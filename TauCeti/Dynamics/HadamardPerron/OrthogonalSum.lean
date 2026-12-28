/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Dynamics.HadamardPerron.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Chord

/-!
# The Hadamard–Perron theorem in an orthogonal sum

Let `V` be a real inner product space which is the orthogonal sum of two subspaces `E`, the unstable
one, and `F = Eᗮ`, the stable one. Let `f n`, for `n : ℤ`, be maps with `f n 0 = 0` which are `C¹`
on the box of points whose components in `E` and `F` have norm less than `r`, and which are
perturbations `(x, y) ↦ (A n x + g n (x, y), B n y + h n (x, y))` of split linear maps with
`‖A n x‖ ≥ μ ‖x‖` and `‖B n‖ ≤ λ`, where the derivatives of `g n` and `h n` have norm at most `δ` on
the box (`TauCeti.HadamardPerron.IsC1PerturbedSplit`).

If `V` is finite-dimensional and `max 1 λ < μ`, then for small slopes `γ` and small `δ` there is
exactly one family of graphs `W n = {x + φ n x : ‖x‖ < r}` of `C¹` maps `φ n : E → F` through zero
with `‖Dφ n‖ < γ`, for which `f n (W n)` meets the box in `W (n + 1)`, `f n` expands distances on
`W n` by more than `μ' = (μ - (1 + γ) δ) / (1 + γ)`, and `W n` contains the points whose backward
orbits stay in the box and decay faster than `ν⁻¹ ^ L` for some `ν` with
`λ' = λ + (1 + γ⁻¹) δ < ν < μ'`. This is `TauCeti.HadamardPerron.exists_isHadamardPerronFamily`. The
threshold for `γ` depends only on `μ` and `λ`, and that for `δ` only on `μ`, `λ` and `γ`: neither
depends on `r` or on the maps.

In infinite dimension the same holds if `E` and `F` are complete and the maps `A n` are surjective
(`TauCeti.HadamardPerron.exists_isHadamardPerronFamily_of_surjective`). Surjectivity cannot be
omitted there: for `r > 0` it follows from the existence of the family
(`TauCeti.HadamardPerron.IsPerturbedSplit.surjective_of_isInvariantFamily`), and it fails for twice
the unilateral shift of `ℓ²`, which satisfies `‖A x‖ = 2 ‖x‖`.

The rate `λ` may be one or larger, so the theorem gives strong unstable manifolds in dominated
splittings.

The two subspaces are kept as separate variables with the hypothesis `Eᗮ = F`, so that the theorem
applies with their roles exchanged, as in `TauCeti.Dynamics.HadamardPerron.Stable`.

The proof transports the maps to the product `E × F`, where
`TauCeti.HadamardPerron.exists_isInvariantFamily` and
`TauCeti.HadamardPerron.IsInvariantFamily.contDiffOn` apply. The norm of `V` is not the maximum norm
of the product; the factor `1 + γ` in `μ'` compares the two norms on the unstable cone.

## Main definitions

* `TauCeti.HadamardPerron.hadamardPerronBox`: the box in an orthogonal sum.
* `TauCeti.HadamardPerron.hadamardPerronGraph`: the graph in `V` of a map `E → F` over a ball.
* `TauCeti.HadamardPerron.IsC1PerturbedSplit`: the hypotheses on each of the maps.
* `TauCeti.HadamardPerron.IsHadamardPerronFamily`: the conclusions on the family of graphs.

## Main results

* `TauCeti.HadamardPerron.mem_hadamardPerronGraph_iff_projection`: the graph in terms of the
  components of its points in `E` and `F`.
* `TauCeti.HadamardPerron.IsC1PerturbedSplit.cone_step`: the unstable cones are invariant, and the
  maps expand the unstable components of their vectors.
* `TauCeti.HadamardPerron.isHadamardPerronFamily_of_isGraphMap`: an invariant family of Lipschitz
  graphs has all the properties in the conclusion of the theorem.
* `TauCeti.HadamardPerron.IsHadamardPerronFamily.eqOn`: uniqueness of the family.
* `TauCeti.HadamardPerron.IsHadamardPerronFamily.fderiv_zero_eq_zero`: if the derivative of every
  `f n` at zero is the split linear map, then the graphs are tangent to `E` at zero.
* `TauCeti.HadamardPerron.exists_isC1PerturbedSplit_of_norm_fderiv_sub_le`: a map whose
  derivative at zero preserves `U` and `Uᗮ`, and whose derivatives on the box are close to that at
  zero, is a `C¹` perturbation of the split linear map given by its derivative at zero.
* `TauCeti.HadamardPerron.IsC1PerturbedSplit.mul_norm_projection_le`: expansion of the components in
  `E` on the graph of a map of small slope.
* `TauCeti.HadamardPerron.RateConditions.exists_isHadamardPerronFamily`: the theorem for given
  constants, complete subspaces and surjective linear parts `A n`.
* `TauCeti.HadamardPerron.exists_isHadamardPerronFamily_of_surjective`: the theorem for complete
  subspaces and surjective linear parts `A n`.
* `TauCeti.HadamardPerron.exists_isHadamardPerronFamily`: the theorem in finite dimension, where the
  maps `A n` are automatically surjective.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open Function Metric Set
open scoped ContDiff NNReal

namespace TauCeti.HadamardPerron

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Defs

variable (E F : Submodule ℝ V)

/-- The box of radius `r` in `V`, for two subspaces `E` and `F`: the points whose orthogonal
projections to `E` and to `F` have norm less than `r`. -/
def hadamardPerronBox [E.HasOrthogonalProjection] [F.HasOrthogonalProjection] (r : ℝ) : Set V :=
  {z | ‖E.orthogonalProjectionOnto z‖ < r ∧ ‖F.orthogonalProjectionOnto z‖ < r}

variable {E F} in
/-- The graph `{x + φ x : x ∈ E, ‖x‖ < r}` in `V` of a map `φ : E → F` over the ball of radius
`r`. -/
def hadamardPerronGraph (r : ℝ) (φ : E → F) : Set V :=
  (fun x : E ↦ (x + φ x : V)) '' ball 0 r

variable [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]

/-- `IsC1PerturbedSplit E F A B μ lam δ r f` says that `f 0 = 0`, that `‖A x‖ ≥ μ ‖x‖` for `x ∈ E`
and `‖B‖ ≤ lam`, and that on the box of radius `r` the map `f` is `C¹` and the components in `E`
and `F` of its derivative differ from `z ↦ A (P_E z)` and `z ↦ B (P_F z)` by at most `δ` in norm. If
`V` is the orthogonal sum of `E` and `F`, this means that
`f (x + y) = (A x + g (x + y)) + (B y + h (x + y))` for `C¹` maps `g` to `E` and `h` to `F` which
vanish at zero and have derivatives of norm at most `δ` on the box. -/
structure IsC1PerturbedSplit (A : E →L[ℝ] E) (B : F →L[ℝ] F) (μ lam : ℝ) (δ : ℝ≥0) (r : ℝ)
    (f : V → V) : Prop where
  map_zero : f 0 = 0
  le_norm_apply : ∀ x, μ * ‖x‖ ≤ ‖A x‖
  opNorm_le : ‖B‖ ≤ lam
  contDiffOn : ContDiffOn ℝ 1 f (hadamardPerronBox E F r)
  norm_fst_fderiv_sub_le : ∀ z ∈ hadamardPerronBox E F r,
    ‖E.orthogonalProjectionOnto ∘L fderiv ℝ f z - A ∘L E.orthogonalProjectionOnto‖ ≤ δ
  norm_snd_fderiv_sub_le : ∀ z ∈ hadamardPerronBox E F r,
    ‖F.orthogonalProjectionOnto ∘L fderiv ℝ f z - B ∘L F.orthogonalProjectionOnto‖ ≤ δ

/-- `IsHadamardPerronFamily E F r γ lam' μ' f φ` collects the conclusions of the Hadamard–Perron
theorem for a family of maps `φ n : E → F` and the maps `f n` of `V`. Each `φ n` vanishes at zero
and, on the ball of radius `r`, is `C¹` with values in the ball of radius `r` and with derivative of
norm less than `γ`; the image under `f n` of the graph of `φ n` meets the box in the graph of
`φ (n + 1)`; `f n` expands distances on the graph of `φ n` by more than `μ'`; and a point `z` lies
on the graph of `φ n` if it has a backward orbit `z = zs 0, zs 1, …` in the box with
`‖zs L‖ < C ν⁻¹ ^ L ‖z‖` for some `C` and some `ν` between `lam'` and `μ'`. -/
structure IsHadamardPerronFamily (r γ lam' μ' : ℝ) (f : ℤ → V → V) (φ : ℤ → E → F) : Prop where
  map_zero : ∀ n, φ n 0 = 0
  contDiffOn : ∀ n, ContDiffOn ℝ 1 (φ n) (ball 0 r)
  mapsTo : ∀ n, MapsTo (φ n) (ball 0 r) (ball 0 r)
  norm_fderiv_lt : ∀ n, ∀ x ∈ ball (0 : E) r, ‖fderiv ℝ (φ n) x‖ < γ
  image_inter : ∀ n, f n '' hadamardPerronGraph r (φ n) ∩ hadamardPerronBox E F r =
    hadamardPerronGraph r (φ (n + 1))
  mul_norm_sub_lt : ∀ n, ∀ y ∈ hadamardPerronGraph r (φ n), ∀ z ∈ hadamardPerronGraph r (φ n),
    y ≠ z → μ' * ‖y - z‖ < ‖f n y - f n z‖
  mem_graph_of_backward : ∀ (n : ℤ) (z : V) (zs : ℕ → V) (C ν : ℝ), lam' < ν → ν < μ' →
    zs 0 = z → (∀ L, zs L ∈ hadamardPerronBox E F r) →
    (∀ L : ℕ, f (n - (L + 1 : ℕ)) (zs (L + 1)) = zs L) → (∀ L, ‖zs L‖ < C * ν⁻¹ ^ L * ‖z‖) →
    z ∈ hadamardPerronGraph r (φ n)

end Defs

section BoxGraph

variable {E F : Submodule ℝ V} {r : ℝ}

section Projection

variable [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]

@[simp]
theorem mem_hadamardPerronBox {z : V} : z ∈ hadamardPerronBox E F r ↔
    ‖E.orthogonalProjectionOnto z‖ < r ∧ ‖F.orthogonalProjectionOnto z‖ < r :=
  Iff.rfl

/-- The box does not depend on the order of the two subspaces. -/
theorem hadamardPerronBox_comm (E F : Submodule ℝ V) [E.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (r : ℝ) : hadamardPerronBox E F r = hadamardPerronBox F E r :=
  ext fun _ ↦ and_comm

theorem zero_mem_hadamardPerronBox (hr : 0 < r) : (0 : V) ∈ hadamardPerronBox E F r := by
  simpa [mem_hadamardPerronBox] using hr

theorem isOpen_hadamardPerronBox : IsOpen (hadamardPerronBox E F r) :=
  (isOpen_lt E.orthogonalProjectionOnto.continuous.norm continuous_const).inter
    (isOpen_lt F.orthogonalProjectionOnto.continuous.norm continuous_const)

theorem convex_hadamardPerronBox : Convex ℝ (hadamardPerronBox E F r) := by
  have h : hadamardPerronBox E F r = E.orthogonalProjectionOnto.toLinearMap ⁻¹' ball 0 r ∩
      F.orthogonalProjectionOnto.toLinearMap ⁻¹' ball 0 r := by
    ext z
    simp [mem_hadamardPerronBox]
  rw [h]
  exact ((convex_ball 0 r).linear_preimage _).inter ((convex_ball 0 r).linear_preimage _)

end Projection

@[simp]
theorem mem_hadamardPerronGraph {φ : E → F} {z : V} :
    z ∈ hadamardPerronGraph r φ ↔ ∃ x : E, ‖x‖ < r ∧ (x + φ x : V) = z := by
  simp [hadamardPerronGraph]

theorem hadamardPerronGraph_congr {φ ψ : E → F} (h : EqOn φ ψ (ball 0 r)) :
    hadamardPerronGraph r φ = hadamardPerronGraph r ψ :=
  image_congr fun x hx ↦ by rw [h hx]

/-- In the orthogonal sum of `E` and `F`, a point lies on the graph of `φ` over the ball exactly
when its component in `E` lies in the ball and is sent by `φ` to its component in `F`. -/
theorem mem_hadamardPerronGraph_iff_projection [E.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (hEF : Eᗮ = F) {φ : E → F} {z : V} :
    z ∈ hadamardPerronGraph r φ ↔ ‖E.orthogonalProjectionOnto z‖ < r ∧
      F.orthogonalProjectionOnto z = φ (E.orthogonalProjectionOnto z) := by
  subst hEF
  rw [mem_hadamardPerronGraph]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [E.orthogonalProjectionOnto_coe_add, E.orthogonalProjectionOnto_orthogonal_coe_add]
    exact ⟨hx, rfl⟩
  · rintro ⟨hz, hφ⟩
    exact ⟨_, hz, by rw [← hφ]; exact E.starProjection_add_starProjection_orthogonal z⟩

/-- In the orthogonal sum of `E` and `F`, the graph over the ball of radius `r` of a map with values
in the ball of radius `r` lies in the box. -/
theorem hadamardPerronGraph_subset_hadamardPerronBox [E.HasOrthogonalProjection]
    [F.HasOrthogonalProjection] (hEF : Eᗮ = F) {φ : E → F} (hφ : MapsTo φ (ball 0 r) (ball 0 r)) :
    hadamardPerronGraph r φ ⊆ hadamardPerronBox E F r := by
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := (mem_hadamardPerronGraph_iff_projection hEF).1 hz
  exact ⟨hz₁, hz₂ ▸ mem_ball_zero_iff.1 (hφ (mem_ball_zero_iff.2 hz₁))⟩

/-- The box of radius `r` lies in the ball of radius `2 r`. -/
theorem hadamardPerronBox_subset_ball [E.HasOrthogonalProjection] :
    hadamardPerronBox E Eᗮ r ⊆ ball (0 : V) (2 * r) := by
  intro z hz
  rw [mem_ball_zero_iff]
  have h : ‖z‖ ≤ ‖E.orthogonalProjectionOnto z‖ + ‖Eᗮ.orthogonalProjectionOnto z‖ := by
    simpa using E.dist_le_dist_orthogonalProjectionOnto_add_dist z 0
  obtain ⟨h₁, h₂⟩ := mem_hadamardPerronBox.1 hz
  linarith

end BoxGraph

/-! ### Transport to the product -/

section Transport

variable {E F : Submodule ℝ V} [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]

/-- The addition map `E × F → V`, for the orthogonal sum `V` of `E` and `F`. -/
private noncomputable def sumEquiv (hEF : Eᗮ = F) : (E × F) ≃L[ℝ] V :=
  E.prodEquivOfIsTopCompl F (hEF ▸ E.isTopCompl_orthogonal)

variable (hEF : Eᗮ = F)

omit [F.HasOrthogonalProjection] in
private theorem sumEquiv_apply (p : E × F) : sumEquiv hEF p = (p.1 + p.2 : V) := by
  simp [sumEquiv]

private theorem sumEquiv_symm_apply (z : V) : (sumEquiv hEF).symm z =
    (E.orthogonalProjectionOnto z, F.orthogonalProjectionOnto z) := by
  subst hEF
  rw [sumEquiv, Submodule.coe_symm_prodEquivOfIsTopCompl]
  exact E.prodEquivOfIsCompl_orthogonal_symm_apply z

private theorem orthogonalProjectionOnto_sumEquiv (p : E × F) :
    E.orthogonalProjectionOnto (sumEquiv hEF p) = p.1 ∧
      F.orthogonalProjectionOnto (sumEquiv hEF p) = p.2 := by
  rw [← Prod.ext_iff (x := (_, _)), ← sumEquiv_symm_apply hEF,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem symm_mem_ball {r : ℝ} {z : V} :
    (sumEquiv hEF).symm z ∈ ball 0 r ↔ z ∈ hadamardPerronBox E F r := by
  rw [sumEquiv_symm_apply, mem_ball_zero_iff, Prod.norm_mk, max_lt_iff, mem_hadamardPerronBox]

private theorem image_sumEquiv_ball (r : ℝ) :
    sumEquiv hEF '' ball 0 r = hadamardPerronBox E F r := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  exact ext fun z ↦ symm_mem_ball hEF

omit [F.HasOrthogonalProjection] in
private theorem image_sumEquiv_graphOn (r : ℝ) (φ : E → F) :
    sumEquiv hEF '' (ball 0 r).graphOn φ = hadamardPerronGraph r φ := by
  simp only [graphOn, image_image, hadamardPerronGraph, sumEquiv_apply]

include hEF

/-- On the unstable cone of slope `γ > 0`, the norm of a nonzero vector is less than `1 + γ` times
the norm of its component in `E`. -/
private theorem norm_lt_of_cone {γ : ℝ} (hγ : 0 < γ) {z : V} (hz : z ≠ 0)
    (hcone : ‖F.orthogonalProjectionOnto z‖ ≤ γ * ‖E.orthogonalProjectionOnto z‖) :
    ‖z‖ < (1 + γ) * ‖E.orthogonalProjectionOnto z‖ := by
  have hpos : 0 < ‖E.orthogonalProjectionOnto z‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h ↦ hz (norm_le_zero_iff.1 ?_)
    have : ‖z‖ ≤ ‖E.orthogonalProjectionOnto z‖ + ‖F.orthogonalProjectionOnto z‖ := by
      subst hEF
      simpa using E.dist_le_dist_orthogonalProjectionOnto_add_dist z 0
    rw [h, mul_zero] at hcone
    linarith
  have hsq : ‖z‖ ^ 2 = ‖E.orthogonalProjectionOnto z‖ ^ 2 + ‖F.orthogonalProjectionOnto z‖ ^ 2 := by
    subst hEF
    exact Submodule.norm_sq_eq_add_norm_sq_projection z E
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have := pow_le_pow_left₀ (norm_nonneg _) hcone 2
  nlinarith [mul_pos hγ (pow_pos hpos 2)]

namespace IsC1PerturbedSplit

variable {A : E →L[ℝ] E} {B : F →L[ℝ] F} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ} {f : V → V}

omit hEF in
theorem differentiableAt (hf : IsC1PerturbedSplit E F A B μ lam δ r f) {z : V}
    (hz : z ∈ hadamardPerronBox E F r) : DifferentiableAt ℝ f z :=
  (hf.contDiffOn.differentiableOn one_ne_zero).differentiableAt
    (isOpen_hadamardPerronBox.mem_nhds hz)

/-- The mean value inequality for one component of `f` minus its linear part. -/
private theorem norm_component_sub_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hf : IsC1PerturbedSplit E F A B μ lam δ r f) {p C : V →L[ℝ] G}
    (hp : ∀ z ∈ hadamardPerronBox E F r, ‖p ∘L fderiv ℝ f z - C‖ ≤ δ) {z z' : V}
    (hz : z ∈ hadamardPerronBox E F r) (hz' : z' ∈ hadamardPerronBox E F r) :
    ‖(p (f z) - C z) - (p (f z') - C z')‖ ≤ δ * (‖E.orthogonalProjectionOnto z -
      E.orthogonalProjectionOnto z'‖ + ‖F.orthogonalProjectionOnto z -
        F.orthogonalProjectionOnto z'‖) := by
  have h := convex_hadamardPerronBox.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ p (f z) - C z)
    (fun w hw ↦ ((p.hasFDerivAt.comp w (hf.differentiableAt hw).hasFDerivAt).sub
      C.hasFDerivAt).hasFDerivWithinAt) hp hz' hz
  refine h.trans (mul_le_mul_of_nonneg_left ?_ δ.coe_nonneg)
  subst hEF
  simpa only [dist_eq_norm] using E.dist_le_dist_orthogonalProjectionOnto_add_dist z z'

/-- In the coordinates of `E × F`, the map `f` is a perturbed split map. -/
private theorem isPerturbedSplit (hf : IsC1PerturbedSplit E F A B μ lam δ r f) :
    IsPerturbedSplit A B μ lam δ r fun p ↦ (sumEquiv hEF).symm (f (sumEquiv hEF p)) := by
  have hmem {p : E × F} (hp : p ∈ ball 0 r) : sumEquiv hEF p ∈ hadamardPerronBox E F r :=
    image_sumEquiv_ball hEF r ▸ mem_image_of_mem _ hp
  have h := orthogonalProjectionOnto_sumEquiv hEF
  refine ⟨by simp [hf.map_zero], hf.le_norm_apply, hf.opNorm_le, fun p hp q hq ↦ ?_,
    fun p hp q hq ↦ ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply, h, sumEquiv_symm_apply] using
      hf.norm_component_sub_le hEF hf.norm_fst_fderiv_sub_le (hmem hp) (hmem hq)
  · simpa only [ContinuousLinearMap.comp_apply, h, sumEquiv_symm_apply] using
      hf.norm_component_sub_le hEF hf.norm_snd_fderiv_sub_le (hmem hp) (hmem hq)

private theorem contDiffOn_symm_comp (hf : IsC1PerturbedSplit E F A B μ lam δ r f) :
    ContDiffOn ℝ 1 (fun p ↦ (sumEquiv hEF).symm (f (sumEquiv hEF p))) (ball 0 r) :=
  (sumEquiv hEF).symm.contDiff.comp_contDiffOn (hf.contDiffOn.comp
    (sumEquiv hEF).contDiff.contDiffOn fun _ hp ↦
      image_sumEquiv_ball hEF r ▸ mem_image_of_mem _ hp)

/-- **Invariance and expansion of the unstable cones.** Let `V` be the orthogonal sum of `E` and
`F`. Assume the smallness condition `δ (1 + γ) ^ 2 ≤ γ (μ - λ)`. If the difference of two points of
the box has components `Δx` and `Δy` with `‖Δy‖ ≤ γ ‖Δx‖`, then the components `Δx'` and `Δy'` of
the difference of their images satisfy `‖Δy'‖ ≤ γ ‖Δx'‖` and `(μ - (1 + γ) δ) ‖Δx‖ ≤ ‖Δx'‖`. -/
theorem cone_step (hf : IsC1PerturbedSplit E F A B μ lam δ r f)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) {z z' : V} (hz : z ∈ hadamardPerronBox E F r)
    (hz' : z' ∈ hadamardPerronBox E F r) (hcone : ‖F.orthogonalProjectionOnto (z - z')‖ ≤
      γ * ‖E.orthogonalProjectionOnto (z - z')‖) :
    ‖F.orthogonalProjectionOnto (f z - f z')‖ ≤ γ * ‖E.orthogonalProjectionOnto (f z - f z')‖ ∧
      (μ - (1 + γ) * δ) * ‖E.orthogonalProjectionOnto (z - z')‖ ≤
        ‖E.orthogonalProjectionOnto (f z - f z')‖ := by
  rw [map_sub, map_sub] at hcone
  have key := (hf.isPerturbedSplit hEF).cone_step hsmall ((symm_mem_ball hEF).2 hz)
    ((symm_mem_ball hEF).2 hz') (by simpa only [sumEquiv_symm_apply] using hcone)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at key
  simpa only [sumEquiv_symm_apply, ← map_sub] using key

end IsC1PerturbedSplit

variable {A : ℤ → E →L[ℝ] E} {B : ℤ → F →L[ℝ] F} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ} {f : ℤ → V → V}
  {φ : ℤ → E → F}

/-- The image condition in `V` and that in the coordinates of `E × F`. -/
private theorem image_inter_iff (n : ℤ) :
    (fun p ↦ (sumEquiv hEF).symm (f n (sumEquiv hEF p))) '' (ball 0 r).graphOn (φ n) ∩ ball 0 r =
        (ball 0 r).graphOn (φ (n + 1)) ↔
      f n '' hadamardPerronGraph r (φ n) ∩ hadamardPerronBox E F r =
        hadamardPerronGraph r (φ (n + 1)) := by
  rw [← (sumEquiv hEF).injective.image_injective.eq_iff, image_inter (sumEquiv hEF).injective,
    image_sumEquiv_ball, image_sumEquiv_graphOn, ← image_sumEquiv_graphOn hEF r (φ n), image_image,
    image_image]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- The maps of a family as in the Hadamard–Perron theorem give an invariant family of Lipschitz
graphs in the coordinates of `E × F`. -/
private theorem IsHadamardPerronFamily.isInvariantFamily {lam' μ' : ℝ}
    (hφ : IsHadamardPerronFamily E F r γ lam' μ' f φ) :
    IsInvariantFamily (fun n p ↦ (sumEquiv hEF).symm (f n (sumEquiv hEF p))) γ r φ where
  isGraphMap n := isGraphMap_of_norm_fderiv_le ((hφ.contDiffOn n).differentiableOn one_ne_zero)
    (fun x hx ↦ (hφ.norm_fderiv_lt n x hx).le) (hφ.map_zero n)
  image_inter n := (image_inter_iff hEF n).2 (hφ.image_inter n)

/-- **Lipschitz invariant graphs have all the properties of the Hadamard–Perron theorem.** Let `V`
be the orthogonal sum of `E` and `F`, and let `f n` be `C¹` perturbations of split linear maps with
uniform constants which satisfy `RateConditions μ λ γ δ`, with the strict smallness condition
`δ (1 + γ) ^ 2 < γ (μ - λ)`. If the maps `φ n : E → F` through zero are `γ`-Lipschitz on the ball
and the image under `f n` of the graph of `φ n` meets the box in the graph of `φ (n + 1)`, then the
maps `φ n` are `C¹` with derivatives of norm less than `γ`, and their graphs have the expansion
property and contain the points with fast decaying backward orbits. -/
theorem isHadamardPerronFamily_of_isGraphMap [CompleteSpace E] [CompleteSpace F]
    (hf : ∀ n, IsC1PerturbedSplit E F (A n) (B n) μ lam δ r (f n))
    (h : RateConditions μ lam γ δ) (hsmall : δ * (1 + γ) ^ 2 < γ * (μ - lam))
    (hφγ : ∀ n, IsGraphMap γ r (φ n))
    (himage : ∀ n, f n '' hadamardPerronGraph r (φ n) ∩ hadamardPerronBox E F r =
      hadamardPerronGraph r (φ (n + 1))) :
    IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f φ := by
  have hφ : IsInvariantFamily (fun n p ↦ (sumEquiv hEF).symm (f n (sumEquiv hEF p))) γ r φ :=
    ⟨hφγ, fun n ↦ (image_inter_iff hEF n).2 (himage n)⟩
  have hγ₀ : (0 : ℝ) < γ := by exact_mod_cast h.slope_pos
  have hf' (n : ℤ) := (hf n).isPerturbedSplit hEF
  have hfd (n : ℤ) := (hf n).contDiffOn_symm_comp hEF
  have hmem (n : ℤ) {z : V} (hz : z ∈ hadamardPerronGraph r (φ n)) :
      ∃ x ∈ ball (0 : E) r, sumEquiv hEF (x, φ n x) = z := by
    rwa [← image_sumEquiv_graphOn hEF, graphOn, image_image] at hz
  refine ⟨fun n ↦ (hφ.isGraphMap n).map_zero,
    hφ.contDiffOn hf' h.slope_le_one h.cone_gap h.weighted_gap hfd, fun n x hx ↦ ?_,
    fun n x hx ↦ hφ.norm_fderiv_lt hf' h.slope_le_one hsmall h.weighted_gap hfd n hx,
    himage, fun n y hy z hz hyz ↦ ?_,
    fun n z zs C ν hν _ hz₀ hbox horbit hdecay ↦ ?_⟩
  · have := (hφ.isGraphMap n).mk_mem_ball h.slope_le_one hx
    exact mem_ball_zero_iff.2 ((norm_snd_le _).trans_lt (mem_ball_zero_iff.1 this))
  · -- the difference of two points of the graph lies in the unstable cone
    obtain ⟨x, hx, rfl⟩ := hmem n hy
    obtain ⟨x', hx', rfl⟩ := hmem n hz
    have hx₁ : sumEquiv hEF (x, φ n x) ∈ hadamardPerronBox E F r :=
      image_sumEquiv_ball hEF r ▸
        mem_image_of_mem _ ((hφ.isGraphMap n).mk_mem_ball h.slope_le_one hx)
    have hx₁' : sumEquiv hEF (x', φ n x') ∈ hadamardPerronBox E F r :=
      image_sumEquiv_ball hEF r ▸
        mem_image_of_mem _ ((hφ.isGraphMap n).mk_mem_ball h.slope_le_one hx')
    have hcone : ‖F.orthogonalProjectionOnto (sumEquiv hEF (x, φ n x) - sumEquiv hEF (x', φ n x'))‖
        ≤ γ * ‖E.orthogonalProjectionOnto
          (sumEquiv hEF (x, φ n x) - sumEquiv hEF (x', φ n x'))‖ := by
      simp only [map_sub, orthogonalProjectionOnto_sumEquiv hEF]
      exact (hφ.isGraphMap n).norm_sub_le hx hx'
    have hlt := norm_lt_of_cone hEF hγ₀ (sub_ne_zero.2 hyz) hcone
    refine lt_of_lt_of_le ?_ (((hf n).cone_step hEF h.cone_gap hx₁ hx₁' hcone).2.trans
      (E.norm_orthogonalProjectionOnto_apply_le _))
    rw [unstableRate_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), mul_assoc,
      mul_comm ‖_‖ (1 + (γ : ℝ))]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_one.trans h.one_lt_expansion)
  · -- the backward orbit in the coordinates of `E × F` decays at the rate `ν`
    have hν' : lam + δ * (1 + γ) < ν := h.weighted_le_stableRate.trans_lt hν
    have hle (w : V) : ‖(sumEquiv hEF).symm w‖ ≤ ‖w‖ := by
      rw [sumEquiv_symm_apply]
      exact max_le (E.norm_orthogonalProjectionOnto_apply_le w)
        (F.norm_orthogonalProjectionOnto_apply_le w)
    have key := hφ.mem_graphOn_of_backward hf' h.slope_le_one h.cone_gap (n := n)
      (z := fun L ↦ (sumEquiv hEF).symm (zs L)) (fun L ↦ (symm_mem_ball hEF).2 (hbox L))
      (fun L ↦ by simp only [ContinuousLinearEquiv.apply_symm_apply, horbit L]) (C := C * ‖z‖) hν'
      fun L ↦ (hle _).trans ((hdecay L).le.trans_eq (by ring))
    rw [← image_sumEquiv_graphOn hEF]
    exact ⟨_, key, by rw [ContinuousLinearEquiv.apply_symm_apply, hz₀]⟩

/-- **Uniqueness in the Hadamard–Perron theorem.** Let `V` be the orthogonal sum of `E` and `F`, and
let `f n` be `C¹` perturbations of split linear maps with uniform constants
(`IsC1PerturbedSplit`), where `γ ≤ 1`, `δ (1 + γ) ^ 2 ≤ γ (μ - λ)` and
`λ + δ (1 + γ) < μ - (1 + γ) δ`, as under `RateConditions μ λ γ δ`. Two families of graphs with the
properties of the theorem for the maps `f n`, for the same slope `γ`, agree on the ball. Their rates
`λ'` and `μ'` may differ: of the properties in `IsHadamardPerronFamily`, only the condition
`φ n 0 = 0`, the regularity of the maps, the bound on their derivatives and the image condition are
used. -/
theorem IsHadamardPerronFamily.eqOn {ψ : ℤ → E → F} {lam₁ μ₁ lam₂ μ₂ : ℝ}
    (hφ : IsHadamardPerronFamily E F r γ lam₁ μ₁ f φ)
    (hψ : IsHadamardPerronFamily E F r γ lam₂ μ₂ f ψ)
    (hf : ∀ n, IsC1PerturbedSplit E F (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    (n : ℤ) : EqOn (φ n) (ψ n) (ball 0 r) :=
  (hφ.isInvariantFamily hEF).eqOn (hψ.isInvariantFamily hEF) (fun n ↦ (hf n).isPerturbedSplit hEF)
    hγ hsmall hgap n

/-- **Tangency at zero.** Let `V` be the orthogonal sum of `E` and `F`, let `r > 0`, and let `f n`
be `C¹` perturbations of split linear maps with uniform constants, with the inequalities between the
rates of `IsHadamardPerronFamily.eqOn`. If the derivative of every `f n` at zero is the split linear
map `x + y ↦ A n x + B n y`, then the derivatives at zero of the maps of a family as in the
Hadamard–Perron theorem vanish: the graphs are tangent to `E`. -/
theorem IsHadamardPerronFamily.fderiv_zero_eq_zero [CompleteSpace E] [CompleteSpace F]
    {lam' μ' : ℝ} (hφ : IsHadamardPerronFamily E F r γ lam' μ' f φ)
    (hf : ∀ n, IsC1PerturbedSplit E F (A n) (B n) μ lam δ r (f n)) (hγ : γ ≤ 1)
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    (hr : 0 < r) (hf0 : ∀ n (x : E) (y : F), fderiv ℝ (f n) 0 (x + y : V) = A n x + B n y)
    (n : ℤ) : fderiv ℝ (φ n) 0 = 0 := by
  refine (hφ.isInvariantFamily hEF).fderiv_zero_eq_zero (fun n ↦ (hf n).isPerturbedSplit hEF) hγ
    hsmall hgap (fun n ↦ (hf n).contDiffOn_symm_comp hEF) hr (fun n ↦ ?_) n
  have hd : HasFDerivAt (f n) (fderiv ℝ (f n) 0) (sumEquiv hEF 0) := by
    rw [_root_.map_zero]
    exact ((hf n).differentiableAt (zero_mem_hadamardPerronBox hr)).hasFDerivAt
  have hd' : HasFDerivAt (fun p ↦ (sumEquiv hEF).symm (f n (sumEquiv hEF p)))
      (((sumEquiv hEF).symm : V →L[ℝ] E × F) ∘L fderiv ℝ (f n) 0 ∘L
        (sumEquiv hEF : E × F →L[ℝ] V)) 0 :=
    (sumEquiv hEF).symm.hasFDerivAt.comp 0 (hd.comp 0 (sumEquiv hEF).hasFDerivAt)
  rw [hd'.fderiv]
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearEquiv.symm_apply_eq, sumEquiv_apply, sumEquiv_apply, hf0]
  simp

end Transport

/-- **Perturbations of the derivative at zero.** Let `U` be a subspace with an orthogonal
projection, and let `f` be a map with `f 0 = 0`, whose derivative at zero maps `U` and `Uᗮ` into
themselves, expands the vectors of `U` at least by `μ` and those of `Uᗮ` at most by `λ`. If `f` is
`C¹` on the box of radius `r` and its derivatives there differ by at most `δ` from that at zero,
then on this box `f` is a `C¹` perturbation, with constants `μ`, `λ` and `δ`, of a split linear map,
in the sense of `IsC1PerturbedSplit`, and the split linear map is the derivative at zero. -/
theorem exists_isC1PerturbedSplit_of_norm_fderiv_sub_le {U : Submodule ℝ V}
    [U.HasOrthogonalProjection] {f : V → V} {μ lam : ℝ} {δ : ℝ≥0} {r : ℝ} (h0 : f 0 = 0)
    (hf : ContDiffOn ℝ 1 f (hadamardPerronBox U Uᗮ r)) (hU : ∀ u ∈ U, fderiv ℝ f 0 u ∈ U)
    (hU' : ∀ u ∈ Uᗮ, fderiv ℝ f 0 u ∈ Uᗮ) (hμ : ∀ u ∈ U, μ * ‖u‖ ≤ ‖fderiv ℝ f 0 u‖)
    (hlam₀ : 0 ≤ lam) (hlam : ∀ u ∈ Uᗮ, ‖fderiv ℝ f 0 u‖ ≤ lam * ‖u‖)
    (hδ : ∀ z ∈ hadamardPerronBox U Uᗮ r, ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ δ) :
    ∃ (A : U →L[ℝ] U) (B : Uᗮ →L[ℝ] Uᗮ), IsC1PerturbedSplit U Uᗮ A B μ lam δ r f ∧
      ∀ (x : U) (y : Uᗮ), fderiv ℝ f 0 (x + y : V) = A x + B y := by
  set T := fderiv ℝ f 0
  let A : U →L[ℝ] U := T.restrict hU
  let B : Uᗮ →L[ℝ] Uᗮ := T.restrict hU'
  have hT (x : U) (y : Uᗮ) : T (x + y : V) = A x + B y := by
    rw [map_add, ContinuousLinearMap.coe_restrict_apply, ContinuousLinearMap.coe_restrict_apply]
  -- the components of `T z` are the images under `A` and `B` of the components of `z`
  have hTz (z : V) : T z =
      A (U.orthogonalProjectionOnto z) + B (Uᗮ.orthogonalProjectionOnto z) := by
    rw [← hT, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, U.starProjection_add_starProjection_orthogonal]
  have hA' : A ∘L U.orthogonalProjectionOnto = U.orthogonalProjectionOnto ∘L T := by
    ext1 z
    simp only [ContinuousLinearMap.comp_apply]
    rw [hTz z, U.orthogonalProjectionOnto_coe_add]
  have hB' : B ∘L Uᗮ.orthogonalProjectionOnto = Uᗮ.orthogonalProjectionOnto ∘L T := by
    ext1 z
    simp only [ContinuousLinearMap.comp_apply]
    rw [hTz z, U.orthogonalProjectionOnto_orthogonal_coe_add]
  have hcomp (W : Submodule ℝ V) [W.HasOrthogonalProjection] {z : V}
      (hz : z ∈ hadamardPerronBox U Uᗮ r) :
      ‖W.orthogonalProjectionOnto ∘L fderiv ℝ f z - W.orthogonalProjectionOnto ∘L T‖ ≤ δ := by
    rw [← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) W.orthogonalProjectionOnto_norm_le).trans (hδ z hz)
  exact ⟨A, B, ⟨h0, fun u ↦ hμ u u.property,
    ContinuousLinearMap.opNorm_le_bound _ hlam₀ fun u ↦ hlam u u.property, hf,
    fun z hz ↦ hA' ▸ hcomp U hz, fun z hz ↦ hB' ▸ hcomp Uᗮ hz⟩, hT⟩

/-- **The Hadamard–Perron theorem for given constants.** Let `V` be the orthogonal sum of the
complete subspaces `E` and `F`, and let `f n`, for `n : ℤ`, be `C¹` perturbations of split linear
maps with surjective unstable parts `A n` and uniform constants which satisfy
`RateConditions μ λ γ δ`, with the strict smallness condition `δ (1 + γ) ^ 2 < γ (μ - λ)`. Then
there is a family of graphs of maps `φ n : E → F` with the properties of `IsHadamardPerronFamily`,
and the maps of any other such family agree with `φ n` on the ball. -/
theorem RateConditions.exists_isHadamardPerronFamily {E F : Submodule ℝ V} [CompleteSpace E]
    [CompleteSpace F] (hEF : Eᗮ = F) {μ lam : ℝ} {γ δ : ℝ≥0} (h : RateConditions μ lam γ δ)
    (hsmall : δ * (1 + γ) ^ 2 < γ * (μ - lam)) {A : ℤ → E →L[ℝ] E} {B : ℤ → F →L[ℝ] F} {r : ℝ}
    {f : ℤ → V → V} (hf : ∀ n, IsC1PerturbedSplit E F (A n) (B n) μ lam δ r (f n))
    (hA : ∀ n, Surjective (A n)) :
    ∃ φ, IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f φ ∧
      ∀ ψ, IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f ψ →
        ∀ n, EqOn (ψ n) (φ n) (ball 0 r) := by
  obtain ⟨φ, hφ⟩ := exists_isInvariantFamily (fun n ↦ (hf n).isPerturbedSplit hEF) hA h
  have hφ' := isHadamardPerronFamily_of_isGraphMap hEF hf h hsmall hφ.isGraphMap
    fun n ↦ (image_inter_iff hEF n).1 (hφ.image_inter n)
  exact ⟨φ, hφ', fun ψ hψ ↦ hψ.eqOn hEF hφ' hf h.slope_le_one h.cone_gap h.weighted_gap⟩

/-- In a finite-dimensional space, the unstable linear part of a perturbed split map with rate
`μ > 0` is surjective, since `‖A x‖ ≥ μ ‖x‖`. -/
theorem IsC1PerturbedSplit.surjective {E F : Submodule ℝ V} [FiniteDimensional ℝ E]
    [F.HasOrthogonalProjection] {A : E →L[ℝ] E} {B : F →L[ℝ] F} {μ lam : ℝ} {δ : ℝ≥0} {r : ℝ}
    {f : V → V} (hf : IsC1PerturbedSplit E F A B μ lam δ r f) (hμ : 0 < μ) : Surjective A := by
  refine LinearMap.surjective_of_injective (f := A.toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  have hx' := hf.le_norm_apply x
  have hx₀ : A x = 0 := by simpa using hx
  rw [hx₀, norm_zero] at hx'
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right hx' hμ)

/-- Let `φ : E → F` be a map of slope at most `γ` with `φ 0 = 0`, which maps the ball of radius `r`
into the ball of radius `r`. If `δ (1 + γ) ^ 2 ≤ γ (μ - λ)`, then a perturbed split map expands the
components in `E` of the points of the graph of `φ` at least by the factor `μ - (1 + γ) δ`. -/
theorem IsC1PerturbedSplit.mul_norm_projection_le {E F : Submodule ℝ V}
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection] (hEF : Eᗮ = F) {A : E →L[ℝ] E}
    {B : F →L[ℝ] F} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ} {f : V → V}
    (hf : IsC1PerturbedSplit E F A B μ lam δ r f) (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam))
    {φ : E → F} (hφ : IsGraphMap γ r φ) (hmaps : MapsTo φ (ball 0 r) (ball 0 r)) {z : V}
    (hz : z ∈ hadamardPerronGraph r φ) :
    (μ - (1 + γ) * δ) * ‖E.orthogonalProjectionOnto z‖ ≤ ‖E.orthogonalProjectionOnto (f z)‖ := by
  obtain ⟨hz₁, hz₂⟩ := (mem_hadamardPerronGraph_iff_projection hEF).1 hz
  have h := (hf.cone_step hEF hsmall (hadamardPerronGraph_subset_hadamardPerronBox hEF hmaps hz)
    (zero_mem_hadamardPerronBox ((norm_nonneg _).trans_lt hz₁)) (by
      rw [sub_zero, hz₂]
      exact hφ.norm_apply_le (mem_ball_zero_iff.2 hz₁))).2
  rwa [hf.map_zero, sub_zero, sub_zero] at h

/-- **The Hadamard–Perron theorem**, for complete subspaces. Let `V` be the orthogonal sum of `E`
and `F`, and let `max 1 λ < μ`. For every small enough slope `γ > 0` there is `δ₀ > 0` such that for
`δ < δ₀` the rates `λ' = λ + (1 + γ⁻¹) δ` and `μ' = (μ - (1 + γ) δ) / (1 + γ)` satisfy
`max 1 λ' < μ'` and the following holds. Let `f n`, for `n : ℤ`, be `C¹` perturbations of size `δ`,
on the box of radius `r`, of split linear maps with rates `μ` and `λ` and surjective unstable parts
`A n`. Then there is a family of graphs of maps `φ n : E → F` with the properties of
`IsHadamardPerronFamily`, and the maps of any other such family agree with `φ n` on the ball. -/
theorem exists_isHadamardPerronFamily_of_surjective {E F : Submodule ℝ V} [CompleteSpace E]
    [CompleteSpace F] (hEF : Eᗮ = F) {μ lam : ℝ} (hμ : max 1 lam < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀,
      RateConditions μ lam γ δ ∧
      ∀ (A : ℤ → E →L[ℝ] E) (B : ℤ → F →L[ℝ] F) (r : ℝ) (f : ℤ → V → V),
        (∀ n, IsC1PerturbedSplit E F (A n) (B n) μ lam δ r (f n)) → (∀ n, Surjective (A n)) →
          ∃ φ, IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f φ ∧
            ∀ ψ, IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f ψ →
              ∀ n, EqOn (ψ n) (φ n) (ball 0 r) := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_slope_threshold hμ
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hrates⟩ := H γ hγ hγγ₀
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨hrates δ hδ, fun A B r f hf hA ↦ ?_⟩⟩
  have h := hrates δ hδ
  -- the smallness condition for a slightly larger `δ` gives the strict one for `δ`
  have hsmall : δ * (1 + γ) ^ 2 < γ * (μ - lam) := by
    obtain ⟨δ', hδδ', hδ'⟩ := exists_between hδ
    exact (mul_lt_mul_of_pos_right (NNReal.coe_lt_coe.2 hδδ') (by positivity)).trans_le
      (hrates δ' hδ').cone_gap
  exact h.exists_isHadamardPerronFamily hEF hsmall hf hA

/-- **The Hadamard–Perron theorem.** Let the finite-dimensional space `V` be the orthogonal sum of
`E` and `F`, and let `max 1 λ < μ`. For every small enough slope `γ > 0` there is `δ₀ > 0` such that
for `δ < δ₀` the rates `λ' = λ + (1 + γ⁻¹) δ` and `μ' = (μ - (1 + γ) δ) / (1 + γ)` satisfy
`max 1 λ' < μ'` and the following holds. Let `f n`, for `n : ℤ`, be `C¹` perturbations of size `δ`,
on the box of radius `r`, of split linear maps with rates `μ` and `λ`.

There is a family of graphs of maps `φ n : E → F` with the properties of `IsHadamardPerronFamily`,
and the maps of any other such family agree with `φ n` on the ball. Moreover the cones
`‖Δy‖ ≤ γ ‖Δx‖` are invariant under differences of images, and the unstable component of the
differences in them is multiplied by at least `μ - (1 + γ) δ > 1`. -/
theorem exists_isHadamardPerronFamily [FiniteDimensional ℝ V] {E F : Submodule ℝ V}
    (hEF : Eᗮ = F) {μ lam : ℝ} (hμ : max 1 lam < μ) :
    ∃ γ₀ : ℝ≥0, 0 < γ₀ ∧ ∀ γ, 0 < γ → γ < γ₀ → ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ ∀ δ < δ₀,
      max 1 (stableRate lam γ δ) < unstableRate μ γ δ ∧ 1 < μ - (1 + γ) * δ ∧
      ∀ (A : ℤ → E →L[ℝ] E) (B : ℤ → F →L[ℝ] F) (r : ℝ) (f : ℤ → V → V),
        (∀ n, IsC1PerturbedSplit E F (A n) (B n) μ lam δ r (f n)) →
          (∃ φ, IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f φ ∧
            ∀ ψ, IsHadamardPerronFamily E F r γ (stableRate lam γ δ) (unstableRate μ γ δ) f ψ →
              ∀ n, EqOn (ψ n) (φ n) (ball 0 r)) ∧
          ∀ n, ∀ z ∈ hadamardPerronBox E F r, ∀ z' ∈ hadamardPerronBox E F r,
            ‖F.orthogonalProjectionOnto (z - z')‖ ≤ γ * ‖E.orthogonalProjectionOnto (z - z')‖ →
            ‖F.orthogonalProjectionOnto (f n z - f n z')‖ ≤
                γ * ‖E.orthogonalProjectionOnto (f n z - f n z')‖ ∧
              (μ - (1 + γ) * δ) * ‖E.orthogonalProjectionOnto (z - z')‖ ≤
                ‖E.orthogonalProjectionOnto (f n z - f n z')‖ := by
  obtain ⟨γ₀, hγ₀, H⟩ := exists_isHadamardPerronFamily_of_surjective hEF hμ
  refine ⟨γ₀, hγ₀, fun γ hγ hγγ₀ ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, H'⟩ := H γ hγ hγγ₀
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨h, H''⟩ := H' δ hδ
  exact ⟨h.rate_gap, h.one_lt_expansion, fun A B r f hf ↦ ⟨H'' A B r f hf fun n ↦
    (hf n).surjective ((zero_lt_one.trans_le (le_max_left ..)).trans hμ),
    fun n z hz z' hz' ↦ (hf n).cone_step hEF h.cone_gap hz hz'⟩⟩

end TauCeti.HadamardPerron
