/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.NearestPoint
import TauCeti.Analysis.Calculus.DifferentialForm.Gradient
import TauCeti.Geometry.Manifold.TubularNeighborhood.NormalFrame
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The tube primitive of a totally real submanifold

Let `L` be a submanifold of a real inner product space `V`, let `p` be a retraction of a
neighbourhood of `L` onto `L` whose displacement `q - p q` is normal to `L` at `p q`, such as the
nearest-point retraction, and let `J` be a field of endomorphisms of `V`. The one-form

`β_q(ζ) = ⟪J(p q) (q - p q), dp_q ζ⟫`

(`TauCeti.tubePrimitive`) is McDuff and Salamon's primitive `β_(y, ν)(ζ) = -g(J⁻¹ ν, dπ ζ)` on the
normal tube `y + ν` around `L`, for `J² = -1`. It is the curved version of the linear model
`TauCeti.IsMaximalTotallyReal.normalPrimitive`: it vanishes along `L`, it is bounded by the
distance to `L`, and when `L` is totally real for `J` and orthogonal to its image `J T L`, as a
Lagrangian submanifold of `ℂⁿ` is for `J = i`, its exterior derivative tames `J` near `L`. These
are the properties used to remove boundary punctures of holomorphic curves with boundary on a
curved totally real submanifold: Stokes' formula with `β` bounds the energy of a half-disc near
the puncture by the square of the length of its boundary arc, since `β` vanishes on `T L` and is
small near `L`.

The computation rests on one observation. At a point `y` of `L` every term of the derivative of
`β` which differentiates `J ∘ p` or `dp` is multiplied by the displacement `y - p y = 0`, so

`dβ_y(v, w) = ⟪J y (v - dp_y v), dp_y w⟫ - ⟪J y (w - dp_y w), dp_y v⟫`

(`TauCeti.extDeriv_tubePrimitive_apply_pair_of_isFixedPt`). When `dp_y` is the orthogonal
projection onto the tangent space `T = Nᗮ` and `J y` exchanges `T` and the normal space `N`, this
gives
`dβ_y(v, J y v) = ‖J y (P_N v)‖² + ‖P_T v‖²`, which is positive for `v ≠ 0`
(`TauCeti.extDeriv_tubePrimitive_apply_map_self`). For a retraction with normal displacement the
derivative `dp_y` is that projection
(`TauCeti.hasFDerivAt_comp_of_eventually_sub_mem_normalSubspace`), so `dβ` tames `J` along `L`
(`TauCeti.extDeriv_tubePrimitive_comp_apply_map_self_pos`). For a compact `C³` embedded
submanifold and the nearest-point retraction, positivity on the compact set `L` spreads to a
uniform bound `c ‖v‖² ≤ dβ_q(v, J q v)` on a thickening of `L`, and the bound
`‖β_q‖ ≤ ‖J(p q)‖ ‖q - p q‖ ‖dp_q‖` becomes `‖β_q‖ ≤ C dist(q, L)`
(`TauCeti.exists_tubePrimitive_comp_nearestPoint`).

## Main definitions

* `TauCeti.tubePrimitive`: the one-form `β_q(ζ) = ⟪J(p q) (q - p q), dp_q ζ⟫`.

## Main results

* `TauCeti.tubePrimitive_eq_zero_of_isFixedPt`: `β` vanishes at the fixed points of `p`.
* `TauCeti.norm_tubePrimitive_le`: `‖β_q‖ ≤ ‖J(p q)‖ ‖q - p q‖ ‖dp_q‖`.
* `TauCeti.contDiffOn_tubePrimitive`: `β` is `C^n` where `p` is `C^(n + 1)` and `J ∘ p` is `C^n`.
* `TauCeti.extDeriv_tubePrimitive_apply_pair_of_isFixedPt`: the exterior derivative of `β` at a
  fixed point of `p`.
* `TauCeti.extDeriv_tubePrimitive_apply_map_self` and
  `TauCeti.extDeriv_tubePrimitive_apply_map_self_pos`: `dβ_y(v, J y v)` when `dp_y` is an
  orthogonal projection exchanged with its complement by `J y`, and its positivity.
* `TauCeti.extDeriv_tubePrimitive_comp_apply_map_self_pos`: for a retraction with normal
  displacement onto a submanifold that is totally real for `J` and orthogonal to its image, `dβ`
  tames `J` along the submanifold.
* `TauCeti.exists_tubePrimitive_comp_nearestPoint`: for a compact embedded submanifold and its
  nearest-point retraction, `β` is `C¹` near the submanifold, vanishes along it, is bounded by a
  multiple of the distance to it, and `dβ` tames `J` with a uniform constant on a thickening.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52** (2012), Section 4.5 (the primitive on a tube around a totally
  real submanifold, in the removal of boundary singularities).
-/

public section

open Set Function Filter Topology Metric ContinuousAlternatingMap
open scoped Manifold InnerProductSpace ContDiff

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Retraction

variable {J : V → V →L[ℝ] V} {p : V → V}

/-- The covector field `q ↦ ⟪J(p q) (q - p q), dp_q ·⟫` of the tube primitive. -/
private def tubeCovector (J : V → V →L[ℝ] V) (p : V → V) (q : V) : V →L[ℝ] ℝ :=
  (innerSL ℝ (J (p q) (q - p q))).comp (fderiv ℝ p q)

/-- The **tube primitive** `β_q(ζ) = ⟪J(p q) (q - p q), dp_q ζ⟫` of a map `p : V → V`, as a
differential one-form on `V`. For the nearest-point retraction `p` onto a submanifold `L`, whose
displacement `q - p q` is normal to `L` at `p q`, this is McDuff and Salamon's primitive
`β_(y, ν)(ζ) = -g(J⁻¹ ν, dπ ζ)` on the normal tube `y + ν` around `L`, written with `J` in place
of `-J⁻¹`. -/
def tubePrimitive (J : V → V →L[ℝ] V) (p : V → V) (q : V) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingletonLIE (0 : Fin 1) (tubeCovector J p q)

private theorem tubePrimitive_eq_ofSubsingletonLIE (J : V → V →L[ℝ] V) (p : V → V) :
    tubePrimitive J p = fun q ↦ ofSubsingletonLIE (0 : Fin 1) (tubeCovector J p q) :=
  (rfl)

/-- Evaluation of the tube primitive: `β_q(ζ) = ⟪J(p q) (q - p q), dp_q ζ⟫`. -/
@[simp]
theorem tubePrimitive_apply (J : V → V →L[ℝ] V) (p : V → V) (q : V) (v : Fin 1 → V) :
    tubePrimitive J p q v = ⟪J (p q) (q - p q), fderiv ℝ p q (v 0)⟫_ℝ := by
  simp [tubePrimitive, tubeCovector, inner_sub_left]

/-- The tube primitive vanishes at the fixed points of `p`, in particular along the submanifold
onto which `p` retracts. -/
theorem tubePrimitive_eq_zero_of_isFixedPt {q : V} (hq : IsFixedPt p q) :
    tubePrimitive J p q = 0 := by
  ext v
  simp [hq.eq]

/-- The tube primitive at `q` is bounded by the displacement `q - p q`:
`‖β_q‖ ≤ ‖J(p q)‖ ‖q - p q‖ ‖dp_q‖`. -/
theorem norm_tubePrimitive_le (J : V → V →L[ℝ] V) (p : V → V) (q : V) :
    ‖tubePrimitive J p q‖ ≤ ‖J (p q)‖ * ‖q - p q‖ * ‖fderiv ℝ p q‖ := by
  rw [tubePrimitive, LinearIsometryEquiv.norm_map, tubeCovector]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [innerSL_apply_norm]
  gcongr
  exact (J (p q)).le_opNorm _

private theorem contDiffOn_tubeCovector {n : WithTop ℕ∞} {U : Set V} (hU : IsOpen U)
    (hp : ContDiffOn ℝ (n + 1) p U) (hJ : ContDiffOn ℝ n (fun q ↦ J (p q)) U) :
    ContDiffOn ℝ n (tubeCovector J p) U :=
  ((innerSL ℝ).contDiff.comp_contDiffOn
    (hJ.clm_apply (contDiffOn_id.sub (hp.of_le le_self_add)))).clm_comp
    (hp.fderiv_of_isOpen hU le_rfl)

/-- The tube primitive of a `C^(n + 1)` map `p` is `C^n` where `J ∘ p` is `C^n`. -/
theorem contDiffOn_tubePrimitive {n : WithTop ℕ∞} {U : Set V} (hU : IsOpen U)
    (hp : ContDiffOn ℝ (n + 1) p U) (hJ : ContDiffOn ℝ n (fun q ↦ J (p q)) U) :
    ContDiffOn ℝ n (tubePrimitive J p) U := by
  rw [tubePrimitive_eq_ofSubsingletonLIE]
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn
    (contDiffOn_tubeCovector hU hp hJ)

/-- At a fixed point `y` of `p` the derivative of the covector field of the tube primitive is
`(v, w) ↦ ⟪J y (v - dp_y v), dp_y w⟫`: every other term carries the displacement `y - p y = 0`. -/
private theorem differentiableAt_tubeCovector_and_fderiv_apply {y : V} (hy : IsFixedPt p y)
    (hp : ContDiffAt ℝ 2 p y) (hJ : DifferentiableAt ℝ (fun q ↦ J (p q)) y) :
    DifferentiableAt ℝ (tubeCovector J p) y ∧ ∀ v w,
      fderiv ℝ (tubeCovector J p) y v w = ⟪J y (v - fderiv ℝ p y v), fderiv ℝ p y w⟫_ℝ := by
  have hp₁ : DifferentiableAt ℝ p y := hp.differentiableAt (by norm_num)
  have hdp : DifferentiableAt ℝ (fderiv ℝ p) y :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg := hJ.hasFDerivAt.clm_apply ((hasFDerivAt_id y).sub hp₁.hasFDerivAt)
  have hL : HasFDerivAt (tubeCovector J p) _ y :=
    ((innerSL ℝ).hasFDerivAt.comp y hg).clm_comp hdp.hasFDerivAt
  refine ⟨hL.differentiableAt, fun v w ↦ ?_⟩
  rw [hL.fderiv]
  simp only [Pi.sub_apply, id_eq, hy.eq, sub_self, _root_.map_zero, map_sub, comp_apply,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, zero_apply, zero_add, add_zero, inner_sub_left]
  rw [innerSL_apply_apply, innerSL_apply_apply]

/-- **The exterior derivative of the tube primitive at a fixed point.** At a fixed point `y` of a
`C²` map `p`, the exterior derivative of the tube primitive is
`dβ_y(v, w) = ⟪J y (v - dp_y v), dp_y w⟫ - ⟪J y (w - dp_y w), dp_y v⟫`. -/
theorem extDeriv_tubePrimitive_apply_pair_of_isFixedPt {y : V} (hy : IsFixedPt p y)
    (hp : ContDiffAt ℝ 2 p y) (hJ : DifferentiableAt ℝ (fun q ↦ J (p q)) y) (v w : V) :
    extDeriv (tubePrimitive J p) y ![v, w] =
      ⟪J y (v - fderiv ℝ p y v), fderiv ℝ p y w⟫_ℝ -
        ⟪J y (w - fderiv ℝ p y w), fderiv ℝ p y v⟫_ℝ := by
  obtain ⟨hd, hL⟩ := differentiableAt_tubeCovector_and_fderiv_apply hy hp hJ
  rw [tubePrimitive_eq_ofSubsingletonLIE, extDeriv_ofSubsingletonLIE_apply_pair hd, hL, hL]

variable {N : Submodule ℝ V} [N.HasOrthogonalProjection]

/-- **The tube primitive on a complex line, at a fixed point.** Let `y` be a fixed point of a `C²`
map `p` whose derivative at `y` is the orthogonal projection onto `Nᗮ`, and let `J y` be a complex
structure exchanging `N` and `Nᗮ`, as when `Nᗮ` is the tangent space of a submanifold, `N` its
normal space, and the submanifold is totally real for `J y` and orthogonal to its image. Then
`dβ_y(v, J y v) = ‖J y (P_N v)‖² + ‖P_(Nᗮ) v‖²`. -/
theorem extDeriv_tubePrimitive_apply_map_self {y : V} (hy : IsFixedPt p y)
    (hp : ContDiffAt ℝ 2 p y) (hJ : DifferentiableAt ℝ (fun q ↦ J (p q)) y)
    (hdp : fderiv ℝ p y = Nᗮ.starProjection)
    (hJN : ∀ v ∈ N, J y v ∈ Nᗮ) (hJT : ∀ v ∈ Nᗮ, J y v ∈ N) (hJsq : ∀ v, J y (J y v) = -v)
    (v : V) :
    extDeriv (tubePrimitive J p) y ![v, J y v] =
      ‖J y (N.starProjection v)‖ ^ 2 + ‖Nᗮ.starProjection v‖ ^ 2 := by
  set a := N.starProjection v
  set b := Nᗮ.starProjection v with hb_def
  have ha : a ∈ N := N.starProjection_apply_mem v
  have hb : b ∈ Nᗮ := Nᗮ.starProjection_apply_mem v
  have hv : v = a + b := (N.starProjection_add_starProjection_orthogonal v).symm
  have hPa : Nᗮ.starProjection (J y a) = J y a :=
    Nᗮ.starProjection_eq_self_iff.mpr (hJN a ha)
  have hPb : Nᗮ.starProjection (J y b) = 0 :=
    (Nᗮ.starProjection_apply_eq_zero_iff).mpr
      (Submodule.le_orthogonal_orthogonal N (hJT b hb))
  rw [extDeriv_tubePrimitive_apply_pair_of_isFixedPt hy hp hJ, hdp]
  simp only [← hb_def]
  rw [hv, map_add, map_add, hPa, hPb, add_zero, show a + b - b = a by abel,
    show J y a + J y b - J y a = J y b by abel, hJsq, inner_neg_left, sub_neg_eq_add,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **The exterior derivative of the tube primitive tames `J` along the submanifold.** Under the
hypotheses of `TauCeti.extDeriv_tubePrimitive_apply_map_self`, `dβ_y(v, J y v) > 0` for every
nonzero `v`. -/
theorem extDeriv_tubePrimitive_apply_map_self_pos {y : V} (hy : IsFixedPt p y)
    (hp : ContDiffAt ℝ 2 p y) (hJ : DifferentiableAt ℝ (fun q ↦ J (p q)) y)
    (hdp : fderiv ℝ p y = Nᗮ.starProjection) (hJN : ∀ v ∈ N, J y v ∈ Nᗮ)
    (hJT : ∀ v ∈ Nᗮ, J y v ∈ N) (hJsq : ∀ v, J y (J y v) = -v) {v : V} (hv : v ≠ 0) :
    0 < extDeriv (tubePrimitive J p) y ![v, J y v] := by
  rw [extDeriv_tubePrimitive_apply_map_self hy hp hJ hdp hJN hJT hJsq]
  by_contra h
  have hsq₁ := sq_nonneg ‖J y (N.starProjection v)‖
  have hsq₂ := sq_nonneg ‖Nᗮ.starProjection v‖
  have h₁ : J y (N.starProjection v) = 0 := by
    simpa using (show ‖J y (N.starProjection v)‖ ^ 2 = 0 by linarith)
  have h₂ : Nᗮ.starProjection v = 0 := by
    simpa using (show ‖Nᗮ.starProjection v‖ ^ 2 = 0 by linarith)
  -- `P_N v = -J y (J y (P_N v)) = 0`, so `v = P_N v + P_(Nᗮ) v = 0`.
  have h₃ : N.starProjection v = 0 := by
    simpa [h₁] using (hJsq (N.starProjection v)).symm
  exact hv (by rw [← N.starProjection_add_starProjection_orthogonal v, h₂, h₃, add_zero])

variable [FiniteDimensional ℝ V] in
/-- **Uniform taming near a compact set.** If `p` is `C²`, `J ∘ p` is `C¹` and `J` is continuous
on an open set `U`, and `dβ` tames `J` at every point of a compact set `K ⊆ U`, then on some closed
thickening of `K` inside `U` one constant `c > 0` gives `c ‖v‖² ≤ dβ_q(v, J q v)`. -/
private theorem exists_pos_forall_mul_norm_sq_le_extDeriv_tubePrimitive {K U : Set V}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hp : ContDiffOn ℝ 2 p U)
    (hJp : ContDiffOn ℝ 1 (fun q ↦ J (p q)) U) (hJ : ContinuousOn J U)
    (hpos : ∀ y ∈ K, ∀ v, v ≠ 0 → 0 < extDeriv (tubePrimitive J p) y ![v, J y v]) :
    ∃ δ > 0, cthickening δ K ⊆ U ∧ ∃ c > 0, ∀ q ∈ cthickening δ K, ∀ v,
      c * ‖v‖ ^ 2 ≤ extDeriv (tubePrimitive J p) q ![v, J q v] := by
  have hL : ContDiffOn ℝ 1 (tubeCovector J p) U :=
    contDiffOn_tubeCovector hU (by simpa [one_add_one_eq_two] using hp) hJp
  -- The bilinear forms `b q (v, w) = dβ_q(v, J q w)`, continuous on `U`.
  set D := fderiv ℝ (tubeCovector J p)
  set b : V → V →L[ℝ] V →L[ℝ] ℝ := fun q ↦
    ((ContinuousLinearMap.compL ℝ V V ℝ).flip (J q)).comp (D q - (D q).flip)
  have hb (q : V) (hq : q ∈ U) (v : V) :
      b q v v = extDeriv (tubePrimitive J p) q ![v, J q v] := by
    rw [tubePrimitive_eq_ofSubsingletonLIE, extDeriv_ofSubsingletonLIE_apply_pair
      ((hL.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hq))]
    simp [b, D]
  have hbc : ContinuousOn b U := by
    -- Supply the existing topological instance for the nested operator space explicitly.
    let : ContinuousSub (V →L[ℝ] V →L[ℝ] ℝ) :=
      IsTopologicalAddGroup.to_continuousSub (G := V →L[ℝ] V →L[ℝ] ℝ)
    have hD : ContinuousOn D U := hL.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn hJ).clm_comp
      (hD.sub ((ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp_continuousOn hD))
  obtain ⟨δ, hδ, hsub, c, hc, hle⟩ := hK.exists_pos_cthickening_subset_forall_mul_norm_sq_le hU
    hKU hbc fun y hy v hv ↦ by simpa [hb y (hKU hy)] using hpos y hy v hv
  exact ⟨δ, hδ, hsub, c, hc, fun q hq v ↦ by simpa [hb q (hsub hq)] using hle q hq v⟩

end Retraction

section Submanifold

variable [FiniteDimensional ℝ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → V}
  {J : V → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- **`dβ` tames `J` along the submanifold.** Let `r` be a `C²` retraction, near `f x`, onto an
immersed `C²` submanifold `f`, whose displacement `q - f (r q)` is normal at `r q`, and let
`J (f x)` be a complex structure exchanging the normal space `normalSubspace I f x` and the
tangent space `(normalSubspace I f x)ᗮ`. Then the tube primitive `β` of `f ∘ r` satisfies
`dβ_(f x)(v, J (f x) v) > 0` for every nonzero `v`. -/
theorem extDeriv_tubePrimitive_comp_apply_map_self_pos [IsManifold I 2 M] {r : V → M} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, V) 2 f x) (himm : Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hr : ContMDiffAt 𝓘(ℝ, V) I 2 r (f x)) (hrx : r (f x) = x)
    (hnormal : ∀ᶠ q in 𝓝 (f x), q - f (r q) ∈ normalSubspace I f (r q))
    (hJ : DifferentiableAt ℝ J (f x)) (hJsq : ∀ v, J (f x) (J (f x) v) = -v)
    (hJN : ∀ v ∈ normalSubspace I f x, J (f x) v ∈ (normalSubspace I f x)ᗮ)
    (hJT : ∀ v ∈ (normalSubspace I f x)ᗮ, J (f x) v ∈ normalSubspace I f x) {v : V}
    (hv : v ≠ 0) : 0 < extDeriv (tubePrimitive J (f ∘ r)) (f x) ![v, J (f x) v] := by
  have : IsManifold I ((1 : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  have hpx : IsFixedPt (f ∘ r) (f x) := by simp [IsFixedPt, hrx]
  have hp : ContDiffAt ℝ 2 (f ∘ r) (f x) :=
    contMDiffAt_iff_contDiffAt.mp ((hrx ▸ hf).comp (f x) hr)
  have hdp : fderiv ℝ (f ∘ r) (f x) = (normalSubspace I f x)ᗮ.starProjection :=
    (hasFDerivAt_comp_of_eventually_sub_mem_normalSubspace (n := 1) (hf.of_le (by norm_num))
      le_rfl himm (hr.of_le (by norm_num)) hrx hnormal).fderiv
  exact extDeriv_tubePrimitive_apply_map_self_pos hpx hp
    ((hpx.eq ▸ hJ).comp (f x) (hp.differentiableAt two_ne_zero)) hdp hJN hJT hJsq hv

/-- **The tube primitive of a compact totally real submanifold.** Let `f : M → V` be a compact
`C³` embedded submanifold of a finite-dimensional inner product space, and let `J` be a `C¹` field
of endomorphisms near it which at each point `f x` is a complex structure exchanging the tangent
space `(normalSubspace I f x)ᗮ` and the normal space `normalSubspace I f x`: the submanifold is
totally real for `J` and orthogonal to its image, as a Lagrangian submanifold of `ℂⁿ` is for
`J = i`. Let `r` be the nearest-point retraction onto `M`. Then on a thickening of the image the
tube primitive `β_q(ζ) = ⟪J(f (r q)) (q - f (r q)), d(f ∘ r)_q ζ⟫`

* is `C¹`;
* vanishes along the submanifold;
* is bounded by a multiple of the distance to the submanifold, `‖β_q‖ ≤ C dist(q, f(M))`;
* has exterior derivative taming `J` uniformly: `c ‖v‖² ≤ dβ_q(v, J q v)` for one `c > 0`. -/
theorem exists_tubePrimitive_comp_nearestPoint [Nonempty M] [CompactSpace M] [IsManifold I 3 M]
    (hf : ContMDiff I 𝓘(ℝ, V) 3 f) (himm : ∀ x, Injective (mfderiv I 𝓘(ℝ, V) f x))
    (hinj : Injective f) {W : Set V} (hW : IsOpen W) (hfW : range f ⊆ W)
    (hJ : ContDiffOn ℝ 1 J W) (hJsq : ∀ x v, J (f x) (J (f x) v) = -v)
    (hJN : ∀ x, ∀ v ∈ normalSubspace I f x, J (f x) v ∈ (normalSubspace I f x)ᗮ)
    (hJT : ∀ x, ∀ v ∈ (normalSubspace I f x)ᗮ, J (f x) v ∈ normalSubspace I f x) :
    ∃ δ > 0, ∃ r : V → M, (∀ x, r (f x) = x) ∧
      (∀ q, IsMinOn (fun z ↦ dist q (f z)) univ (r q)) ∧
      ContDiffOn ℝ 1 (tubePrimitive J (f ∘ r)) (thickening δ (range f)) ∧
      (∀ x, tubePrimitive J (f ∘ r) (f x) = 0) ∧
      (∃ C, ∀ q ∈ thickening δ (range f),
        ‖tubePrimitive J (f ∘ r) q‖ ≤ C * infDist q (range f)) ∧
      ∃ c > 0, ∀ q ∈ thickening δ (range f), ∀ v,
        c * ‖v‖ ^ 2 ≤ extDeriv (tubePrimitive J (f ∘ r)) q ![v, J q v] := by
  have h3 : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
  have : IsManifold I ((2 : WithTop ℕ∞) + 1) M := h3 ▸ inferInstance
  have : IsManifold I 2 M := IsManifold.of_le (n := 3) (by norm_num)
  obtain ⟨δ₀, hδ₀, r, hr, hrf, hmin, -⟩ :=
    exists_contMDiffOn_nearestPoint_retraction_of_injective (n := 2) (h3 ▸ hf) (by norm_num) himm
      hinj
  -- On the open set `U = T ∩ W`, with `T` the neighbourhood where the retraction is `C²`, the map
  -- `p = f ∘ r` is `C²` and `J ∘ p` is `C¹`.
  set T := thickening δ₀ (range f)
  set p := f ∘ r
  have hT : IsOpen T := isOpen_thickening
  have hfT : range f ⊆ T := self_subset_thickening hδ₀ _
  have hp : ContDiffOn ℝ 2 p T :=
    contMDiffOn_iff_contDiffOn.mp ((hf.of_le (by norm_num)).comp_contMDiffOn hr)
  have hJp : ContDiffOn ℝ 1 (fun q ↦ J (p q)) T :=
    hJ.comp (hp.of_le (by norm_num)) fun q _ ↦ hfW (mem_range_self _)
  -- The displacement to the nearest point is normal, so `dβ` tames `J` along the submanifold,
  -- hence uniformly on a closed thickening of it.
  have hnormal (q : V) : q - f (r q) ∈ normalSubspace I f (r q) :=
    sub_mem_normalSubspace_of_isLocalMin ((hf (r q)).mdifferentiableAt (by norm_num))
      ((hmin q).isLocalMin univ_mem)
  obtain ⟨δ, hδ, hsub, c, hc, hle⟩ := exists_pos_forall_mul_norm_sq_le_extDeriv_tubePrimitive
    (isCompact_range hf.continuous) (hT.inter hW) (subset_inter hfT hfW)
    (hp.mono inter_subset_left) (hJp.mono inter_subset_left)
    (hJ.continuousOn.mono inter_subset_right) fun _ ⟨x, hx⟩ v hv ↦ hx ▸
      extDeriv_tubePrimitive_comp_apply_map_self_pos (hf.of_le (by norm_num)).contMDiffAt
        (himm x) (hr.contMDiffAt (hT.mem_nhds (hfT (mem_range_self x)))) (hrf x)
        (Eventually.of_forall hnormal) ((hJ.differentiableOn one_ne_zero).differentiableAt
          (hW.mem_nhds (hfW (mem_range_self x)))) (hJsq x) (hJN x) (hJT x) hv
  have hsubT : thickening δ (range f) ⊆ T := fun q hq ↦
    (hsub (thickening_subset_cthickening _ _ hq)).1
  -- The factor `‖J(p q)‖ ‖dp_q‖` of the bound on `β` is bounded on the closed thickening.
  obtain ⟨C, hC⟩ :=
    ((isCompact_range hf.continuous).cthickening (r := δ)).exists_bound_of_continuousOn
      (f := fun q ↦ ‖J (p q)‖ * ‖fderiv ℝ p q‖)
    ((hJp.continuousOn.norm.mul (hp.continuousOn_fderiv_of_isOpen hT (by norm_num)).norm).mono
      fun q hq ↦ (hsub hq).1)
  refine ⟨δ, hδ, r, hrf, hmin,
    (contDiffOn_tubePrimitive hT (by simpa [one_add_one_eq_two] using hp) hJp).mono hsubT,
    fun x ↦ tubePrimitive_eq_zero_of_isFixedPt (by simp [IsFixedPt, hrf]), ⟨C, fun q hq ↦ ?_⟩,
    c, hc, fun q hq v ↦ hle q (thickening_subset_cthickening _ _ hq) v⟩
  have hCq : ‖J (p q)‖ * ‖fderiv ℝ p q‖ ≤ C :=
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC q (thickening_subset_cthickening _ _ hq))
  calc ‖tubePrimitive J p q‖ ≤ ‖J (p q)‖ * ‖q - p q‖ * ‖fderiv ℝ p q‖ :=
        norm_tubePrimitive_le J p q
    _ = ‖J (p q)‖ * ‖fderiv ℝ p q‖ * infDist q (range f) := by
        -- The nearest point `p q` realizes the distance from `q` to the image.
        rw [← dist_eq_norm, show dist q (p q) = infDist q (range f) from le_antisymm
          ((le_infDist (range_nonempty f)).mpr fun _ ⟨z, hz⟩ ↦ hz ▸ hmin q (mem_univ z))
          (infDist_le_dist_of_mem (mem_range_self _))]
        ring
    _ ≤ C * infDist q (range f) := mul_le_mul_of_nonneg_right hCq infDist_nonneg

end Submanifold

end TauCeti
