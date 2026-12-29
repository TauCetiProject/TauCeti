/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Subspace
import TauCeti.Geometry.Lie.Subgroup.Embedded
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Critical
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The fibres of a symplectic toric manifold are orbits

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact preconnected symplectic manifold `(M, σ)` without boundary, preserving
`σ`, with invariant moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and
suppose that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic toric manifold. This file proves
that every fibre of `μ` is a single orbit of `G`:

`μ(x) = μ(y)` exactly when `y = g • x` for some `g ∈ G`

(`TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`). In particular
the moment polytope `μ(M)` is the orbit space `M / G`.

The fibres of `μ` are connected
(`TauCeti.SmoothTwoForm.IsMomentMap.isPreconnected_preimage_singleton`) and the orbits are
compact, so it suffices to show that each orbit is open in its fibre: every point `y` near `x`
with `μ(y) = μ(x)` lies in the orbit of `x`
(`TauCeti.SmoothTwoForm.HamiltonianTorusData.eventually_exists_smul_eq`). This is read off the
weight normal form of the stabilizer `G_x` at `x`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_weightModelChart`): in a symplectic chart `z = (q, p)`
of `M` at `x` onto a ball of `ℂⁿ`, `2 n = dim M`, the stabilizer rotates the coordinate `zⱼ` with
real weight `βⱼ` on the Lie algebra `𝔥` of `G_x`, and `μ = μ(x) - ½ Σⱼ |zⱼ|² βⱼ` on `𝔥`.

* **Linear algebra at `x`.** The orbit directions `W = 𝔤 · x` have no coordinates of nonzero
  weight, they are isotropic, and `dim W = dim G - dim 𝔥`. Effectiveness makes the weights span
  `𝔥*`. Counting dimensions in the `σ`-orthogonal `W^σ`, which contains `W` and the coordinate
  space `ℂ^J` of the nonzero weights, shows that there are exactly `dim 𝔥` nonzero weights, that
  they form a basis of `𝔥*` (`TauCeti.bijective_pi_of_weightChart`), and that `W^σ = W ⊕ ℂ^J`.
  This is where `dim M = 2 dim G` is used; for higher complexity the nonzero weights at a point
  can be dependent, as for the circle acting on `ℂ²` with weights `1` and `-1`, whose zero fibre
  is a cone rather than an orbit.
* **The fibre meets a slice only at `x`.** Since the nonzero weights are independent, there is
  `η ∈ 𝔥` with `βⱼ(η) = 1` for each of them, so a point of the fibre in the chart has no coordinates
  of nonzero weight. On a complement `Q` of `W` in the coordinate space of the zero weights, the
  derivative of `μ` is injective, because `W^σ = W ⊕ ℂ^J`; so near `x` the fibre meets the slice
  `ℂ^J ⊕ Q` only at `x`.
* **Sweeping the slice.** The orbit directions and the slice span `ℂⁿ`, so the slice map
  `(g, s) ↦ g • s` has surjective differential at `(1, x)` (`TauCeti.mfderiv_smul_slice_apply`). As
  a submersion it has a local section through `x`, so every point near `x` is `g • s` for a point
  `s` of the slice near `x`. If it lies in the fibre, so does `s`, by invariance, and then
  `s = x`.

## Main results

* `TauCeti.bijective_pi_of_weightChart`: the nonzero weights of a weight chart of the stabilizer
  form a basis of the dual of its Lie algebra.
* `TauCeti.SmoothTwoForm.IsMomentMap.eventually_exists_smul_eq_of_weightChart`: the local statement
  in a weight chart of the stabilizer.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.eventually_exists_smul_eq`: on a symplectic toric
  manifold, the points of the fibre through `x` near `x` lie in the orbit of `x`.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.preimage_singleton_eq_orbit`: every fibre of the
  moment map is an orbit.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`: two points have
  the same moment image exactly when they lie in the same orbit.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.exists_isOpen_preimage_subset_of_smul_mem`: since
  the moment map is moreover closed, a `G`-invariant open set contains the full preimage of a
  neighbourhood of the moment image of each of its points.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–28.
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513.
-/

public section

open Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Linear algebra at a point of a symplectic toric manifold -/

section Linear

variable {n : ℕ} {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {β : Fin n → StrongDual ℝ F}

omit [FiniteDimensional ℝ F] in
/-- If the image of `A` is isotropic for the standard symplectic form, has no coordinates of
nonzero weight, and `ker A` has dimension `dim F` with `dim E = n`, then the image of `A` and the
coordinate space `ℂ^J` of the nonzero weights span a subspace of `(im A)^σ`, with
`dim (im A + ℂ^J) + 2 dim F = dim (im A)^σ + dim ℂ^J`. In particular `dim ℂ^J ≤ 2 dim F`. -/
private theorem finrank_coordSubmodule_le (hn : finrank ℝ E = n)
    (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0) :
    finrank ℝ (coordSubmodule {k | β k ≠ 0}) ≤ 2 * finrank ℝ F ∧
      LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} ≤
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A) ∧
      finrank ℝ ↥(LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0}) + 2 * finrank ℝ F =
        finrank ℝ ↥((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal
          (LinearMap.range A)) + finrank ℝ (coordSubmodule {k | β k ≠ 0}) := by
  set ωs := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hWK : LinearMap.range A ≤ ωs.orthogonal (LinearMap.range A) := by
    rintro _ ⟨η, rfl⟩
    exact SymplecticForm.mem_orthogonal_iff.2 fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hωA ξ η
  have hAC (ξ : E) : A ξ ∈ coordSubmodule {k | β k ≠ 0}ᶜ :=
    mem_coordSubmodule.2 fun k hk ↦ hAβ ξ k (by simpa using hk)
  -- The orbit directions and `ℂ^J` have disjoint supports, so they pair to zero.
  have hCK : coordSubmodule {k | β k ≠ 0} ≤ ωs.orthogonal (LinearMap.range A) := by
    intro c hc
    rw [SymplecticForm.mem_orthogonal_iff]
    rintro _ ⟨ξ, rfl⟩
    exact stdSymplecticForm_eq_zero_of_mem_coordSubmodule (hAC ξ) (by rwa [compl_compl])
  have hdisj : LinearMap.range A ⊓ coordSubmodule {k | β k ≠ 0} = ⊥ :=
    eq_bot_iff.2 fun w ⟨⟨ξ, hξ⟩, hc⟩ ↦ (Submodule.mem_bot ℝ).2
      (Submodule.disjoint_def.1 (isCompl_coordSubmodule _).disjoint w hc (hξ ▸ hAC ξ))
  have h₁ := ωs.finrank_orthogonal (LinearMap.range A)
  have h₂ := Submodule.finrank_le (LinearMap.range A)
  have h₃ := LinearMap.finrank_range_add_finrank_ker A
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A)
    (coordSubmodule {k | β k ≠ 0})
  have h₅ := Submodule.finrank_mono (sup_le hWK hCK)
  rw [finrank_prod, finrank_euclideanSpace_fin] at h₁ h₂
  rw [hdisj, finrank_bot, add_zero] at h₄
  exact ⟨by omega, sup_le hWK hCK, by omega⟩

/-- **The weights at a point of a symplectic toric manifold.** Under the hypotheses of
`finrank_coordSubmodule_le`, suppose moreover that the weights `βₖ` span `F*`. Then the nonzero
weights take independent values, `η ↦ (βₖ(η))_{βₖ ≠ 0}` is onto, and `(im A)^σ = im A ⊕ ℂ^J`. -/
private theorem surjective_pi_and_orthogonal_eq (hn : finrank ℝ E = n)
    (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hβ : ∀ η, (∀ k, β k η = 0) → η = 0)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0) :
    Surjective (LinearMap.pi fun k : {k // β k ≠ 0} ↦ (β k : F →ₗ[ℝ] ℝ)) ∧
      LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} =
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A) := by
  classical
  obtain ⟨hle, hsub, hdim⟩ := finrank_coordSubmodule_le hn hker hAβ hωA
  -- The weights embed `F × F` into `ℂ^J`, so the bound is an equality.
  let P₀ : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k ↦ (β k : F →ₗ[ℝ] ℝ)
  let P : F × F →ₗ[ℝ] coordSubmodule {k | β k ≠ 0} :=
    LinearMap.codRestrict _ (P₀.prodMap P₀) fun p ↦ mem_coordSubmodule.2 fun k hk ↦ by
      simp only [mem_ofPred_eq, not_not] at hk
      exact ⟨by simp [P₀, hk], by simp [P₀, hk]⟩
  have hP (p : F × F) (k : Fin n) :
      ((P p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).1 k = β k p.1) ∧
        ((P p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).2 k = β k p.2) := by
    simp [P, P₀]
  have hPinj : Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun p hp ↦ Prod.ext (hβ _ fun k ↦ ?_) (hβ _ fun k ↦ ?_)
    · rw [← (hP p k).1, hp]
      simp
    · rw [← (hP p k).2, hp]
      simp
  have hge := LinearMap.finrank_le_finrank_of_injective hPinj
  rw [finrank_prod, ← two_mul] at hge
  have hPsurj : Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod]; omega)).1 hPinj
  refine ⟨fun t ↦ ?_, Submodule.eq_of_le_of_finrank_eq hsub (by omega)⟩
  obtain ⟨⟨η₁, η₂⟩, hη⟩ := hPsurj ⟨(WithLp.toLp 2 fun k ↦ if hk : β k = 0 then 0 else t ⟨k, hk⟩,
    0), mem_coordSubmodule.2 fun k hk ↦ by simp only [mem_ofPred_eq, not_not] at hk; simp [hk]⟩
  refine ⟨η₁, funext fun k ↦ ?_⟩
  have := congrArg (fun c : coordSubmodule {k | β k ≠ 0} ↦
    (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).1 k) hη
  rw [(hP _ k).1] at this
  simpa [k.property] using this

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **A slice transverse to the orbit directions.** If `(im A)^σ = im A ⊕ ℂ^J` and `im A` has no
coordinates of nonzero weight, there is a subspace `Q` supported on the zero weights such that
`ℂⁿ = im A + ℂ^J + Q`, and no nonzero vector of `Q` lies in `(im A)^σ`. -/
private theorem exists_slice
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hK : LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A)) :
    ∃ Q : Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      Q ≤ coordSubmodule {k | β k ≠ 0}ᶜ ∧
      (∀ v, ∃ ξ, ∃ c ∈ coordSubmodule {k | β k ≠ 0}, ∃ q ∈ Q, v = A ξ + c + q) ∧
      ∀ q ∈ Q, (∀ ξ, stdSymplecticForm (A ξ) q = 0) → q = 0 := by
  set C := coordSubmodule {k | β k ≠ 0}ᶜ
  have hAC (ξ : E) : A ξ ∈ C := mem_coordSubmodule.2 fun k hk ↦ hAβ ξ k (by simpa using hk)
  obtain ⟨Q₀, hQ₀⟩ := Submodule.exists_isCompl ((LinearMap.range A).comap C.subtype)
  refine ⟨Q₀.map C.subtype, Submodule.map_subtype_le _ _, fun v ↦ ?_, ?_⟩
  · -- Split `v = c + w` along `ℂ^J ⊕ C`, then `w = A ξ + q` along the complement in `C`.
    obtain ⟨c, hc, w, hw, rfl⟩ := Submodule.mem_sup.1
      ((isCompl_coordSubmodule {k | β k ≠ 0}).sup_eq_top ▸ Submodule.mem_top (x := v))
    obtain ⟨a, ⟨ξ, hξ⟩, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (hQ₀.sup_eq_top ▸ Submodule.mem_top (x := (⟨w, hw⟩ : C)))
    refine ⟨ξ, c, hc, b, ⟨b, hb, rfl⟩, ?_⟩
    have := congrArg Subtype.val hab
    simp only [Submodule.coe_add] at this
    rw [show (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = A ξ from hξ.symm] at this
    rw [← this]
    abel
  · rintro _ ⟨q, hq, rfl⟩ hqK
    -- `q ∈ (im A)^σ = im A ⊕ ℂ^J` and `q ∈ C` force `q ∈ im A`, which meets `Q₀` only in `0`.
    have hmem : (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} :=
      hK ▸ SymplecticForm.mem_orthogonal_iff.2 fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hqK ξ
    obtain ⟨_, ⟨ξ, rfl⟩, c, hc, hqc⟩ := Submodule.mem_sup.1 hmem
    have hc0 : c = 0 := Submodule.disjoint_def.1 (isCompl_coordSubmodule _).disjoint c hc
      (by rw [show c = q - A ξ by rw [← hqc]; abel]; exact C.sub_mem q.property (hAC ξ))
    rw [hc0, add_zero] at hqc
    have := hQ₀.disjoint.le_bot
      ⟨Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨ξ, hqc⟩), hq⟩
    simpa using this

end Linear

/-! ### Fibres near a point, in a weight chart of its stabilizer -/

namespace SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {n : ℕ} {K F : Type*} [Monoid K] [MulAction K M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {χ : Fin n → K → Circle} {β : Fin n → StrongDual ℝ F} {exp : F → K}
  {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞} {x : M}

omit [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- The orbit directions `ξ ↦ d chart (ξ_M x)` at `x`, read in a weight chart. They have no
coordinates of nonzero weight, they are isotropic when the orbit of `x` is, and their kernel is
the isotropy algebra. -/
private theorem exists_orbitDirections (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    (hx : x ∈ chart.source)
    {ι : F →L[ℝ] GroupLieAlgebra I G} (hι : Injective ι)
    (hiso : LinearMap.range (ι : F →ₗ[ℝ] GroupLieAlgebra I G) =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η))
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (horbit : ∀ ξ η : GroupLieAlgebra I G,
      σ.eval₂ x (fundamentalVectorField I' ξ x) (fundamentalVectorField I' η x) = 0) :
    ∃ A : GroupLieAlgebra I G →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ ξ, A ξ = mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField I' ξ x)) ∧
      finrank ℝ (GroupLieAlgebra I G) = n ∧ finrank ℝ (LinearMap.ker A) = finrank ℝ F ∧
      (∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0) ∧
      ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0 := by
  -- The chart has `n = dim G` complex coordinates.
  have hn : finrank ℝ (GroupLieAlgebra I G) = n := by
    have := (chart.isLocalDiffeomorphAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) ∞ hx).finrank_eq (by simp)
    rw [finrank_prod, finrank_euclideanSpace_fin] at this
    rw [finrank_tangentSpace]
    omega
  -- The orbit map `ξ ↦ ξ_M x` followed by the differential of the chart.
  set A : GroupLieAlgebra I G →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x).toLinearMap ∘ₗ
      (InfinitesimalAction.fundamental I G I' M).eval x with hAdef
  have hA (ξ : GroupLieAlgebra I G) : A ξ = mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) chart x (fundamentalVectorField I' ξ x) :=
    congrArg (mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x) (by
      rw [InfinitesimalAction.eval_apply, InfinitesimalAction.fundamental_apply])
  -- The kernel of `A` is the isotropy algebra `ι(F)`, since the chart is a local diffeomorphism.
  have hker : LinearMap.ker A = LinearMap.range (ι : F →ₗ[ℝ] GroupLieAlgebra I G) := by
    rw [hiso, InfinitesimalAction.isotropy_toSubmodule, hAdef]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.2 (chart.isInvertible_mfderiv (by simp) hx).injective)
  refine ⟨A, hA, hn, by rw [hker, LinearMap.finrank_range_of_inj hι], fun ξ k hk ↦ ?_,
    fun ξ η ↦ ?_⟩
  · rw [hA]
    exact coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hβ hx hequiv hfix hk ξ
  · rw [hA, hA, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply,
      mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
      NormedSpace.fromTangentSpace_symm_apply, ← hform]
    exact horbit ξ η

omit [I.Boundaryless] in
/-- **The nonzero weights at a point of a symplectic toric manifold form a basis.** Let
`ι : F → 𝔤` be injective with image the isotropy algebra `𝔤_x`, and let `chart` be a symplectic
chart at `x` in which a group `K` fixing the orbit of `x` pointwise acts by the rotations of
characters `χⱼ` with real weights `βⱼ ∈ F*`. Suppose that the weights span `F*`, that the orbit of
`x` is isotropic and that `dim M = 2 dim G`. Then the nonzero weights are the coordinates of a
linear isomorphism `F ≃ ℝ^J`, `J = {k | βₖ ≠ 0}`: they are linearly independent and span `F*`, and
there are `dim F` of them. At a fixed point, where every weight is nonzero, this is
`TauCeti.bijective_pi_of_mfderiv_eq`. -/
theorem _root_.TauCeti.bijective_pi_of_weightChart (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {ι : F →L[ℝ] GroupLieAlgebra I G} (hι : Injective ι)
    (hiso : LinearMap.range (ι : F →ₗ[ℝ] GroupLieAlgebra I G) =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (hweight : ∀ η, (∀ k, β k η = 0) → η = 0)
    (horbit : ∀ ξ η : GroupLieAlgebra I G,
      σ.eval₂ x (fundamentalVectorField I' ξ x) (fundamentalVectorField I' η x) = 0) :
    Bijective (LinearMap.pi fun k : {k // β k ≠ 0} ↦ (β k : F →ₗ[ℝ] ℝ)) := by
  obtain ⟨A, -, hn, hker, hAβ, hωA⟩ := exists_orbitDirections (G := G) (σ := σ) hdim hx hι hiso
    hβ hequiv hfix hform horbit
  refine ⟨(injective_iff_map_eq_zero _).2 fun η hη ↦ hweight η fun k ↦ ?_,
    (surjective_pi_and_orthogonal_eq hn hker hweight hAβ hωA).1⟩
  by_cases hk : β k = 0
  · simp [hk]
  · simpa using congrFun hη ⟨k, hk⟩

omit [FiniteDimensional ℝ E'] [IsManifold I' ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  [LieGroup I ∞ G] in
/-- The slice map `(g, p) ↦ g • chart⁻¹ (T p)` of a linear slice through `x`, with `chart x = 0`,
has surjective differential at `(1, 0)` when the orbit directions `d chart (ξ_M x)` and the image
of `T` span: read in the chart, the differential is `(ξ, p) ↦ d chart (ξ_M x) + T p`. -/
private theorem surjective_mfderiv_smul_chart_symm {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (hx : x ∈ chart.source) (hcx : chart x = 0)
    (T : P →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hspan : ∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∃ (ξ : GroupLieAlgebra I G) (p : P), mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) chart x (fundamentalVectorField I' ξ x) = v - T p) :
    Surjective (mfderiv (I.prod 𝓘(ℝ, P)) I' (fun p : G × P ↦ p.1 • chart.symm (T p.2)) (1, 0)) := by
  have : ContMDiffSMul I I' 1 G M := ContMDiffSMul.of_le (M := M) (m := ∞) (by simp)
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  -- Work at the base point `chart⁻¹ 0`, which is `x`.
  obtain rfl : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I'
      chart.symm (T 0) := by
    rw [map_zero]
    exact ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt
      (chart.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  -- The slice `chart⁻¹ ∘ T` has differential `d chart⁻¹ ∘ T`, and `d chart` is injective at `x`.
  have hσ := hsymm.hasMFDerivAt.comp (0 : P) T.hasMFDerivAt
  have hdσ (p : P) : mfderiv 𝓘(ℝ, P) I' (chart.symm ∘ T) 0 p =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I' chart.symm (T 0)
        (T p) :=
    congrArg (fun L ↦ L p) hσ.mfderiv
  intro w
  set v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart (chart.symm 0) w
    with hv
  obtain ⟨ξ, p, hw⟩ := hspan v
  refine ⟨(ξ, p), (mfderiv_smul_slice_apply hσ.mdifferentiableAt _ _).trans ?_⟩
  rw [hdσ, Function.comp_apply, map_zero T]
  refine (chart.isInvertible_mfderiv (by simp) hx).injective ?_
  rw [map_add, hw, ← hv]
  exact (congrArg (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ v - T p + z)
    (chart.mfderiv_apply_mfderiv_symm_apply (by simp) h0 (T p))).trans (sub_add_cancel v (T p))

omit [FiniteDimensional ℝ E'] in
/-- **Sweeping a linear slice by the action.** If the orbit directions `d chart (ξ_M x)` at `x`,
with `chart x = 0`, and the image of `T` span, then every point `y` near `x` is
`g • chart⁻¹ (T p)` for some `g ∈ G` and some `p` in any prescribed neighbourhood `N` of `0`:
the slice map is a submersion at `(1, 0)`, so it has a local section through `x`. -/
private theorem eventually_exists_smul_chart_symm_eq {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] (hx : x ∈ chart.source) (hcx : chart x = 0)
    (T : P →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hspan : ∀ v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∃ (ξ : GroupLieAlgebra I G) (p : P), mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) chart x (fundamentalVectorField I' ξ x) = v - T p)
    {N : Set P} (hN : N ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 x, ∃ g : G, ∃ p ∈ N, T p ∈ chart.target ∧ g • chart.symm (T p) = y := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  have hT0 : (0 : P) ∈ T ⁻¹' chart.target := by rw [mem_preimage, map_zero]; exact h0
  have hsl : ContMDiffOn (I.prod 𝓘(ℝ, P)) I' ∞ (fun p : G × P ↦ p.1 • chart.symm (T p.2))
      (univ ×ˢ (T ⁻¹' chart.target)) :=
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞) (G := G) (M := M)).comp_contMDiffOn
      (contMDiffOn_fst.prodMk ((chart.symm.contMDiffOn_toFun.comp
        (T.contDiff.contMDiff.contMDiffOn (s := T ⁻¹' chart.target)) fun _ hp ↦ hp).comp
          (contMDiffOn_snd (s := univ ×ˢ (T ⁻¹' chart.target))) fun _ hp ↦ hp.2))
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  have hx₁ : ((1 : G), (0 : P)).1 • chart.symm (T ((1 : G), (0 : P)).2) = x := by
    rw [map_zero, one_smul, hs]
  obtain ⟨U, hU, hxU, sec, hsec1, hseccont, hsec⟩ :=
    (hsl.isSubmersionAtOfComplement_of_surjective_mfderiv
      (isOpen_univ.prod (chart.open_target.preimage T.continuous)) ⟨mem_univ _, hT0⟩ (by simp)
      (surjective_mfderiv_smul_chart_symm hx hcx T hspan)).exists_contMDiffOn_section
  rw [hx₁] at hxU hsec1
  -- The section is continuous at `x`, with `sec x = (1, 0)`.
  have hsnd : Tendsto (fun y ↦ (sec y).2) (𝓝 x) (𝓝 0) :=
    (continuous_snd.tendsto ((1 : G), (0 : P))).comp
      (hsec1 ▸ (hseccont.continuousOn.continuousAt (hU.mem_nhds hxU)).tendsto)
  filter_upwards [hU.mem_nhds hxU, hsnd.eventually
    (inter_mem hN ((chart.open_target.preimage T.continuous).mem_nhds hT0))] with y hyU ⟨hyN, hyT⟩
  exact ⟨(sec y).1, (sec y).2, hyN, hyT, hsec y hyU⟩

/-- **Fibres near a point lie in its orbit, in a weight chart of its stabilizer.** Let
`ι : F → 𝔤` be injective with image the isotropy algebra `𝔤_x`, and let `chart` be a symplectic
chart at `x` with `chart x = 0`, in which a group `K` fixing the orbit of `x` pointwise acts by
the rotations of characters `χⱼ` with real weights `βⱼ ∈ F*`, and in which
`μ ∘ ι = μ(x) ∘ ι + μ_β`. Suppose that the weights span `F*`, that the orbit of `x` is isotropic,
that `μ` is invariant and that `dim M = 2 dim G`. Then every point `y` near `x` with
`μ(y) = μ(x)` lies in the orbit of `x`.

The weight normal form of the stabilizer of a point of a symplectic toric manifold provides such
a chart (`TauCeti.SmoothTwoForm.HamiltonianTorusData.eventually_exists_smul_eq`). -/
theorem eventually_exists_smul_eq_of_weightChart
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hinv : ∀ (g : G) (y : M), μ (g • y) = μ y) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {ι : F →L[ℝ] GroupLieAlgebra I G} (hι : Injective ι)
    (hiso : LinearMap.range (ι : F →ₗ[ℝ] GroupLieAlgebra I G) =
      ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η)) (hx : x ∈ chart.source) (hcx : chart x = 0)
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (hμ : ∀ y ∈ chart.source, ∀ η, μ y (ι η) = μ x (ι η) + weightMomentMap β (chart y) η)
    (hweight : ∀ η, (∀ k, β k η = 0) → η = 0)
    (horbit : ∀ ξ η : GroupLieAlgebra I G,
      σ.eval₂ x (fundamentalVectorField I' ξ x) (fundamentalVectorField I' η x) = 0) :
    ∀ᶠ y in 𝓝 x, μ y = μ x → ∃ g : G, g • x = y := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  obtain ⟨A, hA, hn, hker, hAβ, hωA⟩ := exists_orbitDirections (G := G) (σ := σ) hdim hx hι hiso
    hβ hequiv hfix hform horbit
  obtain ⟨hsurj, hK⟩ := surjective_pi_and_orthogonal_eq hn hker hweight hAβ hωA
  obtain ⟨η₁, hη₁'⟩ := hsurj fun _ ↦ 1
  have hη₁ (k : Fin n) (hk : β k ≠ 0) : β k η₁ = 1 := by simpa using congrFun hη₁' ⟨k, hk⟩
  obtain ⟨Q, hQC, hspan, hQK⟩ := exists_slice hAβ hK
  -- The moment map read in the chart has derivative `w ↦ ω(A ·, w)` at `0`, injective on `Q`.
  set f := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm
    with hf
  have hcd : ContDiffAt ℝ ∞ f 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiff_toContinuousLinearMap (chart.symm 0)).comp 0
      ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)))
  have hinj := (hcd.differentiableAt (by simp)).hasFDerivAt.eventually_eq_of_sub_mem_of_apply_eq
    (Q := Q) fun q hq hDq ↦ hQK q hq fun ξ ↦ by
      rw [hA, ← fderiv_comp_symm_apply_eq_stdSymplecticForm h hx hcx hform, hDq]; exact zero_apply _
  -- Sweep the slice `ℂ^J ⊕ Q` by the action, and pull a point of the fibre back to the slice.
  let T : coordSubmodule {k | β k ≠ 0} × Q →L[ℝ] EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) := (coordSubmodule {k | β k ≠ 0}).subtypeL.coprod Q.subtypeL
  have hT (p : coordSubmodule {k | β k ≠ 0} × Q) : T p = p.1 + p.2 := by simp [T]
  have hspan' (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      ∃ (ξ : GroupLieAlgebra I G) (p : coordSubmodule {k | β k ≠ 0} × Q),
        mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
          (fundamentalVectorField I' ξ x) = v - T p := by
    obtain ⟨ξ, c, hc, q, hq, rfl⟩ := hspan v
    exact ⟨ξ, (⟨c, hc⟩, ⟨q, hq⟩), by rw [← hA, hT]; abel⟩
  filter_upwards [eventually_exists_smul_chart_symm_eq hx hcx T hspan'
    (T.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact eventually_iff.1 hinj))]
    with y ⟨g, p, hpN, hpT, hy⟩ hμy
  have hsw : μ (chart.symm (T p)) = μ x := by rw [← hinv g, hy, hμy]
  -- The point `chart⁻¹ (c + q)` of the slice lies in the fibre, so `c = 0`, and then `q = 0`.
  have hwC : T p ∈ coordSubmodule {k | β k ≠ 0}ᶜ := by
    refine mem_coordSubmodule_of_weightMomentMap_apply_eq_zero hη₁ ?_
    have h1 := (hμ (chart.symm (T p)) (chart.map_target hpT) η₁).trans
      (congrArg (fun z ↦ μ x (ι η₁) + weightMomentMap β z η₁) (chart.right_inv hpT))
    have h2 := congrArg (fun ν : Module.Dual ℝ (GroupLieAlgebra I G) ↦ ν (ι η₁)) hsw
    linarith
  have hc := Submodule.disjoint_def.1 (isCompl_coordSubmodule _).disjoint _ p.1.property (by
    rw [show (p.1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = T p - p.2 by
      rw [hT]; abel]
    exact Submodule.sub_mem _ hwC (hQC p.2.property))
  rw [mem_preimage, mem_ofPred_eq] at hpN
  have hw0 : T p = 0 := hpN (by simpa only [sub_zero, hT, hc, zero_add] using p.2.property)
    (by simp only [Function.comp_apply, hf, hs, hsw])
  rw [hw0, hs] at hy
  exact ⟨g, hy⟩

end SmoothTwoForm.IsMomentMap

/-! ### The fibres of a symplectic toric manifold -/

namespace SmoothTwoForm.HamiltonianTorusData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G]
  [CompactSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M] [FaithfulSMul G M] [T2Space M]
  [CompactSpace M] {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

/-- **Fibres of a symplectic toric manifold are locally orbits.** Let a compact commutative Lie
group `G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with invariant moment map `μ`, and with `dim M = 2 dim G`. Then every
point `y` near `x` with `μ(y) = μ(x)` lies in the orbit of `x`. -/
theorem eventually_exists_smul_eq [PreconnectedSpace M] (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    ∀ᶠ y in 𝓝 x, μ y = μ x → ∃ g : G, g • x = y := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  have hH : IsClosed (MulAction.stabilizer G x : Set G) :=
    isClosed_stabilizer (continuous_id.smul continuous_const)
  -- The stabilizer `G_x` is a compact commutative Lie group fixing `x`; take its weight chart.
  set F := (Lie.lieSubalgebraOfSubgroup (I := I) (MulAction.stabilizer G x)).toSubmodule
  set d := Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hH
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have : ContMDiffSMul 𝓘(ℝ, F) I' ∞ (MulAction.stabilizer G x) M := d.contMDiffSMul
  have : CompactSpace (MulAction.stabilizer G x) := isCompact_iff_compactSpace.mp hH.isCompact
  have hφ : MDifferentiableAt 𝓘(ℝ, F) I (MulAction.stabilizer G x).subtype 1 :=
    (d.contMDiff_subtypeVal 1).mdifferentiableAt (by simp)
  obtain ⟨n, χ, β, chart, r, hβ, -, hxc, hcx, -, -, hequiv, hform, hgen, hμc⟩ :=
    (h.toIsMomentMap.comp_monoidHom _ hφ fun _ _ ↦ rfl).exists_weightModelChart hσ
      (fun g ↦ h.mpullback_smul g) fun g ↦ g.property
  -- The differential `dι : Lie(G_x) → 𝔤` of the inclusion is injective, onto `𝔤_x`.
  set L := (MulAction.stabilizer G x).subtype.groupLieAlgebraMap 𝓘(ℝ, F) I
  have hL : Injective L := d.injective_groupLieAlgebraMap_subtype
  have hrange : L.range = ((InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule :=
    Lie.range_groupLieAlgebraMap_subtype_stabilizer d
  -- Effectiveness: an element of `Lie(G_x)` killed by every weight is zero.
  have hweight (η : F) (hη : ∀ k, β k η = 0) : η = 0 :=
    hL ((MonoidHom.groupLieAlgebraMap_eq_zero_of_forall_weight_eq_zero _ hφ
      (fun k z ↦ Subgroup.smul_def k z) hgen ⟨x, hxc⟩ hη).trans L.map_zero.symm)
  refine h.toIsMomentMap.eventually_exists_smul_eq_of_weightChart h.apply_smul_eq hdim (F := F)
    (ι := L) hL hrange hβ hxc hcx (fun g y hy ↦ (hequiv g y hy).2) (fun g g' ↦
      MulAction.le_stabilizer_smul_right g' x g.property) (hform x hxc) hμc hweight fun ξ η ↦ ?_
  -- The orbit of `x` is isotropic: the cocycle of `μ` vanishes on a compact manifold.
  simpa [InfinitesimalAction.fundamental_apply, trivial_lie_zero] using
    momentCocycle_eq_zero_iff.1 (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) ξ η

variable [PreconnectedSpace M]

/-- **The fibres of a symplectic toric manifold are orbits.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact preconnected symplectic manifold `(M, σ)` without
boundary, preserving `σ`, with invariant moment map `μ`, and with `dim M = 2 dim G`. Then the fibre
of `μ` through every point `x` is the orbit of `x`. -/
theorem preimage_singleton_eq_orbit (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x : M) :
    μ ⁻¹' {μ x} = MulAction.orbit G x := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  refine Subset.antisymm (fun z hz ↦ ?_) (by rintro _ ⟨g, rfl⟩; exact h.apply_smul_eq g x)
  -- The orbit is compact, hence closed, and it is open in the fibre, which is connected.
  have hO : IsClosed (MulAction.orbit G x) :=
    (isCompact_range (continuous_id.smul continuous_const)).isClosed
  have hPO (y) (hy : y ∈ MulAction.orbit G x) :
      ∀ᶠ z' in 𝓝 y, μ z' = μ x → z' ∈ MulAction.orbit G x := by
    obtain ⟨g, rfl⟩ := hy
    filter_upwards [h.eventually_exists_smul_eq hσ hdim (g • x)] with z' hz' hμ
    obtain ⟨g', rfl⟩ := hz' (hμ.trans (h.apply_smul_eq g x).symm)
    exact ⟨g' * g, mul_smul g' g x⟩
  rcases isPreconnected_iff_subset_of_disjoint.1
      (h.toIsMomentMap.isPreconnected_preimage_singleton hσ h.mpullback_smul (μ x))
      {z | ∀ᶠ z' in 𝓝 z, μ z' = μ x → z' ∈ MulAction.orbit G x} (MulAction.orbit G x)ᶜ
      isOpen_setOfPred_eventually_nhds hO.isOpen_compl
      (fun z _ ↦ (em (z ∈ MulAction.orbit G x)).imp (hPO z) id)
      (eq_empty_iff_forall_notMem.2 fun z ⟨hzs, hzP, hzO⟩ ↦ hzO (hzP.self_of_nhds hzs)) with
    hs | hs
  · exact (hs hz).self_of_nhds hz
  · exact absurd (MulAction.mem_orbit_self x) (hs rfl)

/-- **Toric fibres.** On a symplectic toric manifold, two points have the same moment image
exactly when they lie in the same orbit: `μ(x) = μ(y)` if and only if `g • x = y` for some
`g ∈ G`. -/
theorem apply_eq_apply_iff_exists_smul_eq (h : σ.HamiltonianTorusData μ) (hσ : σ.IsSymplectic)
    (hdim : finrank ℝ E' = 2 * finrank ℝ E) (x y : M) :
    μ x = μ y ↔ ∃ g : G, g • x = y := by
  rw [eq_comm, ← mem_singleton_iff, ← mem_preimage, h.preimage_singleton_eq_orbit hσ hdim x,
    MulAction.mem_orbit_iff]

/-- **Invariant open sets of a symplectic toric manifold contain full preimages.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ` and `dim M = 2 dim G`. If `S` is a
`G`-invariant open set containing `x`, then `S` contains the full preimage `μ⁻¹(W)` of an open
neighbourhood `W` of `μ(x)`. -/
theorem exists_isOpen_preimage_subset_of_smul_mem (h : σ.HamiltonianTorusData μ)
    (hσ : σ.IsSymplectic) (hdim : finrank ℝ E' = 2 * finrank ℝ E) {S : Set M} (hS : IsOpen S)
    (hSg : ∀ g : G, ∀ x ∈ S, g • x ∈ S) {x : M} (hx : x ∈ S) :
    ∃ W : Set (StrongDual ℝ E), IsOpen W ∧
      (LinearMap.toContinuousLinearMap (μ x) : StrongDual ℝ E) ∈ W ∧
      (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ⁻¹' W ⊆ S := by
  set p : M → StrongDual ℝ E := fun y ↦ LinearMap.toContinuousLinearMap (μ y)
  have hpc : Continuous p := h.toIsMomentMap.contMDiff_toContinuousLinearMap.continuous
  -- `p` is a closed map, and its fibre through `x` is the orbit of `x`, contained in `S`.
  obtain ⟨W, hWS, hW, hxW⟩ := eventually_nhds_iff.1 <|
    hpc.isClosedMap.eventually_nhds_fiber (p x) fun z (hz : p z = p x) ↦ hS.mem_nhds <| by
      obtain ⟨g, rfl⟩ := (h.apply_eq_apply_iff_exists_smul_eq hσ hdim x z).1
        (LinearMap.toContinuousLinearMap.injective hz).symm
      exact hSg g x hx
  exact ⟨W, hW, hxW, fun z hz ↦ hWS _ hz z rfl⟩

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
