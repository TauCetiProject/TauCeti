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
import TauCeti.Geometry.Manifold.GroupAction.LocallyFree
import TauCeti.Geometry.Manifold.GroupAction.TransverseSlice.Exponential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.NormalForm
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# The fibres of a symplectic toric manifold are orbits

Let a compact commutative Lie group `G` with Lie algebra `𝔤`, such as a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with invariant moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.HamiltonianTorusData`), and suppose
that `dim M = 2 dim G`. So `(M, σ, μ)` is a symplectic toric manifold. This file proves that every
fibre of `μ` is a single orbit of `G`:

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
  they form a basis of `𝔥*`, and that `W^σ = W ⊕ ℂ^J`. This is where `dim M = 2 dim G` is used;
  for higher complexity the nonzero weights at a point can be dependent, as for the circle acting
  on `ℂ²` with weights `1` and `-1`, whose zero fibre is a cone rather than an orbit.
* **The fibre meets a slice only at `x`.** Since the nonzero weights are independent, there is
  `η ∈ 𝔥` with `βⱼ(η) = 1` for each of them, so a point of the fibre in the chart has no coordinates
  of nonzero weight. On a complement `Q` of `W` in the coordinate space of the zero weights, the
  derivative of `μ` is injective, because `W^σ = W ⊕ ℂ^J`; so near `x` the fibre meets the slice
  `ℂ^J ⊕ Q` only at `x`.
* **Sweeping the slice.** The orbit directions and the slice span `ℂⁿ`, so every point near `x` is
  `exp ξ • s` for a point `s` of the slice and small `ξ`
  (`TauCeti.eventually_exists_mulInvariantExp_smul_eq`). If it lies in the fibre, so does `s`, by
  invariance, and then `s = x`.

## Main results

* `TauCeti.SmoothTwoForm.IsMomentMap.eventually_exists_smul_eq_of_weightChart`: the local statement
  in a weight chart of the stabilizer.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.eventually_exists_smul_eq`: on a symplectic toric
  manifold, the points of the fibre through `x` near `x` lie in the orbit of `x`.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.preimage_singleton_eq_orbit`: every fibre of the
  moment map is an orbit.
* `TauCeti.SmoothTwoForm.HamiltonianTorusData.apply_eq_apply_iff_exists_smul_eq`: two points have
  the same moment image exactly when they lie in the same orbit.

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

variable {n : ℕ}

/-- The vectors of `ℂⁿ = ℝⁿ × ℝⁿ` whose coordinates `zₖ = (qₖ, pₖ)` vanish outside `s`. -/
private def coordSubmodule (s : Set (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  carrier := {c | ∀ k ∉ s, c.1 k = 0 ∧ c.2 k = 0}
  add_mem' ha hb k hk := by simp [(ha k hk).1, (hb k hk).1, (ha k hk).2, (hb k hk).2]
  zero_mem' k _ := by simp
  smul_mem' a c hc k hk := by simp [(hc k hk).1, (hc k hk).2]

private theorem mem_coordSubmodule {s : Set (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    c ∈ coordSubmodule s ↔ ∀ k ∉ s, c.1 k = 0 ∧ c.2 k = 0 :=
  Iff.rfl

/-- A vector supported both in `s` and in its complement is zero. -/
private theorem eq_zero_of_mem_coordSubmodule {s : Set (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hs : c ∈ coordSubmodule s)
    (hsc : c ∈ coordSubmodule sᶜ) : c = 0 := by
  refine Prod.ext (PiLp.ext fun k ↦ ?_) (PiLp.ext fun k ↦ ?_) <;> by_cases hk : k ∈ s
  · exact (hsc k (by simpa using hk)).1
  · exact (hs k hk).1
  · exact (hsc k (by simpa using hk)).2
  · exact (hs k hk).2

/-- Every vector is the sum of a vector supported in `s` and one supported in its complement. -/
private theorem exists_mem_coordSubmodule_sub_mem (s : Set (Fin n))
    (v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ∃ c ∈ coordSubmodule s, v - c ∈ coordSubmodule sᶜ := by
  classical
  refine ⟨(WithLp.toLp 2 fun k ↦ if k ∈ s then v.1 k else 0,
    WithLp.toLp 2 fun k ↦ if k ∈ s then v.2 k else 0), fun k hk ↦ by simp [hk],
    fun k hk ↦ by simp [show k ∈ s by simpa using hk]⟩

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} {β : Fin n → StrongDual ℝ F}

omit [FiniteDimensional ℝ F] in
/-- If the image of `A` is isotropic for the standard symplectic form, has no coordinates of
nonzero weight, and `ker A` has dimension `dim F` with `dim E = n`, then the image of `A` and the
coordinate space `ℂ^J` of the nonzero weights span a subspace of `(im A)^σ` of dimension
`dim (im A) + dim ℂ^J`, at most `2n - dim (im A)`. -/
private theorem finrank_coordSubmodule_le (hn : finrank ℝ E = n)
    (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0) :
    finrank ℝ (coordSubmodule {k | β k ≠ 0}) ≤ 2 * finrank ℝ F ∧
      LinearMap.range A ⊓ coordSubmodule {k | β k ≠ 0} = ⊥ ∧
      LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} ≤
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A) := by
  set ωs := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hWK : LinearMap.range A ≤ ωs.orthogonal (LinearMap.range A) := by
    rintro _ ⟨η, rfl⟩
    exact SymplecticForm.mem_orthogonal_iff.2 fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hωA ξ η
  -- Each coordinate plane pairs to zero: either the weight or the coordinates of `A ξ` vanish.
  have hCK : coordSubmodule {k | β k ≠ 0} ≤ ωs.orthogonal (LinearMap.range A) := by
    intro c hc
    rw [SymplecticForm.mem_orthogonal_iff]
    rintro _ ⟨ξ, rfl⟩
    simp only [ωs, stdSymplecticForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_eq_zero fun k _ ↦ ?_, Finset.sum_eq_zero fun k _ ↦ ?_, sub_zero] <;>
      by_cases hβk : β k = 0
    all_goals first
      | simp [(hc k (by simpa using hβk)).1, (hc k (by simpa using hβk)).2]
      | simp [(hAβ ξ k hβk).1, (hAβ ξ k hβk).2]
  have hdisj : LinearMap.range A ⊓ coordSubmodule {k | β k ≠ 0} = ⊥ :=
    eq_bot_iff.2 fun w ⟨⟨ξ, hξ⟩, hc⟩ ↦ (Submodule.mem_bot ℝ).2
      (eq_zero_of_mem_coordSubmodule hc (fun k hk ↦ hξ ▸ hAβ ξ k (by simpa using hk)))
  have h₁ := ωs.finrank_orthogonal (LinearMap.range A)
  have h₂ := Submodule.finrank_le (LinearMap.range A)
  have h₃ := LinearMap.finrank_range_add_finrank_ker A
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A)
    (coordSubmodule {k | β k ≠ 0})
  have h₅ := Submodule.finrank_mono (sup_le hWK hCK)
  rw [finrank_prod, finrank_euclideanSpace_fin] at h₁ h₂
  rw [hdisj, finrank_bot, add_zero] at h₄
  exact ⟨by omega, hdisj, sup_le hWK hCK⟩

/-- **The weights at a point of a symplectic toric manifold.** Under the hypotheses of
`finrank_coordSubmodule_le`, suppose moreover that the weights `βₖ` span `F*`. Then some `η ∈ F`
has `βₖ(η) = 1` for every nonzero weight, and `(im A)^σ = im A ⊕ ℂ^J`. -/
private theorem exists_weights_eq_one_and_orthogonal_eq (hn : finrank ℝ E = n)
    (hker : finrank ℝ (LinearMap.ker A) = finrank ℝ F)
    (hβ : ∀ η, (∀ k, β k η = 0) → η = 0)
    (hAβ : ∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0)
    (hωA : ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0) :
    (∃ η₁, ∀ k, β k ≠ 0 → β k η₁ = 1) ∧
      LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} =
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).orthogonal (LinearMap.range A) := by
  classical
  obtain ⟨hle, hdisj, hsub⟩ := finrank_coordSubmodule_le hn hker hAβ hωA
  -- The weights embed `F × F` into `ℂ^J`, so the bound is an equality.
  let P₀ : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun k ↦ (β k : F →ₗ[ℝ] ℝ)
  let P : F × F →ₗ[ℝ] coordSubmodule {k | β k ≠ 0} :=
    LinearMap.codRestrict _ (P₀.prodMap P₀) fun p k hk ↦ by
      simp only [mem_ofPred_eq, not_not] at hk
      exact ⟨by simp [P₀, hk], by simp [P₀, hk]⟩
  have hP (p : F × F) (k : Fin n) :
      ((P p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).1 k = β k p.1) ∧
        ((P p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).2 k = β k p.2) :=
    ⟨rfl, rfl⟩
  have hPinj : Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun p hp ↦ Prod.ext (hβ _ fun k ↦ ?_) (hβ _ fun k ↦ ?_)
    · rw [← (hP p k).1, hp]
      rfl
    · rw [← (hP p k).2, hp]
      rfl
  have hge := LinearMap.finrank_le_finrank_of_injective hPinj
  rw [finrank_prod, ← two_mul] at hge
  have hPsurj : Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_prod]; omega)).1 hPinj
  refine ⟨?_, Submodule.eq_of_le_of_finrank_eq hsub ?_⟩
  · obtain ⟨⟨η₁, η₂⟩, hη⟩ := hPsurj ⟨(WithLp.toLp 2 fun k ↦ if β k = 0 then 0 else 1, 0),
      fun k hk ↦ by simp only [mem_ofPred_eq, not_not] at hk; simp [hk]⟩
    refine ⟨η₁, fun k hk ↦ ?_⟩
    have := congrArg (fun c : coordSubmodule {k | β k ≠ 0} ↦
      (c : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)).1 k) hη
    rw [(hP _ k).1] at this
    simpa [hk] using this
  · have h₁ := (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).finrank_orthogonal
      (LinearMap.range A)
    have h₂ := Submodule.finrank_le (LinearMap.range A)
    have h₃ := LinearMap.finrank_range_add_finrank_ker A
    have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A)
      (coordSubmodule {k | β k ≠ 0})
    rw [finrank_prod, finrank_euclideanSpace_fin] at h₁ h₂
    rw [hdisj, finrank_bot, add_zero] at h₄
    omega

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
  have hAC (ξ : E) : A ξ ∈ C := fun k hk ↦ hAβ ξ k (by simpa using hk)
  obtain ⟨Q₀, hQ₀⟩ := Submodule.exists_isCompl ((LinearMap.range A).comap C.subtype)
  refine ⟨Q₀.map C.subtype, Submodule.map_subtype_le _ _, fun v ↦ ?_, ?_⟩
  · -- Split `v = c + w` along `ℂ^J ⊕ C`, then `w = A ξ + q` along the complement in `C`.
    obtain ⟨c, hc, hvc⟩ := exists_mem_coordSubmodule_sub_mem {k | β k ≠ 0} v
    obtain ⟨a, ⟨ξ, hξ⟩, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (hQ₀.sup_eq_top ▸ Submodule.mem_top (x := (⟨v - c, hvc⟩ : C)))
    refine ⟨ξ, c, hc, b, ⟨b, hb, rfl⟩, ?_⟩
    have := congrArg Subtype.val hab
    simp only [Submodule.coe_add] at this
    rw [show (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = A ξ from hξ.symm] at this
    rw [add_assoc, add_comm c, ← add_assoc, this, sub_add_cancel]
  · rintro _ ⟨q, hq, rfl⟩ hqK
    -- `q ∈ (im A)^σ = im A ⊕ ℂ^J` and `q ∈ C` force `q ∈ im A`, which meets `Q₀` only in `0`.
    have hmem : (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        LinearMap.range A ⊔ coordSubmodule {k | β k ≠ 0} :=
      hK ▸ SymplecticForm.mem_orthogonal_iff.2 fun _ ⟨ξ, hξ⟩ ↦ hξ ▸ hqK ξ
    obtain ⟨_, ⟨ξ, rfl⟩, c, hc, hqc⟩ := Submodule.mem_sup.1 hmem
    have hc0 : c = 0 := eq_zero_of_mem_coordSubmodule hc
      (by rw [show c = q - A ξ by rw [← hqc]; abel]; exact C.sub_mem q.property (hAC ξ))
    rw [hc0, add_zero] at hqc
    have := hQ₀.disjoint.le_bot ⟨show q ∈ (LinearMap.range A).comap C.subtype from ⟨ξ, hqc⟩, hq⟩
    simpa using this

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Points of the zero fibre of the weight model.** If `η ∈ F` has `βₖ(η) = 1` for every nonzero
weight, then a point `w` of `ℂⁿ` with `μ_β(w)(η) = 0` has no coordinates of nonzero weight. -/
private theorem mem_coordSubmodule_of_weightMomentMap_apply_eq_zero {η₁ : F}
    (hη₁ : ∀ k, β k ≠ 0 → β k η₁ = 1)
    {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hw : weightMomentMap β w η₁ = 0) :
    w ∈ coordSubmodule {k | β k ≠ 0}ᶜ := by
  intro k hk
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hk
  rw [weightMomentMap_apply] at hw
  have hnn (i : Fin n) : 0 ≤ β i η₁ * (w.1 i ^ 2 + w.2 i ^ 2) := by
    by_cases hi : β i = 0
    · simp [hi]
    · rw [hη₁ i hi, one_mul]
      positivity
  have hsum : ∑ i, β i η₁ * (w.1 i ^ 2 + w.2 i ^ 2) = 0 := by linarith
  have hk' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).1 hsum k (Finset.mem_univ k)
  rw [hη₁ k hk, one_mul] at hk'
  constructor <;> nlinarith [sq_nonneg (w.1 k), sq_nonneg (w.2 k)]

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
    {ι : F →L[ℝ] E} (hι : Injective ι)
    (hiso : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ∃ η, ι η = ξ)
    (hβ : ∀ k η, χ k (exp η) = Circle.exp (β k η))
    (hequiv : ∀ h : K, ∀ y ∈ chart.source,
      chart (h • y) = weightRotation (fun j ↦ Complex.arg (χ j h)) (chart y))
    (hfix : ∀ (h : K) (g : G), h • g • x = g • x)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    (horbit : ∀ ξ η : GroupLieAlgebra I G,
      σ.eval₂ x (fundamentalVectorField I' ξ x) (fundamentalVectorField I' η x) = 0) :
    ∃ A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ ξ : E, A ξ = mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField (I := I) (G := G) I' (ξ : GroupLieAlgebra I G) x)) ∧
      finrank ℝ E = n ∧ finrank ℝ (LinearMap.ker A) = finrank ℝ F ∧
      (∀ ξ k, β k ≠ 0 → (A ξ).1 k = 0 ∧ (A ξ).2 k = 0) ∧
      ∀ ξ η, stdSymplecticForm (A ξ) (A η) = 0 := by
  -- The chart has `n = dim G` complex coordinates.
  have hn : finrank ℝ E = n := by
    have := (chart.isLocalDiffeomorphAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) ∞ hx).finrank_eq (by simp)
    rw [finrank_prod, finrank_euclideanSpace_fin] at this
    omega
  let A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    { toFun := fun ξ ↦ mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (mfderiv I I' (fun g : G ↦ g • x) 1 (ξ : GroupLieAlgebra I G))
      map_add' := fun ξ η ↦ (congrArg (mfderiv I' _ chart x)
        ((mfderiv I I' (fun g : G ↦ g • x) 1).map_add ξ η)).trans
          ((mfderiv I' _ chart x).map_add _ _)
      map_smul' := fun c ξ ↦ (congrArg (mfderiv I' _ chart x)
        ((mfderiv I I' (fun g : G ↦ g • x) 1).map_smul c ξ)).trans
          ((mfderiv I' _ chart x).map_smul c _) }
  have hA (ξ : E) : A ξ = mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      chart x (fundamentalVectorField I' (ξ : GroupLieAlgebra I G) x) :=
    congrArg (mfderiv I' _ chart x) (fundamentalVectorField_apply _ x).symm
  -- The kernel of `A` is the isotropy algebra `ι(F)`, since the chart is a local diffeomorphism.
  have hker : LinearMap.ker A = LinearMap.range (ι : F →ₗ[ℝ] E) := by
    ext ξ
    have e1 := (InfinitesimalAction.mem_isotropy_iff (a := InfinitesimalAction.fundamental I G I' M)
      (x := x) (Z := (ξ : GroupLieAlgebra I G))).trans (Eq.to_iff (congrArg (· x = 0)
        (InfinitesimalAction.fundamental_apply (I := I) (G := G) (I' := I') (M := M)
          (ξ : GroupLieAlgebra I G))))
    have e2 : A ξ = 0 ↔
        fundamentalVectorField (I := I) (G := G) I' (ξ : GroupLieAlgebra I G) x = 0 := by
      rw [hA]
      refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv]; exact map_zero _⟩
      exact (chart.mfderiv_symm_apply_mfderiv_apply (by simp) hx _).symm.trans
        ((congrArg _ hv).trans (map_zero _))
    exact e2.trans (e1.symm.trans ((hiso _).trans (by simp)))
  refine ⟨A, hA, hn, by rw [hker, LinearMap.finrank_range_of_inj hι], fun ξ k hk ↦ ?_,
    fun ξ η ↦ ?_⟩
  · rw [hA]
    exact coord_mfderiv_fundamentalVectorField_eq_zero (G := G) hβ hx hequiv hfix hk ξ
  · rw [hA, hA, ← mvfderiv_apply_eq_mfderiv_apply, ← mvfderiv_apply_eq_mfderiv_apply, ← hform]
    exact horbit ξ η

omit [I.Boundaryless] [FiniteDimensional ℝ F] in
/-- In a symplectic chart at `x` with `chart x = 0`, the derivative at `0` of the moment map read
through the chart is `w ↦ ω(d chart (· _M x), w)`. -/
private theorem fderiv_comp_symm_apply_eq_stdSymplecticForm
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hx : x ∈ chart.source)
    (hcx : chart x = 0)
    (hform : ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = stdSymplecticForm (mvfderiv I' chart x v) (mvfderiv I' chart x w))
    {A : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hA : ∀ ξ : E, A ξ = mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      chart x (fundamentalVectorField (I := I) (G := G) I' (ξ : GroupLieAlgebra I G) x))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (ξ : E) :
    fderiv ℝ ((fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm)
      0 w ξ = stdSymplecticForm (A ξ) w := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ chart.target :=
    hcx ▸ chart.map_source hx
  have hs : chart.symm 0 = x := hcx ▸ chart.left_inv hx
  have hu : mvfderiv I' chart x (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) I' chart.symm 0 w) = w := by
    subst hs
    exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans
      (chart.mfderiv_apply_mfderiv_symm_apply (by simp) h0 w)
  have hv : mvfderiv I' chart x
      ((InfinitesimalAction.fundamental I G I' M) (ξ : GroupLieAlgebra I G) x) = A ξ :=
    (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans ((congrArg (fun Z : ∀ y : M, TangentSpace I' y ↦
      mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x (Z x))
        (InfinitesimalAction.fundamental_apply (I := I) (G := G) (I' := I') (M := M)
          (ξ : GroupLieAlgebra I G))).trans (hA ξ).symm)
  exact (fderiv_comp_symm_apply_apply h hx hcx w ξ).trans
    ((h.differential_apply_eq_eval₂ x _ (ξ : GroupLieAlgebra I G)).trans
      ((hform _ _).trans (congrArg₂ (fun a b ↦ stdSymplecticForm a b) hv hu)))

/-- **Fibres near a point lie in its orbit, in a weight chart of its stabilizer.** Let
`ι : F → 𝔤` be injective with image the isotropy algebra `𝔤_x`, and let `chart` be a symplectic
chart at `x` with `chart x = 0`, in which a group `K` fixing the orbit of `x` pointwise acts by
the rotations of characters `χⱼ` with real weights `βⱼ ∈ F*`, and in which
`μ ∘ ι = μ(x) ∘ ι + μ_β`. Suppose that the weights span `F*`, that the orbit of `x` is isotropic,
that `μ` is invariant and that `dim M = 2 dim G`. Then every point `y` near `x` with
`μ(y) = μ(x)` lies in the orbit of `x`.

The weight normal form of the stabilizer of a point of a symplectic toric manifold provides such
a chart (`TauCeti.SmoothTwoForm.HamiltonianTorusData.eventually_exists_smul_eq`). -/
theorem eventually_exists_smul_eq_of_weightChart [T2Space G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ)
    (hinv : ∀ (g : G) (y : M), μ (g • y) = μ y) (hdim : finrank ℝ E' = 2 * finrank ℝ E)
    {ι : F →L[ℝ] E} (hι : Injective ι)
    (hiso : ∀ ξ, ξ ∈ (InfinitesimalAction.fundamental I G I' M).isotropy x ↔ ∃ η, ι η = ξ)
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
  obtain ⟨⟨η₁, hη₁⟩, hK⟩ := exists_weights_eq_one_and_orthogonal_eq hn hker hweight hAβ hωA
  obtain ⟨Q, hQC, hspan, hQK⟩ := exists_slice hAβ hK
  -- The moment map read in the chart has derivative `w ↦ ω(A ·, w)` at `0`, injective on `Q`.
  set f := (fun y ↦ (LinearMap.toContinuousLinearMap (μ y) : StrongDual ℝ E)) ∘ chart.symm
    with hf
  have hcd : ContDiffAt ℝ ∞ f 0 :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiff_toContinuousLinearMap (chart.symm 0)).comp 0
      ((chart.symm.contMDiffOn_toFun 0 h0).contMDiffAt (chart.open_target.mem_nhds h0)))
  have hinj := (hcd.differentiableAt (by simp)).hasFDerivAt.eventually_eq_of_sub_mem_of_apply_eq
    (Q := Q) fun q hq hDq ↦ hQK q hq fun ξ ↦ by
      rw [← fderiv_comp_symm_apply_eq_stdSymplecticForm h hx hcx hform hA, hDq]
      rfl
  -- Sweep the slice `ℂ^J ⊕ Q` by the action, and pull a point of the fibre back to the slice.
  let T : coordSubmodule {k | β k ≠ 0} × Q →L[ℝ] EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) := (coordSubmodule {k | β k ≠ 0}).subtypeL.coprod Q.subtypeL
  have hT (p : coordSubmodule {k | β k ≠ 0} × Q) : T p = p.1 + p.2 := rfl
  have hspan' (v) : ∃ (ξ : E) (p : coordSubmodule {k | β k ≠ 0} × Q),
      mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x
        (fundamentalVectorField (I := I) (G := G) I' (ξ : GroupLieAlgebra I G) x) =
          (v - T p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨ξ, c, hc, q, hq, rfl⟩ := hspan v
    exact ⟨ξ, (⟨c, hc⟩, ⟨q, hq⟩), by rw [← hA, hT]; abel⟩
  filter_upwards [eventually_exists_mulInvariantExp_smul_eq (I := I) (G := G) hx hcx T hspan'
    ((T.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      (by rw [Function.comp_apply, Prod.snd_zero, map_zero]; exact Filter.eventually_iff.1 hinj))]
    with y ⟨q, hqN, hqT, hy⟩ hμy
  have hsw : μ (chart.symm (T q.2)) = μ x := by
    rw [← hinv (mulInvariantExp (I := I) (G := G) (q.1 : GroupLieAlgebra I G)), ← hy, hμy]
  -- The point `chart⁻¹ (c + q)` of the slice lies in the fibre, so `c = 0`, and then `q = 0`.
  have hwC : T q.2 ∈ coordSubmodule {k | β k ≠ 0}ᶜ := by
    refine mem_coordSubmodule_of_weightMomentMap_apply_eq_zero hη₁ ?_
    have h1 := (hμ (chart.symm (T q.2)) (chart.map_target hqT) η₁).trans
      (congrArg (fun z ↦ μ x (ι η₁) + weightMomentMap β z η₁) (chart.right_inv hqT))
    have h2 := congrArg (fun ν : Module.Dual ℝ (GroupLieAlgebra I G) ↦ ν (ι η₁)) hsw
    linarith
  have hc := eq_zero_of_mem_coordSubmodule q.2.1.property (by
    rw [show (q.2.1 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = T q.2 - q.2.2 by
      rw [hT]; abel]
    exact Submodule.sub_mem _ hwC (hQC q.2.2.property))
  have hw0 : T q.2 = 0 :=
    hqN (by simpa only [Function.comp_apply, sub_zero, hT, hc, zero_add] using q.2.2.property)
      (by simp only [Function.comp_apply, hf, hs, hsw])
  exact ⟨_, by rw [hy, hw0, hs]⟩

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

omit [I.Boundaryless] [CompactSpace M] in
/-- **Weights of an effective action.** Let `K` act on `M` through a homomorphism `φ : K →* G`,
and let `chart` be a chart of `M` in which the fundamental vector fields of `K` are the generators
of the rotations with weights `βⱼ`. If `G` acts effectively, an element of the Lie algebra of `K`
killed by every weight is mapped to `0` by `dφ`. -/
private theorem groupLieAlgebraMap_eq_zero_of_forall_weight_eq_zero [PreconnectedSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    [ChartedSpace F K] [Group K] [MulAction K M] (φ : K →* G)
    (hφ : MDifferentiableAt 𝓘(ℝ, F) I φ 1) (hsmul : ∀ (k : K) (z : M), k • z = φ k • z) {n : ℕ}
    {β : Fin n → StrongDual ℝ F}
    {chart : PartialDiffeomorph I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞}
    (hgen : ∀ y ∈ chart.source, ∀ ξ : GroupLieAlgebra 𝓘(ℝ, F) K,
      mfderiv I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart y
        (fundamentalVectorField I' ξ y) = weightInfinitesimalAction β (chart y) ξ)
    (hne : chart.source.Nonempty) {η : F} (hη : ∀ k, β k η = 0) :
    φ.groupLieAlgebraMap 𝓘(ℝ, F) I η = 0 := by
  have : IsMulCommutative G := ⟨⟨mul_comm⟩⟩
  obtain ⟨y, hy, hyfree⟩ := (Lie.dense_setOf_isotropy_eq_bot (I := I) (I' := I') (G := G)
    (M := M)).inter_open_nonempty chart.source chart.open_source hne
  -- The fundamental vector field of `η` vanishes on the chart, so `dφ η` lies in the isotropy
  -- algebra of a locally free point.
  have h1 : fundamentalVectorField I' (η : GroupLieAlgebra 𝓘(ℝ, F) K) y = 0 :=
    (chart.mfderiv_symm_apply_mfderiv_apply (by simp) hy _).symm.trans ((congrArg _
      ((hgen y hy η).trans ((mem_ker_weightInfinitesimalAction_iff β _ η).2
        fun i _ ↦ hη i))).trans (map_zero _))
  have h2 : φ.groupLieAlgebraMap 𝓘(ℝ, F) I η ∈
      (InfinitesimalAction.fundamental I G I' M).isotropy y :=
    (InfinitesimalAction.mem_isotropy_iff _ y).2 ((congrFun (InfinitesimalAction.fundamental_apply
      (I := I) (G := G) (I' := I') (M := M) _) y).trans ((congrFun
        (φ.fundamentalVectorField_groupLieAlgebraMap hφ hsmul η) y).trans h1))
  rw [mem_ofPred_eq.mp hyfree] at h2
  exact (LieSubalgebra.mem_bot _).1 h2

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
  let ι : F →L[ℝ] E :=
    { toFun := fun η ↦ L η
      map_add' := L.map_add
      map_smul' := L.map_smul
      cont := L.continuous }
  -- Effectiveness: an element of `Lie(G_x)` killed by every weight is zero.
  have hweight (η : F) (hη : ∀ k, β k η = 0) : η = 0 :=
    hL ((groupLieAlgebraMap_eq_zero_of_forall_weight_eq_zero _ hφ
      (fun k z ↦ Subgroup.smul_def k z) hgen ⟨x, hxc⟩ hη).trans L.map_zero.symm)
  refine h.toIsMomentMap.eventually_exists_smul_eq_of_weightChart h.apply_smul_eq hdim (ι := ι) hL
    (fun ξ ↦ by rw [← LieSubalgebra.mem_toSubmodule, ← hrange, LinearMap.mem_range]; rfl) hβ hxc
    hcx (fun g y hy ↦ (hequiv g y hy).2) (fun g g' ↦ by rw [Subgroup.smul_def, smul_smul,
      mul_comm, mul_smul, MulAction.mem_stabilizer_iff.1 g.property]) (hform x hxc) hμc hweight
    fun ξ η ↦ ?_
  -- The orbit of `x` is isotropic: the cocycle of `μ` vanishes on a compact manifold.
  simpa [InfinitesimalAction.fundamental_apply, trivial_lie_zero] using
    momentCocycle_eq_zero_iff.1 (h.momentCocycle_eq_zero_of_isLieAbelian hσ.isClosed x) ξ η

variable [ConnectedSpace M]

/-- **The fibres of a symplectic toric manifold are orbits.** Let a compact commutative Lie group
`G` act smoothly and effectively on a compact connected symplectic manifold `(M, σ)` without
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
  rw [eq_comm, ← mem_singleton_iff, ← mem_preimage, h.preimage_singleton_eq_orbit hσ hdim x]
  rfl

end SmoothTwoForm.HamiltonianTorusData

end TauCeti
