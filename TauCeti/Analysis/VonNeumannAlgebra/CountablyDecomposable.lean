/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional.CompletelyAdditive

/-!
# Faithful functionals and countably decomposable von Neumann algebras

A linear functional `τ` on a concrete von Neumann algebra `M` is **faithful**
(`VonNeumannAlgebra.IsFaithfulFunctional`) when it vanishes at no nonzero positive element of
`M`; equivalently `τ (x⋆ x) = 0` forces `x = 0`
(`VonNeumannAlgebra.isFaithfulFunctional_iff_star_mul_self`). The algebra `M` is **countably
decomposable**, or σ-finite (`VonNeumannAlgebra.IsCountablyDecomposable`), when every set of
pairwise orthogonal nonzero projections of `M` is countable; the same then holds for indexed
families (`VonNeumannAlgebra.IsCountablyDecomposable.countable`). The zero algebra is countably
decomposable, having no nonzero projections.

A faithful functional that is positive or normal makes `M` countably decomposable. Its values on
an orthogonal family of nonzero projections are nonzero by faithfulness, and they form a summable
family, which therefore has countable support: for a positive functional because the finite sums
are values at finite joins, bounded by the value at `1`
(`VonNeumannAlgebra.IsFaithfulFunctional.isCountablyDecomposable_of_nonneg`), and for a normal
functional by complete additivity
(`VonNeumannAlgebra.IsFaithfulFunctional.isCountablyDecomposable_of_isNormalFunctional`). The
converse, the existence of a faithful normal positive functional on a countably decomposable
algebra, is not proved here.

Every von Neumann algebra acting on a separable Hilbert space is countably decomposable
(`VonNeumannAlgebra.isCountablyDecomposable_of_separableSpace`): unit vectors chosen in the ranges
of pairwise orthogonal projections form an orthonormal family. On the other hand `B(ℓ²(I))` for an
uncountable set `I` is not countably decomposable, as the projections onto the coordinate lines
show.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §2.5.
* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Definition II.3.18 and
  Proposition II.3.19.
-/

public section

open scoped InnerProductSpace ComplexOrder

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-! ### Faithful functionals -/

/-- A linear functional on `M` is **faithful** when it vanishes at no nonzero positive element of
`M`. -/
def IsFaithfulFunctional (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) : Prop :=
  ∀ x : M.toStarSubalgebra, 0 ≤ x → τ x = 0 → x = 0

theorem isFaithfulFunctional_def (M : VonNeumannAlgebra H) (τ : M.toStarSubalgebra →ₗ[ℂ] ℂ) :
    M.IsFaithfulFunctional τ ↔ ∀ x : M.toStarSubalgebra, 0 ≤ x → τ x = 0 → x = 0 :=
  Iff.rfl

/-- A faithful functional vanishes at a positive element only if it is zero. -/
theorem IsFaithfulFunctional.eq_zero {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsFaithfulFunctional τ) {x : M.toStarSubalgebra} (hx : 0 ≤ x) (h : τ x = 0) : x = 0 :=
  (isFaithfulFunctional_def M τ).1 hτ x hx h

/-- A linear functional on `M` is faithful exactly when `τ (x⋆ x) = 0` forces `x = 0`, since the
positive elements of `M` are the products `x⋆ x`. -/
theorem isFaithfulFunctional_iff_star_mul_self {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} :
    M.IsFaithfulFunctional τ ↔ ∀ x : M.toStarSubalgebra, τ (star x * x) = 0 → x = 0 := by
  refine ⟨fun hτ x hx ↦ star_mul_self_eq_zero.1 (hτ.eq_zero (star_mul_self_nonneg x) hx),
    fun h ↦ (isFaithfulFunctional_def M τ).2 fun x hx hτx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
  rw [h y hτx, star_zero, zero_mul]

/-- A faithful functional does not vanish at a nonzero projection. -/
theorem IsFaithfulFunctional.apply_ne_zero {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hτ : M.IsFaithfulFunctional τ) {p : M.Projection} (hp : p ≠ ⊥) : τ ⟨p, p.coe_mem⟩ ≠ 0 :=
  fun h ↦ hp <| Projection.toNonneg_eq_zero.1 <| Nonneg.ext <|
    (hτ.eq_zero p.toNonneg.val_nonneg (by rwa [Projection.coe_toNonneg_val])).trans
      Nonneg.coe_zero.symm

/-! ### Countable decomposability -/

/-- A von Neumann algebra is **countably decomposable** (σ-finite) when every set of pairwise
orthogonal nonzero projections of `M` is countable. -/
def IsCountablyDecomposable (M : VonNeumannAlgebra H) : Prop :=
  ∀ S : Set M.Projection, ⊥ ∉ S → S.Pairwise (fun p q ↦ (p : H →L[ℂ] H) * q = 0) → S.Countable

theorem isCountablyDecomposable_def (M : VonNeumannAlgebra H) :
    M.IsCountablyDecomposable ↔ ∀ S : Set M.Projection, ⊥ ∉ S →
      S.Pairwise (fun p q ↦ (p : H →L[ℂ] H) * q = 0) → S.Countable :=
  Iff.rfl

/-- In a countably decomposable von Neumann algebra, every indexed family of pairwise orthogonal
nonzero projections is countable. -/
theorem IsCountablyDecomposable.countable (hM : M.IsCountablyDecomposable) {ι : Type*}
    {p : ι → M.Projection} (hne : ∀ i, p i ≠ ⊥)
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0) : Countable ι := by
  have hinj : Function.Injective p := fun i j hij ↦
    Projection.injOn_of_pairwise_mul_eq_zero hp (hne i) (hne j) hij
  have hS : (Set.range p).Countable := (isCountablyDecomposable_def M).1 hM _
    (fun ⟨i, hi⟩ ↦ hne i hi) (Pairwise.range_pairwise hp)
  have := hS.to_subtype
  exact (Set.rangeFactorization_injective.2 hinj).countable

/-- **A faithful positive functional makes `M` countably decomposable.** On a set `S` of pairwise
orthogonal nonzero projections, the values of a faithful positive functional `τ` are positive
reals, and their finite sums are the values at finite joins, so they are bounded by `τ 1`. -/
theorem IsFaithfulFunctional.isCountablyDecomposable_of_nonneg
    {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ} (hf : M.IsFaithfulFunctional τ)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ τ x) : M.IsCountablyDecomposable := by
  classical
  refine (isCountablyDecomposable_def M).2 fun S hbot hS ↦ ?_
  have hnonneg (p : M.Projection) : 0 ≤ τ ⟨p, p.coe_mem⟩ :=
    hpos _ (by simpa only [Projection.coe_toNonneg_val] using p.toNonneg.val_nonneg)
  have hre (p : S) : 0 < (τ ⟨p, (p : M.Projection).coe_mem⟩).re := by
    have h := hnonneg p
    refine (Complex.nonneg_iff.1 h).1.lt_of_ne fun h0 ↦ hf.apply_ne_zero
      (fun hp ↦ hbot (hp ▸ p.property)) ?_
    rw [Complex.eq_re_of_ofReal_le h, ← h0, Complex.ofReal_zero]
  -- The partial sums are the values at the finite joins, which lie below `1`.
  have hle (t : Finset S) :
      ∑ p ∈ t, (τ ⟨p, (p : M.Projection).coe_mem⟩).re ≤ (τ 1).re := by
    let g : M.Projection := t.sup Subtype.val
    have hg1 : (⟨g, g.coe_mem⟩ : M.toStarSubalgebra) ≤ 1 :=
      Subtype.coe_le_coe.1 (by simpa using Projection.coe_le_coe.2 (le_top : g ≤ ⊤))
    have h := (Complex.nonneg_iff.1 (hpos _ (sub_nonneg.2 hg1))).1
    rwa [map_sub, Projection.mk_finset_sup_of_pairwise fun p _ q _ hpq ↦
      hS p.property q.property (Subtype.coe_injective.ne hpq), map_sum, Complex.sub_re,
      Complex.re_sum, sub_nonneg] at h
  have hc := (summable_of_sum_le (fun p ↦ (hre p).le) hle).countable_support
  rw [Function.support_eq_univ fun p ↦ (hre p).ne'] at hc
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hc)

/-- **A faithful normal functional makes `M` countably decomposable.** On a set of pairwise
orthogonal nonzero projections, a normal functional is summable by complete additivity, and a
faithful one is nonzero at every member, so the set is countable. No positivity is needed. -/
theorem IsFaithfulFunctional.isCountablyDecomposable_of_isNormalFunctional
    {τ : M.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hf : M.IsFaithfulFunctional τ) (hn : M.IsNormalFunctional τ) : M.IsCountablyDecomposable := by
  refine (isCountablyDecomposable_def M).2 fun S hbot hS ↦ ?_
  have hc := (hn.hasSum_sSup hS).summable.countable_support
  rw [Function.support_eq_univ fun p ↦ hf.apply_ne_zero fun h ↦ hbot (h ▸ p.property)] at hc
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hc)

/-- **Separably acting von Neumann algebras are countably decomposable.** Unit vectors in the
ranges of pairwise orthogonal projections are orthonormal, so in a separable Hilbert space there
are only countably many of them. -/
theorem isCountablyDecomposable_of_separableSpace [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) : M.IsCountablyDecomposable := by
  refine (isCountablyDecomposable_def M).2 fun S hbot hS ↦ ?_
  -- Each nonzero projection `p` fixes the unit vector `‖p w‖⁻¹ • p w` for any `w` with `p w ≠ 0`.
  have hv (p : S) : ∃ v : H, ‖v‖ = 1 ∧ (p : H →L[ℂ] H) v = v := by
    have hp0 : (p : H →L[ℂ] H) ≠ 0 := fun h ↦
      hbot (Projection.coe_injective (h.trans Projection.coe_bot.symm) ▸ p.property)
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hp0
    have hw' : (p : H →L[ℂ] H) w ≠ 0 := by simpa using hw
    refine ⟨(‖(p : H →L[ℂ] H) w‖⁻¹ : ℂ) • (p : H →L[ℂ] H) w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw')]
    · rw [map_smul, ← mul_apply_eq_comp, (p : M.Projection).mul_self]
  choose v hv1 hvp using hv
  have horth : Orthonormal ℂ v := by
    refine ⟨hv1, fun p q hpq ↦ ?_⟩
    have hsym : ⟪(p : H →L[ℂ] H) (v p), (q : H →L[ℂ] H) (v q)⟫_ℂ =
        ⟪v p, (p : H →L[ℂ] H) ((q : H →L[ℂ] H) (v q))⟫_ℂ :=
      (p : M.Projection).isStarProjection.isSelfAdjoint.isSymmetric _ _
    dsimp only
    rw [← hvp p, ← hvp q, hsym, ← mul_apply_eq_comp,
      hS p.property q.property (Subtype.coe_injective.ne hpq)]
    simp
  exact Set.countable_coe_iff.1 horth.countable_of_separableSpace

end VonNeumannAlgebra
