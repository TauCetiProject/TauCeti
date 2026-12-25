/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.TraceKernel
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Faithful functionals and countably decomposable von Neumann algebras

A positive functional `τ` on a concrete von Neumann algebra `M` is **faithful** when it vanishes at
no nonzero positive element of `M`; this is `PositiveContinuousLinearMap.IsFaithfulTrace` on
`M.toStarSubalgebra` (see `PositiveContinuousLinearMap.isFaithfulTrace_iff_eq_zero_of_nonneg`). It
then vanishes at no nonzero projection
(`PositiveContinuousLinearMap.IsFaithfulTrace.apply_projection_ne_zero`). The algebra `M` is
**countably decomposable**, or σ-finite (`VonNeumannAlgebra.IsCountablyDecomposable`), when every
set of pairwise orthogonal nonzero projections of `M` is countable; the same then holds for indexed
families (`VonNeumannAlgebra.IsCountablyDecomposable.countable`). The zero algebra is countably
decomposable, having no nonzero projections.

A faithful positive functional makes `M` countably decomposable
(`PositiveContinuousLinearMap.IsFaithfulTrace.isCountablyDecomposable`). Its values on an
orthogonal family of nonzero projections are positive reals by faithfulness, and their finite sums
are values at finite joins, bounded by the value at `1`; so the family is summable and has
countable support. The converse, the existence of a faithful normal positive functional on a
countably decomposable algebra, is not proved here.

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

/-! ### Faithful positive functionals -/

/-- A faithful positive functional on `M` does not vanish at a nonzero projection. -/
theorem _root_.PositiveContinuousLinearMap.IsFaithfulTrace.apply_projection_ne_zero
    {τ : M.toStarSubalgebra →P[ℂ] ℂ} (hτ : τ.IsFaithfulTrace) {p : M.Projection} (hp : p ≠ ⊥) :
    τ ⟨p, p.coe_mem⟩ ≠ 0 :=
  fun h ↦ hp <| Projection.toNonneg_eq_zero.1 <| Nonneg.ext <|
    (PositiveContinuousLinearMap.isFaithfulTrace_iff_eq_zero_of_nonneg.1 hτ _
      p.toNonneg.val_nonneg (by rwa [Projection.coe_toNonneg_val])).trans Nonneg.coe_zero.symm

/-- **A faithful positive functional makes `M` countably decomposable.** -/
theorem _root_.PositiveContinuousLinearMap.IsFaithfulTrace.isCountablyDecomposable
    {τ : M.toStarSubalgebra →P[ℂ] ℂ} (hf : τ.IsFaithfulTrace) : M.IsCountablyDecomposable := by
  -- On a set `S` of pairwise orthogonal nonzero projections the values of `τ` are positive reals,
  -- and their finite sums are the values at finite joins, so they are bounded by `τ 1`.
  classical
  refine (isCountablyDecomposable_def M).2 fun S hbot hS ↦ ?_
  have hre (p : S) : 0 < (τ ⟨p, (p : M.Projection).coe_mem⟩).re := by
    have hpos : 0 < (⟨p, (p : M.Projection).coe_mem⟩ : M.toStarSubalgebra) := by
      rw [← Projection.coe_toNonneg_val]
      refine (p : M.Projection).toNonneg.val_nonneg.lt_of_ne' fun h0 ↦ hbot ?_
      rw [← Projection.toNonneg_eq_zero.1 (Nonneg.ext (h0.trans Nonneg.coe_zero.symm))]
      exact p.property
    exact (Complex.pos_iff.1
      (PositiveContinuousLinearMap.isFaithfulTrace_iff_map_pos.1 hf _ hpos)).1
  -- The partial sums are the values at the finite joins, which lie below `1`.
  have hle (t : Finset S) :
      ∑ p ∈ t, (τ ⟨p, (p : M.Projection).coe_mem⟩).re ≤ (τ 1).re := by
    let g : M.Projection := t.sup Subtype.val
    have hg1 : (⟨g, g.coe_mem⟩ : M.toStarSubalgebra) ≤ 1 :=
      Subtype.coe_le_coe.1 (by simpa using Projection.coe_le_coe.2 (le_top : g ≤ ⊤))
    have h := (Complex.nonneg_iff.1 (τ.map_nonneg (sub_nonneg.2 hg1))).1
    rwa [map_sub, Projection.mk_finset_sup_of_pairwise fun p _ q _ hpq ↦
      hS p.property q.property (Subtype.coe_injective.ne hpq), map_sum, Complex.sub_re,
      Complex.re_sum, sub_nonneg] at h
  have hc := (summable_of_sum_le (fun p ↦ (hre p).le) hle).countable_support
  rw [Function.support_eq_univ fun p ↦ (hre p).ne'] at hc
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 hc)

/-! ### Separably acting von Neumann algebras -/

/-- **Separably acting von Neumann algebras are countably decomposable.** Every von Neumann
algebra on a separable Hilbert space is countably decomposable. -/
theorem isCountablyDecomposable_of_separableSpace [TopologicalSpace.SeparableSpace H]
    (M : VonNeumannAlgebra H) : M.IsCountablyDecomposable := by
  -- Unit vectors in the ranges of pairwise orthogonal projections are orthonormal, so in a
  -- separable Hilbert space there are only countably many of them.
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
