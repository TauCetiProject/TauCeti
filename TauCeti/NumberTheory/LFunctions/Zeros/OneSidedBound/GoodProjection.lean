/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.RepresentationTheory.LevelForms.GroupAlgebra
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ProjectionBudget

/-!
# The archimedean cost of the good projection on theta lifts

A pointwise squared-norm bound for the conjugated lift bounds the class sum after the
order-scaled central projector. For the product of general linear groups at the auxiliary
places, the bound in the exponent is independent of the number of classes and residue sizes
once they fit the admissible data's budget.

This is the archimedean estimate of `New.Data.normSqAt_goodProjTranslate_le` in
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean`][source].

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open NumberField Real
open scoped MatrixGroups NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

/-- For the good projection, a squared-norm bound `exp B` on the observed orbit at the
chosen class representatives gives a class-sum bound `exp (x^99 + B)`. This uses a class
count of at most `exp (x^30)` and a product of coefficient-ring cardinalities of at most
`(p₀ * p₁)^f`, where `f` is the number of infinite places of the host field. The semilinear
observations need not intertwine the group action. -/
theorem doubleCosetClassSum_norm_sq_card_nsmul_asAlgebraHom_apply_le
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {ι G V E : Type*} [Fintype ι] [Group G] [AddCommMonoid V] [Module ℂ V]
    [SeminormedAddCommGroup E] [Module ℂ E] [IsBoundedSMul ℂ E]
    (R : ι → Type*) [∀ i, Semiring (R i)] [∀ i, Finite (R i)]
    {Γ J : Subgroup G} [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    (hclass : (Nat.card (DoubleCoset.Quotient (Γ : Set G) J) : ℝ) ≤ exp ((x : ℝ) ^ 30))
    (hres : (∏ i, Nat.card (R i)) ≤
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace (P.hostField (22 * D.e))))
    {H : Type*} [Group H] [Fintype H] (equiv : H ≃ ∀ i, GL (Fin (3 ^ D.e')) (R i))
    (ρ : Representation ℂ H V)
    {e : MonoidAlgebra ℂ H} (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ H))
    {σ : ℂ ≃+* ℂ} (ev : G → V →ₛₗ[σ.toRingHom] E) (s : H) (v : V) {B : ℝ}
    (hB : ∀ (q : DoubleCoset.Quotient (Γ : Set G) J) t, ‖ev q.out (ρ t v)‖ ^ 2 ≤ exp B) :
    doubleCosetClassSum Γ J (fun g ↦ ‖ev g (Fintype.card H • ρ.asAlgebraHom e (ρ s v))‖ ^ 2) ≤
      exp ((x : ℝ) ^ 99 + B) := by
  let C := DoubleCoset.Quotient (Γ : Set G) J
  have hC : (0 : ℝ) < Nat.card C := Nat.cast_pos.mpr Nat.card_pos
  have hH : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Fintype.card H = Nat.card (∀ i, GL (Fin (3 ^ D.e')) (R i)) :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_congr equiv)
  have hlog := D.log_classCount_add_four_mul_log_reductionOrder_le R hclass hres
  rw [← hcard] at hlog
  have hpow : exp (4 * log (Fintype.card H)) = (Fintype.card H : ℝ) ^ 4 := by
    simpa only [Nat.cast_ofNat, exp_log hH] using exp_natCast_mul 4 (log (Fintype.card H))
  have hnorm :=
    ρ.doubleCosetClassSum_norm_sq_card_nsmul_asAlgebraHom_apply_le Γ J he hc σ ev s v hB
  refine hnorm.trans ?_
  calc
    _ = exp (log (Nat.card C) + 4 * log (Fintype.card H) + B) := by
      rw [exp_add, exp_add, exp_log hC, hpow]
      ring
    _ ≤ _ := exp_le_exp.mpr (add_le_add_left hlog B)

/-- For a lift equivariant under right translation, the good projection costs at most
`x^99` in the exponent of the squared class-sum norm under the stated class-count and
residue-size bounds. Here `γ` are the translation representatives and `c` is the semilinear
change of coefficients used for the norm. -/
theorem doubleCosetClassSum_norm_sq_lift_card_nsmul_asAlgebraHom_apply_le
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {ι G V M E : Type*} [Fintype ι] [Group G] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid M] [Module ℂ M] [SeminormedAddCommGroup E] [Module ℂ E] [IsBoundedSMul ℂ E]
    (R : ι → Type*) [∀ i, Semiring (R i)] [∀ i, Finite (R i)]
    {Γ J : Subgroup G} [Finite (DoubleCoset.Quotient (Γ : Set G) J)]
    (hclass : (Nat.card (DoubleCoset.Quotient (Γ : Set G) J) : ℝ) ≤ exp ((x : ℝ) ^ 30))
    (hres : (∏ i, Nat.card (R i)) ≤
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace (P.hostField (22 * D.e))))
    {H : Type*} [Group H] [Fintype H] (equiv : H ≃ ∀ i, GL (Fin (3 ^ D.e')) (R i))
    (ρ : Representation ℂ H V) (F : V →ₗ[ℂ] G → M) {γ : H → G}
    {e : MonoidAlgebra ℂ H} (he : IsIdempotentElem e) (hc : e ∈ Subring.center (MonoidAlgebra ℂ H))
    {σ : ℂ ≃+* ℂ} (c : M →ₛₗ[σ.toRingHom] E) (s : H) (v : V) {B : ℝ}
    (hF : ∀ t g, F (ρ t v) g = F v (g * γ t)) (hB : ∀ g, ‖c (F v g)‖ ^ 2 ≤ exp B) :
    doubleCosetClassSum Γ J (fun g ↦ ‖c (F (Fintype.card H • ρ.asAlgebraHom e (ρ s v)) g)‖ ^ 2) ≤
      exp ((x : ℝ) ^ 99 + B) := by
  exact D.doubleCosetClassSum_norm_sq_card_nsmul_asAlgebraHom_apply_le R hclass hres equiv ρ he hc
    (fun g ↦ c.comp ((LinearMap.proj g).comp F)) s v fun q t ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.proj_apply, hF] using hB (q.out * γ t)

end TauCeti.OneSidedBound.AdmissibleData
