/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Field
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.Localization

/-!
# The Galois group of a modular value field as multiplication matrices

Let `τ ∈ ℍ` satisfy `τ² + B τ + C = 0` with `B, C ∈ ℤ`, let `k ⊆ ℂ` be a subfield containing `τ`
and `j(τ)`, and let `V = TauCeti.modularFunctionValueField N τ k` be the field generated over `k`
by the values at `τ` of the level-`N` modular functions of `F_N`. Write `W` for the group
`QuadraticAlgebra.periodMatrixGroup (-C) (-B)` of level-`N` multiplication matrices in the basis
`(τ, 1)` and `U = QuadraticAlgebra.unitPeriodMatrixSubgroup (-C) (-B) N` for the reductions of the
units of `ℤ[τ]`.

Every automorphism `σ` of `V` over `k` acts on the values at `τ` through a multiplication matrix,
`σ(F(τ)) = F^M(τ)`
(`TauCeti.exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`),
and `M` is determined modulo `U`, since `U` is exactly the common stabilizer of the values
(`TauCeti.forall_modularFunctionFieldGLAction_apply_ofQuotient_eq_iff_mem_unitPeriodMatrixSubgroup`).
This file packages the class of `M` as an injective group homomorphism

`TauCeti.modularFunctionValueFieldPeriodMatrixHom : Gal(V/k) →* W ⧸ U`,

characterized by `TauCeti.modularFunctionValueFieldPeriodMatrixHom_eq_mk_iff`: its value at `σ` is
the class of `M` exactly when `σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` finite at `τ`. Consequently
`[V : k]` divides `#(W ⧸ U)` (`TauCeti.finrank_modularFunctionValueField_dvd_card`).

At the maximal-order CM point `τ_D` of an imaginary quadratic field `K`, the same quotient `W ⧸ U`
is the Galois group of the ray class field `K_(N)` over the Hilbert class field
(`TauCeti.ClassFieldTheory.periodMatrixQuotientArtinEquiv`); composing the two embeds `Gal(V/k)`
into that Galois group (`TauCeti.ClassFieldTheory.modularFunctionValueFieldPeriodMatrixArtinHom`).

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2 (the group
  `W_(N, τ_K)` and Proposition 2.5).
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §6.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite OnePoint QuadraticAlgebra Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N] {τ : ℍ} {B C : ℤ} {k : Subfield ℂ}

/-- The value law `σ(F(τ)) = F^M(τ)` of an automorphism `σ` of the value field and a matrix `M`,
for every `F ∈ F_N` finite at `τ`. -/
private def ValueLaw (σ : Gal(modularFunctionValueField N τ k/k)) (M : GL (Fin 2) (ZMod N)) :
    Prop :=
  ∀ (F : modularFunctionField N) (z : ℂ)
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z),
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      ((σ ⟨z, mem_modularFunctionValueField k F hz⟩ : modularFunctionValueField N τ k) : ℂ)

private theorem exists_valueLaw (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (hτk : (τ : ℂ) ∈ k)
    (hjk : ModularForm.j τ ∈ k) (σ : Gal(modularFunctionValueField N τ k/k)) :
    ∃ M ∈ periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N), ValueLaw σ M := by
  obtain ⟨σ', hσ'⟩ := σ.exists_algEquiv_apply_algebraMap (Ω := ℂ)
  obtain ⟨M, hM, hlaw⟩ :=
    exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
      (N := N) hτ (σ := σ'.toRingEquiv.toRingHom) (σ'.commutes ⟨_, hjk⟩)
      (σ'.commutes ⟨_, hτk⟩)
  exact ⟨M, hM, fun F z hz ↦ (hlaw F z hz).trans (congrArg (fun w : ℂ ↦ (w : OnePoint ℂ))
    (hσ' ⟨z, mem_modularFunctionValueField k F hz⟩))⟩

/-- A value law determines the values of `F^M` at `τ` also at the poles. -/
private theorem apply_eq_apply_of_valueLaw {σ : Gal(modularFunctionValueField N τ k/k)}
    {M M' : GL (Fin 2) (ZMod N)} (hM : ValueLaw σ M) (hM' : ValueLaw σ M')
    (F : modularFunctionField N) :
    (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) =
      (unop (modularFunctionFieldGLAction N M') F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) := by
  -- A value law sends zeros to zeros, hence poles to poles.
  have hzero {M : GL (Fin 2) (ZMod N)} (hM : ValueLaw σ M) (G : modularFunctionField N)
      (hG : (G : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = ((0 : ℂ) : OnePoint ℂ)) :
      (unop (modularFunctionFieldGLAction N M) G :
          MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hM G 0 hG]
    exact congrArg (fun w : modularFunctionValueField N τ k ↦ ((w : ℂ) : OnePoint ℂ))
      (map_zero σ)
  rcases eq_or_ne ((F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ))) ∞ with h | h
  · rw [unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_infty (hzero hM) h,
      unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_infty (hzero hM') h]
  · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp h
    rw [hM F z hz.symm, hM' F z hz.symm]

/-- Two multiplication matrices satisfying the value law of the same automorphism have the same
class modulo the units. -/
private theorem mk_eq_mk_of_valueLaw (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    {σ : Gal(modularFunctionValueField N τ k/k)}
    {M M' : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)}
    (hM : ValueLaw σ M) (hM' : ValueLaw σ M') :
    (M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) ⧸
      unitPeriodMatrixSubgroup (-C) (-B) N) = M' := by
  refine QuotientGroup.eq.mpr
    ((forall_modularFunctionFieldGLAction_apply_ofQuotient_eq_iff_mem_unitPeriodMatrixSubgroup
      hτ).mp fun F ↦ ?_)
  -- `F^(M⁻¹ M') = (F^M⁻¹)^M'`, whose value agrees with that of `(F^M⁻¹)^M = F`.
  rw [Subgroup.coe_mul, map_mul, unop_mul, RingAut.mul_apply,
    ← apply_eq_apply_of_valueLaw hM hM', ← RingAut.mul_apply, ← unop_mul, ← map_mul,
    ← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one, map_one, unop_one,
    RingAut.one_apply]

/-- The value laws of two automorphisms compose. -/
private theorem valueLaw_mul {σ ρ : Gal(modularFunctionValueField N τ k/k)}
    {M P : GL (Fin 2) (ZMod N)} (hM : ValueLaw σ M) (hP : ValueLaw ρ P) :
    ValueLaw (σ * ρ) (P * M) := by
  intro F z hz
  rw [map_mul, unop_mul, RingAut.mul_apply, hM _ _ (hP F z hz), AlgEquiv.mul_apply]

private theorem valueLaw_one : ValueLaw (1 : Gal(modularFunctionValueField N τ k/k)) 1 := by
  intro F z hz
  rw [map_one, unop_one, RingAut.one_apply, hz, AlgEquiv.one_apply]

variable (N) in
/-- **The multiplication-matrix class of an automorphism of the value field.** Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` and let `k ⊆ ℂ` contain `τ` and `j(τ)`. An automorphism `σ` of the field
`V = modularFunctionValueField N τ k` over `k` is sent to the class, modulo the reductions of the
units of `ℤ[τ]`, of a level-`N` multiplication matrix `M` with `σ(F(τ)) = F^M(τ)` for every
`F ∈ F_N` finite at `τ` (`TauCeti.modularFunctionValueFieldPeriodMatrixHom_eq_mk_iff`). This class
is unique, and the map is an injective group homomorphism
(`TauCeti.modularFunctionValueFieldPeriodMatrixHom_injective`). -/
def modularFunctionValueFieldPeriodMatrixHom (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0)
    (hτk : (τ : ℂ) ∈ k) (hjk : ModularForm.j τ ∈ k) :
    Gal(modularFunctionValueField N τ k/k) →*
      periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) ⧸
        unitPeriodMatrixSubgroup (-C) (-B) N where
  toFun σ := ((⟨_, (exists_valueLaw hτ hτk hjk σ).choose_spec.1⟩ :
    periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)) : _ ⧸ _)
  map_one' := (mk_eq_mk_of_valueLaw (M' := 1) hτ (exists_valueLaw hτ hτk hjk 1).choose_spec.2
    valueLaw_one).trans (QuotientGroup.mk_one _)
  map_mul' σ ρ := by
    rw [← QuotientGroup.mk_mul, mul_comm' (⟨_, (exists_valueLaw hτ hτk hjk σ).choose_spec.1⟩ :
      periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N))]
    exact mk_eq_mk_of_valueLaw hτ (exists_valueLaw hτ hτk hjk (σ * ρ)).choose_spec.2
      (valueLaw_mul (exists_valueLaw hτ hτk hjk σ).choose_spec.2
        (exists_valueLaw hτ hτk hjk ρ).choose_spec.2)

variable (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (hτk : (τ : ℂ) ∈ k) (hjk : ModularForm.j τ ∈ k)

/-- **Characterization of `modularFunctionValueFieldPeriodMatrixHom`.** An automorphism `σ` of the
value field over `k` is sent to the class of a multiplication matrix `M` exactly when
`σ(F(τ)) = F^M(τ)` for every `F ∈ F_N` finite at `τ`. -/
theorem modularFunctionValueFieldPeriodMatrixHom_eq_mk_iff
    (σ : Gal(modularFunctionValueField N τ k/k))
    (M : periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N)) :
    modularFunctionValueFieldPeriodMatrixHom N hτ hτk hjk σ = M ↔
      ∀ (F : modularFunctionField N) (z : ℂ)
        (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = z),
        (unop (modularFunctionFieldGLAction N M) F :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) =
          ((σ ⟨z, mem_modularFunctionValueField k F hz⟩ : modularFunctionValueField N τ k) :
            ℂ) := by
  have hspec := (exists_valueLaw hτ hτk hjk σ).choose_spec.2
  refine ⟨fun h F z hz ↦ ?_, fun h ↦ mk_eq_mk_of_valueLaw hτ hspec h⟩
  rw [← modularFunctionFieldGLAction_apply_ofQuotient_eq_of_mk_eq hτ h F]
  exact hspec F z hz

/-- **The multiplication-matrix class determines the automorphism.** An automorphism of the value
field over `k` whose multiplication matrix is the reduction of a unit fixes every value `F(τ)`,
hence is the identity. -/
theorem modularFunctionValueFieldPeriodMatrixHom_injective :
    Function.Injective (modularFunctionValueFieldPeriodMatrixHom N hτ hτk hjk) := by
  refine (injective_iff_map_eq_one _).mpr fun σ hσ ↦ ?_
  have hlaw := (modularFunctionValueFieldPeriodMatrixHom_eq_mk_iff hτ hτk hjk σ 1).mp
    (hσ.trans (QuotientGroup.mk_one _).symm)
  apply AlgEquiv.coe_toAlgHom_injective
  apply modularFunctionValueField_algHom_ext
  intro F _ z hz
  rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.one_apply]
  apply Subtype.ext
  apply OnePoint.coe_injective
  rw [← hlaw F z hz, OneMemClass.coe_one, map_one, unop_one, RingAut.one_apply, hz]

include hτ hτk hjk in
/-- **The degree of the value field divides the order of the matrix quotient.** For `τ ∈ ℍ` with
`τ² + B τ + C = 0` and `k ⊆ ℂ` containing `τ` and `j(τ)`, the degree over `k` of the field generated
by the values at `τ` of `F_N` divides the number of level-`N` multiplication matrices modulo the
reductions of the units of `ℤ[τ]`. -/
theorem finrank_modularFunctionValueField_dvd_card :
    Module.finrank k (modularFunctionValueField N τ k) ∣
      Nat.card (periodMatrixGroup ((-C : ℤ) : ZMod N) ((-B : ℤ) : ZMod N) ⧸
        unitPeriodMatrixSubgroup (-C) (-B) N) := by
  have := finiteDimensional_modularFunctionValueField (N := N) (τ := τ) k
    (isAlgebraic_algebraMap (A := ℂ) (⟨_, hjk⟩ : k))
  have := normal_modularFunctionValueField (N := N) (τ := τ) k hjk
  have : IsGalois k (modularFunctionValueField N τ k) := ⟨⟩
  rw [← IsGalois.card_aut_eq_finrank]
  exact Subgroup.card_dvd_of_injective _
    (modularFunctionValueFieldPeriodMatrixHom_injective hτ hτk hjk)

end TauCeti
