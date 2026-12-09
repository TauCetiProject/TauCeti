/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Twist
public import TauCeti.Topology.Algebra.ValuativeRel.Nonarchimedean
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RepresentationTheory.GroupAlgebra.IdempotentEval
import TauCeti.RingTheory.Valuation.AdicSeparated
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Units
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Specialization at an inverse power of the cyclotomic character

The cyclotomic tower over `ℚ` has a continuous character `κ` with values in `ℤ_pˣ`.
Specialization at `κ⁻ʰ` sends a group element to its value under this inverse power.
Over the ring of integers of a finite extension of `ℚ_p`, it is augmentation after a
character twist. After inverting `p` its kernel is maximal with residue field the
coefficient field. This is the specialization used at the central point of even weight `2h`.
It takes complex conjugation to `(-1)^h` and evaluates finite-character idempotents
according to the restriction of `κ⁻ʰ`.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*](https://www.numdam.org/item/AST_2004__295__117_0/),
  §14.13.
* [A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier,
  Kolyvagin and Rubin*](https://arxiv.org/abs/2506.03465v2), proof of Theorem 3.1.
-/

public section

open Algebra TensorProduct ValuativeRel

namespace TauCeti

open completedGroupAlgebra

variable (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [FinitePadicExtension E p]

local notation "Γ" => Gal(cyclotomicTower p ℚ (AlgebraicClosure ℚ)/ℚ)
local notation "Λ" => completedGroupAlgebra 𝒪[E] Γ
local notation "A" => E ⊗[𝒪[E]] Λ

/-- The inverse `h`-th power of the cyclotomic character on the full cyclotomic tower,
with values in the units of the coefficient ring. -/
noncomputable def cyclotomicSpecializationCharacter (h : ℕ) : Γ →ₜ* 𝒪[E]ˣ :=
  let f : ℤ_[p] →+* 𝒪[E] :=
    (algebraMap 𝒪[ℚ_[p]] 𝒪[E]).comp (Padic.integerRingEquiv p).symm.toRingHom
  have hcoe : Continuous ((↑) : ℤ_[p] → ℚ_[p]) := PadicInt.isOpenEmbedding_coe.continuous
  have hf : Continuous f := (continuous_algebraMap_integerRing ℚ_[p] E).comp <|
    continuous_induced_rng.2 <| hcoe.congr fun x ↦
      (Padic.coe_integerRingEquiv_symm_apply p x).symm
  let κ : Γ →ₜ* ℤ_[p]ˣ :=
    ⟨cyclotomicTowerCharacter p ℚ (AlgebraicClosure ℚ),
      continuous_cyclotomicTowerCharacter p ℚ (AlgebraicClosure ℚ)⟩
  ((ContinuousMonoidHom.unitsMap ⟨f.toMonoidHom, hf⟩).comp κ) ^ (-(h : ℤ))

/-- In the coefficient field, the specialization character is the inverse `h`-th power
of the cyclotomic character. -/
theorem coe_cyclotomicSpecializationCharacter (h : ℕ) (σ : Γ) :
    ((cyclotomicSpecializationCharacter p E h σ : 𝒪[E]) : E) =
      (algebraMap ℚ_[p] E
        (((cyclotomicTowerCharacter p ℚ (AlgebraicClosure ℚ) σ : ℤ_[p]) : ℚ_[p]))) ^
        (-(h : ℤ)) := by
  -- Map the powered unit to the field before coercing, so integer powers agree with field powers.
  have hu (u : 𝒪[E]ˣ) : ((u : 𝒪[E]) : E) =
      (Units.map (algebraMap 𝒪[E] E).toMonoidHom u : Eˣ) := rfl
  rw [hu,
    cyclotomicSpecializationCharacter, ContinuousMonoidHom.zpow_apply, map_zpow,
    Units.val_zpow_eq_zpow_val, Units.coe_map]
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_unitsMap_apply]
  -- The remaining integral coefficient map is the restriction of the map of local fields.
  change ((algebraMap 𝒪[ℚ_[p]] 𝒪[E]
    ((Padic.integerRingEquiv p).symm _) : 𝒪[E]) : E) ^ (-(h : ℤ)) = _
  rw [Valuation.HasExtension.val_algebraMap, Padic.coe_integerRingEquiv_symm_apply]
  rfl

/-- Integral specialization on the cyclotomic completed group algebra. -/
noncomputable def cyclotomicSpecialization (h : ℕ) : Λ →ₐ[𝒪[E]] 𝒪[E] :=
  evalCharacter (cyclotomicSpecializationCharacter p E h)

/-- Specialization is augmentation after the inverse cyclotomic character twist. -/
theorem cyclotomicSpecialization_apply (h : ℕ) (x : Λ) :
    cyclotomicSpecialization p E h x =
      augmentation 𝒪[E] Γ (charTwist (cyclotomicSpecializationCharacter p E h) x) :=
  evalCharacter_apply _ _

/-- Integral specialization sends a group element to its inverse cyclotomic power. -/
@[simp]
theorem cyclotomicSpecialization_of (h : ℕ) (σ : Γ) :
    cyclotomicSpecialization p E h (of 𝒪[E] Γ σ) = cyclotomicSpecializationCharacter p E h σ :=
  evalCharacter_of _ _

attribute [local instance] Algebra.TensorProduct.rightAlgebra

omit [FinitePadicExtension E p] in
/-- Scalar extension of the integral cyclotomic Iwasawa algebra to the coefficient field
localizes it at `p` when `p` is nonzero and in the maximal ideal of the coefficient ring. -/
theorem isLocalizationAway_cyclotomicIwasawa (hp : (p : 𝒪[E]) ≠ 0)
    (hpmax : (p : 𝒪[E]) ∈ 𝓂[E]) :
    IsLocalization.Away (p : Λ) A := by
  have : IsHausdorff (Ideal.span {(p : 𝒪[E])}) 𝒪[E] :=
    IsHausdorff.of_le_jacobson _ _ <| ((Ideal.span_singleton_le_iff_mem _).mpr hpmax).trans
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge
  have : IsLocalization.Away (p : 𝒪[E]) E :=
    PreValuationRing.isLocalization_away_of_isFractionRing hp E
  have h := IsLocalization.tensorRight (S := Λ) E (Submonoid.powers (p : 𝒪[E]))
  simpa only [Algebra.algebraMapSubmonoid, Submonoid.map_powers, map_natCast] using h

/-- Rational specialization, obtained by extending scalars to the coefficient field. -/
noncomputable def cyclotomicSpecializationRat (h : ℕ) : A →ₐ[E] E :=
  AlgHom.liftEquiv 𝒪[E] E Λ E ((Algebra.ofId 𝒪[E] E).comp (cyclotomicSpecialization p E h))

/-- Rational specialization agrees with integral specialization on the completed group algebra. -/
@[simp]
theorem cyclotomicSpecializationRat_one_tmul (h : ℕ) (x : Λ) :
    cyclotomicSpecializationRat p E h (1 ⊗ₜ[𝒪[E]] x) =
      (cyclotomicSpecialization p E h x : E) := by
  simp only [cyclotomicSpecializationRat, AlgHom.liftEquiv_tmul, one_smul, AlgHom.comp_apply]
  rfl

/-- The element with cyclotomic character `-1` specializes to the sign `(-1)^h`. -/
theorem cyclotomicSpecializationRat_of_eq_neg_one_pow (h : ℕ) {σ : Γ}
    (hσ : cyclotomicTowerCharacter p ℚ (AlgebraicClosure ℚ) σ = -1) :
    cyclotomicSpecializationRat p E h (1 ⊗ₜ[𝒪[E]] of 𝒪[E] Γ σ) = (-1 : E) ^ h := by
  simp [coe_cyclotomicSpecializationCharacter, hσ, zpow_neg, ← inv_pow]

/-- The restriction of complex conjugation specializes to the sign `(-1)^h` at every prime. -/
theorem cyclotomicSpecializationRat_of_isConj (h : ℕ) {ι : AlgebraicClosure ℚ →+* ℂ}
    {c : Gal(AlgebraicClosure ℚ/ℚ)} (hc : NumberField.ComplexEmbedding.IsConj ι c) :
    cyclotomicSpecializationRat p E h
        (1 ⊗ₜ[𝒪[E]] of 𝒪[E] Γ (AlgEquiv.restrictNormalHom (cyclotomicTower p ℚ _) c)) =
      (-1 : E) ^ h := by
  apply cyclotomicSpecializationRat_of_eq_neg_one_pow
  rw [cyclotomicTowerCharacter_restrictNormalHom]
  exact cyclotomicCharacter_eq_neg_one_of_isConj p hc

omit [FinitePadicExtension E p] [IsNonarchimedeanLocalField E] [TopologicalSpace E] in
/-- The algebra homomorphism from a group algebra to the rational cyclotomic Iwasawa algebra
induced by a homomorphism into the cyclotomic Galois group. -/
noncomputable def cyclotomicGroupAlgebraHom {Δ : Type*} [Monoid Δ] (f : Δ →* Γ) :
    MonoidAlgebra E Δ →ₐ[E] A :=
  MonoidAlgebra.lift E A Δ
    ((algebraMap Λ A).toMonoidHom.comp ((of 𝒪[E] Γ).comp f))

omit [FinitePadicExtension E p] [IsNonarchimedeanLocalField E] [TopologicalSpace E] in
/-- The group algebra map sends a basis element to its image in the rational Iwasawa algebra. -/
@[simp]
theorem cyclotomicGroupAlgebraHom_single_one {Δ : Type*} [Monoid Δ] (f : Δ →* Γ) (δ : Δ) :
    cyclotomicGroupAlgebraHom p E f (MonoidAlgebra.single δ 1) =
      1 ⊗ₜ[𝒪[E]] of 𝒪[E] Γ (f δ) := by
  rw [← MonoidAlgebra.of_apply, cyclotomicGroupAlgebraHom, MonoidAlgebra.lift_of]
  rfl

/-- On the source group algebra, specialization evaluates at the pullback of the character. -/
theorem cyclotomicSpecializationRat_comp_cyclotomicGroupAlgebraHom (h : ℕ) {Δ : Type*}
    [CommGroup Δ] (f : Δ →* Γ) :
    (cyclotomicSpecializationRat p E h).comp (cyclotomicGroupAlgebraHom p E f) =
      ((Units.map (algebraMap 𝒪[E] E).toMonoidHom).comp
        ((cyclotomicSpecializationCharacter p E h).toMonoidHom.comp f)).charEval := by
  apply MonoidAlgebra.algHom_ext
  · intro δ
    rw [AlgHom.comp_apply, cyclotomicGroupAlgebraHom_single_one]
    simp
    rfl
  · ext

/-- Among the idempotents of a finite subgroup, specialization takes value one on the component
of the restricted character and zero on the other components. This applies to the subgroup of
order two at `p = 2`, since its order is a unit in the coefficient field. -/
theorem cyclotomicSpecializationRat_charIdempotent (h : ℕ) {Δ : Type*} [CommGroup Δ] [Fintype Δ]
    (f : Δ →* Γ) (ψ : Δ →* Eˣ) [DecidableEq (Δ →* Eˣ)] :
    cyclotomicSpecializationRat p E h (cyclotomicGroupAlgebraHom p E f (charIdempotent ψ)) =
      if ψ = (Units.map (algebraMap 𝒪[E] E).toMonoidHom).comp
          ((cyclotomicSpecializationCharacter p E h).toMonoidHom.comp f) then 1 else 0 := by
  have : CharZero E := FinitePadicExtension.charZero E p
  have hΔ : IsUnit (Nat.card Δ : E) := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero).isUnit
  exact (DFunLike.congr_fun
    (cyclotomicSpecializationRat_comp_cyclotomicGroupAlgebraHom p E h f) _).trans
      (MonoidHom.charEval_charIdempotent hΔ _ _)

/-- Rational specialization is surjective since it fixes the coefficient field. -/
theorem cyclotomicSpecializationRat_surjective (h : ℕ) :
    Function.Surjective (cyclotomicSpecializationRat p E h) := fun x ↦
  ⟨algebraMap E A x, (cyclotomicSpecializationRat p E h).commutes x⟩

/-- The central specialization prime of the rational cyclotomic Iwasawa algebra. -/
noncomputable def cyclotomicSpecializationPrime (h : ℕ) : Ideal A :=
  RingHom.ker (cyclotomicSpecializationRat p E h)

/-- Membership in the central prime means vanishing under rational specialization. -/
@[simp]
theorem mem_cyclotomicSpecializationPrime (h : ℕ) (x : A) :
    x ∈ cyclotomicSpecializationPrime p E h ↔ cyclotomicSpecializationRat p E h x = 0 :=
  (RingHom.mem_ker)

/-- The central specialization prime is maximal since specialization surjects onto the field. -/
instance (h : ℕ) : (cyclotomicSpecializationPrime p E h).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (cyclotomicSpecializationRat_surjective p E h)

/-- The central prime avoids the residue prime `p`, which is a unit in the rational algebra. -/
theorem natCast_notMem_cyclotomicSpecializationPrime (h : ℕ) :
    (p : A) ∉ cyclotomicSpecializationPrime p E h := by
  have : CharZero E := FinitePadicExtension.charZero E p
  simpa using (Fact.out : p.Prime).ne_zero

/-- The residue field of the central specialization prime is the coefficient field. -/
noncomputable def cyclotomicSpecializationQuotientEquiv (h : ℕ) :
    (A ⧸ cyclotomicSpecializationPrime p E h) ≃ₐ[E] E :=
  Ideal.quotientKerAlgEquivOfSurjective (cyclotomicSpecializationRat_surjective p E h)

/-- The quotient map followed by the residue field equivalence is rational specialization. -/
@[simp]
theorem cyclotomicSpecializationQuotientEquiv_mk (h : ℕ) (x : A) :
    cyclotomicSpecializationQuotientEquiv p E h (Ideal.Quotient.mk _ x) =
      cyclotomicSpecializationRat p E h x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ _

end TauCeti
