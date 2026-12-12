/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Principal
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FunctionField
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.InvariantDivisor
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.Weights
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic

/-!
# Principal divisors of rational characters on toric schemes

Let `Φ` be a nonempty finite fan in a lattice `N`, and let `X = X_{Φ,R}` be its toric scheme over
a Noetherian domain `R`. Each integral character `m : N →+ ℤ` defines a nonzero rational function
`χ^m` on `X` (`TauCeti.Toric.Fan.functionFieldCharacter`), regular and invertible on the dense
torus, with order `m(v_ρ)` along the invariant prime divisor `D_ρ` of each ray `ρ`
(`TauCeti.Toric.Fan.ord_functionFieldCharacter_rayGenericPoint`). Hence the principal Weil divisor
of `χ^m` is the invariant divisor `∑_ρ m(v_ρ) D_ρ`
(`TauCeti.Toric.Fan.principalDivisor_functionFieldCharacter`).

When `R` is moreover integrally closed, a rational function regular and invertible on the dense
torus is a unit of `R` times a character, so an invariant Weil divisor is principal on `X_{Φ,R}`
exactly when its coefficients are those of the divisor of a character
(`TauCeti.Toric.Fan.invariantWeilDivisor_mem_principalSubgroup_iff`).

## Main declarations

* `TauCeti.Toric.Fan.ord_functionFieldCharacter_rayGenericPoint`: `ord_{D_ρ}(χ^m) = m(v_ρ)`.
* `TauCeti.Toric.Fan.principalDivisor_functionFieldCharacter`: `div(χ^m) = ∑_ρ m(v_ρ) D_ρ`.
* `TauCeti.Toric.Fan.principalDivisor_algebraMap_mul_functionFieldCharacter`: multiplying `χ^m` by
  a unit of `R` does not change its principal divisor.
* `TauCeti.Toric.Fan.invariantWeilDivisor_mem_principalSubgroup_iff`: an invariant Weil divisor is
  principal on `X_{Φ,R}` exactly when its coefficient vector is `Φ.characterDivisor m`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §3.3.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Proposition 4.1.2 and Theorem 4.1.3.
-/

public section

open AlgebraicGeometry AddMonoidAlgebra CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (Φ : Fan i)

variable [IsDomain R] [IsNoetherianRing R]

/-- Coercing the generic point of `D_ρ` to `X_{Φ,R}` agrees with the image of `rayChartPoint`
under the affine chart inclusion of `ρ.toCone`. -/
private theorem coe_rayGenericPoint_eq_rayChartPoint (ρ : Φ.Ray) :
    (Φ.rayGenericPoint R ρ : Φ.finiteFanScheme R) =
      Φ.affineChartι R ρ.toCone
        (rayChartPoint Φ.lattice (Φ.isToricCone ρ.toCone.property) R
          (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl)).val := by
  rw [Φ.coe_rayGenericPoint_eq_affineChartι R ρ ρ.toCone le_rfl]
  congr 1
  exact PrimeSpectrum.ext (rayChartPoint_asIdeal Φ.lattice
    (Φ.isToricCone ρ.toCone.property) R (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl)).symm

variable [Nonempty Φ.cones]

/-- On the affine chart of `ρ`, the order of a rational character along `D_ρ` is the order of the
corresponding monomial at the generic point of the orbit closure. -/
private theorem ord_functionFieldCharacter_rayGenericPoint_eq_ord_rayChartPoint (ρ : Φ.Ray)
    [IsLocallyNoetherian (affineChart R Φ.lattice ρ.toCone.val)]
    (a : dualSemigroup Φ.lattice ρ.toCone.val) :
    (Φ.finiteFanScheme R).ord (Φ.functionFieldCharacter R (ofAdd a.val))
        (Φ.rayGenericPoint R ρ) =
      (affineChart R Φ.lattice ρ.toCone.val).ord
        (algebraMap (affineChartRing R Φ.lattice ρ.toCone.val) _ (single a 1))
        (rayChartPoint Φ.lattice (Φ.isToricCone ρ.toCone.property) R
          (Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl)).val := by
  rw [Φ.coe_rayGenericPoint_eq_rayChartPoint R ρ,
    ← Scheme.ord_functionFieldMap (Φ.affineChartι R ρ.toCone),
    functionFieldMap_affineChartι_functionFieldCharacter]

/-- A character of a ray chart taking value `1` on the primitive generator of `ρ` has order `1`
along the invariant prime divisor `D_ρ`. -/
private theorem ord_functionFieldCharacter_rayGenericPoint_of_eq_one
    (ρ : Φ.Ray) (a : dualSemigroup Φ.lattice ρ.toCone.val)
    (ha : a.val (primitiveGenerator Φ.lattice (Φ.isToricCone ρ.toCone.property)
      (ρ.toToricRay Φ ρ.toCone le_rfl)) = 1) :
    (Φ.finiteFanScheme R).ord (Φ.functionFieldCharacter R (ofAdd a.val))
      (Φ.rayGenericPoint R ρ) = 1 := by
  let hσ := Φ.isToricCone ρ.toCone.property
  let hr := Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl
  have : IsLocallyNoetherian (affineChart R Φ.lattice ρ.toCone.val) :=
    isLocallyNoetherian_of_isOpenImmersion (Φ.affineChartι R ρ.toCone)
  rw [Φ.ord_functionFieldCharacter_rayGenericPoint_eq_ord_rayChartPoint R ρ a,
    ← StructureSheaf.algebraMap_functionField_toStalk (rayChartPoint Φ.lattice hσ R hr).val
      (single a (1 : R))]
  refine Scheme.ord_algebraMap_stalk_eq_one (rayChartPoint Φ.lattice hσ R hr).property
    (specializes_refl _) ?_
  rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]
  refine StructureSheaf.maximalIdeal_stalk_eq_span ?_
  rw [rayChartPoint_asIdeal]
  exact rayChartIdeal_eq_span_singleton Φ.lattice hσ R hr a ha

/-- A character vanishing on the primitive generator of `ρ` has order `0` along `D_ρ`, because it
defines a unit on the affine chart of the ray `ρ`. -/
private theorem ord_functionFieldCharacter_rayGenericPoint_of_eq_zero
    (ρ : Φ.Ray) {u : N →+ ℤ} (hu : u ρ.primitiveGenerator = 0) :
    (Φ.finiteFanScheme R).ord (Φ.functionFieldCharacter R (ofAdd u))
      (Φ.rayGenericPoint R ρ) = 0 := by
  let σ := ρ.toCone
  let hσ := Φ.isToricCone σ.property
  let r := ρ.toToricRay Φ σ le_rfl
  let hr : r.toPointedCone = σ.val := Ray.toPointedCone_toToricRay Φ ρ σ le_rfl
  have hmem (v : N →+ ℤ) (hv : v ρ.primitiveGenerator = 0) : v ∈ dualSemigroup Φ.lattice σ.val := by
    refine (mem_dualSemigroup_iff_primitiveGenerator Φ.lattice hσ _).2 fun ρ' ↦ ?_
    have hρ' : ρ' = r :=
      ToricRay.eq_of_toPointedCone_le hσ.salient (ρ'.val.isFaceOf.le.trans hr.symm.le)
    rw [hρ', Ray.primitiveGenerator_toToricRay]
    exact le_of_eq hv.symm
  let uPos : dualSemigroup Φ.lattice σ.val := ⟨u, hmem u hu⟩
  let uNeg : dualSemigroup Φ.lattice σ.val := ⟨-u, hmem (-u) (by simp [hu])⟩
  have huUnit : IsUnit (single uPos (1 : R)) :=
    (isUnit_single_iff _ _).2
      ⟨⟨⟨uPos, uNeg, Subtype.ext (add_neg_cancel u), Subtype.ext (neg_add_cancel u)⟩, rfl⟩,
        isUnit_one⟩
  exact Φ.ord_eq_zero_of_functionFieldMap_eq_algebraMap R σ huUnit
    (Φ.functionFieldMap_affineChartι_functionFieldCharacter R σ uPos)
    ((Φ.rayGenericPoint_mem_range_affineChartι_iff R ρ σ).2 le_rfl)

/-- **Order of a rational character along a boundary divisor.** The order of vanishing of `χ^m` at
the generic point of `D_ρ` is `m(v_ρ)`. -/
@[simp]
theorem ord_functionFieldCharacter_rayGenericPoint (ρ : Φ.Ray) (m : N →+ ℤ) :
    (Φ.finiteFanScheme R).ord (Φ.functionFieldCharacter R (ofAdd m)) (Φ.rayGenericPoint R ρ) =
      m ρ.primitiveGenerator := by
  let hσ := Φ.isToricCone ρ.toCone.property
  let r := ρ.toToricRay Φ ρ.toCone le_rfl
  have hr : r.toPointedCone = ρ.toCone.val := Ray.toPointedCone_toToricRay Φ ρ ρ.toCone le_rfl
  obtain ⟨a, ha⟩ := exists_apply_primitiveGenerator_eq_one Φ.lattice hσ hr
  let k : ℤ := m ρ.primitiveGenerator
  let u : N →+ ℤ := m - k • a.val
  have ha' : a.val ρ.primitiveGenerator = 1 := by
    rwa [← Ray.primitiveGenerator_toToricRay ρ ρ.toCone le_rfl]
  have hu : u ρ.primitiveGenerator = 0 := by
    simp [u, k, ha']
  have hm : ofAdd m = ofAdd u * (ofAdd a.val) ^ k := by
    rw [← ofAdd_zsmul, ← ofAdd_add]
    congr 1
    ext x
    simp [u]
  rw [hm, map_mul, map_zpow, Units.val_mul, Units.val_zpow_eq_zpow_val,
    Scheme.ord_mul (Units.ne_zero _) (zpow_ne_zero k (Units.ne_zero _)),
    Scheme.ord_zpow, Φ.ord_functionFieldCharacter_rayGenericPoint_of_eq_zero R ρ hu,
    Φ.ord_functionFieldCharacter_rayGenericPoint_of_eq_one R ρ a ha]
  simp [k]

/-- **Divisor of a rational character.** The principal Weil divisor of `χ^m` on `X_{Φ,R}` is the
invariant Weil divisor `∑_ρ m(v_ρ) D_ρ`. -/
@[simp]
theorem principalDivisor_functionFieldCharacter (m : N →+ ℤ) :
    (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor
        (Additive.ofMul (Φ.functionFieldCharacter R (ofAdd m))) =
      Φ.invariantWeilDivisor R (Φ.characterDivisor m) := by
  have h₀ := Φ.bot_mem (Classical.arbitrary Φ.cones).property
  refine WeilDivisor.ext fun x ↦ ?_
  rw [SchemeWeilDivisor.coeff_principalDivisor, toMul_ofMul, WeilDivisor.coeff_eq_apply]
  by_cases hx : x ∈ Set.range (Φ.rayGenericPoint R)
  · obtain ⟨ρ, rfl⟩ := hx
    rw [Φ.ord_functionFieldCharacter_rayGenericPoint R ρ m,
      Φ.invariantWeilDivisor_apply_rayGenericPoint R _ ρ, characterDivisor_apply]
  · have hxT : (x : Φ.finiteFanScheme R) ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩) := by
      simpa only [range_rayGenericPoint R h₀, Set.mem_ofPred_eq, not_not] using hx
    rw [Φ.ord_functionFieldCharacter R h₀ m hxT,
      Φ.invariantWeilDivisor_apply_of_notMem_range R _ hx]

/-- Multiplying a rational character by a unit of the base ring does not change its principal
divisor. -/
theorem principalDivisor_algebraMap_mul_functionFieldCharacter (c : Rˣ) (m : N →+ ℤ) :
    (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor
        (Additive.ofMul (Units.map (algebraMap R _).toMonoidHom c *
          Φ.functionFieldCharacter R (ofAdd m))) =
      Φ.invariantWeilDivisor R (Φ.characterDivisor m) := by
  rw [ofMul_mul, map_add, principalDivisor_functionFieldCharacter, add_eq_right]
  refine WeilDivisor.ext fun x ↦ ?_
  have hunit : IsUnit (Scheme.Modules.baseRingToGlobalSections R (Φ.finiteFanScheme R) (c : R)) :=
    c.isUnit.map _
  rw [SchemeWeilDivisor.coeff_principalDivisor, toMul_ofMul, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.ord_of_isUnit hunit trivial,
    WeilDivisor.coeff_zero]

/-- Over a Noetherian integrally closed domain, an invariant Weil divisor is principal on `X_{Φ,R}`
exactly when its coefficients are those of the divisor of a character. -/
theorem invariantWeilDivisor_mem_principalSubgroup_iff [IsIntegrallyClosed R] (a : Φ.Ray → ℤ) :
    Φ.invariantWeilDivisor R a ∈
        (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalSubgroup ↔
      ∃ m : N →+ ℤ, Φ.characterDivisor m = a := by
  have h₀ := Φ.bot_mem (Classical.arbitrary Φ.cones).property
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ ?_⟩
  · rw [WeilDivisor.OrderSystem.mem_principalSubgroup] at h
    obtain ⟨g, hg⟩ := h
    have hgT : ∀ x : CodimensionOnePoint (Φ.finiteFanScheme R),
        (x : Φ.finiteFanScheme R) ∈ Set.range (Φ.affineChartι R ⟨⊥, h₀⟩) →
          (Φ.finiteFanScheme R).ord (g.toMul : (Φ.finiteFanScheme R).functionField) x = 0 := by
      intro x hx
      rw [← SchemeWeilDivisor.coeff_principalDivisor, hg, WeilDivisor.coeff_eq_apply,
        Φ.invariantWeilDivisor_apply_of_notMem_range R a]
      simpa only [range_rayGenericPoint R h₀, Set.mem_ofPred_eq, not_not] using hx
    obtain ⟨c, m, hcm⟩ := Φ.exists_eq_algebraMap_mul_functionFieldCharacter R h₀ g.toMul hgT
    have hg_eq : g = Additive.ofMul (Units.map (algebraMap R _).toMonoidHom c *
        Φ.functionFieldCharacter R (ofAdd m)) :=
      Additive.toMul.injective (Units.ext hcm)
    rw [hg_eq, Φ.principalDivisor_algebraMap_mul_functionFieldCharacter R c m] at hg
    exact ⟨m, Φ.invariantWeilDivisor_injective R hg⟩
  · rw [← Φ.principalDivisor_functionFieldCharacter R m]
    exact WeilDivisor.OrderSystem.principalDivisor_mem_principalSubgroup _ _

end TauCeti.Toric.Fan
