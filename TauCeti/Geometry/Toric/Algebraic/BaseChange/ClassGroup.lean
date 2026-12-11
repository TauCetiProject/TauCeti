/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.UniqueFactorization
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.FunctionField
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.InvariantDivisor
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
public import TauCeti.Geometry.Toric.Algebraic.Examples.ProjectiveLine
public import TauCeti.Geometry.Toric.Algebraic.Fan.Divisor.ClassGroup
import TauCeti.AlgebraicGeometry.StructureSheaf.Stalk.Basic
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

/-!
# The divisor class group and Picard group of a toric scheme

Let `Φ` be a nonempty finite fan in a lattice `N`, and let `X = X_{Φ,R}` be its toric scheme over
a Noetherian domain `R`. Each integral character `m : N →+ ℤ` defines a nonzero rational function
`χ^m` on `X` (`TauCeti.Toric.Fan.functionFieldCharacter`), regular and invertible on the dense
torus, with order `m v_ρ` along the invariant prime divisor `D_ρ` of each ray `ρ`. Hence the
principal Weil divisor of `χ^m` is the invariant divisor `∑_ρ m(v_ρ) D_ρ`
(`TauCeti.Toric.Fan.principalDivisor_functionFieldCharacter`), so the map `a ↦ ∑_ρ a_ρ D_ρ`
descends to a group homomorphism `Φ.ClassGroup →+ Cl(X)`
(`TauCeti.Toric.Fan.classGroupToSchemeClassGroup`).

When `R` is integrally closed, a rational function regular and invertible on the dense torus is a
unit of `R` times a character, so this map from the combinatorial class group `Φ.ClassGroup` to
`Cl(X)` is injective (`TauCeti.Toric.Fan.classGroupToSchemeClassGroup_injective`). When `R` is a
Noetherian unique factorization domain (in particular any field), the coordinate ring `R[M]` of the
dense torus is factorial, so every Weil divisor on `X` restricts to a principal divisor on the
torus and is linearly equivalent to an invariant divisor
(`TauCeti.Toric.Fan.exists_linearlyEquivalent_invariantWeilDivisor`). This gives the canonical
presentation

  `M → ℤ^{Σ(1)} → Cl(X_{Φ,R}) → 0`,

identifying `Φ.ClassGroup ≃+ Cl(X_{Φ,R})` (`TauCeti.Toric.Fan.classGroupAddEquiv`) and canonically
identifying the divisor class groups `Cl(X_{Φ,R}) ≃+ Cl(X_{Φ,S})` across all Noetherian UFD
coefficient rings (`TauCeti.Toric.Fan.classGroupChangeCoeffAddEquiv`).

When the fan `Φ` is regular, every affine chart coordinate ring `R[P_σ]` over a unique
factorization domain `R` is a mixed polynomial–Laurent ring over `R`, hence factorial
(`TauCeti.Toric.IsRegularCone.uniqueFactorizationMonoid_affineChartRing`), so every local ring of
`X_{Φ,R}` is factorial (`TauCeti.Toric.Fan.IsRegular.uniqueFactorizationMonoid_stalk`). The
Weil–Cartier–Picard equivalence then identifies `Φ.ClassGroup ≃+ Pic(X_{Φ,R})`
(`TauCeti.Toric.Fan.IsRegular.classGroupAddEquivLineBundleClass`). For a complete regular fan, both
`Cl(X_{Φ,R})` and `Pic(X_{Φ,R})` are torsion-free, free abelian of rank `#Φ.Ray - rank N`.

## References

* W. Fulton, *Introduction to Toric Varieties*, §§3.3–3.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Theorem 4.1.3 and Proposition 4.2.5.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §8, Definition/Proposition 8.4
  and Proposition 8.7.
-/

public section

open AlgebraicGeometry AddMonoidAlgebra CategoryTheory Multiplicative
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric

/-! ### Factoriality of regular affine toric charts -/

section RegularChart

/-- The coordinate ring of a regular toric cone over a unique factorization domain is a unique
factorization domain, being isomorphic to a mixed polynomial–Laurent ring `R[(ToricRay σ →₀ ℕ) ×
(Fin l →₀ ℤ)]`. -/
theorem IsRegularCone.uniqueFactorizationMonoid_affineChartRing
    (R : Type*) [CommRing R] [UniqueFactorizationMonoid R]
    {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsRegularCone i σ) :
    UniqueFactorizationMonoid (affineChartRing R hi σ) := by
  obtain ⟨l, b, hb⟩ := hσ.exists_basis_sum
  have e := regularDualSemigroupEquiv hi hσ.toIsToricCone hb
  exact (mapDomainRingEquiv R e).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

end RegularChart

namespace Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} (Φ : Fan i)

/-! ### Principal divisors of rational characters -/

section CharacterDivisor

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

/-- A character of a ray chart taking value `1` on the primitive generator of `ρ` has order `1`
along the invariant prime divisor `D_ρ`. -/
private theorem ord_functionFieldCharacter_rayGenericPoint_of_eq_one
    (ρ : Φ.Ray) (a : dualSemigroup Φ.lattice ρ.toCone.val)
    (ha : a.val (primitiveGenerator Φ.lattice (Φ.isToricCone ρ.toCone.property)
      (ρ.toToricRay Φ ρ.toCone le_rfl)) = 1) :
    (Φ.finiteFanScheme R).ord (Φ.functionFieldCharacter R (ofAdd a.val))
      (Φ.rayGenericPoint R ρ) = 1 := by
  let σ := ρ.toCone
  let hσ := Φ.isToricCone σ.property
  let r := ρ.toToricRay Φ σ le_rfl
  let hr : r.toPointedCone = σ.val := Ray.toPointedCone_toToricRay Φ ρ σ le_rfl
  let j := Φ.affineChartι R σ
  let pt := rayChartPoint Φ.lattice hσ R hr
  have : IsLocallyNoetherian (affineChart R Φ.lattice σ.val) :=
    isLocallyNoetherian_of_isOpenImmersion j
  rw [Φ.coe_rayGenericPoint_eq_rayChartPoint R ρ, ← Scheme.ord_functionFieldMap j _ pt.val,
    functionFieldMap_affineChartι_functionFieldCharacter,
    ← StructureSheaf.algebraMap_functionField_toStalk pt.val (single a (1 : R))]
  refine Scheme.ord_algebraMap_stalk_eq_one pt.property (specializes_refl _) ?_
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
  let j := Φ.affineChartι R σ
  let pt := rayChartPoint Φ.lattice hσ R hr
  have hmem (v : N →+ ℤ) (hv : v ρ.primitiveGenerator = 0) : v ∈ dualSemigroup Φ.lattice σ.val := by
    refine (mem_dualSemigroup_iff_primitiveGenerator Φ.lattice hσ _).2 fun ρ' ↦ ?_
    have hρ' : ρ' = r :=
      ToricRay.eq_of_toPointedCone_le hσ.salient (ρ'.val.isFaceOf.le.trans hr.symm.le)
    rw [hρ', Ray.primitiveGenerator_toToricRay]
    exact le_of_eq hv.symm
  let uPos : dualSemigroup Φ.lattice σ.val := ⟨u, hmem u hu⟩
  let uNeg : dualSemigroup Φ.lattice σ.val := ⟨-u, hmem (-u) (by simp [hu])⟩
  have huUnit : IsUnit (single uPos (1 : R)) :=
    ⟨⟨single uPos 1, single uNeg 1,
      by simp only [single_mul_single, mul_one, AddMonoidAlgebra.one_def]; congr 1
         exact Subtype.ext (add_neg_cancel u),
      by simp only [single_mul_single, mul_one, AddMonoidAlgebra.one_def]; congr 1
         exact Subtype.ext (neg_add_cancel u)⟩, rfl⟩
  have : IsLocallyNoetherian (affineChart R Φ.lattice σ.val) :=
    isLocallyNoetherian_of_isOpenImmersion j
  rw [Φ.coe_rayGenericPoint_eq_rayChartPoint R ρ, ← Scheme.ord_functionFieldMap j _ pt.val,
    Φ.functionFieldMap_affineChartι_functionFieldCharacter R σ uPos,
    ← germToFunctionField_ΓSpecIso_inv]
  exact Scheme.ord_of_isUnit
    (huUnit.map (Scheme.ΓSpecIso (.of (affineChartRing R Φ.lattice σ.val))).inv.hom) trivial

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
  have hord := congrArg (SchemeWeilDivisor.orderAt (Φ.rayGenericPoint R ρ))
    (congrArg Additive.ofMul (congrArg (Φ.functionFieldCharacter R) hm))
  rw [map_mul, map_zpow, ofMul_mul, ofMul_zpow, map_add, map_zsmul] at hord
  simp only [SchemeWeilDivisor.orderAt_apply, toMul_ofMul] at hord
  rw [hord, Φ.ord_functionFieldCharacter_rayGenericPoint_of_eq_zero R ρ hu,
    Φ.ord_functionFieldCharacter_rayGenericPoint_of_eq_one R ρ a ha, zero_add]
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
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, toMul_ofMul, WeilDivisor.coeff_eq_apply]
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
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, toMul_ofMul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.ord_of_isUnit hunit trivial,
    WeilDivisor.coeff_zero]

end CharacterDivisor

/-! ### Invariant divisor representatives -/

section InvariantRepresentative

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones]

/-- Over a unique factorization domain, the coordinate ring of the dense torus of a fan is a
unique factorization domain. -/
instance uniqueFactorizationMonoid_affineChartRing_bot :
    UniqueFactorizationMonoid (affineChartRing R Φ.lattice ⊥) :=
  (isRegularCone_bot Φ.lattice).uniqueFactorizationMonoid_affineChartRing R Φ.lattice

/-- Every Weil divisor on `X_{Φ,R}` over a Noetherian unique factorization domain differs from an
invariant Weil divisor by a principal divisor. -/
theorem exists_sub_principalDivisor_eq_invariantWeilDivisor
    (D : SchemeWeilDivisor (Φ.finiteFanScheme R)) :
    ∃ (g : Additive (Φ.finiteFanScheme R).functionFieldˣ) (a : Φ.Ray → ℤ),
      D - (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor g =
        Φ.invariantWeilDivisor R a := by
  have h₀ := Φ.bot_mem (Classical.arbitrary Φ.cones).property
  let j := Φ.affineChartι R ⟨⊥, h₀⟩
  let T := affineChart R Φ.lattice ⊥
  have hNoethRing : IsNoetherianRing (affineChartRing R Φ.lattice ⊥) :=
    have := (Φ.isToricCone h₀).fg_dualSemigroup Φ.lattice
    Algebra.FiniteType.isNoetherianRing R _
  have : IsNoetherian T := isNoetherian_Spec.2 hNoethRing
  have hsub : Subsingleton (WeilDivisor.OrderSystem.ofScheme T).ClassGroup :=
    @SchemeWeilDivisor.subsingleton_classGroup_of_uniqueFactorizationMonoid
      (.of (affineChartRing R Φ.lattice ⊥)) _ hNoethRing
      (Φ.uniqueFactorizationMonoid_affineChartRing_bot R)
  let D_T := WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j) D
  have hcl : (WeilDivisor.OrderSystem.ofScheme T).divisorClass D_T = 0 :=
    hsub.elim _ _
  rw [← (WeilDivisor.OrderSystem.ofScheme T).divisorClass.map_zero,
    WeilDivisor.OrderSystem.divisorClass_eq_iff,
    WeilDivisor.OrderSystem.linearlyEquivalent_iff, sub_zero,
    WeilDivisor.OrderSystem.mem_principalSubgroup] at hcl
  obtain ⟨gT, hgT⟩ := hcl
  let g : (Φ.finiteFanScheme R).functionFieldˣ :=
    Units.map j.functionFieldEquiv.symm.toMonoidHom gT.toMul
  have hjg : Units.map j.functionFieldMap.hom.toMonoidHom g = gT.toMul := by
    ext
    simp [g]
  have hpull : WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)
      (D - (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor
        (Additive.ofMul g)) = 0 := by
    rw [map_sub, Scheme.Hom.pullback_principalDivisor_of_isOpenImmersion j (Additive.ofMul g),
      toMul_ofMul, hjg, ofMul_toMul, hgT, sub_self]
  have hmem : D - (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).principalDivisor
      (Additive.ofMul g) ∈ Set.range (Φ.invariantWeilDivisor R) := by
    refine (Φ.mem_range_invariantWeilDivisor_iff R h₀ _).2 fun x hx ↦ ?_
    rw [← CodimensionOnePoint.mem_range_mapOfIsOpenImmersion j] at hx
    obtain ⟨y, rfl⟩ := hx
    exact (WeilDivisor.coeff_pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j) _
      y).symm.trans (by rw [hpull, WeilDivisor.coeff_zero])
  obtain ⟨a, ha⟩ := hmem
  exact ⟨Additive.ofMul g, a, ha.symm⟩

/-- **Invariant divisor representatives.** Over a Noetherian unique factorization domain `R`, every
Weil divisor on `X_{Φ,R}` is linearly equivalent to an invariant Weil divisor. -/
theorem exists_linearlyEquivalent_invariantWeilDivisor
    (D : SchemeWeilDivisor (Φ.finiteFanScheme R)) :
    ∃ a : Φ.Ray → ℤ, (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).LinearlyEquivalent D
      (Φ.invariantWeilDivisor R a) := by
  obtain ⟨g, a, hga⟩ := Φ.exists_sub_principalDivisor_eq_invariantWeilDivisor R D
  refine ⟨a, (WeilDivisor.OrderSystem.linearlyEquivalent_iff _).2 ?_⟩
  rw [← hga, sub_sub_cancel]
  exact WeilDivisor.OrderSystem.principalDivisor_mem_principalSubgroup _ g

end InvariantRepresentative

/-! ### The divisor class group presentation -/

section ClassGroup

variable [IsDomain R] [IsNoetherianRing R] [Nonempty Φ.cones]

/-- The canonical homomorphism `Φ.ClassGroup →+ Cl(X_{Φ,R})` sending the combinatorial class of
`a : Φ.Ray → ℤ` to the Weil divisor class of `∑_ρ a_ρ D_ρ`. -/
noncomputable def classGroupToSchemeClassGroup :
    Φ.ClassGroup →+ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup :=
  (ClassGroup.lift
    ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass.comp
      (Φ.invariantWeilDivisor R)).toIntLinearMap fun u ↦ by
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      ← Φ.principalDivisor_functionFieldCharacter R u,
      WeilDivisor.OrderSystem.divisorClass_eq_mk', QuotientAddGroup.mk'_apply]
    exact (QuotientAddGroup.eq_zero_iff _).2
      (WeilDivisor.OrderSystem.principalDivisor_mem_principalSubgroup _ _)).toAddMonoidHom

/-- The class-group homomorphism sends the combinatorial class of `a` to the Weil divisor class of
`Φ.invariantWeilDivisor R a`. -/
@[simp]
theorem classGroupToSchemeClassGroup_divisorClass (a : Φ.Ray → ℤ) :
    Φ.classGroupToSchemeClassGroup R (Φ.divisorClass a) =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
        (Φ.invariantWeilDivisor R a) := by
  dsimp only [classGroupToSchemeClassGroup, LinearMap.toAddMonoidHom_coe]
  exact ClassGroup.lift_divisorClass _ _ a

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
      rw [← SchemeWeilDivisor.orderAt_apply, ← WeilDivisor.OrderSystem.ofScheme_ord,
        ← WeilDivisor.OrderSystem.coeff_principalDivisor, hg, WeilDivisor.coeff_eq_apply,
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

/-- Over a Noetherian integrally closed domain, the canonical map `Φ.ClassGroup →+ Cl(X_{Φ,R})` is
injective. -/
theorem classGroupToSchemeClassGroup_injective [IsIntegrallyClosed R] :
    Function.Injective (Φ.classGroupToSchemeClassGroup R) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := divisorClass_surjective x
  rw [classGroupToSchemeClassGroup_divisorClass,
    (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass_eq_mk',
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    invariantWeilDivisor_mem_principalSubgroup_iff] at hx
  exact divisorClass_eq_zero_iff.2 hx

variable [UniqueFactorizationMonoid R]

/-- Over a Noetherian unique factorization domain, the canonical map `Φ.ClassGroup →+ Cl(X_{Φ,R})`
is surjective. -/
theorem classGroupToSchemeClassGroup_surjective :
    Function.Surjective (Φ.classGroupToSchemeClassGroup R) := by
  intro x
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨a, ha⟩ := Φ.exists_linearlyEquivalent_invariantWeilDivisor R D
  refine ⟨Φ.divisorClass a, ?_⟩
  rw [classGroupToSchemeClassGroup_divisorClass,
    ← (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass_eq_mk']
  exact (WeilDivisor.OrderSystem.divisorClass_eq_iff _).2 ha.symm

/-- **The class group presentation of a toric scheme.** Over a Noetherian unique factorization
domain `R` (in particular any field), the combinatorial class group `Φ.ClassGroup` of the fan is
canonically isomorphic to the Weil divisor class group `Cl(X_{Φ,R})`. -/
noncomputable def classGroupAddEquiv :
    Φ.ClassGroup ≃+ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup :=
  AddEquiv.ofBijective (Φ.classGroupToSchemeClassGroup R)
    ⟨Φ.classGroupToSchemeClassGroup_injective R, Φ.classGroupToSchemeClassGroup_surjective R⟩

/-- `classGroupAddEquiv` sends the combinatorial class of `a` to the Weil divisor class of
`Φ.invariantWeilDivisor R a`. -/
@[simp]
theorem classGroupAddEquiv_divisorClass (a : Φ.Ray → ℤ) :
    Φ.classGroupAddEquiv R (Φ.divisorClass a) =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
        (Φ.invariantWeilDivisor R a) :=
  Φ.classGroupToSchemeClassGroup_divisorClass R a

/-- The inverse of `classGroupAddEquiv` sends the Weil divisor class of `Φ.invariantWeilDivisor R a`
to the combinatorial class of `a`. -/
@[simp]
theorem classGroupAddEquiv_symm_divisorClass_invariantWeilDivisor (a : Φ.Ray → ℤ) :
    (Φ.classGroupAddEquiv R).symm
        ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
          (Φ.invariantWeilDivisor R a)) =
      Φ.divisorClass a := by
  rw [← Φ.classGroupAddEquiv_divisorClass R a, AddEquiv.symm_apply_apply]

/-- Over any two Noetherian unique factorization domains `R` and `S`, the divisor class groups
`Cl(X_{Φ,R})` and `Cl(X_{Φ,S})` are canonically isomorphic via `Φ.ClassGroup`. -/
noncomputable def classGroupChangeCoeffAddEquiv (S : Type u) [CommRing S] [IsDomain S]
    [IsNoetherianRing S] [UniqueFactorizationMonoid S] :
    (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup ≃+
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme S)).ClassGroup :=
  (Φ.classGroupAddEquiv R).symm.trans (Φ.classGroupAddEquiv S)

/-- Changing coefficients sends the class of `Φ.invariantWeilDivisor R a` to the class of
`Φ.invariantWeilDivisor S a`. -/
@[simp]
theorem classGroupChangeCoeffAddEquiv_divisorClass_invariantWeilDivisor (S : Type u) [CommRing S]
    [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S] (a : Φ.Ray → ℤ) :
    Φ.classGroupChangeCoeffAddEquiv R S
        ((WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).divisorClass
          (Φ.invariantWeilDivisor R a)) =
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme S)).divisorClass
        (Φ.invariantWeilDivisor S a) := by
  simp [classGroupChangeCoeffAddEquiv]

end ClassGroup

/-! ### Regular fans, Picard groups, and complete regular fans -/

section Regular

variable {Φ}

/-- On a regular fan over a unique factorization domain, every stalk of `X_{Φ,R}` is a unique
factorization domain. -/
theorem IsRegular.uniqueFactorizationMonoid_stalk (hreg : Φ.IsRegular)
    [UniqueFactorizationMonoid R] (x : Φ.finiteFanScheme R) :
    UniqueFactorizationMonoid ((Φ.finiteFanScheme R).presheaf.stalk x) := by
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  have : UniqueFactorizationMonoid (affineChartRing R Φ.lattice σ.val) :=
    (isRegular_iff.1 hreg σ.val σ.property).uniqueFactorizationMonoid_affineChartRing R Φ.lattice
  exact (asIso ((Φ.affineChartι R σ).stalkMap y)).symm.commRingCatIsoToRingEquiv.toMulEquiv
    |>.uniqueFactorizationMonoid inferInstance

variable (Φ)

/-- **Picard group presentation of a regular toric scheme.** On a regular nonempty finite fan over
a Noetherian unique factorization domain `R` (in particular any field), `Φ.ClassGroup` is
canonically isomorphic to `Pic(X_{Φ,R})`. -/
noncomputable def IsRegular.classGroupAddEquivLineBundleClass (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones] :
    Φ.ClassGroup ≃+ Additive (LineBundleClass (Φ.finiteFanScheme R)) :=
  letI := hreg.uniqueFactorizationMonoid_stalk R
  (Φ.classGroupAddEquiv R).trans
    (SchemeWeilDivisor.classGroupAddEquivLineBundleClassOfUniqueFactorizationMonoid
      (Φ.finiteFanScheme R))

/-- `IsRegular.classGroupAddEquivLineBundleClass` sends the class of `a` to the line-bundle class
of the Cartier divisor associated to `Φ.invariantWeilDivisor R a`. -/
@[simp]
theorem IsRegular.classGroupAddEquivLineBundleClass_divisorClass (hreg : Φ.IsRegular)
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Nonempty Φ.cones]
    (a : Φ.Ray → ℤ) :
    hreg.classGroupAddEquivLineBundleClass R Φ (Φ.divisorClass a) =
      letI := hreg.uniqueFactorizationMonoid_stalk R
      Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
        (Φ.invariantWeilDivisor R a)).toLineBundleClass := by
  simp [IsRegular.classGroupAddEquivLineBundleClass]

/-- The inverse of `IsRegular.classGroupAddEquivLineBundleClass` sends the line-bundle class of the
Cartier divisor of `Φ.invariantWeilDivisor R a` back to the combinatorial class of `a`. -/
@[simp]
theorem IsRegular.classGroupAddEquivLineBundleClass_symm_toLineBundleClass_invariantWeilDivisor
    (hreg : Φ.IsRegular) [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [Nonempty Φ.cones] (a : Φ.Ray → ℤ) :
    letI := hreg.uniqueFactorizationMonoid_stalk R
    (hreg.classGroupAddEquivLineBundleClass R Φ).symm
        (Additive.ofMul (SchemeWeilDivisor.equivCartierDivisorOfUniqueFactorizationMonoid
          (Φ.invariantWeilDivisor R a)).toLineBundleClass) =
      Φ.divisorClass a := by
  rw [← hreg.classGroupAddEquivLineBundleClass_divisorClass R Φ a, AddEquiv.symm_apply_apply]

/-- On a regular nonempty finite fan, the Picard groups `Pic(X_{Φ,R})` and `Pic(X_{Φ,S})` over any
two Noetherian unique factorization domains `R` and `S` are canonically isomorphic via
`Φ.ClassGroup`. -/
noncomputable def IsRegular.lineBundleClassChangeCoeffAddEquiv (hreg : Φ.IsRegular) (S : Type u)
    [CommRing S] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]
    [IsDomain S] [IsNoetherianRing S] [UniqueFactorizationMonoid S] [Nonempty Φ.cones] :
    Additive (LineBundleClass (Φ.finiteFanScheme R)) ≃+
      Additive (LineBundleClass (Φ.finiteFanScheme S)) :=
  (hreg.classGroupAddEquivLineBundleClass R Φ).symm.trans
    (hreg.classGroupAddEquivLineBundleClass S Φ)

section Complete

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

/-- For a complete regular fan over a Noetherian unique factorization domain, the Weil divisor
class group `Cl(X_{Φ,R})` is torsion-free. -/
theorem IsComplete.isTorsionFree_schemeClassGroup [Nonempty Φ.cones] (hcomp : Φ.IsComplete)
    (hreg : Φ.IsRegular) :
    Module.IsTorsionFree ℤ
      (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup := by
  have := hcomp.isTorsionFree_classGroup hreg
  exact (Φ.classGroupAddEquiv R).toIntLinearEquiv.symm.injective.moduleIsTorsionFree
    (R := ℤ) _ (fun r m ↦ map_zsmul _ r m)

/-- For a complete regular fan over a Noetherian unique factorization domain, the Weil divisor
class group `Cl(X_{Φ,R})` is a free abelian group. -/
theorem IsComplete.free_schemeClassGroup [Nonempty Φ.cones] (hcomp : Φ.IsComplete)
    (hreg : Φ.IsRegular) :
    Module.Free ℤ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup := by
  have := hcomp.free_classGroup hreg
  exact Module.Free.of_equiv (Φ.classGroupAddEquiv R).toIntLinearEquiv

/-- For a complete fan over a Noetherian unique factorization domain, `rank Cl(X_{Φ,R}) + rank N
= #Φ.Ray`. -/
theorem IsComplete.finrank_schemeClassGroup_add_finrank [Nonempty Φ.cones] (hcomp : Φ.IsComplete) :
    Module.finrank ℤ (WeilDivisor.OrderSystem.ofScheme (Φ.finiteFanScheme R)).ClassGroup +
        Module.finrank ℤ N =
      Nat.card Φ.Ray := by
  rw [← (Φ.classGroupAddEquiv R).toIntLinearEquiv.finrank_eq]
  exact hcomp.finrank_classGroup_add_finrank

/-- For a complete regular fan over a Noetherian unique factorization domain, the Picard group
`Pic(X_{Φ,R})` is torsion-free. -/
theorem IsComplete.isTorsionFree_lineBundleClass (hcomp : Φ.IsComplete) (hreg : Φ.IsRegular) :
    Module.IsTorsionFree ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) := by
  have := hcomp.nonempty_cones
  have := hcomp.isTorsionFree_classGroup hreg
  exact (hreg.classGroupAddEquivLineBundleClass R Φ).toIntLinearEquiv.symm.injective
    |>.moduleIsTorsionFree (R := ℤ) _ (fun r m ↦ map_zsmul _ r m)

/-- For a complete regular fan over a Noetherian unique factorization domain, the Picard group
`Pic(X_{Φ,R})` is a free abelian group. -/
theorem IsComplete.free_lineBundleClass (hcomp : Φ.IsComplete) (hreg : Φ.IsRegular) :
    Module.Free ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) := by
  have := hcomp.nonempty_cones
  have := hcomp.free_classGroup hreg
  exact Module.Free.of_equiv (hreg.classGroupAddEquivLineBundleClass R Φ).toIntLinearEquiv

/-- For a complete regular fan over a Noetherian unique factorization domain, `rank Pic(X_{Φ,R}) +
rank N = #Φ.Ray`. -/
theorem IsComplete.finrank_lineBundleClass_add_finrank (hcomp : Φ.IsComplete) (hreg : Φ.IsRegular) :
    Module.finrank ℤ (Additive (LineBundleClass (Φ.finiteFanScheme R))) + Module.finrank ℤ N =
      Nat.card Φ.Ray := by
  have := hcomp.nonempty_cones
  rw [← (hreg.classGroupAddEquivLineBundleClass R Φ).toIntLinearEquiv.finrank_eq]
  exact hcomp.finrank_classGroup_add_finrank

end Complete

end Regular

/-! ### Concrete checks on the zero-cone fan and the projective line -/

section Checks

variable [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R]

/-- The combinatorial class group of the fan of the zero cone is trivial because it has no
rays. -/
private theorem subsingleton_classGroup_ofCone_bot (hi : IsIntegralLattice i) :
    Subsingleton (ofCone hi (isRegularCone_bot hi).toIsToricCone).ClassGroup :=
  ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := divisorClass_surjective x
    obtain ⟨b, rfl⟩ := divisorClass_surjective y
    exact congrArg _ (Subsingleton.elim a b)⟩

/-- The Weil divisor class group of the split torus (the fan of the zero cone) over a Noetherian
unique factorization domain is trivial. -/
instance subsingleton_schemeClassGroup_ofCone_bot (hi : IsIntegralLattice i) :
    Subsingleton
      (WeilDivisor.OrderSystem.ofScheme
        ((ofCone hi (isRegularCone_bot hi).toIsToricCone).finiteFanScheme R)).ClassGroup :=
  have := subsingleton_classGroup_ofCone_bot hi
  ((ofCone hi (isRegularCone_bot hi).toIsToricCone).classGroupAddEquiv R).symm.toEquiv.subsingleton

/-- The Picard group of the split torus (the fan of the zero cone) over a Noetherian unique
factorization domain is trivial. -/
instance subsingleton_lineBundleClass_ofCone_bot (hi : IsIntegralLattice i) :
    Subsingleton
      (LineBundleClass
        ((ofCone hi (isRegularCone_bot hi).toIsToricCone).finiteFanScheme R)) :=
  have := subsingleton_classGroup_ofCone_bot hi
  let e := (isRegular_ofCone hi (isRegularCone_bot hi)).classGroupAddEquivLineBundleClass R
    (ofCone hi (isRegularCone_bot hi).toIsToricCone)
  (e.toEquiv.trans Additive.toMul).symm.subsingleton

/-- On the toric projective line over a Noetherian domain, the coordinate character `t` has
principal divisor `D₊ - D₋`. -/
theorem principalDivisor_functionFieldCharacter_projectiveLineFan (R : Type) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).principalDivisor
        (Additive.ofMul (projectiveLineFan.functionFieldCharacter R
          (ofAdd (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0)))) =
      Finsupp.single (projectiveLineFan.rayGenericPoint R projectiveLinePositiveRay) 1 -
        Finsupp.single (projectiveLineFan.rayGenericPoint R projectiveLineNegativeRay) 1 := by
  classical
  rw [projectiveLineFan.principalDivisor_functionFieldCharacter R]
  have hchar : projectiveLineFan.characterDivisor
      (Pi.evalAddMonoidHom (fun _ : Fin 1 ↦ ℤ) 0) =
      Pi.single projectiveLinePositiveRay 1 - Pi.single projectiveLineNegativeRay 1 := by
    ext ρ
    rcases projectiveLineFan_ray_eq_or ρ with rfl | rfl
    · simp [projectiveLinePositiveRay_ne_negativeRay]
    · simp [projectiveLinePositiveRay_ne_negativeRay.symm]
  rw [hchar, map_sub, projectiveLineFan.invariantWeilDivisor_pi_single R,
    projectiveLineFan.invariantWeilDivisor_pi_single R]

private def projectiveLineDeg : (projectiveLineFan.Ray → ℤ) →ₗ[ℤ] ℤ where
  toFun a := a projectiveLinePositiveRay + a projectiveLineNegativeRay
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' c _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def projectiveLineClassGroupToInt : projectiveLineFan.ClassGroup →+ ℤ :=
  (ClassGroup.lift projectiveLineDeg fun u ↦ by
    simp [projectiveLineDeg, Fan.characterDivisor_apply,
      primitiveGenerator_projectiveLinePositiveRay,
      primitiveGenerator_projectiveLineNegativeRay]).toAddMonoidHom

/-- The Weil divisor class group of the toric projective line over a Noetherian unique factorization
domain is canonically isomorphic to `ℤ` via the degree `a₊ + a₋`. -/
noncomputable def projectiveLineClassGroupAddEquivInt (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] :
    (WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).ClassGroup ≃+ ℤ :=
  have hbij : Function.Bijective projectiveLineClassGroupToInt := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun d ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := divisorClass_surjective x
      rw [← map_zero (projectiveLineFan.divisorClass), divisorClass_projectiveLineFan_eq_iff]
      simpa [projectiveLineClassGroupToInt, projectiveLineDeg] using hx
    · refine ⟨projectiveLineFan.divisorClass (Pi.single projectiveLinePositiveRay d), ?_⟩
      simp [projectiveLineClassGroupToInt, projectiveLineDeg,
        projectiveLinePositiveRay_ne_negativeRay.symm]
  (projectiveLineFan.classGroupAddEquiv R).symm.trans
    (AddEquiv.ofBijective projectiveLineClassGroupToInt hbij)

/-- On the toric projective line, `projectiveLineClassGroupAddEquivInt` maps the class of an
invariant divisor to its degree `a₊ + a₋`. -/
@[simp]
theorem projectiveLineClassGroupAddEquivInt_divisorClass (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] (a : projectiveLineFan.Ray → ℤ) :
    projectiveLineClassGroupAddEquivInt R
        ((WeilDivisor.OrderSystem.ofScheme (projectiveLineFan.finiteFanScheme R)).divisorClass
          (projectiveLineFan.invariantWeilDivisor R a)) =
      a projectiveLinePositiveRay + a projectiveLineNegativeRay := by
  rw [projectiveLineClassGroupAddEquivInt, AddEquiv.trans_apply,
    classGroupAddEquiv_symm_divisorClass_invariantWeilDivisor]
  exact ClassGroup.lift_divisorClass projectiveLineDeg _ a

/-- The Picard group of the toric projective line over a Noetherian unique factorization domain is
canonically isomorphic to `ℤ`. -/
noncomputable def projectiveLineLineBundleClassAddEquivInt (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [UniqueFactorizationMonoid R] :
    Additive (LineBundleClass (projectiveLineFan.finiteFanScheme R)) ≃+ ℤ :=
  letI := isRegular_projectiveLineFan.uniqueFactorizationMonoid_stalk R
  (SchemeWeilDivisor.classGroupAddEquivLineBundleClassOfUniqueFactorizationMonoid
    (projectiveLineFan.finiteFanScheme R)).symm.trans (projectiveLineClassGroupAddEquivInt R)

end Checks

end Fan

end TauCeti.Toric
