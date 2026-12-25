/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Mass.Extended
public import TauCeti.FieldTheory.FunctionField.CoherentSheaf.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
import TauCeti.Algebra.Module.Equiv.Units
import TauCeti.CategoryTheory.Aut.Basic

/-!
# Line bundles on the curve of a function field

Let `F / k` be an algebraic function field. A divisor `D` defines the line bundle `𝒪(D)` on the
complete regular curve with function field `F`. Its generic stalk is `F`, and its stalk at a place
`P` consists of the functions `f` with `ord_P f ≥ -D(P)`. In terms of stalk families this is
`TauCeti.StalkFamily.ofDivisor D`, of rank one and degree `deg D`.

Every vector bundle of rank one is isomorphic to some `𝒪(D)`. An isomorphism `𝒪(D) ≅ 𝒪(D')` is the
multiplication by a function with divisor `D - D'`. Hence the isomorphism classes of line bundles of
degree `d` are the divisor classes of degree `d`, and the automorphisms of a line bundle are the
nonzero elements of the field of constants, the algebraic closure of `k` in `F`. If `k` is finite
and the field of constants has `q'` elements, the mass of the line bundles of degree `d` is
therefore `h / (q' - 1)`, with `h` the class number, for every `d` which is the degree of a divisor.
By a theorem of F. K. Schmidt every integer is such a degree when `k` is finite and is the exact
constant field; this is not used or proved here.

## Main definitions

* `TauCeti.StalkFamily.ofDivisor D`: the line bundle `𝒪(D)`.
* `TauCeti.StalkFamily.ofDivisorIsoEquiv`: isomorphisms `𝒪(D) ≅ 𝒪(D')` as functions with divisor
  `D - D'`.
* `TauCeti.StalkFamily.unitsMulEquivAutOfDivisor`: automorphisms of `𝒪(D)` as nonzero constants.

## Main results

* `TauCeti.StalkFamily.hasLatticeDegree_ofDivisor`: `𝒪(D)` has rank one and degree `deg D`.
* `TauCeti.StalkFamily.exists_iso_ofDivisor`: every line bundle is isomorphic to some `𝒪(D)`.
* `TauCeti.StalkFamily.nonempty_iso_ofDivisor_iff`: `𝒪(D)` and `𝒪(D')` are isomorphic exactly when
  `D` and `D'` are linearly equivalent.
* `TauCeti.bijective_quotientMk_ofDivisor`: the isomorphism classes of line bundles of degree `d`
  are the divisor classes of degree `d`.
* `TauCeti.groupoidEMass_vectorBundleOfDegree_one_eq_classNumber`: the mass of the line bundles of
  degree `d` is `h / (q' - 1)`.
* `TauCeti.groupoidEMass_vectorBundleOfDegree_one_of_isIntegrallyClosedIn`: it is `h / (q - 1)` if
  `k` has `q` elements and is the exact constant field.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.4 and V.1.
-/

public noncomputable section

open CategoryTheory Limits Module Function Filter
open scoped ENNReal

universe v u

namespace TauCeti

open AlgebraicGeometry

variable {k : Type v} {F : Type u} [Field k] [Field F] [Algebra k F]

namespace StalkFamily

variable (D : Divisor k F) (P : Place k F)

/-- The stalk of `𝒪(D)` at `P`: the functions `f` with `ord_P f ≥ -D(P)`, that is, the step
`𝔪_P ^ (-D(P))` of the filtration of `F` at `P`, as a module over `𝒪_P`. -/
def divisorStalk : Submodule P.integers F where
  toAddSubmonoid := (P.filtration (-D.coeff P)).toAddSubmonoid
  smul_mem' a f hf := by
    have h := P.mul_mem_filtration (P.mem_filtration_zero_iff.mpr a.property) hf
    rwa [zero_add] at h

/-- The line bundle `𝒪(D)` of a divisor: the generic stalk is `F`, and the stalk at `P` consists of
the functions `f` with `ord_P f ≥ -D(P)`. -/
abbrev ofDivisor : StalkFamily k F :=
  of (fun P ↦ ModuleCat.of P.integers (divisorStalk D P)) (ModuleCat.of F F) fun _ ↦
    { toFun f := f.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

variable {D P}

@[simp]
theorem mem_divisorStalk_iff {f : F} :
    f ∈ divisorStalk D P ↔ f ∈ P.filtration (-D.coeff P) := (Iff.rfl)

/-- The image of the stalk of `𝒪(D)` in `F`. -/
theorem mem_range_toGeneric_ofDivisor {f : F} :
    f ∈ Set.range ((ofDivisor D).toGeneric P) ↔ f ∈ P.filtration (-D.coeff P) := by
  rw [toGeneric_of]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

/-- The line bundle `𝒪(D)` is torsion-free. -/
theorem toGeneric_ofDivisor_injective : Injective ((ofDivisor D).toGeneric P) := by
  rw [toGeneric_of]
  exact Subtype.val_injective

/-- A function `u` with `ord_P u = -D(P)` generates the stalk of `𝒪(D)` at `P`. -/
theorem isLocalBasis_ofDivisor (b : Basis (Fin 1) F F) (hb : b 0 = 1) (u : Fˣ)
    (hu : P.ord (u : F) = -D.coeff P) :
    (ofDivisor D).IsLocalBasis P (b.unitsSMul fun _ ↦ u) := isLocalBasis_iff.mpr fun v ↦ by
  have hv : b.repr v 0 = v := by
    simpa [hb] using b.sum_repr v
  have hvu : (b.unitsSMul fun _ ↦ u).repr v 0 = ↑u⁻¹ * v := by
    simp [Basis.repr_unitsSMul, hv, Units.smul_def]
  have h := P.mul_mem_filtration_ord_iff u.ne_zero (z := ↑u⁻¹ * v)
  rw [Units.mul_inv_cancel_left, hu] at h
  rw [mem_range_toGeneric_ofDivisor, Fin.forall_fin_one, hvu, h]

/-- **The line bundle `𝒪(D)` has rank one and degree `deg D`.** -/
theorem hasLatticeDegree_ofDivisor : (ofDivisor D).HasLatticeDegree 1 D.degree := by
  classical
  let b : Basis (Fin 1) F F := Basis.singleton (Fin 1) F
  choose t ht0 ht using fun P : Place k F ↦ P.exists_ne_zero_ord_eq (-D.coeff P)
  let u (P : Place k F) : Fˣ := if D.coeff P = 0 then 1 else Units.mk0 (t P) (ht0 P)
  have hu (P : Place k F) : P.ord (u P : F) = -D.coeff P := by
    by_cases h : D.coeff P = 0
    · simp [u, h, P.ord_one]
    · simp [u, h, ht]
  refine hasLatticeDegree_iff.mpr ⟨b, fun P ↦ b.unitsSMul fun _ ↦ u P,
    D.support.finite_toSet.subset fun P hP ↦ ?_,
    fun P ↦ isLocalBasis_ofDivisor b (Basis.singleton_apply _ _ _) _ (hu P), ?_⟩
  · by_contra h
    have h0 : D.coeff P = 0 := not_not.mp (WeilDivisor.mem_support_iff.not.mp h)
    exact hP (Basis.eq_of_apply_eq fun i ↦ by
      rw [Basis.unitsSMul_apply, show u P = 1 from ite_eq_left h0, one_smul])
  · simp only [Basis.det_unitsSMul_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_one, hu, neg_mul, finsum_neg_distrib, neg_neg]
    rw [Divisor.degree_eq_finsum]

/-- **Every vector bundle of rank one is the line bundle of a divisor**, whose degree is the degree
of the bundle. -/
theorem exists_iso_ofDivisor {E : StalkFamily k F} {d : ℤ}
    (hE : vectorBundleOfDegree k F 1 d E) :
    ∃ D : Divisor k F, D.degree = d ∧ Nonempty (E ≅ ofDivisor D) := by
  obtain ⟨hinj, hdeg⟩ := vectorBundleOfDegree_iff.mp hE
  obtain ⟨b, c, hbc, hc, rfl⟩ := hasLatticeDegree_iff.mp hdeg
  let u (P : Place k F) : F := b.det (c P)
  have hu (P : Place k F) : u P = b.repr (c P 0) 0 := by
    simp [u, Basis.det_apply, Basis.toMatrix_apply]
  have hu0 (P : Place k F) : u P ≠ 0 := (b.isUnit_det (c P)).ne_zero
  let D : Divisor k F := Finsupp.ofSupportFinite (fun P ↦ -P.ord (u P)) <|
    hbc.subset fun P hP hP' ↦ hP (by simp [u, show c P = b from hP', b.det_self, P.ord_one])
  have hD (P : Place k F) : D.coeff P = -P.ord (u P) := by
    rw [WeilDivisor.coeff_eq_apply, Finsupp.ofSupportFinite_coe]
  refine ⟨D, ?_, ⟨(isoEquivOfInjective hinj fun _ ↦ toGeneric_ofDivisor_injective).symm
    ⟨b.equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) F F, fun P v ↦ ?_⟩⟩⟩
  · rw [Divisor.degree_eq_finsum, ← finsum_neg_distrib]
    exact finsum_congr fun P ↦ by rw [hD, neg_mul]
  · have hv : b.repr v 0 = u P * (c P).repr v 0 := by
      conv_lhs => rw [← (c P).sum_repr v]
      simp [hu, mul_comm]
    have he : (b.equivFun ≪≫ₗ LinearEquiv.funUnique (Fin 1) F F) v = b.repr v 0 := by simp
    rw [mem_range_toGeneric_ofDivisor, he, hv]
    simp [isLocalBasis_iff.mp (hc P), hD, P.mul_mem_filtration_ord_iff (hu0 P)]

/-- **The isomorphisms `𝒪(D) ≅ 𝒪(D')` are the functions with divisor `D - D'`**, acting by
multiplication. -/
def ofDivisorIsoEquiv (hF : IsFunctionField k F) (D D' : Divisor k F) :
    (ofDivisor D ≅ ofDivisor D') ≃ {z : Fˣ // Divisor.principal hF z = D - D'} :=
  (isoEquivOfInjective (fun _ ↦ toGeneric_ofDivisor_injective)
    fun _ ↦ toGeneric_ofDivisor_injective).trans <| Equiv.symm <|
  (LinearEquiv.unitsEquivAut F).toEquiv.subtypeEquiv fun z ↦ by
    rw [WeilDivisor.ext_iff]
    refine .trans (forall_congr' fun P ↦ ?_) (forall₂_congr fun P f ↦
      iff_congr mem_range_toGeneric_ofDivisor.symm mem_range_toGeneric_ofDivisor.symm)
    rw [Divisor.coeff_principal, WeilDivisor.coeff_sub, ← neg_sub_neg]
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, LinearEquiv.unitsEquivAut_apply]
    exact (P.forall_mem_filtration_iff_mul_mem_iff z.ne_zero).symm

/-- An isomorphism `𝒪(D) ≅ 𝒪(D')` is the multiplication by its function on the generic stalk. -/
@[simp]
theorem ofDivisorIsoEquiv_symm_apply_hom_right (hF : IsFunctionField k F) {D D' : Divisor k F}
    (z : {z : Fˣ // Divisor.principal hF z = D - D'}) (f : F) :
    ((ofDivisorIsoEquiv hF D D').symm z).hom.right.hom f = z.val * f := by
  rw [ofDivisorIsoEquiv, Equiv.symm_trans_apply, isoEquivOfInjective_symm_apply_hom_right]
  simp

/-- The inverse of the isomorphism `𝒪(D) ≅ 𝒪(D')` given by `z` is the multiplication by `z⁻¹` on the
generic stalk. -/
@[simp]
theorem ofDivisorIsoEquiv_symm_apply_inv_right (hF : IsFunctionField k F) {D D' : Divisor k F}
    (z : {z : Fˣ // Divisor.principal hF z = D - D'}) (f : F) :
    ((ofDivisorIsoEquiv hF D D').symm z).inv.right.hom f = (z.val : F)⁻¹ * f := by
  rw [ofDivisorIsoEquiv, Equiv.symm_trans_apply, isoEquivOfInjective_symm_apply_inv_right]
  simp

/-- The function of an isomorphism `𝒪(D) ≅ 𝒪(D')` is the image of `1` on the generic stalk. -/
@[simp]
theorem coe_ofDivisorIsoEquiv_apply (hF : IsFunctionField k F) {D D' : Divisor k F}
    (e : ofDivisor D ≅ ofDivisor D') :
    ((ofDivisorIsoEquiv hF D D' e).val : F) = e.hom.right.hom (1 : F) := by
  conv_rhs => rw [← (ofDivisorIsoEquiv hF D D').symm_apply_apply e]
  rw [ofDivisorIsoEquiv_symm_apply_hom_right, mul_one]

/-- **Two line bundles `𝒪(D)` and `𝒪(D')` are isomorphic exactly when `D` and `D'` are linearly
equivalent.** -/
theorem nonempty_iso_ofDivisor_iff (hF : IsFunctionField k F) {D D' : Divisor k F} :
    Nonempty (ofDivisor D ≅ ofDivisor D') ↔ (Place.orderSystem hF).LinearlyEquivalent D D' := by
  rw [(ofDivisorIsoEquiv hF D D').nonempty_congr, Divisor.linearlyEquivalent_iff,
    nonempty_subtype]

/-- The functions with divisor zero are the nonzero constants. -/
private def unitsEquivPrincipalEqSelfSub (hF : IsFunctionField k F) (D : Divisor k F) :
    (algebraicClosure k F)ˣ ≃ {z : Fˣ // Divisor.principal hF z = D - D} :=
  .ofBijective (fun c ↦ ⟨Units.map (algebraMap (algebraicClosure k F) F).toMonoidHom c, by
      rw [sub_self]
      exact (Divisor.principal_eq_zero_iff_mem_algebraicClosure hF _).mpr c.val.property⟩)
    ⟨fun c c' h ↦ Units.ext (Subtype.ext (congrArg (fun z ↦ (z.val : F)) h)), fun ⟨z, hz⟩ ↦ by
      rw [sub_self, Divisor.principal_eq_zero_iff_mem_algebraicClosure] at hz
      exact ⟨Units.mk0 ⟨z, hz⟩ (Subtype.coe_ne_coe.mp z.ne_zero), Subtype.ext (Units.ext rfl)⟩⟩

private theorem coe_unitsEquivPrincipalEqSelfSub (hF : IsFunctionField k F)
    (c : (algebraicClosure k F)ˣ) : ((unitsEquivPrincipalEqSelfSub hF D c).val : F) = c.val := by
  simp [unitsEquivPrincipalEqSelfSub]

/-- **The automorphisms of a line bundle are the nonzero constants**, that is, the nonzero elements
of the algebraic closure of `k` in `F`, acting by multiplication. -/
def unitsMulEquivAutOfDivisor (hF : IsFunctionField k F) (D : Divisor k F) :
    (algebraicClosure k F)ˣ ≃* Aut (ofDivisor D) :=
  .mk' (((unitsEquivPrincipalEqSelfSub hF D).trans (ofDivisorIsoEquiv hF D D).symm).trans
    Aut.isoEquiv.symm) fun a b ↦ by
      have h (c : (algebraicClosure k F)ˣ) (f : F) : ((ofDivisorIsoEquiv hF D D).symm
          (unitsEquivPrincipalEqSelfSub hF D c)).hom.right.hom f = c.val * f := by
        rw [ofDivisorIsoEquiv_symm_apply_hom_right, coe_unitsEquivPrincipalEqSelfSub]
      refine Aut.ext <| Iso.ext <| hom_ext_of_injective (fun _ ↦ toGeneric_ofDivisor_injective) <|
        ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
      simp only [Equiv.trans_apply, Aut.isoEquiv_symm_apply_asIso, Aut.mul_asIso, Iso.trans_hom]
      rw [comp_right_hom_apply, h b f, h a, h (a * b) f, Units.val_mul, MulMemClass.coe_mul,
        mul_assoc]

private theorem asIso_unitsMulEquivAutOfDivisor (hF : IsFunctionField k F)
    (c : (algebraicClosure k F)ˣ) : (unitsMulEquivAutOfDivisor hF D c).asIso =
      (ofDivisorIsoEquiv hF D D).symm (unitsEquivPrincipalEqSelfSub hF D c) := by
  simp [unitsMulEquivAutOfDivisor, MulEquiv.mk']

/-- A nonzero constant acts on the generic stalk of `𝒪(D)` by multiplication. -/
@[simp]
theorem unitsMulEquivAutOfDivisor_apply_hom_right (hF : IsFunctionField k F)
    (c : (algebraicClosure k F)ˣ) (f : F) :
    (unitsMulEquivAutOfDivisor hF D c).asIso.hom.right.hom f = c.val * f := by
  rw [asIso_unitsMulEquivAutOfDivisor, ofDivisorIsoEquiv_symm_apply_hom_right,
    coe_unitsEquivPrincipalEqSelfSub]

/-- The inverse of the automorphism of `𝒪(D)` given by a nonzero constant `c` is the multiplication
by `c⁻¹` on the generic stalk. -/
@[simp]
theorem unitsMulEquivAutOfDivisor_apply_inv_right (hF : IsFunctionField k F)
    (c : (algebraicClosure k F)ˣ) (f : F) :
    (unitsMulEquivAutOfDivisor hF D c).asIso.inv.right.hom f = (c.val : F)⁻¹ * f := by
  rw [asIso_unitsMulEquivAutOfDivisor, ofDivisorIsoEquiv_symm_apply_inv_right,
    coe_unitsEquivPrincipalEqSelfSub]

/-- The constant of an automorphism of `𝒪(D)` is the image of `1` on the generic stalk. -/
@[simp]
theorem coe_unitsMulEquivAutOfDivisor_symm_apply (hF : IsFunctionField k F)
    (e : Aut (ofDivisor D)) :
    (((unitsMulEquivAutOfDivisor hF D).symm e).val : F) = e.asIso.hom.right.hom (1 : F) := by
  conv_rhs => rw [← (unitsMulEquivAutOfDivisor hF D).apply_symm_apply e]
  rw [unitsMulEquivAutOfDivisor_apply_hom_right, mul_one]

end StalkFamily

/-- If `D` has degree `d`, then `𝒪(D)` is a vector bundle of rank one and degree `d`. -/
theorem vectorBundleOfDegree_ofDivisor {D : Divisor k F} {d : ℤ} (hD : D.degree = d) :
    vectorBundleOfDegree k F 1 d (StalkFamily.ofDivisor D) :=
  vectorBundleOfDegree_iff.mpr ⟨fun _ ↦ StalkFamily.toGeneric_ofDivisor_injective,
    hD ▸ StalkFamily.hasLatticeDegree_ofDivisor⟩

/-- **The isomorphism classes of line bundles of degree `d` are the divisor classes of degree `d`**:
if `D c` is a divisor in the class `c`, for every class `c` of degree `d`, then every line bundle of
degree `d` is isomorphic to `𝒪(D c)` for exactly one `c`. -/
theorem bijective_quotientMk_ofDivisor (hF : IsFunctionField k F) {d : ℤ}
    {D : Divisor.degreeClass hF ⁻¹' {d} → Divisor k F}
    (hD : ∀ c, (Place.orderSystem hF).divisorClass (D c) = c) :
    Bijective fun c ↦ (⟦⟨StalkFamily.ofDivisor (D c), vectorBundleOfDegree_ofDivisor <| by
      rw [← Divisor.degreeClass_divisorClass hF, hD c, Set.mem_singleton_iff.mp c.property]⟩⟧ :
        _root_.Quotient (isIsomorphicSetoid (vectorBundleOfDegree k F 1 d).FullSubcategory)) := by
  refine ⟨fun c c' h ↦ Subtype.ext ?_, fun q ↦ ?_⟩
  · rw [← hD c, ← hD c', (Place.orderSystem hF).divisorClass_eq_iff,
      ← StalkFamily.nonempty_iso_ofDivisor_iff]
    exact ⟨(ObjectProperty.ι _).mapIso (_root_.Quotient.exact h).some⟩
  · induction q using _root_.Quotient.inductionOn with
    | h E =>
      obtain ⟨D₀, hd, ⟨e⟩⟩ := StalkFamily.exists_iso_ofDivisor E.property
      let c : Divisor.degreeClass hF ⁻¹' {d} := ⟨(Place.orderSystem hF).divisorClass D₀,
        (Divisor.degreeClass_divisorClass hF D₀).trans hd⟩
      obtain ⟨e'⟩ := (StalkFamily.nonempty_iso_ofDivisor_iff hF).mpr
        ((Place.orderSystem hF).divisorClass_eq_iff.mp (hD c))
      exact ⟨c, _root_.Quotient.sound ⟨ObjectProperty.isoMk _ (e' ≪≫ e.symm)⟩⟩

/-- Over a finite field `k`, the mass of the line bundles of degree `d` is the number of divisor
classes of degree `d` divided by `q' - 1`, with `q'` the number of elements of the field of
constants of `F`. It is zero if there are no such classes. -/
theorem groupoidEMass_vectorBundleOfDegree_one [Finite k] (hF : IsFunctionField k F) (d : ℤ) :
    groupoidEMass (vectorBundleOfDegree k F 1 d).FullSubcategory =
      Nat.card (Divisor.degreeClass hF ⁻¹' {d}) / (Nat.card (algebraicClosure k F) - 1 : ℕ) := by
  choose D hD using fun c : Divisor.degreeClass hF ⁻¹' {d} ↦
    (Place.orderSystem hF).divisorClass_surjective c.val
  have := hF.finiteDimensional_algebraicClosure
  have := Module.finite_of_finite k (M := algebraicClosure k F)
  have hcard {E : (vectorBundleOfDegree k F 1 d).FullSubcategory} {D' : Divisor k F}
      (hE : E.obj = StalkFamily.ofDivisor D') :
      ENat.card (Aut E) = (Nat.card (algebraicClosure k F) - 1 : ℕ) := by
    rw [← (ObjectProperty.fullyFaithfulι _).enatCard_aut_obj, ObjectProperty.ι_obj, hE,
      ← Nat.card_units, ← ENat.card_eq_coe_natCard]
    exact ENat.card_congr (StalkFamily.unitsMulEquivAutOfDivisor hF D').symm.toEquiv
  have := (Divisor.finite_preimage_degreeClass_singleton hF
    (Divisor.finite_ker_degreeClass hF) d).to_subtype
  rw [groupoidEMass_eq_tsum _ (bijective_quotientMk_ofDivisor hF hD),
    tsum_congr fun c ↦ by rw [hcard rfl], ENNReal.tsum_const, ENat.card_eq_coe_natCard,
    div_eq_mul_inv, ENat.toENNReal_coe, ENat.toENNReal_coe]

/-- The mass of the line bundles of degree `d` is finite. -/
theorem groupoidEMass_vectorBundleOfDegree_one_ne_top [Finite k] (hF : IsFunctionField k F)
    (d : ℤ) : groupoidEMass (vectorBundleOfDegree k F 1 d).FullSubcategory ≠ ∞ := by
  have := hF.finiteDimensional_algebraicClosure
  have := Module.finite_of_finite k (M := algebraicClosure k F)
  rw [groupoidEMass_vectorBundleOfDegree_one hF]
  exact ENNReal.div_ne_top (by simp)
    (by exact_mod_cast (Nat.sub_pos_of_lt Finite.one_lt_card).ne')

/-- **The mass of line bundles.** Over a finite field `k`, the line bundles of degree `d` have mass
`h / (q' - 1)`, with `h` the class number and `q'` the number of elements of the field of constants
of `F`, if some divisor has degree `d`. -/
theorem groupoidEMass_vectorBundleOfDegree_one_eq_classNumber [Finite k]
    (hF : IsFunctionField k F) {d : ℤ} (hd : ∃ D : Divisor k F, D.degree = d) :
    groupoidEMass (vectorBundleOfDegree k F 1 d).FullSubcategory =
      Divisor.classNumber hF / (Nat.card (algebraicClosure k F) - 1 : ℕ) := by
  obtain ⟨D, rfl⟩ := hd
  rw [groupoidEMass_vectorBundleOfDegree_one hF, Divisor.classNumber_def,
    ← Divisor.degreeClass_divisorClass hF,
    Nat.card_congr ((Divisor.degreeClass hF).fiberEquivKer _)]

/-- **The mass of line bundles over an exact constant field** with `q` elements is `h / (q - 1)` in
every degree attained by a divisor. -/
theorem groupoidEMass_vectorBundleOfDegree_one_of_isIntegrallyClosedIn [Finite k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {d : ℤ}
    (hd : ∃ D : Divisor k F, D.degree = d) :
    groupoidEMass (vectorBundleOfDegree k F 1 d).FullSubcategory =
      Divisor.classNumber hF / (Nat.card k - 1 : ℕ) := by
  have := hF.finiteDimensional_algebraicClosure
  rw [groupoidEMass_vectorBundleOfDegree_one_eq_classNumber hF hd,
    Module.natCard_eq_pow_finrank (K := k) (V := algebraicClosure k F),
    isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex, pow_one]

end TauCeti
