/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.SemilinearAction
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Formal.Cusp
public import Mathlib.FieldTheory.KrullTopology
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
import TauCeti.FieldTheory.Galois.SemilinearDescent

/-!
# The Galois action on the formal `q`-expansion field

Let `TauCeti.qExpansionField L N` be the subfield of `L⸨q⸩` generated over a field `L` by the series
`j(q ^ d)`, `d ∣ N`; in characteristic zero it is the function field of `X₀(N)` over `L`. Since the
series `j(q ^ d)` have integer coefficients, a group acting on `L` by field automorphisms acts on
this field through the coefficients. The action is semilinear over `L`, fixes the generators
`j(q ^ d)` and commutes with the degeneracy embeddings `q ↦ q ^ d`.

For a Galois extension `L / K` this is the semilinear action of `Gal(L/K)` that describes
`qExpansionField K N` as a `K`-form of `qExpansionField L N`: every element has an open stabilizer
for the Krull topology, and the fixed field is the image of `qExpansionField K N`.

The group then acts on the places of the field over `L`, on the divisors, on the divisor class group
and on its degree-zero part `Cl⁰`. This preserves degrees and principal divisors
(`TauCeti.Divisor.degree_semilinear_smul`, `TauCeti.Divisor.principal_semilinear_smul`), and it
fixes the cusp at infinity. Other places can move: for `N ≠ 0`, an element acting nontrivially on
`L` moves some place (`TauCeti.Place.exists_semilinear_smul_ne`). For `L / K` algebraic and `N ≠ 0`,
places and divisor classes have open stabilizers in `Gal(L/K)`, so the actions on `Cl⁰` and on its
`n`-torsion are continuous for the discrete topology.

## Main definitions

* `TauCeti.instMulSemiringActionQExpansionField`: the coefficientwise action on
  `qExpansionField L N` of a monoid acting on `L`.
* `TauCeti.qExpansionGaloisAction K L N`: the action of `Gal(L/K)`, as a homomorphism to the
  `K`-automorphisms of `qExpansionField L N`.

## Main results

* `TauCeti.smul_qExpansionCuspInfty`: the cusp at infinity is fixed.
* `TauCeti.isOpen_stabilizer_qExpansionField`: the action of `Gal(L/K)` is discrete.
* `TauCeti.forall_smul_eq_iff_mem_fieldRange_qExpansionFieldMap`: Galois descent of the field.
* `TauCeti.isOpen_stabilizer_place_qExpansionField`,
  `TauCeti.isSmooth_degreeZeroClassGroup_qExpansionField`,
  `TauCeti.isSmooth_torsion_degreeZeroClassGroup_qExpansionField`: continuity of the actions on
  places, on `Cl⁰` and on its `n`-torsion.

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §7.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, VII §§1–2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.4 and III.5.
-/

public noncomputable section

open HahnSeries IntermediateField
open scoped LaurentSeries

namespace TauCeti

section Action

variable {L G : Type*} [Field L] [Monoid G] [MulSemiringAction G L] {N : ℕ}

/-- The coefficientwise action preserves the field of level `N`. -/
theorem smul_mem_qExpansionField (g : G) {f : L⸨X⸩} (hf : f ∈ qExpansionField L N) :
    g • f ∈ qExpansionField L N := by
  rw [← mapRingHom_toRingHom_apply]
  exact mapRingHom_mem_qExpansionField _ hf

/-- **The coefficientwise action on the formal `q`-expansion field** of a monoid acting on the
coefficients by field homomorphisms. -/
instance instMulSemiringActionQExpansionField : MulSemiringAction G (qExpansionField L N) :=
  have : IsInvariantSubfield G (qExpansionField L N).toSubfield := ⟨smul_mem_qExpansionField⟩
  IsInvariantSubfield.toMulSemiringAction G (qExpansionField L N).toSubfield

/-- The action on the field of level `N` is the restriction of the coefficientwise action on
Laurent series. -/
@[simp]
theorem coe_smul_qExpansionField (g : G) (f : qExpansionField L N) :
    ((g • f : qExpansionField L N) : L⸨X⸩) = g • (f : L⸨X⸩) :=
  (rfl)

/-- The action on the field of level `N` is the change of coefficients along the homomorphism given
by the action on the coefficients. So it commutes with the degeneracy embeddings `q ↦ q ^ d`, by
`TauCeti.qExpansionFieldMap_qExpansionDegeneracy`. -/
@[simp]
theorem qExpansionFieldMap_toRingHom_apply (g : G) (f : qExpansionField L N) :
    qExpansionFieldMap N (MulSemiringAction.toRingHom G L g) f = g • f :=
  Subtype.ext (by simp)

/-- The coefficientwise action is semilinear. -/
instance instSMulDistribClassQExpansionField : SMulDistribClass G L (qExpansionField L N) where
  smul_distrib_smul g c f := Subtype.ext (by
    -- The scalar action of `L` on `L⸨X⸩` is given by its algebra structure, through `C`.
    simp only [coe_smul_qExpansionField, IntermediateField.coe_smul]
    simp only [Algebra.smul_def, LaurentSeries.algebraMap_apply, C_mul_eq_smul, smul_distrib_smul])

/-- The coefficientwise action is linear over a field of coefficients that it fixes. -/
instance instSMulCommClassQExpansionField {K : Type*} [Field K] [Algebra K L]
    [SMulCommClass G K L] : SMulCommClass G K (qExpansionField L N) :=
  MulSemiringAction.smulCommClass_of_smulDistribClass K L G (qExpansionField L N)

/-- The action fixes the series with coefficients in a fixed field. -/
@[simp]
theorem smul_qExpansionFieldMap_algebraMap {K : Type*} [Field K] [Algebra K L]
    [SMulCommClass G K L] (g : G) (f : qExpansionField K N) :
    g • qExpansionFieldMap N (algebraMap K L) f = qExpansionFieldMap N (algebraMap K L) f :=
  Subtype.ext (HahnSeries.ext (funext fun n ↦ by simp))

/-- **The coefficientwise action fixes the cusp at infinity.** -/
@[simp]
theorem smul_qExpansionCuspInfty {G : Type*} [Group G] [MulSemiringAction G L] (g : G) :
    g • qExpansionCuspInfty L N = qExpansionCuspInfty L N := by
  refine Place.eq_of_integers_le fun f hf ↦ ?_
  rw [Place.mem_integers_iff_ord_nonneg, Place.ord_semilinear_smul, ord_qExpansionCuspInfty,
    coe_smul_qExpansionField, ← mapRingHom_toRingHom_apply,
    order_mapRingHom_of_injective _ (RingHom.injective _)] at hf
  exact mem_integers_qExpansionCuspInfty_iff.mpr hf

end Action

section Galois

variable (K L : Type*) [Field K] [Field L] [Algebra K L] (N : ℕ)

/-- **The Galois action on the formal `q`-expansion field** of level `N` over `L`: an element of
`Gal(L/K)` acts on the coefficients of a Laurent series. It fixes every `j(q ^ d)` and is semilinear
over `L`. -/
def qExpansionGaloisAction :
    Gal(L/K) →* (qExpansionField L N ≃ₐ[K] qExpansionField L N) :=
  MulSemiringAction.toAlgAut Gal(L/K) K (qExpansionField L N)

variable {K L N}

@[simp]
theorem qExpansionGaloisAction_apply (σ : Gal(L/K)) (f : qExpansionField L N) :
    qExpansionGaloisAction K L N σ f = σ • f :=
  (rfl)

/-- **The Galois action is semilinear** over the coefficients. -/
theorem qExpansionGaloisAction_algebraMap (σ : Gal(L/K)) (c : L) :
    qExpansionGaloisAction K L N σ (algebraMap L _ c) = algebraMap L _ (σ c) := by
  rw [qExpansionGaloisAction_apply, ← algebraMap.smul', AlgEquiv.smul_def]

/-- The Galois action is faithful. -/
theorem qExpansionGaloisAction_injective :
    Function.Injective (qExpansionGaloisAction K L N) := fun σ τ h ↦
  AlgEquiv.ext fun c ↦ (algebraMap L (qExpansionField L N)).injective <| by
    rw [← qExpansionGaloisAction_algebraMap, h, qExpansionGaloisAction_algebraMap]

/-- **The Galois action is discrete**: every element of the field has an open stabilizer for the
Krull topology. -/
theorem isOpen_stabilizer_qExpansionField [Algebra.IsIntegral K L] (f : qExpansionField L N) :
    IsOpen (MulAction.stabilizer Gal(L/K) f : Set Gal(L/K)) := by
  refine GaloisDescent.isOpen_of_adjoin_eq_top (ρ := qExpansionGaloisAction K L N)
    qExpansionGaloisAction_algebraMap ?_
    (adjoin_range_expand_tateCurveLaurent_j_eq_top L) f
  rintro _ ⟨d, rfl⟩
  convert isOpen_univ
  simp [Subtype.ext_iff]

/-- **Galois descent of the formal `q`-expansion field.** For a Galois extension `L / K`, an element
of the field of level `N` over `L` is fixed by `Gal(L/K)` exactly when it comes from the field of
level `N` over `K`. -/
theorem forall_smul_eq_iff_mem_fieldRange_qExpansionFieldMap [IsGalois K L]
    {f : qExpansionField L N} :
    (∀ σ : Gal(L/K), σ • f = f) ↔ f ∈ (qExpansionFieldMap N (algebraMap K L)).fieldRange := by
  let E : IntermediateField K (qExpansionField L N) :=
    (qExpansionFieldMap N (algebraMap K L)).fieldRange.toIntermediateField fun c ↦
      ⟨algebraMap K _ c, by
        rw [IsScalarTower.algebraMap_apply K L (qExpansionField L N), qExpansionFieldMap_algebraMap]⟩
  have hE : constantCompositum E L (qExpansionField L N) = ⊤ := by
    rw [constantCompositum_eq_top_iff_adjoin_range_eq_top]
    refine eq_top_iff.mpr ((adjoin_range_expand_tateCurveLaurent_j_eq_top (N := N) L).ge.trans
      (adjoin_le_iff.mpr ?_))
    rintro _ ⟨d, rfl⟩
    exact subset_adjoin _ _ ⟨⟨_, ⟨_, expand_tateCurveLaurent_j_mem_qExpansionField d.property⟩,
      Subtype.ext (by simp)⟩, rfl⟩
  have h := GaloisDescent.fixedField_range_eq_of_constantCompositum_eq_top
    (ρ := qExpansionGaloisAction K L N) qExpansionGaloisAction_algebraMap (E := E)
    (by rintro σ _ ⟨f, rfl⟩; simp) hE
  have hmem : f ∈ E ↔ f ∈ (qExpansionFieldMap N (algebraMap K L)).fieldRange := by
    rw [← SetLike.mem_coe, ← SetLike.mem_coe]
    exact Set.ext_iff.mp (Subfield.coe_toIntermediateField _ _) f
  rw [← hmem, ← h]
  simp [mem_fixedField_iff]

/-! ### Continuity of the actions on places and divisor classes -/

section Continuity

variable [Algebra.IsIntegral K L] (hN : N ≠ 0)
include hN

/-- **The action of `Gal(L/K)` on the places** of the field of level `N` over `L` is discrete:
every place has an open stabilizer. -/
theorem isOpen_stabilizer_place_qExpansionField (P : Place L (qExpansionField L N)) :
    IsOpen (MulAction.stabilizer Gal(L/K) P : Set Gal(L/K)) :=
  P.isOpen_stabilizer_of_forall_isOpen_stabilizer (isFunctionField_qExpansionField L hN)
    isOpen_stabilizer_qExpansionField

/-- **The action of `Gal(L/K)` on `Cl⁰`** of the field of level `N` over `L` is continuous for the
discrete topology on `Cl⁰`. -/
theorem isSmooth_degreeZeroClassGroup_qExpansionField :
    (Representation.ofDistribMulAction ℤ Gal(L/K)
      (Divisor.degreeClass (isFunctionField_qExpansionField L hN)).ker).IsSmooth :=
  Divisor.isSmooth_degreeZeroClassGroup _ isOpen_stabilizer_qExpansionField

/-- **The action of `Gal(L/K)` on the `n`-torsion of `Cl⁰`** of the field of level `N` over `L` is
continuous for the discrete topology on the torsion. -/
theorem isSmooth_torsion_degreeZeroClassGroup_qExpansionField (n : ℤ) :
    ((Representation.ofDistribMulAction ℤ Gal(L/K)
      (Divisor.degreeClass (isFunctionField_qExpansionField L hN)).ker).torsionByIdeal
        (Ideal.span {n})).IsSmooth :=
  have := isSmooth_degreeZeroClassGroup_qExpansionField (K := K) (L := L) hN
  inferInstance

end Continuity

end Galois

end TauCeti
