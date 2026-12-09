/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Laurent.Specialization
public import TauCeti.Algebra.Cluster.Seed.Positive
public import TauCeti.Algebra.Cluster.YSeed.Separation
public import TauCeti.Algebra.MvPolynomial.Laurent.Sum
public import TauCeti.RingTheory.Localization.TotalQuotient

/-!
# Positive embeddings and separation for normalized cluster seeds

A generating classical seed `s` over the group ring `ℤ[P]` induces an injective semiring
homomorphism `IsGenerating.posZeroEmbedding : PosZero P I →+* F` and an injective group
homomorphism `IsGenerating.posEmbedding : Pos P I →* Fˣ` whose image `IsGenerating.posSubgroup`
is an addition-closed subgroup of units in `F`. Under mutation of normalized seeds over `ℤ[P]`,
this image is invariant across all reachable seeds (`Reachable.posSubgroup_eq`), inducing canonical
coefficient-semifield automorphisms `Reachable.posTransitionEquiv : Pos P I ≃+* Pos P I`.

For square normalized binomial seeds, this identifies every reachable mutable coordinate with
Y-seed word transport in `Pos P K` and yields Fomin–Zelevinsky's separation formula
(`IsMutationWord.coordinate_eq_posEmbedding_principalPoint_div` and
`IsMutationWord.laurentChart_separation`), expressing every reachable variable as a ratio of an
evaluated principal coordinate over `ℤ[P]` and a denominator in `P`.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
  §§2–3, Propositions 3.9, 3.12, and Theorem 3.7.
-/

public section

noncomputable section

namespace TauCeti.Seed

open CoefficientSemifield

section PosEmbedding

variable {𝕂 P I K F : Type*} [CommMonoidWithZero 𝕂] [CoefficientSemifield P]
  [Fintype I] [DecidableEq I] {row : K ↪ I} [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]
  {c : CoefficientSystem 𝕂 (MonoidAlgebra ℤ P)} {s : Seed c row 1 F}

/-- The canonical embedding of `PosZero P I` into the ambient ring of a generating seed over
`ℤ[P]`, obtained by composing `PosZero.toFractionRing` with `equivTotalQuotient`. -/
def IsGenerating.posZeroEmbedding (hs : s.IsGenerating) : PosZero P I →+* F where
  toFun x := hs.equivTotalQuotient
    ((TotalQuotient.equivFractionRing (LaurentRing (MonoidAlgebra ℤ P) I)).symm
      (PosZero.toFractionRing P I x))
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp

/-- The positive embedding of a generating seed over `ℤ[P]` is injective. -/
theorem IsGenerating.posZeroEmbedding_injective (hs : s.IsGenerating) :
    Function.Injective hs.posZeroEmbedding :=
  fun _ _ h ↦ PosZero.toFractionRing_injective
    ((TotalQuotient.equivFractionRing _).symm.injective (hs.equivTotalQuotient.injective h))

/-- On the initial positive Laurent chart, `posZeroEmbedding` restricts to the seed's Laurent
chart on natural-coefficient polynomials. -/
@[simp]
theorem IsGenerating.posZeroEmbedding_laurentChart (hs : s.IsGenerating)
    (p : LaurentRing (MonoidAlgebra ℕ P) I) :
    hs.posZeroEmbedding (PosZero.laurentChart p) =
      s.laurentChart (LaurentRing.natCoeffMap P I p) := by
  simp [posZeroEmbedding, TotalQuotient.equivFractionRing_symm_algebraMap]

/-- `posZeroEmbedding` sends each positive variable to the corresponding coordinate of `s`. -/
@[simp]
theorem IsGenerating.posZeroEmbedding_X (hs : s.IsGenerating) (i : I) :
    hs.posZeroEmbedding (PosZero.X (P := P) i) = (s.chart.monomial (Finsupp.single i 1) : F) := by
  rw [← PosZero.laurentChart_X, hs.posZeroEmbedding_laurentChart, LaurentRing.natCoeffMap_X,
    laurentChart_X]

/-- `posZeroEmbedding` sends each formal coefficient unit to the corresponding group-ring
element in `F`. -/
@[simp]
theorem IsGenerating.posZeroEmbedding_coefficient (hs : s.IsGenerating) (p : P) :
    hs.posZeroEmbedding (PosZero.coefficient I p) =
      algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P p) := by
  simp only [posZeroEmbedding, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PosZero.toFractionRing_coefficient,
    IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) I)
      (FractionRing (LaurentRing (MonoidAlgebra ℤ P) I)),
    TotalQuotient.equivFractionRing_symm_algebraMap, IsGenerating.equivTotalQuotient_algebraMap,
    AlgHom.commutes]

/-- The group embedding `Pos P I →* Fˣ` induced by `posZeroEmbedding`. -/
def IsGenerating.posEmbedding (hs : s.IsGenerating) : Pos P I →* Fˣ :=
  Units.map hs.posZeroEmbedding.toMonoidHom

/-- The unit-level positive embedding is injective. -/
theorem IsGenerating.posEmbedding_injective (hs : s.IsGenerating) :
    Function.Injective hs.posEmbedding :=
  Units.map_injective hs.posZeroEmbedding_injective

@[simp]
theorem IsGenerating.val_posEmbedding (hs : s.IsGenerating) (a : Pos P I) :
    (hs.posEmbedding a : F) = hs.posZeroEmbedding a :=
  (rfl)

@[simp]
theorem IsGenerating.posEmbedding_X (hs : s.IsGenerating) (i : I) :
    hs.posEmbedding (PosZero.X i) = s.chart.monomial (Finsupp.single i 1) :=
  Units.ext (hs.posZeroEmbedding_X i)

@[simp]
theorem IsGenerating.posEmbedding_coefficient (hs : s.IsGenerating) (p : P) :
    hs.posEmbedding (PosZero.coefficient I p) =
      Units.map (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom
        ((MonoidAlgebra.of ℤ P).toHomUnits p) :=
  Units.ext (hs.posZeroEmbedding_coefficient p)

/-- The unit-level positive embedding sends auxiliary addition in `Pos P I` to ambient
addition in `F`. -/
theorem IsGenerating.val_posEmbedding_add (hs : s.IsGenerating) (a b : Pos P I) :
    (hs.posEmbedding (a + b) : F) = (hs.posEmbedding a : F) + (hs.posEmbedding b : F) := by
  rw [hs.val_posEmbedding, Units.val_add_of_subsingleton_addUnits, map_add,
    hs.val_posEmbedding, hs.val_posEmbedding]

/-- The image subgroup `χ_s(Pos(P, I)) ≤ Fˣ`. -/
def IsGenerating.posSubgroup (hs : s.IsGenerating) : Subgroup Fˣ :=
  hs.posEmbedding.range

@[simp]
theorem IsGenerating.mem_posSubgroup_iff (hs : s.IsGenerating) {u : Fˣ} :
    u ∈ hs.posSubgroup ↔ ∃ a : Pos P I, hs.posEmbedding a = u :=
  (Iff.rfl)

/-- The positive image subgroup is closed under ambient addition in `F`. -/
instance IsGenerating.isAddClosed_posSubgroup (hs : s.IsGenerating) :
    hs.posSubgroup.IsAddClosed where
  exists_add := by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    exact ⟨⟨hs.posEmbedding (a + b), a + b, rfl⟩, hs.val_posEmbedding_add a b⟩

/-- The coefficient-semifield isomorphism between `Pos P I` and its realized image subgroup
`hs.posSubgroup`. -/
def IsGenerating.posEquivPosSubgroup (hs : s.IsGenerating) : Pos P I ≃+* hs.posSubgroup :=
  let e : Pos P I ≃* hs.posSubgroup :=
    MulEquiv.ofBijective (hs.posEmbedding.rangeRestrict)
      ⟨fun _ _ h ↦ hs.posEmbedding_injective (congrArg Subtype.val h),
        hs.posEmbedding.rangeRestrict_surjective⟩
  { e with
    map_add' := fun a b ↦ Subtype.ext <| Units.ext <| by
      have he (x : Pos P I) : ((e.toFun x : hs.posSubgroup) : Fˣ) = hs.posEmbedding x := rfl
      rw [Subgroup.val_add, he, he, he]
      exact hs.val_posEmbedding_add a b }

@[simp]
theorem IsGenerating.coe_posEquivPosSubgroup (hs : s.IsGenerating) (a : Pos P I) :
    ((hs.posEquivPosSubgroup a : hs.posSubgroup) : Fˣ) = hs.posEmbedding a :=
  (rfl)

theorem IsGenerating.val_posEquivPosSubgroup (hs : s.IsGenerating) (a : Pos P I) :
    (((hs.posEquivPosSubgroup a : hs.posSubgroup) : Fˣ) : F) = hs.posZeroEmbedding a :=
  (rfl)

@[simp]
theorem IsGenerating.posEquivPosSubgroup_symm_posEmbedding (hs : s.IsGenerating) (a : Pos P I) :
    hs.posEquivPosSubgroup.symm ⟨hs.posEmbedding a, hs.mem_posSubgroup_iff.mpr ⟨a, rfl⟩⟩ = a := by
  apply hs.posEquivPosSubgroup.injective
  rw [RingEquiv.apply_symm_apply]
  rfl

end PosEmbedding

section Invariance

variable {P I K F : Type*} [CoefficientSemifield P] [Fintype I] [DecidableEq I] {row : K ↪ I}
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

omit [Fintype I] [DecidableEq I] in
private theorem isNormalized_cNat_of_cInt {d : ExchangeData (WithZero P) row}
    (hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits)) :
    d.IsNormalized (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits) :=
  ExchangeData.isNormalized_iff.mpr fun k ↦ by
    simpa [CoefficientSystem.ofCoefficientSemifield] using hd.apply k

private theorem posZeroEmbedding_toScalar
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (x : WithZero P) :
    hs.posZeroEmbedding (algebraMap (MonoidAlgebra ℕ P) (PosZero P I)
        ((CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits).toScalar x)) =
      algebraMap (MonoidAlgebra ℤ P) F
        ((CoefficientSystem.ofCoefficientSemifield
          (MonoidAlgebra.of ℤ P).toHomUnits).toScalar x) := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [CoefficientSystem.ofCoefficientSemifield]
  | coe p =>
    simp only [CoefficientSystem.ofCoefficientSemifield,
      CoefficientSystem.ofSemifield_toScalar, WithZero.lift'_coe, MonoidHom.coe_comp,
      Function.comp_apply, Units.coeHom_apply, MonoidHom.coe_toHomUnits]
    rw [← PosZero.val_coefficient, hs.posZeroEmbedding_coefficient]

/-- The positive embedding carries the exchange element of the corresponding initial positive
seed to `s.exchangeElement k`. -/
theorem IsGenerating.posZeroEmbedding_exchangeElement_positive
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating)
    (hd : s.state.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits))
    (k : K) :
    hs.posZeroEmbedding ((positive s.state hd).exchangeElement k) = s.exchangeElement k := by
  simp only [exchangeElement_def, positive_state, map_sum, Algebra.smul_def, map_mul,
    val_positive_chart_monomial, IsGenerating.posZeroEmbedding_laurentChart,
    LaurentRing.natCoeffMap_single, map_one, laurentChart_single, one_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [posZeroEmbedding_toScalar hs]

/-- Every exchange element of a generating normalized seed over `ℤ[P]` is a unit of `F`. -/
theorem IsGenerating.isUnit_exchangeElement_ofCoefficientSemifield
    {s : Seed (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (k : K) : IsUnit (s.exchangeElement k) := by
  have hd := isNormalized_cNat_of_cInt s.isNormalized
  rw [← hs.posZeroEmbedding_exchangeElement_positive hd k]
  exact ((positive s.state hd).isUnit_exchangeElement_of_subsingleton_addUnits k).map
    hs.posZeroEmbedding

/-- Generating normalized seeds over `ℤ[P]` form a total class. -/
theorem isTotal_isGenerating_ofCoefficientSemifield [DecidableEq K] :
    IsTotal {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F | s.IsGenerating} where
  isUnit_exchangeElement {_} hs k := IsGenerating.isUnit_exchangeElement_ofCoefficientSemifield hs k
  mem_of_isMutation {_ _ _} hs h := IsMutation.isGenerating h hs

variable [DecidableEq K]

/-- A single mutation of a generating seed over `ℤ[P]` factors its positive embedding through
the polynomial total-quotient equivalence of the mutated positive seed. -/
theorem IsMutation.posZeroEmbedding_comp_positive
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    {k : K} (h : s.IsMutation k t) (hs : s.IsGenerating)
    (hd : s.state.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits)) :
    hs.posZeroEmbedding.comp
        ((((positive s.state hd).isMutation_mutation k
          ((positive s.state hd).isUnit_exchangeElement_of_subsingleton_addUnits k)).isGenerating
            (isGenerating_positive _ _)).equivPolynomialTotalQuotient :
          PosZero P I →+* PosZero P I) =
      (h.isGenerating hs).posZeroEmbedding := by
  let sPos := positive s.state hd
  have hsPos := sPos.isMutation_mutation k (sPos.isUnit_exchangeElement_of_subsingleton_addUnits k)
  have htPos := hsPos.isGenerating (isGenerating_positive _ _)
  apply PosZero.hom_ext
  · intro p
    rw [RingHom.comp_apply, RingHom.coe_coe, PosZero.val_coefficient,
      IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
        (PosZero P I),
      htPos.equivPolynomialTotalQuotient_algebraMap, AlgHom.commutes, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
        (PosZero P I),
      ← PosZero.val_coefficient, hs.posZeroEmbedding_coefficient,
      (h.isGenerating hs).posZeroEmbedding_coefficient]
  · intro i
    rw [RingHom.comp_apply, RingHom.coe_coe, (h.isGenerating hs).posZeroEmbedding_X]
    conv_lhs =>
      rw [PosZero.val_X, ← TotalQuotient.val_polynomialX,
        htPos.equivPolynomialTotalQuotient_polynomialX]
    by_cases hi : i = row k
    · subst hi
      rw [hsPos.coordinate_eq, hs.posZeroEmbedding_exchangeElement_positive hd, h.coordinate_eq]
    · rw [hsPos.coordinate_eq_of_ne i hi, positive_chart_monomial_single, hs.posZeroEmbedding_X,
        h.coordinate_eq_of_ne i hi]

/-- Mutating a generating seed over `ℤ[P]` preserves the semiring image of `PosZero P I`. -/
theorem IsMutation.posZeroEmbedding_rangeS_eq
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    {k : K} (h : s.IsMutation k t) (hs : s.IsGenerating) :
    hs.posZeroEmbedding.rangeS = (h.isGenerating hs).posZeroEmbedding.rangeS := by
  have hd := isNormalized_cNat_of_cInt s.isNormalized
  let sPos := positive s.state hd
  have hsPos := sPos.isMutation_mutation k (sPos.isUnit_exchangeElement_of_subsingleton_addUnits k)
  let htPos := hsPos.isGenerating (isGenerating_positive _ _)
  have hcomp : hs.posZeroEmbedding.comp
      (htPos.equivPolynomialTotalQuotient : PosZero P I →+* PosZero P I) =
      (h.isGenerating hs).posZeroEmbedding :=
    h.posZeroEmbedding_comp_positive hs hd
  rw [← hcomp]
  ext x
  simp only [RingHom.mem_rangeS, RingHom.comp_apply, RingHom.coe_coe]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨htPos.equivPolynomialTotalQuotient.symm a, by
      simpa only [AlgEquiv.apply_symm_apply] using ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨htPos.equivPolynomialTotalQuotient a, ha⟩⟩

/-- Mutating a generating seed over `ℤ[P]` preserves the unit subgroup `χ_s(Pos(P, I))`. -/
theorem IsMutation.posSubgroup_eq
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    {k : K} (h : s.IsMutation k t) (hs : s.IsGenerating) :
    hs.posSubgroup = (h.isGenerating hs).posSubgroup := by
  have hd := isNormalized_cNat_of_cInt s.isNormalized
  let sPos := positive s.state hd
  have hsPos := sPos.isMutation_mutation k (sPos.isUnit_exchangeElement_of_subsingleton_addUnits k)
  let htPos := hsPos.isGenerating (isGenerating_positive _ _)
  let e : Pos P I ≃* Pos P I :=
    Units.mapEquiv (htPos.equivPolynomialTotalQuotient : PosZero P I ≃+* PosZero P I).toMulEquiv
  have he (x : Pos P I) :
      ((e x : Pos P I) : PosZero P I) = htPos.equivPolynomialTotalQuotient x := rfl
  have heSymm (x : Pos P I) :
      ((e.symm x : Pos P I) : PosZero P I) = htPos.equivPolynomialTotalQuotient.symm x := rfl
  have hcomp (x : PosZero P I) :
      hs.posZeroEmbedding (htPos.equivPolynomialTotalQuotient x) =
        (h.isGenerating hs).posZeroEmbedding x :=
    RingHom.congr_fun (h.posZeroEmbedding_comp_positive hs hd) x
  ext u
  simp only [IsGenerating.mem_posSubgroup_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨e.symm a, Units.ext ?_⟩
    rw [IsGenerating.val_posEmbedding, heSymm, ← hcomp, AlgEquiv.apply_symm_apply]
    exact congrArg Units.val ha
  · rintro ⟨a, ha⟩
    refine ⟨e a, Units.ext ?_⟩
    rw [IsGenerating.val_posEmbedding, he, hcomp]
    exact congrArg Units.val ha

/-- Every seed reachable from a generating seed over `ℤ[P]` has the same `PosZero` image. -/
theorem Reachable.posZeroEmbedding_rangeS_eq
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (h : s.Reachable t) (hs : s.IsGenerating) :
    hs.posZeroEmbedding.rangeS = (h.isGenerating hs).posZeroEmbedding.rangeS := by
  suffices H : ∀ (ht : t.IsGenerating),
      hs.posZeroEmbedding.rangeS = ht.posZeroEmbedding.rangeS from
    H (h.isGenerating hs)
  exact h.induction_on (fun _ ↦ rfl) fun _ _ _ ha hab ih _ ↦
    (ih (ha.isGenerating hs)).trans (hab.posZeroEmbedding_rangeS_eq (ha.isGenerating hs))

/-- **Invariance of `χ_s(Pos(P, I))`** (L7a): every seed reachable from a generating seed over
`ℤ[P]` induces the same addition-closed subgroup of `Fˣ`. -/
theorem Reachable.posSubgroup_eq
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (h : s.Reachable t) (hs : s.IsGenerating) :
    hs.posSubgroup = (h.isGenerating hs).posSubgroup := by
  suffices H : ∀ (ht : t.IsGenerating), hs.posSubgroup = ht.posSubgroup from
    H (h.isGenerating hs)
  exact h.induction_on (fun _ ↦ rfl) fun _ _ _ ha hab ih _ ↦
    (ih (ha.isGenerating hs)).trans (hab.posSubgroup_eq (ha.isGenerating hs))

private def equivRangeS {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (hf : Function.Injective f) : A ≃+* f.rangeS :=
  RingEquiv.ofBijective f.rangeSRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeSRestrict_surjective⟩

private theorem equivRangeS_apply {A B : Type*} [Semiring A] [Semiring B] (f : A →+* B)
    (hf : Function.Injective f) (a : A) : (equivRangeS f hf a : B) = f a :=
  (rfl)

/-- The canonical semiring transition automorphism `PosZero P I ≃+* PosZero P I` identifying
the positive embedding at `t` with that at `s`. -/
def Reachable.posZeroTransitionEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) : PosZero P I ≃+* PosZero P I :=
  (equivRangeS (h.isGenerating hs).posZeroEmbedding
      (h.isGenerating hs).posZeroEmbedding_injective).trans
    ((RingEquiv.subsemiringCongr (h.posZeroEmbedding_rangeS_eq hs).symm).trans
      (equivRangeS hs.posZeroEmbedding hs.posZeroEmbedding_injective).symm)

@[simp]
theorem Reachable.posZeroEmbedding_posZeroTransitionEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) (a : PosZero P I) :
    hs.posZeroEmbedding (h.posZeroTransitionEquiv hs a) =
      (h.isGenerating hs).posZeroEmbedding a := by
  have he (y : hs.posZeroEmbedding.rangeS) :
      hs.posZeroEmbedding
          ((equivRangeS hs.posZeroEmbedding hs.posZeroEmbedding_injective).symm y) =
        y := by
    have hy := congrArg Subtype.val
      ((equivRangeS hs.posZeroEmbedding hs.posZeroEmbedding_injective).apply_symm_apply y)
    rwa [equivRangeS_apply] at hy
  rw [posZeroTransitionEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply, he]
  exact equivRangeS_apply (h.isGenerating hs).posZeroEmbedding
    (h.isGenerating hs).posZeroEmbedding_injective a

theorem Reachable.posZeroTransitionEquiv_unique
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) (e : PosZero P I ≃+* PosZero P I)
    (he : ∀ a, hs.posZeroEmbedding (e a) = (h.isGenerating hs).posZeroEmbedding a) :
    e = h.posZeroTransitionEquiv hs := by
  ext a
  exact hs.posZeroEmbedding_injective
    ((he a).trans (h.posZeroEmbedding_posZeroTransitionEquiv hs a).symm)

@[simp]
theorem Reachable.posZeroTransitionEquiv_refl
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) :
    (Reachable.refl s).posZeroTransitionEquiv hs = RingEquiv.refl _ :=
  ((Reachable.refl s).posZeroTransitionEquiv_unique hs (RingEquiv.refl _) fun _ ↦ rfl).symm

theorem Reachable.posZeroTransitionEquiv_trans
    {s t v : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h₁ : s.Reachable t) (h₂ : t.Reachable v) :
    (h₁.trans h₂).posZeroTransitionEquiv hs =
      (h₂.posZeroTransitionEquiv (h₁.isGenerating hs)).trans (h₁.posZeroTransitionEquiv hs) := by
  symm
  refine (h₁.trans h₂).posZeroTransitionEquiv_unique hs _ fun a ↦ ?_
  simp

theorem Reachable.posZeroTransitionEquiv_symm
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) :
    (h.posZeroTransitionEquiv hs).symm = h.symm.posZeroTransitionEquiv (h.isGenerating hs) := by
  refine h.symm.posZeroTransitionEquiv_unique (h.isGenerating hs) _ fun a ↦ ?_
  rw [← h.posZeroEmbedding_posZeroTransitionEquiv hs, RingEquiv.apply_symm_apply]

/-- The canonical coefficient-semifield automorphism `Pos P I ≃+* Pos P I` induced by
chart transition between reachable generating seeds over `ℤ[P]`. -/
def Reachable.posTransitionEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) : Pos P I ≃+* Pos P I :=
  { Units.mapEquiv (h.posZeroTransitionEquiv hs).toMulEquiv with
    map_add' := fun a b ↦ Units.ext <| by
      simp [Units.val_add_of_subsingleton_addUnits] }

@[simp]
theorem Reachable.coe_posTransitionEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) (a : Pos P I) :
    (h.posTransitionEquiv hs a : PosZero P I) = h.posZeroTransitionEquiv hs a :=
  (rfl)

@[simp]
theorem Reachable.posEmbedding_posTransitionEquiv
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) (a : Pos P I) :
    hs.posEmbedding (h.posTransitionEquiv hs a) = (h.isGenerating hs).posEmbedding a :=
  Units.ext (h.posZeroEmbedding_posZeroTransitionEquiv hs a)

theorem Reachable.posTransitionEquiv_unique
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) (e : Pos P I ≃+* Pos P I)
    (he : ∀ a, hs.posEmbedding (e a) = (h.isGenerating hs).posEmbedding a) :
    e = h.posTransitionEquiv hs := by
  apply RingEquiv.ext
  intro a
  exact hs.posEmbedding_injective ((he a).trans (h.posEmbedding_posTransitionEquiv hs a).symm)

@[simp]
theorem Reachable.posTransitionEquiv_refl
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) :
    (Reachable.refl s).posTransitionEquiv hs = RingEquiv.refl _ :=
  ((Reachable.refl s).posTransitionEquiv_unique hs (RingEquiv.refl _) fun _ ↦ rfl).symm

theorem Reachable.posTransitionEquiv_trans
    {s t v : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h₁ : s.Reachable t) (h₂ : t.Reachable v) :
    (h₁.trans h₂).posTransitionEquiv hs =
      (h₂.posTransitionEquiv (h₁.isGenerating hs)).trans (h₁.posTransitionEquiv hs) := by
  symm
  refine (h₁.trans h₂).posTransitionEquiv_unique hs _ fun a ↦ ?_
  simp

theorem Reachable.posTransitionEquiv_symm
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) :
    (h.posTransitionEquiv hs).symm = h.symm.posTransitionEquiv (h.isGenerating hs) := by
  refine h.symm.posTransitionEquiv_unique (h.isGenerating hs) _ fun a ↦ ?_
  rw [← h.posEmbedding_posTransitionEquiv hs, RingEquiv.apply_symm_apply]

@[simp]
theorem Reachable.posTransitionEquiv_coefficient
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (h : s.Reachable t) (p : P) :
    h.posTransitionEquiv hs (PosZero.coefficient I p) = PosZero.coefficient I p :=
  hs.posEmbedding_injective (by simp)

omit [DecidableEq K] in
private theorem IsGenerating.posZeroEmbedding_chart_monomial
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    (hs : s.IsGenerating) (a : I →₀ ℤ) :
    hs.posZeroEmbedding (PosZero.laurentChart (AddMonoidAlgebra.single a 1)) =
      (s.chart.monomial a : F) := by
  rw [hs.posZeroEmbedding_laurentChart, LaurentRing.natCoeffMap_single, map_one,
    laurentChart_single, one_smul]

omit [DecidableEq K] in
private theorem equivPolynomialTotalQuotient_posZeroLaurentChart
    {sPos : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℕ P).toHomUnits) row 1 (PosZero P I)}
    (hsPos : sPos.IsGenerating) (q : LaurentRing (MonoidAlgebra ℕ P) I) :
    hsPos.equivPolynomialTotalQuotient (PosZero.laurentChart q) = sPos.laurentChart q := by
  let f : LaurentRing (MonoidAlgebra ℕ P) I →ₐ[MonoidAlgebra ℕ P] PosZero P I :=
    { (hsPos.equivPolynomialTotalQuotient : PosZero P I →+* PosZero P I).comp
        PosZero.laurentChart.toRingHom with
      commutes' := fun c ↦ by
        dsimp only [RingHom.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [PosZero.laurentChart.commutes, IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P)
            (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I),
          hsPos.equivPolynomialTotalQuotient_algebraMap, AlgHom.commutes, AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P)
          (MvPolynomial I (MonoidAlgebra ℕ P)) (PosZero P I) c).symm }
  exact AlgHom.congr_fun (LaurentRing.algHom_ext (f := f) (g := sPos.laurentChart) fun i ↦ by
    simp only [AlgHom.coe_mk, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PosZero.laurentChart_X, PosZero.val_X, ← TotalQuotient.val_polynomialX,
      hsPos.equivPolynomialTotalQuotient_polynomialX, laurentChart_X, f]) q

omit [Fintype I] in
private theorem mutation_cNat_eq_cInt (d : ExchangeData (WithZero P) row) (k : K) :
    d.mutation (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits) k =
      d.mutation
        (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) k := by
  refine ExchangeData.ext (by simp) (funext fun j ↦ ?_)
  by_cases hj : j = k
  · subst hj; simp
  · refine ExchangePolynomial.ext (by simp) fun l _ ↦ ?_
    rw [ExchangeData.mutation_polynomial, ExchangeData.mutation_polynomial,
      CoefficientSystem.ofCoefficientSemifield,
      ExchangeData.coeff_mutatedPolynomial_ofSemifield_of_ne _ _ hj,
      ExchangeData.coeff_mutatedPolynomial_ofSemifield_of_ne _ _ hj]

private theorem posZeroEmbedding_comp_step
    {s₀ s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    {sPos tPos : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℕ P).toHomUnits) row 1 (PosZero P I)}
    (hs₀ : s₀.IsGenerating) (hs : s.IsGenerating) (hsPos : sPos.IsGenerating)
    (hstate : sPos.state = s.state)
    (hcomp : hs₀.posZeroEmbedding.comp
        (hsPos.equivPolynomialTotalQuotient : PosZero P I →+* PosZero P I) =
      hs.posZeroEmbedding)
    {k : K} (hst : s.IsMutation k t) (hstPos : sPos.IsMutation k tPos) :
    hs₀.posZeroEmbedding.comp
        ((hstPos.isGenerating hsPos).equivPolynomialTotalQuotient : PosZero P I →+* PosZero P I) =
      (hst.isGenerating hs).posZeroEmbedding ∧ tPos.state = t.state := by
  refine ⟨?_, ?_⟩
  · have htPos := hstPos.isGenerating hsPos
    have hcomp' (x : PosZero P I) :
        hs₀.posZeroEmbedding (hsPos.equivPolynomialTotalQuotient x) = hs.posZeroEmbedding x :=
      RingHom.congr_fun hcomp x
    have hmonomial (a : I →₀ ℤ) :
        hs₀.posZeroEmbedding (sPos.chart.monomial a : PosZero P I) =
          (s.chart.monomial a : F) := by
      rw [← one_smul (MonoidAlgebra ℕ P) (sPos.chart.monomial a : PosZero P I),
        ← laurentChart_single, ← equivPolynomialTotalQuotient_posZeroLaurentChart hsPos, hcomp',
        hs.posZeroEmbedding_chart_monomial a]
    apply PosZero.hom_ext
    · intro p
      rw [RingHom.comp_apply, RingHom.coe_coe, PosZero.val_coefficient,
        IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
          (PosZero P I),
        htPos.equivPolynomialTotalQuotient_algebraMap, AlgHom.commutes, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
          (PosZero P I),
        ← PosZero.val_coefficient, hs₀.posZeroEmbedding_coefficient,
        (hst.isGenerating hs).posZeroEmbedding_coefficient]
    · intro i
      rw [RingHom.comp_apply, RingHom.coe_coe, (hst.isGenerating hs).posZeroEmbedding_X]
      conv_lhs =>
        rw [PosZero.val_X, ← TotalQuotient.val_polynomialX,
          htPos.equivPolynomialTotalQuotient_polynomialX]
      by_cases hi : i = row k
      · subst hi
        rw [hstPos.coordinate_eq, hst.coordinate_eq, exchangeElement_def, exchangeElement_def,
          map_sum, hstate]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Algebra.smul_def, map_mul]
        rw [posZeroEmbedding_toScalar hs₀, hmonomial]
      · rw [hstPos.coordinate_eq_of_ne i hi, hmonomial, hst.coordinate_eq_of_ne i hi]
  · rw [hstPos.state_eq, hst.state_eq, hstate, mutation_cNat_eq_cInt]

private theorem IsGenerating.posZeroEmbedding_posEmbedding_comp
    {s₀ t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    {w : List K} (h : s₀.IsMutationWord w t) (hs₀ : s₀.IsGenerating)
    (hd : s₀.state.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits))
    {tPos : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℕ P).toHomUnits) row 1 (PosZero P I)}
    (hPos : (positive s₀.state hd).IsMutationWord w tPos) :
    (h.isGenerating hs₀).posZeroEmbedding =
      hs₀.posZeroEmbedding.comp
        ((hPos.isGenerating (isGenerating_positive _ _)).equivPolynomialTotalQuotient :
          PosZero P I →+* PosZero P I) ∧
      tPos.state = t.state := by
  induction w using List.reverseRecOn generalizing t tPos with
  | nil =>
    cases h
    cases hPos
    refine ⟨?_, positive_state _ _⟩
    apply PosZero.hom_ext
    · intro p
      simp only [RingHom.comp_apply, RingHom.coe_coe, PosZero.val_coefficient]
      rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
          (PosZero P I),
        (isGenerating_positive _ _).equivPolynomialTotalQuotient_algebraMap, AlgHom.commutes,
        AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply (MonoidAlgebra ℕ P) (MvPolynomial I (MonoidAlgebra ℕ P))
          (PosZero P I),
        ← PosZero.val_coefficient]
    · intro i
      rw [RingHom.comp_apply, RingHom.coe_coe]
      conv_rhs =>
        rw [PosZero.val_X, ← TotalQuotient.val_polynomialX,
          (isGenerating_positive _ _).equivPolynomialTotalQuotient_polynomialX,
          positive_chart_monomial_single]
  | append_singleton w k ih =>
    rw [isMutationWord_append_iff] at h hPos
    obtain ⟨v, hsv, hvk⟩ := h
    obtain ⟨vPos, hsvPos, hvkPos⟩ := hPos
    rw [isMutationWord_singleton_iff] at hvk hvkPos
    obtain ⟨hcomp, hvstate⟩ := ih hsv hsvPos
    have hstep := posZeroEmbedding_comp_step hs₀ (hsv.isGenerating hs₀)
      (hsvPos.isGenerating (isGenerating_positive _ _)) hvstate hcomp.symm hvk hvkPos
    exact ⟨hstep.1.symm, hstep.2⟩

/-- Along any admitted mutation word, the positive transition equivalence agrees with the
polynomial total-quotient equivalence of the corresponding positive seed in `PosZero P I`. -/
theorem IsMutationWord.posZeroTransitionEquiv_eq_equivPolynomialTotalQuotient
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) row 1 F}
    {w : List K} (h : s.IsMutationWord w t) (hs : s.IsGenerating)
    (hd : s.state.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits))
    {tPos : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℕ P).toHomUnits) row 1 (PosZero P I)}
    (hPos : (positive s.state hd).IsMutationWord w tPos) :
    h.reachable.posZeroTransitionEquiv hs =
      (hPos.isGenerating
        (isGenerating_positive _ _)).equivPolynomialTotalQuotient.toRingEquiv := by
  refine (h.reachable.posZeroTransitionEquiv_unique hs
    ((hPos.isGenerating (isGenerating_positive _ _)).equivPolynomialTotalQuotient :
      PosZero P I ≃+* PosZero P I)
    fun a ↦ ?_).symm
  simpa only [AlgEquiv.coe_toRingEquiv, RingHom.comp_apply, RingHom.coe_coe] using
    (RingHom.congr_fun (hs.posZeroEmbedding_posEmbedding_comp h hd hPos).1 a).symm

end Invariance

section Separation

variable {P K F : Type*} [CoefficientSemifield P] [Fintype K] [DecidableEq K]
  [CommRing F] [Algebra (MonoidAlgebra ℤ P) F]

private theorem isMutationWord_positive_exists
    (d : ExchangeData (WithZero P) (Function.Embedding.refl K))
    (hd : d.IsNormalized
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℕ P).toHomUnits))
    (w : List K) :
    ∃ tPos, (positive d hd).IsMutationWord w tPos :=
  ⟨(isTotal_univ_of_subsingleton_addUnits.mutationWord ⟨positive d hd, Set.mem_univ _⟩ w).val,
    isTotal_univ_of_subsingleton_addUnits.isMutationWord_mutationWord
      ⟨positive d hd, Set.mem_univ _⟩ w⟩

/-- For a generating normalized binomial seed over `ℤ[P]`, the positive transition along a word
sends `PosZero.X j` to the corresponding Y-seed coordinate transport in `Pos P K`. -/
theorem IsMutationWord.posTransitionEquiv_X
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    h.reachable.posTransitionEquiv hs (PosZero.X j) =
      (YSeed.mk y B).pointMutationWordEquiv (Q := Pos P K)
        (PosZero.coefficient K) w PosZero.X j := by
  obtain ⟨tPos, htPos⟩ := isMutationWord_positive_exists
    (ExchangeData.ofNormalizedBinomials B y)
    (ExchangeData.isNormalized_ofNormalizedBinomials _ _ _) w
  have hd := isNormalized_cNat_of_cInt s.isNormalized
  have hPos : (positive s.state hd).IsMutationWord w tPos := by
    simpa only [hstate] using htPos
  apply Units.ext
  rw [Reachable.coe_posTransitionEquiv,
    h.posZeroTransitionEquiv_eq_equivPolynomialTotalQuotient hs hd hPos, AlgEquiv.coe_toRingEquiv,
    PosZero.val_X, ← TotalQuotient.val_polynomialX,
    (hPos.isGenerating (isGenerating_positive _ _)).equivPolynomialTotalQuotient_polynomialX,
    positive_coordinate_eq_pointMutationWordEquiv (YSeed.mk y B) htPos j]

/-- For a generating normalized binomial seed over `ℤ[P]`, the cluster coordinates reached along
a mutation word equal the positive embedding of Y-seed word transport. -/
theorem IsMutationWord.coordinate_eq_posEmbedding_pointMutationWordEquiv
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    t.chart.monomial (Finsupp.single j 1) =
      hs.posEmbedding ((YSeed.mk y B).pointMutationWordEquiv (Q := Pos P K)
        (PosZero.coefficient K) w PosZero.X j) := by
  rw [← h.posTransitionEquiv_X hs hstate j, h.reachable.posEmbedding_posTransitionEquiv hs,
    (h.isGenerating hs).posEmbedding_X]

/-- Evaluating in a coefficient semifield `Q` along the positive transition automorphism equals
evaluating at the transported variables. -/
theorem IsMutationWord.posEval_comp_posTransitionEquiv
    {Q : Type*} [CoefficientSemifield Q]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (φ : P →* Q) (x : K → Q) :
    (Pos.eval φ x).comp (h.reachable.posTransitionEquiv hs).toCoefficientSemifieldHom =
      Pos.eval φ ((YSeed.mk y B).pointMutationWordEquiv φ w x) := by
  apply Pos.hom_ext
  · intro p
    simp
  · intro j
    have h₁ : ((Pos.eval φ x).toMonoidHom.comp (PosZero.coefficient K : P →* Pos P K)) = φ := by
      ext p
      simp
    have h₂ : (Pos.eval φ x) ∘ (PosZero.X : K → Pos P K) = x := by
      funext i
      simp
    rw [CoefficientSemifieldHom.comp_apply, RingEquiv.coe_toCoefficientSemifieldHom,
      h.posTransitionEquiv_X hs hstate j, ← Function.comp_apply (f := Pos.eval φ x),
      YSeed.map_pointMutationWordEquiv, Pos.eval_X, h₁, h₂]

theorem IsMutationWord.posEval_posTransitionEquiv_X
    {Q : Type*} [CoefficientSemifield Q]
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (φ : P →* Q) (x : K → Q) (j : K) :
    Pos.eval φ x (h.reachable.posTransitionEquiv hs (PosZero.X j)) =
      (YSeed.mk y B).pointMutationWordEquiv φ w x j := by
  have hc := DFunLike.congr_fun
    (h.posEval_comp_posTransitionEquiv hs hstate φ x) (PosZero.X j)
  simpa using hc

/-- The realized hat Y-seed associated to a generating normalized binomial seed `s`, living in
the coefficient semifield `hs.posSubgroup`. -/
noncomputable def IsGenerating.hatYSeed
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (B : ExchangeMatrix (Function.Embedding.refl K)) (y : K → P) :
    YSeed K hs.posSubgroup :=
  (YSeed.mk y B).hat
    { toFun := fun p ↦ hs.posEquivPosSubgroup (PosZero.coefficient K p)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
    (fun j ↦ hs.posEquivPosSubgroup (PosZero.X j))

/-- The ambient unit in `Fˣ` of a mutated coefficient of `hs.hatYSeed B y` is the hatted
Y-coefficient formed from the mutated Y-seed coefficients and the mutated cluster coordinates. -/
theorem IsMutationWord.coe_hatYSeed_mutationWord_coefficient
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    (((hs.hatYSeed B y).mutationWord w).coefficient j : Fˣ) =
      Units.map (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (((YSeed.mk y B).mutationWord w).coefficient j)) *
        ∏ i, t.chart.monomial (Finsupp.single i 1) ^
          ((YSeed.mk y B).mutationWord w).exchangeMatrix.matrix i j := by
  let φ : P →* hs.posSubgroup :=
    { toFun := fun p ↦ hs.posEquivPosSubgroup (PosZero.coefficient K p)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  let g : CoefficientSemifieldHom (Pos P K) hs.posSubgroup :=
    { toFun := fun a ↦ hs.posEquivPosSubgroup a
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ by simp }
  let x : K → hs.posSubgroup := fun i ↦ hs.posEquivPosSubgroup (PosZero.X i)
  have hhat : (hs.hatYSeed B y).mutationWord w =
      ((YSeed.mk y B).mutationWord w).hat φ ((YSeed.mk y B).pointMutationWordEquiv φ w x) :=
    ((YSeed.mk y B).hat_mutationWord φ x w).symm
  have hpoint (i : K) : ((YSeed.mk y B).pointMutationWordEquiv φ w x i : Fˣ) =
      t.chart.monomial (Finsupp.single i 1) := by
    have hmap := congrFun (YSeed.map_pointMutationWordEquiv (YSeed.mk y B)
      (PosZero.coefficient K : P →* Pos P K) g w PosZero.X) i
    have hφ : g.toMonoidHom.comp (PosZero.coefficient K : P →* Pos P K) = φ := by
      ext p
      simp [g, φ]
    rw [hφ] at hmap
    simpa only [Function.comp_def, g, x, RingHom.coe_coe, CoefficientSemifieldHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, IsGenerating.coe_posEquivPosSubgroup,
      h.coordinate_eq_posEmbedding_pointMutationWordEquiv hs hstate i] using
      congrArg (Subtype.val : hs.posSubgroup → Fˣ) hmap.symm
  rw [hhat, YSeed.hat_coefficient, ← Subgroup.coe_subtype, map_mul, map_prod]
  simp only [map_zpow, Subgroup.coe_subtype, φ, MonoidHom.coe_mk, OneHom.coe_mk,
    IsGenerating.coe_posEquivPosSubgroup, IsGenerating.posEmbedding_coefficient, hpoint]

/-- Each mutated coefficient of `hs.hatYSeed B y` equals the evaluation of the corresponding
universal Y-pattern element at the initial hatted coefficients. -/
theorem IsMutationWord.hatYSeed_mutationWord_coefficient_eq_eval
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    (hs : s.IsGenerating) (w : List K) (j : K) :
    ((hs.hatYSeed B y).mutationWord w).coefficient j =
      Qsf.eval (hs.hatYSeed B y).coefficient ((B.universalYSeed.mutationWord w).coefficient j) := by
  have hseed : ({ coefficient := (hs.hatYSeed B y).coefficient, exchangeMatrix := B } :
      YSeed K hs.posSubgroup) = hs.hatYSeed B y :=
    YSeed.ext rfl (by dsimp only; simp [IsGenerating.hatYSeed])
  have hev :=
    (B.eval_universalYSeed_mutationWord_coefficient (hs.hatYSeed B y).coefficient w j).symm
  rwa [hseed] at hev

/-- For a generating normalized binomial seed over `ℤ[P]`, every mutated cluster coordinate equals
the positive embedding of the evaluated principal point divided by the evaluated F-polynomial. -/
theorem IsMutationWord.coordinate_eq_posEmbedding_principalPoint_div
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    t.chart.monomial (Finsupp.single j 1) =
      hs.posEmbedding (Qsf.eval (Sum.elim PosZero.X (PosZero.coefficient K ∘ y))
          (B.principalPoint w j)) /
        Units.map (algebraMap (MonoidAlgebra ℤ P) F).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (Qsf.eval y (B.principalFPolynomial w j))) := by
  rw [h.coordinate_eq_posEmbedding_pointMutationWordEquiv hs hstate j,
    (YSeed.mk y B).pointMutationWordEquiv_eq_eval_principalPoint_div (Q := Pos P K)
      (PosZero.coefficient K) PosZero.X w j,
    map_div, IsGenerating.posEmbedding_coefficient]

/-- **Normalization identity in `F`** (L7b): multiplying a mutated cluster coordinate by the
`ℤ[P]`-realization of its F-polynomial gives the positive embedding of the evaluated principal
point. -/
theorem IsMutationWord.coordinate_mul_principalFPolynomial
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) (j : K) :
    (t.chart.monomial (Finsupp.single j 1) : F) *
        algebraMap (MonoidAlgebra ℤ P) F
          (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) =
      hs.posZeroEmbedding (Qsf.eval (Sum.elim PosZero.X (PosZero.coefficient K ∘ y))
        (B.principalPoint w j)) := by
  have hu :=
    (eq_mul_of_div_eq (h.coordinate_eq_posEmbedding_principalPoint_div hs hstate j).symm).symm
  simpa only [Units.val_mul, IsGenerating.val_posEmbedding, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MonoidHom.coe_toHomUnits] using
    congrArg Units.val hu

/-- **Separation of additions** (L7b): whenever a principal point is represented in the fraction
field by a Laurent polynomial `q` in `(K ⊕ K)`, multiplying the corresponding mutated cluster
coordinate by the realized F-polynomial gives the evaluation of `q` along `s.laurentChart`. -/
theorem IsMutationWord.laurentChart_separation
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) {j : K} {q : LaurentRing ℤ (K ⊕ K)}
    (hq : LaurentRing.toPolynomialFractionRing q =
      QsfZero.toFractionRing (K ⊕ K) (B.principalPoint w j)) :
    s.laurentChart (LaurentRing.aeval (R := ℤ) (Sum.elim LaurentRing.unitX fun k ↦
        Units.map (algebraMap (MonoidAlgebra ℤ P)
          (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
          ((MonoidAlgebra.of ℤ P).toHomUnits (y k))) q) =
      (t.chart.monomial (Finsupp.single j 1) : F) *
        algebraMap (MonoidAlgebra ℤ P) F
          (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) := by
  let ψ : QsfZero (K ⊕ K) →+* F :=
    hs.posZeroEmbedding.comp (QsfZero.eval (Sum.elim PosZero.X (PosZero.coefficient K ∘ y)))
  let c : K ⊕ K → (LaurentRing (MonoidAlgebra ℤ P) K)ˣ :=
    Sum.elim LaurentRing.unitX fun k ↦
      Units.map (algebraMap (MonoidAlgebra ℤ P) (LaurentRing (MonoidAlgebra ℤ P) K)).toMonoidHom
        ((MonoidAlgebra.of ℤ P).toHomUnits (y k))
  have haeval : s.laurentChart (LaurentRing.aeval c q) =
      LaurentRing.aeval (fun i ↦ Units.map ψ (Qsf.X i)) q := by
    have hX (i : K ⊕ K) : Units.map s.laurentChart.toMonoidHom (c i) = Units.map ψ (Qsf.X i) := by
      cases i with
      | inl k =>
        apply Units.ext
        simp [c, ψ]
      | inr k =>
        apply Units.ext
        simp [c, ψ, Algebra.smul_def]
    let lhs : LaurentRing ℤ (K ⊕ K) →ₐ[ℤ] F :=
      { s.laurentChart.toRingHom.comp (LaurentRing.aeval (R := ℤ) c).toRingHom with
        commutes' := fun n ↦ by simp }
    have hcomp : lhs = LaurentRing.aeval (fun i ↦ Units.map ψ (Qsf.X i)) :=
      LaurentRing.algHom_ext fun i ↦ by
        simpa [lhs] using congrArg Units.val (hX i)
    exact AlgHom.congr_fun hcomp q
  rw [haeval, QsfZero.aeval_eq_of_toFractionRing_eq ψ hq]
  simp only [ψ, RingHom.comp_apply, ← Qsf.val_eval]
  exact (h.coordinate_mul_principalFPolynomial hs hstate j).symm

/-- Whenever a principal point is represented by a Laurent polynomial in `(K ⊕ K)`, the
product of the mutated cluster coordinate and its realized F-polynomial lies in the range of
`s.laurentChart`. -/
theorem IsMutationWord.coordinate_mem_range_laurentChart_of_principalPoint_laurent
    {B : ExchangeMatrix (Function.Embedding.refl K)} {y : K → P}
    {s t : Seed (CoefficientSystem.ofCoefficientSemifield
      (MonoidAlgebra.of ℤ P).toHomUnits) (Function.Embedding.refl K) 1 F}
    {w : List K} (hs : s.IsGenerating) (hstate : s.state = ExchangeData.ofNormalizedBinomials B y)
    (h : s.IsMutationWord w t) {j : K}
    (hq : ∃ q : LaurentRing ℤ (K ⊕ K),
      LaurentRing.toPolynomialFractionRing q =
        QsfZero.toFractionRing (K ⊕ K) (B.principalPoint w j)) :
    (t.chart.monomial (Finsupp.single j 1) : F) *
        algebraMap (MonoidAlgebra ℤ P) F
          (MonoidAlgebra.of ℤ P (Qsf.eval y (B.principalFPolynomial w j))) ∈
      Set.range s.laurentChart :=
  let ⟨_, hq⟩ := hq
  ⟨_, h.laurentChart_separation hs hstate hq⟩

end Separation

end TauCeti.Seed
