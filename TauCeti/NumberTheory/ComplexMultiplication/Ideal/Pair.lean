/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ArrowEnd
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Endomorphism
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
import TauCeti.NumberTheory.ComplexMultiplication.LatticeClass

/-!
# Isogeny diagrams of CM ideals

For fractional ideals `I = 𝔫 J` of a number field order `O`, with periods chosen for
their images in ℂ, `idealPair` is the algebraic isogeny induced by the identity on ℂ.
Its map on points is `idealIsogeny`. In particular the residue-ring test for cyclicity
applies to the algebraic isogeny.

When `I` is invertible, `orderEquivHom` identifies the source endomorphisms with `O`.
Every one of them extends uniquely across the isogeny. Thus the endomorphism ring of
the diagram is again `O`, and its automorphisms are precisely the units acting at both
ends. This retains the extra automorphisms at the Gaussian and Eisenstein points of
the modular curve, even at level one.

The isomorphisms between two such diagrams are simultaneous principal rescalings
of both lattices. For invertible sources, `exists_idealPair_iso_iff_of_isUnit` shows
that the source class and the oriented level ideal are complete invariants.

## References

* B. H. Gross, *Heegner points on X₀(N)*, in *Modular forms (Durham, 1983)*,
  Ellis Horwood, 1984, §§I.1–I.2.
-/

public noncomputable section

open TauCeti.Isogeny FractionalIdeal

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}
  {σ : K →+* ℂ} {I J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
  {𝔫 : Ideal O.toSubalgebra} {L M : PeriodPair}
  (hL : (L.lattice : Set ℂ) = σ '' I) (hM : (M.lattice : Set ℂ) = σ '' J)
  (hIJ : I = ↑𝔫 * J)

/-- The isogeny of Weierstrass curves attached to the inclusion `𝔫 J ⊆ J`. -/
def idealPair : TauCeti.Isogeny L.weierstrassCurve.toAffine M.weierstrassCurve.toAffine :=
  PeriodPair.scalarIsogeny 1 fun z hz ↦ by
    rw [Units.val_one, one_mul, ← PeriodPair.weierstrassPoint_eq_zero_iff,
      ← idealIsogeny_weierstrassPoint hL hM hIJ, L.weierstrassPoint_of_mem hz, map_zero]

/-- The algebraic isogeny realizes the analytic ideal map. -/
@[simp]
theorem toPointHom_idealPair : (idealPair hL hM hIJ).toPointHom = idealIsogeny hL hM hIJ := by
  apply L.pointHom_ext
  intro z
  simp [idealPair]

/-- The level ideal's index is the algebraic degree when the target is invertible. -/
theorem degree_idealPair (hJ : IsUnit J) :
    (idealPair hL hM hIJ).degree = Nat.card (O.toSubalgebra ⧸ 𝔫) := by
  rw [← TauCeti.Isogeny.card_ker_toPointHom_eq_degree, toPointHom_idealPair,
    natCard_ker_idealIsogeny hL hM hIJ hJ]

/-- The Γ₀(N) condition on the isogeny is equivalent to the cyclic residue-ring condition. -/
theorem isAddCyclic_ker_idealPair_and_degree_eq_iff (hJ : IsUnit J) (N : ℕ) :
    IsAddCyclic (idealPair hL hM hIJ).ker ∧ (idealPair hL hM hIJ).degree = N ↔
      Nonempty (O.toSubalgebra ⧸ 𝔫 ≃+* ZMod N) := by
  rw [TauCeti.Isogeny.ker_eq_map_ker_toPointHom, ← TauCeti.Isogeny.card_ker_toPointHom_eq_degree,
    toPointHom_idealPair, ← ((WeierstrassCurve.Affine.Point.equivBaseChangeSelf
      L.weierstrassCurve.toAffine).addSubgroupMap (idealIsogeny hL hM hIJ).ker).isAddCyclic]
  exact isAddCyclic_ker_idealIsogeny_and_natCard_eq_iff hL hM hIJ hJ N

/-- The unit level on a single period pair gives the identity isogeny. -/
@[simp]
theorem idealPair_top :
    idealPair hL hL (𝔫 := ⊤) (by rw [coeIdeal_top, one_mul]) =
      TauCeti.Isogeny.id L.weierstrassCurve.toAffine :=
  PeriodPair.scalarIsogeny_one

/-- Multiplication by the same order element on both curves commutes with the isogeny. -/
theorem idealPair_comp_orderEquivHom (hI : O.IsProperFractionalIdeal I)
    (hJ : O.IsProperFractionalIdeal J) (x : O.toSubalgebra) :
    (Hom.ofIsogeny (idealPair hL hM hIJ)).comp (orderEquivHom hI hL x) =
      (orderEquivHom hJ hM x).comp (Hom.ofIsogeny (idealPair hL hM hIJ)) := by
  refine Hom.ext_pointMap fun P ↦ ?_
  rw [Hom.comp_pointMap, Hom.comp_pointMap]
  simp only [← Hom.pointMapHom_apply, Hom.pointMapHom_ofIsogeny_eq_toPointHom,
    toPointHom_idealPair, pointMapHom_orderEquivHom]
  exact idealIsogeny_orderEndRingHom hL hM hIJ x P

variable (hI : IsUnit I)

/-- **The endomorphism ring of the CM diagram.** Both components are given by the
same order element in their respective full endomorphism rings. -/
def orderEquivArrowEnd :
    O.toSubalgebra ≃+* (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEnd := by
  let hJ := O.isProperFractionalIdeal_of_isUnit (isUnit_of_mul_isUnit_right (hIJ ▸ hI))
  let e := orderEquivHom (O.isProperFractionalIdeal_of_isUnit hI) hL
  let g := orderEquivHom hJ hM
  let d := (e.toRingHom.prod g.toRingHom).codRestrict
    (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEnd
    (fun x ↦ Hom.mem_arrowEnd_iff.mpr (idealPair_comp_orderEquivHom hL hM hIJ
      (O.isProperFractionalIdeal_of_isUnit hI) hJ x))
  refine RingEquiv.ofBijective d ⟨fun x y h ↦ e.injective ?_, fun p ↦ ?_⟩
  · exact congrArg (fun q ↦ q.val.1) h
  · exact ⟨e.symm p.val.1, Hom.arrowEnd_ext (Hom.ofIsogeny_ne_zero _) (e.apply_symm_apply _)⟩

/-- The source and target components of the endomorphism attached to `x`. -/
@[simp]
theorem coe_orderEquivArrowEnd (x : O.toSubalgebra) :
    (orderEquivArrowEnd hL hM hIJ hI x).val =
      (orderEquivHom (O.isProperFractionalIdeal_of_isUnit hI) hL x,
        orderEquivHom (O.isProperFractionalIdeal_of_isUnit
          (isUnit_of_mul_isUnit_right (hIJ ▸ hI))) hM x) :=
  (rfl)

/-- **The full stabilizer of the CM pair** is the unit group of the order. -/
def unitsEquivIdealPairAut :
    O.toSubalgebraˣ ≃* (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ :=
  Units.mapEquiv (orderEquivArrowEnd hL hM hIJ hI).toMulEquiv

/-- A unit acts at the two endpoints through its image in the diagram endomorphism ring. -/
@[simp]
theorem coe_unitsEquivIdealPairAut (u : O.toSubalgebraˣ) :
    (unitsEquivIdealPairAut hL hM hIJ hI u).val = orderEquivArrowEnd hL hM hIJ hI u :=
  Units.coe_mapEquiv _ _

include hI in
/-- The effective stabilizer has order `#Oˣ / 2` after removing simultaneous negation. -/
theorem card_idealPairAut_quotient_zpowers_neg_one :
    Nat.card ((Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ ⧸ Subgroup.zpowers (-1)) =
      Nat.card O.toSubalgebraˣ / 2 := by
  let e := unitsEquivIdealPairAut hL hM hIJ hI
  have hne : (-1 : (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u ↦ u.val.val.1) h
    norm_num at this
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, Nat.card_congr e.toEquiv,
    Subgroup.card_zpowers_neg_one_of_neg_one_ne_one hne]

/-! ### Isomorphisms and the oriented level ideal -/

section Homothety

variable (x : Kˣ) (hx : spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I = J)

include hL hM hx in
private theorem lattice_eq_smul_of_spanSingleton_mul :
    M.lattice = (Units.map σ.toMonoidHom x • L).lattice := by
  apply SetLike.coe_injective
  rw [hM, lattice_smul_eq_image_spanSingleton_mul hL, hx]

/-- The canonical isomorphism of ideal curves induced by a principal rescaling `J = x I`. -/
def idealHomothety : TauCeti.Isogeny L.weierstrassCurve.toAffine M.weierstrassCurve.toAffine :=
  PeriodPair.scalarIsogeny (Units.map σ.toMonoidHom x) fun z hz ↦ by
    rwa [lattice_eq_smul_of_spanSingleton_mul hL hM x hx, PeriodPair.mul_mem_lattice_smul_iff]

/-- On uniformizing parameters the isomorphism is multiplication by `σ x`. -/
@[simp]
theorem toPointHom_idealHomothety_weierstrassPoint (z : ℂ) :
    (idealHomothety hL hM x hx).toPointHom (L.weierstrassPoint z) =
      M.weierstrassPoint (σ x * z) := by
  simp [idealHomothety]

/-- A principal rescaling is an isomorphism. -/
@[simp]
theorem degree_idealHomothety : (idealHomothety hL hM x hx).degree = 1 := by
  rw [idealHomothety, PeriodPair.degree_scalarIsogeny,
    lattice_eq_smul_of_spanSingleton_mul hL hM x hx, AddSubgroup.relIndex_self]

/-- Rescaling by one on the same lattice presentation is the identity. -/
@[simp]
theorem idealHomothety_one :
    idealHomothety hL hL 1 (by simp) = TauCeti.Isogeny.id L.weierstrassCurve.toAffine := by
  simp [idealHomothety]

/-- Composition of principal rescalings multiplies the two generators. -/
@[simp]
theorem idealHomothety_comp {P : PeriodPair}
    {A : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
    (hP : (P.lattice : Set ℂ) = σ '' A) (y : Kˣ)
    (hy : spanSingleton (nonZeroDivisors O.toSubalgebra) (y : K) * J = A) :
    (idealHomothety hM hP y hy).comp (idealHomothety hL hM x hx) =
      idealHomothety hL hP (y * x) (by rw [Units.val_mul, map_mul, mul_assoc, hx, hy]) := by
  simp [idealHomothety]

/-- Principal rescalings between fixed ideal curves determine their generators. -/
@[simp]
theorem idealHomothety_inj {y : Kˣ}
    (hy : spanSingleton (nonZeroDivisors O.toSubalgebra) (y : K) * I = J) :
    idealHomothety hL hM x hx = idealHomothety hL hM y hy ↔ x = y := by
  rw [idealHomothety, idealHomothety, PeriodPair.scalarIsogeny_inj]
  exact (Units.map_injective (f := σ.toMonoidHom) σ.injective).eq_iff

/-- **Isomorphisms of ideal curves are principal rescalings.** The two lattices are
oriented by the same embedding, so the rescaling comes from the field. -/
theorem exists_idealHomothety_eq_of_degree_eq_one
    (f : TauCeti.Isogeny L.weierstrassCurve.toAffine M.weierstrassCurve.toAffine)
    (hf : f.degree = 1) :
    ∃ (a : Kˣ) (ha : spanSingleton (nonZeroDivisors O.toSubalgebra) (a : K) * I = J),
      idealHomothety hL hM a ha = f := by
  obtain ⟨C, hC, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one f hf
  obtain ⟨a, ha, hIJ⟩ := exists_eq_spanSingleton_mul_of_lattice_eq_smul hL hM C.u
    (PeriodPair.lattice_eq_smul_of_variableChange_smul_eq hC)
  refine ⟨a, hIJ, ?_⟩
  rw [idealHomothety, PeriodPair.variableChangeIsogeny_eq_scalarIsogeny hC,
    PeriodPair.scalarIsogeny_inj]
  exact Units.ext ha

end Homothety

variable {I' J' : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K}
  {𝔫' : Ideal O.toSubalgebra} {L' M' : PeriodPair}
  (hL' : (L'.lattice : Set ℂ) = σ '' I') (hM' : (M'.lattice : Set ℂ) = σ '' J')
  (hIJ' : I' = ↑𝔫' * J')

/-- **Principal change of representative for an ideal pair.** Two principal rescalings
give an isomorphism of the diagrams exactly when the scalars agree. -/
@[simp]
theorem idealPair_comp_idealHomothety_eq_iff {x y : Kˣ}
    (hx : spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I = I')
    (hy : spanSingleton (nonZeroDivisors O.toSubalgebra) (y : K) * J = J') :
    (idealPair hL' hM' hIJ').comp (idealHomothety hL hL' x hx) =
      (idealHomothety hM hM' y hy).comp (idealPair hL hM hIJ) ↔ x = y := by
  simp only [idealPair, idealHomothety, PeriodPair.scalarIsogeny_comp,
    PeriodPair.scalarIsogeny_inj, one_mul, mul_one]
  exact (Units.map_injective (f := σ.toMonoidHom) σ.injective).eq_iff

/-- **Classification of isomorphisms of ideal pairs.** A single principal rescaling
must carry both ideals to their counterparts. This holds even for noninvertible ideals. -/
theorem exists_idealPair_iso_iff :
    (∃ (f : TauCeti.Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine)
       (g : TauCeti.Isogeny M.weierstrassCurve.toAffine M'.weierstrassCurve.toAffine),
       f.degree = 1 ∧ g.degree = 1 ∧
        (idealPair hL' hM' hIJ').comp f = g.comp (idealPair hL hM hIJ)) ↔
      ∃ x : Kˣ, spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I = I' ∧
        spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * J = J' := by
  constructor
  · rintro ⟨f, g, hf, hg, h⟩
    obtain ⟨x, hx, rfl⟩ := exists_idealHomothety_eq_of_degree_eq_one hL hL' f hf
    obtain ⟨y, hy, rfl⟩ := exists_idealHomothety_eq_of_degree_eq_one hM hM' g hg
    obtain rfl := (idealPair_comp_idealHomothety_eq_iff hL hM hIJ hL' hM' hIJ' hx hy).mp h
    exact ⟨x, hx, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨_, _, degree_idealHomothety hL hL' x hx, degree_idealHomothety hM hM' x hy,
      (idealPair_comp_idealHomothety_eq_iff hL hM hIJ hL' hM' hIJ' hx hy).mpr rfl⟩

include hI in
/-- **The source ideal class and the oriented level ideal classify invertible pairs.**
In particular, changing between the two primes over a split prime gives distinct
isomorphism classes even if the source curve has extra automorphisms. -/
theorem exists_idealPair_iso_iff_of_isUnit :
    (∃ (f : TauCeti.Isogeny L.weierstrassCurve.toAffine L'.weierstrassCurve.toAffine)
       (g : TauCeti.Isogeny M.weierstrassCurve.toAffine M'.weierstrassCurve.toAffine),
       f.degree = 1 ∧ g.degree = 1 ∧
        (idealPair hL' hM' hIJ').comp f = g.comp (idealPair hL hM hIJ)) ↔
      𝔫 = 𝔫' ∧ ∃ x : Kˣ, spanSingleton (nonZeroDivisors O.toSubalgebra) (x : K) * I = I' := by
  rw [exists_idealPair_iso_iff hL hM hIJ hL' hM' hIJ']
  have hu : IsUnit (↑𝔫 * J) := hIJ ▸ hI
  constructor
  · rintro ⟨x, hx, hy⟩
    have hJ' : IsUnit J' := hy ▸ (x.isUnit.map (spanSingleton _)).mul
      (isUnit_of_mul_isUnit_right hu)
    refine ⟨coeIdeal_injective (hJ'.mul_left_inj.mp ?_), x, hx⟩
    rw [← hIJ', ← hx, hIJ, mul_left_comm, hy]
  · rintro ⟨rfl, x, hx⟩
    refine ⟨x, hx, (isUnit_of_mul_isUnit_left hu).mul_right_inj.mp ?_⟩
    rw [mul_left_comm, ← hIJ, hx, hIJ']

end TauCeti.GlobalNumberFields.NumberFieldOrder
