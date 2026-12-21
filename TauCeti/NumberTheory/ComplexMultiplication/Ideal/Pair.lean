/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.ZPowers
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ArrowEnd
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Endomorphism
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Homothety
public import TauCeti.NumberTheory.ComplexMultiplication.Ideal.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Isogeny diagrams of CM ideals

For fractional ideals `I = 𝔫 J` of a number field order `O`, with periods chosen for
their images in ℂ, `idealPair` is the algebraic isogeny induced by the identity on ℂ.
Its map on points is `idealIsogeny`. When the target ideal `J` is invertible, the
residue-ring test for cyclicity applies to the algebraic isogeny.

When `J` is proper, `orderEquivHom` identifies the target endomorphisms with `O`.
Each lifts uniquely to the source. Thus the endomorphism ring of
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
  PeriodPair.scalarIsogeny 1 fun _ hz ↦ by
    simpa using lattice_le_of_le hL hM (hIJ.le.trans (mul_le_of_le_one_left' coeIdeal_le_one)) hz

/-- The inclusion of ideal lattices induces the scalar isogeny with scalar one. -/
theorem idealPair_def :
    idealPair hL hM hIJ = PeriodPair.scalarIsogeny 1
      (fun _ hz ↦ by
        simpa using lattice_le_of_le hL hM
          (hIJ.le.trans (mul_le_of_le_one_left' coeIdeal_le_one)) hz) :=
  (rfl)

/-- The algebraic isogeny realizes the analytic ideal map. -/
@[simp]
theorem toPointHom_idealPair : (idealPair hL hM hIJ).toPointHom = idealIsogeny hL hM hIJ := by
  apply L.pointHom_ext
  intro z
  simp [idealPair_def]

/-- The level ideal's index is the algebraic degree when the target is invertible. -/
theorem degree_idealPair (hJ : IsUnit J) :
    (idealPair hL hM hIJ).degree = Nat.card (O.toSubalgebra ⧸ 𝔫) := by
  rw [← TauCeti.Isogeny.card_ker_toPointHom_eq_degree, toPointHom_idealPair,
    natCard_ker_idealIsogeny hL hM hIJ hJ]

/-- When the target ideal `J` is invertible, the Γ₀(N) condition on the isogeny is
equivalent to the cyclic residue-ring condition. -/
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
theorem idealPair_comp_leftOrderEquivHom (x : O.toSubalgebra) :
    (Hom.ofIsogeny (idealPair hL hM hIJ)).comp
        (L.leftOrderEquivHom ⟨σ x, map_mem_leftOrder_lattice hL x⟩) =
      (M.leftOrderEquivHom ⟨σ x, map_mem_leftOrder_lattice hM x⟩).comp
        (Hom.ofIsogeny (idealPair hL hM hIJ)) := by
  refine Hom.ext_pointMap fun P ↦ ?_
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  simp [idealPair_def]

variable (hJ : O.IsProperFractionalIdeal J)

/-- **The endomorphism ring of the CM diagram.** When the target ideal is proper, each
diagram endomorphism acts through the same order element at both ends. -/
def orderEquivArrowEnd :
    O.toSubalgebra ≃+* (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEnd := by
  let e := L.leftOrderEquivHom.toRingHom.comp
    ((σ.toIntAlgHom.comp O.toSubalgebra.val).codRestrict L.lattice.leftOrder
      (map_mem_leftOrder_lattice hL) : O.toSubalgebra →+* L.lattice.leftOrder)
  let g := orderEquivHom hJ hM
  let d := (e.prod g.toRingHom).codRestrict
    (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEnd fun x ↦ by
      apply Hom.mem_arrowEnd_iff.mpr
      have hx : leftOrderEquiv hJ hM x = ⟨σ x, map_mem_leftOrder_lattice hM x⟩ :=
        Subtype.ext (coe_leftOrderEquiv hJ hM x)
      simp only [RingHom.prod_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, g,
        orderEquivHom_apply, hx]
      exact idealPair_comp_leftOrderEquivHom hL hM hIJ x
  refine RingEquiv.ofBijective d ⟨fun x y h ↦ g.injective ?_, fun p ↦ ?_⟩
  · exact congrArg (fun q ↦ q.val.2) h
  · exact ⟨g.symm p.val.2, Hom.arrowEnd_ext (Hom.ofIsogeny_ne_zero _) (g.apply_symm_apply _)⟩

/-- The source and target components of the endomorphism attached to `x`. -/
@[simp]
theorem coe_orderEquivArrowEnd (x : O.toSubalgebra) :
    (orderEquivArrowEnd hL hM hIJ hJ x).val =
      (L.leftOrderEquivHom ⟨σ x, map_mem_leftOrder_lattice hL x⟩, orderEquivHom hJ hM x) :=
  (rfl)

/-- The target component determines the order element of a diagram endomorphism. -/
@[simp]
theorem orderEquivArrowEnd_symm_apply (p : (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEnd) :
    (orderEquivArrowEnd hL hM hIJ hJ).symm p = (orderEquivHom hJ hM).symm p.val.2 := by
  apply (orderEquivArrowEnd hL hM hIJ hJ).symm_apply_eq.mpr
  apply Hom.arrowEnd_ext (Hom.ofIsogeny_ne_zero _)
  simp

/-- **The full stabilizer of the CM pair** is the unit group of the order. -/
def unitsEquivIdealPairAut :
    O.toSubalgebraˣ ≃* (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ :=
  Units.mapEquiv (orderEquivArrowEnd hL hM hIJ hJ).toMulEquiv

/-- A unit acts at the two endpoints through its image in the diagram endomorphism ring. -/
@[simp]
theorem coe_unitsEquivIdealPairAut (u : O.toSubalgebraˣ) :
    (unitsEquivIdealPairAut hL hM hIJ hJ u).val = orderEquivArrowEnd hL hM hIJ hJ u :=
  Units.coe_mapEquiv _ _

/-- Recover the underlying order element of a stabilizing unit from its target action. -/
@[simp]
theorem coe_unitsEquivIdealPairAut_symm (u : (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ) :
    ((unitsEquivIdealPairAut hL hM hIJ hJ).symm u).val =
      (orderEquivHom hJ hM).symm u.val.val.2 := by
  simp [unitsEquivIdealPairAut]

include hJ in
/-- The effective stabilizer has order `#Oˣ / 2` after removing simultaneous negation. -/
theorem card_idealPairAut_quotient_zpowers_neg_one :
    Nat.card ((Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ ⧸ Subgroup.zpowers (-1)) =
      Nat.card O.toSubalgebraˣ / 2 := by
  let e := unitsEquivIdealPairAut hL hM hIJ hJ
  have hne : (-1 : (Hom.ofIsogeny (idealPair hL hM hIJ)).arrowEndˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u ↦ u.val.val.1) h
    norm_num at this
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, Nat.card_congr e.toEquiv,
    Subgroup.card_zpowers_neg_one_of_neg_one_ne_one hne]

/-! ### Isomorphisms and the oriented level ideal -/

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
  simp only [idealPair_def, idealHomothety_def, PeriodPair.scalarIsogeny_comp,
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

variable (hI : IsUnit I)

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
