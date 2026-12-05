/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.LatticeClassification
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Lattice
public import TauCeti.NumberTheory.ComplexMultiplication.LatticeClass
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Basic

/-!
# The Picard group of an imaginary quadratic order and homothety classes of CM lattices

Let `K` be an imaginary quadratic field, oriented by a non-real embedding `σ : K →+* ℂ`, and let `O`
be an order of `K`. Every nonzero fractional ideal `I` of `O` gives a lattice `σ(I) ⊆ ℂ`, and two
ideals have the same class exactly when their lattices are homothetic
(`TauCeti.GlobalNumberFields.NumberFieldOrder.mk_eq_mk_iff_homothetic`). This file packages these
facts as maps out of the ideal class monoid and the Picard group into the homothety classes of
lattices `TauCeti.PeriodPairHomothetyClass`, and identifies their images:

* the homothety class of the lattice of an ideal class (`IdealClassMonoid.homothetyClass`) is an
  injective map whose image is the set of homothety classes of lattices stable under `σ(O)`
  (`IdealClassMonoid.homothetyClassEquiv`); the multiplier ring of the lattice is `σ` of the
  multiplier ring of the class, so it is `σ(O)` exactly for the proper classes
  (`IdealClassMonoid.leftOrder_homothetyClass_eq_map_iff`);
* since proper and invertible ideals of a quadratic order agree, the Picard group of `O` is in
  bijection with the homothety classes of lattices whose multiplier ring is exactly `σ(O)`
  (`NumberFieldOrder.picEquivHomothetyClass`): the lattices with complex multiplication by `O`, up
  to homothety, correspond to the classes of `Pic(O)`;
* the `j`-invariant classifies lattices up to homothety, so the `j`-invariant of an ideal class
  determines the class (`IdealClassMonoid.jInvariant_injective`), a lattice or a complex elliptic
  curve has multiplier ring `σ(O)` exactly when its `j`-invariant is that of a proper ideal class
  (`NumberFieldOrder.leftOrder_lattice_eq_map_iff`,
  `WeierstrassCurve.leftOrder_periodLattice_eq_map_iff`), and the number of `j`-invariants of
  lattices with multiplier ring `σ(O)` is the Picard number `#Pic(O)`
  (`NumberFieldOrder.ncard_setOf_j_eq_natCard_pic`).

For the order of discriminant `-n` of the model `ℚ(√-n)` with its distinguished embedding, the same
dictionary is reached through binary quadratic forms in
`TauCeti.NumberTheory.BinaryQuadraticForm.ComplexMultiplication`; here the order, the field and the
orientation are arbitrary, and noninvertible ideal classes are included.

## Main definitions

* `TauCeti.GlobalNumberFields.IdealClassMonoid.homothetyClass`: the homothety class of the lattice
  `σ(I)` of an ideal class.
* `TauCeti.GlobalNumberFields.IdealClassMonoid.homothetyClassEquiv`: the ideal class monoid is in
  bijection with the homothety classes of lattices stable under `σ(O)`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.picEquivHomothetyClass`: the Picard group is in
  bijection with the homothety classes of lattices with multiplier ring `σ(O)`.

## Main results

* `TauCeti.GlobalNumberFields.IdealClassMonoid.jInvariant_injective`: the `j`-invariant of an
  ideal class determines the class.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.leftOrder_lattice_eq_map_iff`: a lattice has
  multiplier ring `σ(O)` exactly when its `j`-invariant is that of a proper ideal class.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.ncard_setOf_j_eq_natCard_pic`: there are exactly
  `#Pic(O)` such `j`-invariants.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, 2nd ed., Wiley, 2013, §10.C.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.1.
-/

public noncomputable section

open NumberField FractionalIdeal

namespace TauCeti.GlobalNumberFields

namespace IdealClassMonoid

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K}

variable {σ : K →+* ℂ}

/-- The homothety class of the lattice `σ(I) ⊆ ℂ` of any representative `I` of an ideal class
(`IdealClassMonoid.homothetyClass_mk`), for an order of a quadratic field `K` oriented by a
non-real embedding `σ`. -/
def homothetyClass (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
    (c : IdealClassMonoid O) : PeriodPairHomothetyClass :=
  PeriodPairHomothetyClass.mk (NumberFieldOrder.exists_periodPair_lattice_eq hK hσ
    (nonZeroDivisors.ne_zero (Function.surjInv (mk_surjective O) c).property)).choose

/-- The homothety class of the class of `I` is the homothety class of any period pair with lattice
`σ(I)`. -/
theorem homothetyClass_mk (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
    (I : O.nonzeroFractionalIdeals) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) :
    (mk O I).homothetyClass hK hσ = PeriodPairHomothetyClass.mk L := by
  have hI := Function.surjInv_eq (mk_surjective O) (mk O I)
  have hL₀ := (NumberFieldOrder.exists_periodPair_lattice_eq hK hσ
    (nonZeroDivisors.ne_zero (Function.surjInv (mk_surjective O) (mk O I)).property)).choose_spec
  rw [homothetyClass, PeriodPairHomothetyClass.mk_eq_mk_iff]
  exact (NumberFieldOrder.mk_eq_mk_iff_homothetic hL₀ hL).mp hI

/-- Every ideal class has a representative together with a period pair whose lattice is its image
under `σ`. -/
private theorem exists_mk_eq_and_lattice_eq (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    ∃ (I : O.nonzeroFractionalIdeals) (L : PeriodPair), mk O I = c ∧
      (L.lattice : Set ℂ) = σ '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
  obtain ⟨I, rfl⟩ := mk_surjective O c
  obtain ⟨L, hL⟩ := NumberFieldOrder.exists_periodPair_lattice_eq hK hσ
    (nonZeroDivisors.ne_zero I.property)
  exact ⟨I, L, rfl, hL⟩

/-- **Distinct ideal classes give non-homothetic lattices.** -/
theorem homothetyClass_injective (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) :
    Function.Injective (homothetyClass (O := O) hK hσ) := by
  intro c d h
  obtain ⟨I, L, rfl, hL⟩ := exists_mk_eq_and_lattice_eq hK hσ c
  obtain ⟨J, L', rfl, hL'⟩ := exists_mk_eq_and_lattice_eq hK hσ d
  rw [homothetyClass_mk hK hσ I hL, homothetyClass_mk hK hσ J hL',
    PeriodPairHomothetyClass.mk_eq_mk_iff] at h
  exact (NumberFieldOrder.mk_eq_mk_iff_homothetic hL hL').mpr h

/-- The `j`-invariant of the homothety class of an ideal class is its `j`-invariant. -/
@[simp]
theorem j_homothetyClass (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
    (c : IdealClassMonoid O) : (c.homothetyClass hK hσ).j = c.jInvariant hK hσ := by
  obtain ⟨I, L, rfl, hL⟩ := exists_mk_eq_and_lattice_eq hK hσ c
  rw [homothetyClass_mk hK hσ I hL, PeriodPairHomothetyClass.j_mk, jInvariant_mk,
    NumberFieldOrder.jInvariant_eq hK hσ I hL]

/-- **The `j`-invariant of an ideal class determines the class.** -/
theorem jInvariant_injective (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) :
    Function.Injective (jInvariant (O := O) hK hσ) := fun c d h ↦
  homothetyClass_injective hK hσ <| PeriodPairHomothetyClass.j_injective <| by
    rwa [j_homothetyClass, j_homothetyClass]

/-- The multiplier ring of the lattice of an ideal class is `σ` of the multiplier ring of the
class. -/
@[simp]
theorem toSubring_leftOrder_homothetyClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    (c.homothetyClass hK hσ).leftOrder.toSubring = c.multiplierRing.map σ := by
  obtain ⟨I, L, rfl, hL⟩ := exists_mk_eq_and_lattice_eq hK hσ c
  rw [homothetyClass_mk hK hσ I hL, PeriodPairHomothetyClass.leftOrder_mk, multiplierRing_mk,
    NumberFieldOrder.toSubring_leftOrder_lattice_eq_map hL]

/-- The lattice of every ideal class is stable under `σ(O)`. -/
theorem map_le_leftOrder_homothetyClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    O.toSubalgebra.map σ.toIntAlgHom ≤ (c.homothetyClass hK hσ).leftOrder := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨I, rfl⟩ := mk_surjective O c
  refine Subalgebra.mem_toSubring.mp ?_
  rw [toSubring_leftOrder_homothetyClass, multiplierRing_mk]
  exact ⟨x, O.order_le_multiplierRing _ hx, rfl⟩

/-- **The lattice of an ideal class has multiplier ring exactly `σ(O)` iff the class is proper.** -/
@[simp]
theorem leftOrder_homothetyClass_eq_map_iff (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : IdealClassMonoid O) :
    (c.homothetyClass hK hσ).leftOrder = O.toSubalgebra.map σ.toIntAlgHom ↔ c.IsProper := by
  obtain ⟨I, L, rfl, hL⟩ := exists_mk_eq_and_lattice_eq hK hσ c
  rw [homothetyClass_mk hK hσ I hL, PeriodPairHomothetyClass.leftOrder_mk, isProper_mk_iff]
  exact ⟨NumberFieldOrder.isProperFractionalIdeal_of_leftOrder_lattice_eq_map hL,
    fun hI ↦ NumberFieldOrder.leftOrder_lattice_eq_map_of_isProper hI hL⟩

/-- **Every lattice stable under `σ(O)` is, up to homothety, the lattice of an ideal class.** -/
theorem exists_homothetyClass_eq (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
    {x : PeriodPairHomothetyClass} (hx : O.toSubalgebra.map σ.toIntAlgHom ≤ x.leftOrder) :
    ∃ c : IdealClassMonoid O, c.homothetyClass hK hσ = x := by
  obtain ⟨L, rfl⟩ := PeriodPairHomothetyClass.mk_surjective x
  rw [PeriodPairHomothetyClass.leftOrder_mk] at hx
  obtain ⟨I, c, hI⟩ := NumberFieldOrder.exists_lattice_smul_eq_image hσ hx
  have hI0 : I ≠ 0 := by
    rintro rfl
    have h := (c • L).ω₁_mem_lattice
    rw [← SetLike.mem_coe, hI] at h
    obtain ⟨y, hy, hy'⟩ := h
    exact (c • L).ω₁_ne_zero (by rw [← hy', (FractionalIdeal.mem_zero_iff _).mp hy, map_zero])
  refine ⟨mk O ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩, ?_⟩
  rw [homothetyClass_mk hK hσ _ hI, PeriodPairHomothetyClass.mk_smul]

/-- **The ideal class monoid of an order is the set of homothety classes of lattices stable under
`σ(O)`.** -/
def homothetyClassEquiv (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) :
    IdealClassMonoid O ≃
      {x : PeriodPairHomothetyClass // O.toSubalgebra.map σ.toIntAlgHom ≤ x.leftOrder} :=
  Equiv.ofBijective (fun c ↦ ⟨c.homothetyClass hK hσ, map_le_leftOrder_homothetyClass hK hσ c⟩)
    ⟨fun _ _ h ↦ homothetyClass_injective hK hσ (congrArg Subtype.val h),
      fun x ↦ (exists_homothetyClass_eq hK hσ x.property).imp fun _ h ↦ Subtype.ext h⟩

/-- `IdealClassMonoid.homothetyClassEquiv` sends a class to the homothety class of its lattice. -/
@[simp]
theorem coe_homothetyClassEquiv (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ)
    (c : IdealClassMonoid O) :
    (homothetyClassEquiv hK hσ c : PeriodPairHomothetyClass) = c.homothetyClass hK hσ :=
  (rfl)

end IdealClassMonoid

namespace NumberFieldOrder

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- A homothety class of lattices has multiplier ring `σ(O)` exactly when it is the lattice of a
proper ideal class. -/
theorem leftOrder_eq_map_iff_exists_homothetyClass_eq (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (x : PeriodPairHomothetyClass) :
    x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom ↔
      ∃ c : IdealClassMonoid O, c.IsProper ∧ c.homothetyClass hK hσ = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := IdealClassMonoid.exists_homothetyClass_eq hK hσ hx.ge
    exact ⟨c, (IdealClassMonoid.leftOrder_homothetyClass_eq_map_iff hK hσ c).mp hx, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact (IdealClassMonoid.leftOrder_homothetyClass_eq_map_iff hK hσ c).mpr hc

/-- **The CM dictionary for an imaginary quadratic order.** The Picard group of an order `O` of an
imaginary quadratic field oriented by `σ` is in bijection with the homothety classes of lattices
whose multiplier ring is exactly `σ(O)`: the class of an invertible ideal `I` goes to the class of
the lattice `σ(I)` (`NumberFieldOrder.picEquivHomothetyClass_mkPic`). -/
def picEquivHomothetyClass (hK : Module.finrank ℚ K = 2) (hσ : ¬ ComplexEmbedding.IsReal σ) :
    Pic O ≃ {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} :=
  Equiv.ofBijective
    (fun c ↦ ⟨(IdealClassMonoid.picEquivUnits O c : IdealClassMonoid O).homothetyClass hK hσ,
      (IdealClassMonoid.leftOrder_homothetyClass_eq_map_iff hK hσ _).mpr
        (IdealClassMonoid.isProper_of_isUnit (Units.isUnit _))⟩)
    ⟨fun _ _ h ↦ (IdealClassMonoid.picEquivUnits O).injective <| Units.val_injective <|
        IdealClassMonoid.homothetyClass_injective hK hσ (congrArg Subtype.val h),
      fun x ↦ by
        obtain ⟨c, hc, hcx⟩ :=
          (leftOrder_eq_map_iff_exists_homothetyClass_eq hK hσ x.val).mp x.property
        obtain ⟨u, rfl⟩ := (IdealClassMonoid.isProper_iff_isUnit_of_finrank_eq_two hK c).mp hc
        exact ⟨(IdealClassMonoid.picEquivUnits O).symm u, Subtype.ext (by simpa using hcx)⟩⟩

/-- `NumberFieldOrder.picEquivHomothetyClass` sends a Picard class to the homothety class of the
lattice of the corresponding unit of the ideal class monoid. -/
@[simp]
theorem coe_picEquivHomothetyClass (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (c : Pic O) :
    (picEquivHomothetyClass hK hσ c : PeriodPairHomothetyClass) =
      (IdealClassMonoid.picEquivUnits O c : IdealClassMonoid O).homothetyClass hK hσ :=
  (rfl)

/-- The Picard class of an invertible ideal `I` corresponds to the homothety class of the lattice
`σ(I)`. -/
theorem picEquivHomothetyClass_mkPic (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (I : O.invertibleProperFractionalIdeals) {L : PeriodPair}
    (hL : (L.lattice : Set ℂ) = σ '' (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)) :
    (picEquivHomothetyClass hK hσ (O.mkPic I) : PeriodPairHomothetyClass) =
      PeriodPairHomothetyClass.mk L := by
  rw [coe_picEquivHomothetyClass, IdealClassMonoid.picEquivUnits_mkPic,
    IdealClassMonoid.coe_unitsMk]
  exact IdealClassMonoid.homothetyClass_mk hK hσ _ hL

/-- The number of homothety classes of lattices with multiplier ring `σ(O)` is the Picard number
`#Pic(O)`. -/
theorem natCard_homothetyClass_leftOrder_eq_map_eq_natCard_pic (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) :
    Nat.card {x : PeriodPairHomothetyClass // x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} =
      Nat.card (Pic O) :=
  (Nat.card_congr (picEquivHomothetyClass hK hσ)).symm

/-- **The `j`-invariants with complex multiplication by `O`.** A lattice has multiplier ring
`σ(O)` exactly when its `j`-invariant is the `j`-invariant of a proper ideal class of `O`. -/
theorem leftOrder_lattice_eq_map_iff (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (L : PeriodPair) :
    L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom ↔
      ∃ c : IdealClassMonoid O, c.IsProper ∧ c.jInvariant hK hσ = L.weierstrassCurve.j := by
  rw [← PeriodPairHomothetyClass.leftOrder_mk, leftOrder_eq_map_iff_exists_homothetyClass_eq hK hσ]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← IdealClassMonoid.j_homothetyClass hK hσ, ← PeriodPairHomothetyClass.j_mk]
  exact PeriodPairHomothetyClass.j_injective.eq_iff.symm

/-- **There are exactly `#Pic(O)` `j`-invariants with complex multiplication by `O`**: the
`j`-invariants of the lattices with multiplier ring `σ(O)` form a set with `#Pic(O)` elements. -/
theorem ncard_setOf_j_eq_natCard_pic (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) :
    {z : ℂ | ∃ L : PeriodPair, L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom ∧
      L.weierstrassCurve.j = z}.ncard = Nat.card (Pic O) := by
  have h : {z : ℂ | ∃ L : PeriodPair, L.lattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom ∧
      L.weierstrassCurve.j = z} = PeriodPairHomothetyClass.j ''
        {x | x.leftOrder = O.toSubalgebra.map σ.toIntAlgHom} := by
    ext z
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨.mk L, (PeriodPairHomothetyClass.leftOrder_mk L).trans hL,
        PeriodPairHomothetyClass.j_mk L⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨L, rfl⟩ := PeriodPairHomothetyClass.mk_surjective x
      exact ⟨L, (PeriodPairHomothetyClass.leftOrder_mk L).symm.trans hx,
        (PeriodPairHomothetyClass.j_mk L).symm⟩
  rw [h, Set.ncard_image_of_injective _ PeriodPairHomothetyClass.j_injective,
    ← natCard_homothetyClass_leftOrder_eq_map_eq_natCard_pic hK hσ, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_ofPred)

end NumberFieldOrder

end TauCeti.GlobalNumberFields

namespace WeierstrassCurve

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {O : NumberFieldOrder K} {σ : K →+* ℂ}

/-- **Complex elliptic curves with complex multiplication by `O`.** An elliptic curve `E` over `ℂ`
has period-lattice multiplier ring `σ(O)` exactly when its `j`-invariant is the `j`-invariant of a
proper ideal class of `O`. -/
theorem leftOrder_periodLattice_eq_map_iff (hK : Module.finrank ℚ K = 2)
    (hσ : ¬ ComplexEmbedding.IsReal σ) (E : WeierstrassCurve ℂ) [E.IsElliptic] :
    E.periodLattice.leftOrder = O.toSubalgebra.map σ.toIntAlgHom ↔
      ∃ c : IdealClassMonoid O, c.IsProper ∧ c.jInvariant hK hσ = E.j := by
  obtain ⟨L, hL⟩ := E.exists_periodPair_lattice_eq_periodLattice
  rw [← hL, NumberFieldOrder.leftOrder_lattice_eq_map_iff hK hσ L,
    j_eq_of_periodLattice_eq hL.symm, ← PeriodPair.weierstrassCurve_j]

end WeierstrassCurve
