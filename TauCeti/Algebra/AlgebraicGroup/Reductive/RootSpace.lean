/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.TangentVector
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.Center.Lie
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Reductive.Toral

/-!
# Root spaces of a reductive group are lines

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero.
The adjoint action of `T` decomposes `Lie G` into weight spaces. This file
proves that the weight space of the trivial character is `Lie T` and that every root space is
one-dimensional. The proofs pass to an algebraic closure, using scalar extension of weight spaces
and of the Lie algebra of `T`.

The first statement has consequences for closed subgroups of `G`, which need no further extension of
scalars. If a cocharacter `ψ` of `T` is regular, that is, `⟨α, ψ⟩ ≠ 0` for every root `α`, then its
centralizer `Z(ψ)` is connected with Lie algebra `Lie T`, so it is `T`. A central closed subgroup of
`G` centralizes `ψ`, so it is contained in `T`. In particular `T` contains the centre of `G`, so
`Lie T` contains the centre of `Lie G`.

It follows that `Lie T` is central in `Lie G` only if `T` has no roots, that is, `Lie T = Lie G`.

The Lie algebra of `G` is reductive, and `Lie T` is the sum of its centre and a Cartan subalgebra
of its derived algebra, by the criterion of `LieHom.exists_isCartanSubalgebra_eq_comap`: tangent
vectors commuting with `T` that are semisimple in a faithful representation of `G` belong to
`Lie T`. Both statements then follow from the corresponding facts for semisimple Lie algebras.

## Main declarations

* `TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff`: the zero weight space is `Lie T`.
  In `TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff_mem_range_tangentVector` it is given
  by the additive maps on the characters.
* `TauCeti.SplitMaximalTorus.exists_forall_lie_eq_smul`: a vector of weight zero acts on the weight
  space of each character by a scalar which is additive in the character.
* `TauCeti.SplitMaximalTorus.isSemisimple_ad_of_mem_adjointWeightSpace_one`: a vector of weight zero
  is `ad`-semisimple.
* `TauCeti.SplitMaximalTorus.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal`: `T` is the
  centralizer of each of its regular cocharacters.
* `TauCeti.SplitMaximalTorus.mem_range_mapDomain_coordinateMap_iff_forall_commute`: the
  `A`-points of `T` are their own centralizer, for every algebra `A`.
* `TauCeti.SplitMaximalTorus.definingIdeal_le_of_isCentral`: `T` contains every central closed
  subgroup of `G`.
* `TauCeti.SplitMaximalTorus.center_le_lieSubalgebra_definingIdeal`: `Lie T` contains the centre of
  `Lie G`.
* `TauCeti.SplitMaximalTorus.lieSubalgebra_definingIdeal_le_center_iff`: `Lie T` is central exactly
  when it is all of `Lie G`.
* `TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_eq_one`: root spaces are one-dimensional.
* `TauCeti.SplitMaximalTorus.exists_smul_eq_of_mem_adjointWeightSpace`: a root space consists of
  the multiples of any of its nonzero vectors.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.18.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§8.1–8.4.
-/

public section

open CategoryTheory Module TauCeti
open scoped TensorProduct

universe u

attribute [local instance] Derivation.adjointComodule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- The Lie algebra of a split maximal torus, in the cotangent-dual model. -/
private noncomputable def toral (T : SplitMaximalTorus k H r) :
    LieSubalgebra k (Dual k (Bialgebra.CotangentSpace k H)) :=
  (T.definingIdeal.lieSubalgebra (B := k)).comap
    (Derivation.cotangentDualLieEquiv (R := k) (H := H)).toLieHom

omit [IsAlgClosed k] [CharZero k] in
private theorem mem_toral (T : SplitMaximalTorus k H r)
    (x : Dual k (Bialgebra.CotangentSpace k H)) :
    x ∈ T.toral ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  rw [toral, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
    Derivation.cotangentDualLieEquiv_apply]

omit [IsAlgClosed k] [CharZero k] in
private theorem mem_toral_iff (T : SplitMaximalTorus k H r)
    (x : Dual k (Bialgebra.CotangentSpace k H)) :
    x ∈ T.toral ↔ ∃ e, x = Derivation.cotangentDualLieEquiv.symm
      (derivationComp (B := k) T.coordinateMap.hom e) := by
  rw [toral, LieSubalgebra.mem_comap, lieSubalgebra_definingIdeal, LieHom.mem_range]
  refine exists_congr fun e ↦ ?_
  rw [derivationCompLieHom_apply]
  exact ⟨fun h ↦ ((LieEquiv.symm_apply_eq _).mpr h).symm,
    fun h ↦ ((LieEquiv.eq_symm_apply _).mp h).symm⟩

omit [IsAlgClosed k] [CharZero k] in
private theorem isLieAbelian_toral (T : SplitMaximalTorus k H r) : IsLieAbelian T.toral where
  trivial x y := by
    apply Subtype.ext
    apply (Derivation.cotangentDualLieEquiv (R := k) (H := H)).injective
    rw [LieEquiv.coe_toLieHom, LieSubalgebra.coe_bracket, LieEquiv.map_lie,
      Derivation.cotangentDualLieEquiv_apply, Derivation.cotangentDualLieEquiv_apply,
      ZeroMemClass.coe_zero, map_zero]
    exact T.lie_eq_zero_of_mem_lieSubalgebra_definingIdeal
      ((T.mem_toral x).mp x.property) ((T.mem_toral y).mp y.property)

omit [IsAlgClosed k] in
/-- Some tangent vector of the torus centralizes only the zero weight space. -/
private theorem exists_regular (T : SplitMaximalTorus k H r) :
    ∃ e, ∀ x : Dual k (Bialgebra.CotangentSpace k H),
      ⁅Derivation.cotangentDualLieEquiv.symm
        (derivationComp (B := k) T.coordinateMap.hom e), x⁆ = 0 →
        x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
  let π := T.coordinateMap.hom
  have hs := (Derivation.finite_nontrivialAdjointWeights π).insert 1
  obtain ⟨e, he⟩ := hs.exists_splitTorus_derivation_injOn (K := k)
  refine ⟨e, fun x hx ↦ ?_⟩
  rw [Derivation.adjointWeightSpace_eq_weightSpace,
    DiagonalizableGroup.weightSpace_eq_eigenspace_differential_of_injOn _ π e (fun y hy ↦ ?_) he
      (Set.mem_insert 1 _), End.mem_eigenspace_iff, Derivation.differential_adjointComodule, hx,
    Derivation.algEquivSelf_apply_single_one, zero_smul]
  rw [Set.mem_insert_iff, not_or] at hy
  exact (Derivation.adjointWeightSpace_eq_weightSpace π y).symm.trans
    (Derivation.adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights hy.1 hy.2)

omit [IsAlgClosed k] [CharZero k] in
private theorem isSemisimple_ad (T : SplitMaximalTorus k H r)
    (e : Derivation k _ (Bialgebra.CounitAlgebra k _ k)) :
    (LieAlgebra.ad k (Dual k (Bialgebra.CotangentSpace k H))
      (Derivation.cotangentDualLieEquiv.symm
        (derivationComp (B := k) T.coordinateMap.hom e))).IsSemisimple := by
  convert DiagonalizableGroup.isSemisimple_differential
    (V := Dual k (Bialgebra.CotangentSpace k H)) T.coordinateMap.hom e using 1
  ext1 x
  rw [Derivation.differential_adjointComodule, LieAlgebra.ad_apply]

private theorem exists_cartan
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    [LieAlgebra.HasCentralRadical k (Dual k (Bialgebra.CotangentSpace k H))] :
    ∃ C : LieSubalgebra k (LieAlgebra.derivedSeries k (Dual k (Bialgebra.CotangentSpace k H)) 1),
      C.IsCartanSubalgebra ∧ T.toral = C.comap (derivedSeriesProj k _) := by
  obtain ⟨V, hV⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  have := hV.finite
  have := T.isLieAbelian_toral
  obtain ⟨e, he⟩ := T.exists_regular
  refine LieHom.exists_isCartanSubalgebra_eq_comap
    ((Comodule.differential (R := k) (H := H) (M := V)).comp
    (Derivation.cotangentDualLieEquiv (R := k) (H := H)).toLieHom)
    (hV.differential_injective.comp (Derivation.cotangentDualLieEquiv (R := k) (H := H)).injective)
    (fun z hz ↦ ?_) T.toral (T.isSemisimple_ad e) fun x hx hss ↦ ?_
  · exact hH.isSemisimple_differential_of_mem_center V _
      ((LieEquiv.apply_mem_center_iff _).mpr hz)
  · rw [LieHom.comp_apply, LieEquiv.coe_toLieHom, Derivation.cotangentDualLieEquiv_apply] at hss
    refine (T.mem_toral x).mpr
      (T.isMaximalTorus_definingIdeal.mem_lieSubalgebra_of_isSemisimple_differential hV ?_ hss)
    -- The adjoint action of `T` fixes `x`, so `Lie T` commutes with `x`.
    intro d hd
    rw [T.lieSubalgebra_definingIdeal, LieHom.mem_range] at hd
    obtain ⟨d, rfl⟩ := hd
    rw [derivationCompLieHom_apply,
      Derivation.lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace d (he x hx),
      Derivation.algEquivSelf_apply_single_one]
    exact zero_smul k _

private theorem mem_lieSubalgebra_of_mem_adjointWeightSpace_one_of_isAlgClosed
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  obtain ⟨C, hC, hTC⟩ := T.exists_cartan hH
  rw [← mem_toral, hTC, ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := C.comap _),
    LieSubalgebra.mem_normalizer_iff']
  intro y hy
  rw [← hTC, mem_toral_iff] at hy
  obtain ⟨d, rfl⟩ := hy
  rw [Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d hx,
    Derivation.algEquivSelf_apply_single_one, zero_smul]
  exact zero_mem _

open _root_.TauCeti.CommHopfAlgCat in
omit [IsAlgClosed k] in
/-- The Lie algebra of a split maximal torus of a reductive group over a field of
characteristic zero is the zero weight space. -/
theorem mem_adjointWeightSpace_one_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  constructor
  · intro hx
    let K := AlgebraicClosure k
    have hxK : Derivation.cotangentDualBaseChangeEquiv k K H (1 ⊗ₜ[k] x) ∈
        Derivation.adjointWeightSpace (T.baseChange K).coordinateMap.hom 1 :=
      T.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace K hx 1
    have h := (T.baseChange K).mem_lieSubalgebra_of_mem_adjointWeightSpace_one_of_isAlgClosed
      (hH.baseChange (K := K)) hxK
    rw [SplitMaximalTorus.definingIdeal_baseChange] at h
    exact (cotangentDualBaseChangeEquiv_one_tmul_mem_lieSubalgebra_baseChangeHopfIdeal_iff
      T.definingIdeal x).mp h
  · intro hx
    have := T.isLieAbelian_toral
    obtain ⟨e, he⟩ := T.exists_regular
    refine he x ?_
    have ht := (T.mem_toral_iff _).mpr ⟨e, rfl⟩
    exact LieSubalgebra.lie_eq_zero_of_mem ht ((T.mem_toral x).mpr hx)

omit [IsAlgClosed k] in
/-- **The weight space of the trivial character is the Lie algebra of the torus**: it consists of
the tangent vectors of the torus given by the additive maps on its characters. -/
theorem mem_adjointWeightSpace_one_iff_mem_range_tangentVector
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      x ∈ LinearMap.range (BialgHom.tangentVector
        (X := ULift.{u} (Fin r) →₀ ℤ) T.coordinateMap.hom) := by
  rw [T.mem_adjointWeightSpace_one_iff hH, BialgHom.mem_range_tangentVector_iff,
    lieSubalgebra_definingIdeal, LieHom.mem_range]
  simp only [derivationCompLieHom_apply]

omit [IsAlgClosed k] in
/-- In a reductive group over a field of characteristic zero, a vector `h` of weight zero for a
split maximal torus acts on the weight space of each character `χ` by a scalar `c χ` which is
additive in `χ`. -/
theorem exists_forall_lie_eq_smul
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    {h : Dual k (Bialgebra.CotangentSpace k H)}
    (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    ∃ c : (ULift.{u} (Fin r) →₀ ℤ) →+ k, ∀ (χ : ULift.{u} (Fin r) →₀ ℤ),
      ∀ x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd χ),
        ⁅h, x⁆ = c χ • x := by
  obtain ⟨c, rfl⟩ := (T.mem_adjointWeightSpace_one_iff_mem_range_tangentVector hH).mp hh
  exact ⟨c.toAddMonoidHom, fun χ x hx ↦
    BialgHom.lie_tangentVector (X := ULift.{u} (Fin r) →₀ ℤ) _ c hx⟩

omit [IsAlgClosed k] in
/-- In a reductive group over a field of characteristic zero, a vector of weight zero for a split
maximal torus is `ad`-semisimple. -/
theorem isSemisimple_ad_of_mem_adjointWeightSpace_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {h : Dual k (Bialgebra.CotangentSpace k H)}
    (hh : h ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1) :
    (LieAlgebra.ad k (Dual k (Bialgebra.CotangentSpace k H)) h).IsSemisimple := by
  obtain ⟨e, rfl⟩ := (T.mem_toral_iff h).mp
    ((T.mem_toral h).mpr ((T.mem_adjointWeightSpace_one_iff hH).mp hh))
  exact T.isSemisimple_ad e

omit [IsAlgClosed k] in
/-- **The centralizer of a regular cocharacter is the maximal torus.** If `⟨α, ψ⟩ ≠ 0` for every
root `α` of a reductive group over a field of characteristic zero with split maximal torus `T`,
then `Z(ψ) = T`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_definingIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r)
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom,
      DiagonalizableGroup.pairing α ψ ≠ 0) :
    Cocharacter.leviDefiningHopfIdeal (T.coordinateMap.hom.cocharacter ψ) = T.definingIdeal := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  exact T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal_of_forall_mem
    (fun _ ↦ (T.mem_adjointWeightSpace_one_iff hH).mp) hψ

omit [IsAlgClosed k] in
/-- **The points of a split maximal torus are their own centralizer.** Let `T` be a split maximal
torus of a reductive group over a field `k` of characteristic zero, and let `A` be a commutative
`k`-algebra. A point of the group with values in `A` commutes with every `A`-point of `T` exactly
when it is an `A`-point of `T`. -/
theorem mem_range_mapDomain_coordinateMap_iff_forall_commute
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {A : Type*} [CommRing A] [Algebra k A]
    {g : WithConv (H →ₐ[k] A)} :
    g ∈ (BialgHom.mapDomain (A := A) T.coordinateMap.hom).range ↔
      ∀ t, Commute (BialgHom.mapDomain T.coordinateMap.hom t) g := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨s, rfl⟩ t
    exact (Commute.all t s).map _
  · obtain ⟨ψ, hψ⟩ := T.coordinateMap.hom.exists_forall_nontrivialAdjointWeights_pairing_ne_zero
    -- The centralizer of the torus is that of the single rational point `l(2)`, where `l` is the
    -- regular cocharacter `ψ`.
    have hu (n : ℤ) (hn : n ≠ 0) :
        IsUnit (1 - ((Units.mk0 (2 : k) two_ne_zero ^ n : kˣ) : k)) := by
      refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h2 ↦ hn ?_)
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h2
      exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).mp
        (Rat.cast_injective (α := k) (by push_cast; exact h2.symm))
    have h1 := Cocharacter.pointCentralizer_singleton_pointsHom
      (T.coordinateMap.hom.cocharacter ψ) hu
    have h2 := HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range T.coordinateMap.hom
      T.surjective (CommAlgCat.of k A)
    rw [T.leviDefiningHopfIdeal_cocharacter_eq_definingIdeal hH hψ,
      T.definingIdeal_eq_kerOfSurjective] at h1
    rw [← h1] at h2
    refine h2.le ((HopfIdeal.mem_quotientPointsSubgroup_pointCentralizer_iff _ _ _).mpr ?_)
    rintro _ rfl
    rw [Cocharacter.mapValue_pointsHom, BialgHom.pointsHom_cocharacter]
    exact h _

omit [IsAlgClosed k] in
/-- **A split maximal torus of a reductive group contains every central closed subgroup**, over a
field of characteristic zero. Hopf ideals reverse inclusions of closed subgroups. -/
theorem definingIdeal_le_of_isCentral
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {I : HopfIdeal k H} (hI : I.IsCentral) :
    T.definingIdeal ≤ I := by
  have := hH.smooth
  have := hH.geometricallyConnected.connectedSpace
  rw [T.definingIdeal_eq_kerOfSurjective]
  refine BialgHom.kerOfSurjective_le_of_isCentral T.surjective (fun x hx ↦ ?_) hI
  rw [← T.definingIdeal_eq_kerOfSurjective]
  exact (T.mem_adjointWeightSpace_one_iff hH).mp hx

omit [IsAlgClosed k] in
/-- The centre of the Lie algebra of a reductive group over a field of characteristic zero is
contained in the Lie algebra of every split maximal torus. -/
theorem center_le_lieSubalgebra_definingIdeal
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toLieSubalgebra ≤
      T.definingIdeal.lieSubalgebra (B := k) := by
  rw [← FiniteTypeCommHopfAlgCat.lieSubalgebra_centerDefiningIdeal_eq_center
    (H := FiniteTypeCommHopfAlgCat.of k H) hH.geometricallyConnected]
  exact HopfIdeal.lieSubalgebra_antitone
    (T.definingIdeal_le_of_isCentral hH (CommHopfAlgCat.isCentral_centerDefiningIdeal H))

omit [IsAlgClosed k] in
/-- **The Lie algebra of a maximal torus of a reductive group is central only if it is the whole Lie
algebra.** -/
theorem lieSubalgebra_definingIdeal_le_center_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) :
    T.definingIdeal.lieSubalgebra (B := k) ≤
        (LieAlgebra.center k (Derivation k H (Bialgebra.CounitAlgebra k H k))).toLieSubalgebra ↔
      T.definingIdeal.lieSubalgebra (B := k) = ⊤ := by
  refine ⟨fun hT ↦ ?_, fun hT x hx ↦ (LieModule.mem_maxTrivSubmodule k _ _ _).mpr fun y ↦
    T.lie_eq_zero_of_mem_lieSubalgebra_definingIdeal (hT ▸ LieSubalgebra.mem_top y) hx⟩
  -- Some tangent vector of `T` centralizes only the zero weight space. It is central, so the zero
  -- weight space is everything.
  obtain ⟨e, he⟩ := T.exists_regular
  have hc : Derivation.cotangentDualLieEquiv.symm
      (derivationComp (B := k) T.coordinateMap.hom e) ∈
        LieAlgebra.center k (Dual k (Bialgebra.CotangentSpace k H)) := by
    refine (LieEquiv.apply_mem_center_iff _).mpr (hT ?_)
    rw [lieSubalgebra_definingIdeal]
    exact ⟨e, derivationCompLieHom_apply _ _⟩
  refine eq_top_iff.mpr fun d _ ↦ ?_
  have h := (T.mem_adjointWeightSpace_one_iff hH (x := Derivation.cotangentLinearEquiv.symm d)).mp
    (he _ (by rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ _).mp hc _, neg_zero]))
  rwa [LinearEquiv.apply_symm_apply] at h

private theorem finrank_adjointWeightSpace_eq_one_of_isAlgClosed
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom α) = 1 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  obtain ⟨C, hC, hTC⟩ := T.exists_cartan hH
  rw [Derivation.mem_nontrivialAdjointWeights] at hα
  obtain ⟨e, he⟩ := SplitTorus.exists_derivation_ne_zero (R := k) (B := k) hα.1
  refine le_antisymm (C.finrank_le_one_of_forall_exists_lie_eq_smul _ (fun x hx ↦ ?_)
    (t := Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) T.coordinateMap.hom e))
    ?_ he fun w hw ↦
      Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hw) ?_
  · rw [← hTC, mem_toral_iff] at hx
    obtain ⟨d, rfl⟩ := hx
    exact ⟨_, fun w hw ↦
      Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d hw⟩
  · rw [← hTC, mem_toral_iff]
    exact ⟨e, rfl⟩
  · exact Submodule.one_le_finrank_iff.mpr hα.2

omit [IsAlgClosed k] in
/-- **Root spaces of a reductive group are one-dimensional**, for a split maximal torus over a
field of characteristic zero. -/
theorem finrank_adjointWeightSpace_eq_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom α) = 1 := by
  let K := AlgebraicClosure k
  rw [← T.finrank_adjointWeightSpace_baseChange K α]
  refine (T.baseChange K).finrank_adjointWeightSpace_eq_one_of_isAlgClosed
    (hH.baseChange (K := K)) ?_
  rwa [T.nontrivialAdjointWeights_baseChange K]

omit [IsAlgClosed k] in
/-- Every vector of the weight space of a nonzero character of a split maximal torus of a reductive
group over a field of characteristic zero is a multiple of any nonzero vector of that space. -/
theorem exists_smul_eq_of_mem_adjointWeightSpace
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : ULift.{u} (Fin r) →₀ ℤ} (hα : α ≠ 0)
    {x y : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α))
    (hx₀ : x ≠ 0)
    (hy : y ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd α)) :
    ∃ c : k, c • x = y := by
  have hw : Multiplicative.ofAdd α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    (Derivation.mem_nontrivialAdjointWeights ..).mpr
      ⟨fun h ↦ hα (ofAdd_eq_one.mp h), (Submodule.ne_bot_iff _).mpr ⟨x, hx, hx₀⟩⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hx⟩
    ((Submodule.mk_eq_zero _ hx).not.mpr hx₀)).mp
    (T.finrank_adjointWeightSpace_eq_one hH hw) ⟨y, hy⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end TauCeti.SplitMaximalTorus
