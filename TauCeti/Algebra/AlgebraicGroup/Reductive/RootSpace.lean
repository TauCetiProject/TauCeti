/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Reductive.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Reductive.Toral

/-!
# Root spaces of a reductive group are lines

Let `T` be a split maximal torus of a reductive group `G` over a field of characteristic zero.
The adjoint action of `T` decomposes `Lie G` into weight spaces. This file proves that the weight
space of the trivial character is `Lie T`, that every root space is one-dimensional, and that twice
a root is not a root. The proofs pass to an algebraic closure, using scalar extension of weight
spaces and of the Lie algebra of `T`.

The Lie algebra of `G` is reductive, and `Lie T` is the sum of its centre and a Cartan subalgebra
of its derived algebra, by the criterion of `LieHom.exists_isCartanSubalgebra_eq_comap`: tangent
vectors commuting with `T` that are semisimple in a faithful representation of `G` belong to
`Lie T`. All three statements then follow from the corresponding facts for semisimple Lie algebras.

## Main declarations

* `TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff`: the zero weight space is `Lie T`.
* `TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_eq_one`: root spaces are one-dimensional.
* `TauCeti.SplitMaximalTorus.sq_notMem_nontrivialAdjointWeights`: twice a root is not a root.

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
    exact (T.mem_toral x).mpr
      (T.mem_lieSubalgebra_of_isSemisimple_differential V hV (he x hx) hss)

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
        Derivation.adjointWeightSpace (T.baseChange K).coordinateMap.hom 1 := by
      rw [T.adjointWeightSpace_baseChange K 1]
      exact Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem 1 hx)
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

private theorem sq_notMem_nontrivialAdjointWeights_of_isAlgClosed
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    α ^ 2 ∉ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  intro hα₂
  have := hH.hasCentralRadical_dual_cotangentSpace
  obtain ⟨C, hC, hTC⟩ := T.exists_cartan hH
  rw [Derivation.mem_nontrivialAdjointWeights] at hα hα₂
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  obtain ⟨y, hy, hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα₂.2
  obtain ⟨e, he⟩ := SplitTorus.exists_derivation_ne_zero (R := k) (B := k) hα.1
  refine hy₀ (C.eq_zero_of_forall_exists_lie_eq_two_mul_smul hx₀ (fun z hz ↦ ?_)
    (t := Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) T.coordinateMap.hom e))
    ?_ ?_)
  · rw [← hTC, mem_toral_iff] at hz
    obtain ⟨d, rfl⟩ := hz
    refine ⟨_, Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace
      d hx, ?_⟩
    rw [Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d hy,
      Derivation.algEquivSelf_apply_single_pow, Nat.cast_ofNat]
  · rw [← hTC, mem_toral_iff]
    exact ⟨e, rfl⟩
  · rw [Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hx]
    exact smul_ne_zero he hx₀

omit [IsAlgClosed k] in
/-- **Twice a root of a reductive group is not a root**, for a split maximal torus over a field of
characteristic zero. Characters are written multiplicatively, so this says that `α ^ 2` is not a
root if `α` is one. -/
theorem sq_notMem_nontrivialAdjointWeights
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    α ^ 2 ∉ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  let K := AlgebraicClosure k
  rw [← T.nontrivialAdjointWeights_baseChange K] at hα ⊢
  exact (T.baseChange K).sq_notMem_nontrivialAdjointWeights_of_isAlgClosed
    (hH.baseChange (K := K)) hα

end TauCeti.SplitMaximalTorus
