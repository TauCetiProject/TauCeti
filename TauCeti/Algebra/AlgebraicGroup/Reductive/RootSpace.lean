/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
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

Let `T` be a split maximal torus of a reductive group `G` over an algebraically closed field of
characteristic zero. The adjoint action of `T` decomposes `Lie G` into weight spaces. This file
proves that the weight space of the trivial character is `Lie T` and that every root space is
one-dimensional. The dimension of a root space does not change under extension of the base field,
so root spaces are lines over every field of characteristic zero.

It follows that `Lie T` is central in `Lie G` only if `T` has no roots, that is, `Lie T = Lie G`.

The Lie algebra of `G` is reductive, and `Lie T` is the sum of its centre and a Cartan subalgebra
of its derived algebra, by the criterion of `LieHom.exists_isCartanSubalgebra_eq_comap`: tangent
vectors commuting with `T` that are semisimple in a faithful representation of `G` belong to
`Lie T`. Both statements then follow from the corresponding facts for semisimple Lie algebras.

## Main declarations

* `TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff`: the zero weight space is `Lie T`.
* `TauCeti.SplitMaximalTorus.lieSubalgebra_definingIdeal_le_center_iff`: `Lie T` is central exactly
  when it is all of `Lie G`.
* `TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_eq_one`: root spaces are one-dimensional.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §13.18.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§8.1–8.4.
-/

public section

open CategoryTheory Module TauCeti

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

/-- **The Lie algebra of a maximal torus of a reductive group is the zero weight space.** -/
theorem mem_adjointWeightSpace_one_iff
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {x : Dual k (Bialgebra.CotangentSpace k H)} :
    x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 ↔
      Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  obtain ⟨C, hC, hTC⟩ := T.exists_cartan hH
  have := T.isLieAbelian_toral
  rw [← mem_toral]
  constructor
  · intro hx
    rw [hTC, ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := C.comap _),
      LieSubalgebra.mem_normalizer_iff']
    intro y hy
    rw [← hTC, mem_toral_iff] at hy
    obtain ⟨d, rfl⟩ := hy
    rw [Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace d hx,
      Derivation.algEquivSelf_apply_single_one, zero_smul]
    exact zero_mem _
  · intro hx
    obtain ⟨e, he⟩ := T.exists_regular
    refine he x ?_
    have ht := (T.mem_toral_iff _).mpr ⟨e, rfl⟩
    exact LieSubalgebra.lie_eq_zero_of_mem ht hx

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
  -- The differential of a root is nonzero on some tangent vector of `T`, which is central.
  have hw : Derivation.nontrivialAdjointWeights T.coordinateMap.hom = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun χ hχ ↦ ?_
    rw [Derivation.mem_nontrivialAdjointWeights] at hχ
    obtain ⟨e, he⟩ := SplitTorus.exists_derivation_ne_zero (R := k) (B := k) hχ.1
    refine hχ.2 ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    have h :=
      Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace e hx
    have hc : Derivation.cotangentDualLieEquiv.symm
        (derivationComp (B := k) T.coordinateMap.hom e) ∈
          LieAlgebra.center k (Dual k (Bialgebra.CotangentSpace k H)) := by
      refine (LieEquiv.apply_mem_center_iff _).mpr (hT ?_)
      rw [lieSubalgebra_definingIdeal]
      exact ⟨e, derivationCompLieHom_apply _ _⟩
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule k _ _ _).mp hc x, neg_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left he
  rw [Derivation.nontrivialAdjointWeights_eq_empty_iff] at hw
  refine eq_top_iff.mpr fun d _ ↦ ?_
  have h := (T.mem_adjointWeightSpace_one_iff hH (x := Derivation.cotangentLinearEquiv.symm d)).mp
    (hw ▸ Submodule.mem_top)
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

end TauCeti.SplitMaximalTorus
