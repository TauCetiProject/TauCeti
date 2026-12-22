/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Lie
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Tangent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Reductive.Differential
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
import TauCeti.Algebra.AlgebraicGroup.Torus.Differential
import TauCeti.Algebra.Lie.Reductive.Toral

/-!
# Root spaces of a reductive group are lines

Let `T` be a split maximal torus of a reductive group `G` over an algebraically closed field of
characteristic zero. The adjoint action of `T` decomposes `Lie G` into weight spaces. This file
proves that the weight space of the trivial character is `Lie T` and that every root space is
one-dimensional.

The Lie algebra of `G` is reductive, and `Lie T` is the sum of its centre and a Cartan subalgebra
of its derived algebra, by the criterion of `TauCeti.exists_isCartanSubalgebra_eq_comap`: tangent
vectors commuting with `T` that are semisimple in a faithful representation of `G` belong to
`Lie T`. Both statements then follow from the corresponding facts for semisimple Lie algebras.

## Main declarations

* `Derivation.lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace`: a tangent vector
  of a diagonalizable group acts on an adjoint weight space through the differential of its weight.
* `TauCeti.SplitMaximalTorus.lieSubalgebra_definingIdeal`: `Lie T` is the image of the differential
  of the inclusion of `T`.
* `TauCeti.SplitMaximalTorus.mem_adjointWeightSpace_one_iff`: the zero weight space is `Lie T`.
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

namespace Derivation

/-- A tangent vector coming from a diagonalizable group brackets with an adjoint weight vector
through the differential of its weight. -/
theorem lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace {R H M : Type u}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] [CommGroup M]
    (π : H →ₐc[R] MonoidAlgebra R M)
    (e : Derivation R (MonoidAlgebra R M) (Bialgebra.CounitAlgebra R (MonoidAlgebra R M) R))
    {α : M} {x : Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    ⁅cotangentDualLieEquiv.symm (derivationComp (B := R) π e), x⁆ =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R M) R
        (e (MonoidAlgebra.single α 1)) • x := by
  rw [← differential_adjointComodule]
  exact DiagonalizableGroup.differential_of_mem_weightSpace _ π e
    ((adjointWeightSpace_eq_weightSpace π α).le hx)

/-- The bracket formula `[dπ(e), x] = α(e) • x` for an adjoint weight vector `x` of weight `α`, in
the derivation model of the Lie algebra. -/
theorem lie_derivationComp_cotangentLinearEquiv_of_mem_adjointWeightSpace {R H M : Type u}
    [CommRing R] [CommRing H] [HopfAlgebra R H] [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)] [CommGroup M]
    (π : H →ₐc[R] MonoidAlgebra R M)
    (e : Derivation R (MonoidAlgebra R M) (Bialgebra.CounitAlgebra R (MonoidAlgebra R M) R))
    {α : M} {x : Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    ⁅derivationComp (B := R) π e, cotangentLinearEquiv (B := R) x⁆ =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R M) R
        (e (MonoidAlgebra.single α 1)) • cotangentLinearEquiv (B := R) x := by
  have h := congrArg (cotangentDualLieEquiv (R := R) (H := H))
    (lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace π e hx)
  rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, cotangentDualLieEquiv_apply,
    cotangentDualLieEquiv_apply] at h
  exact h.trans ((cotangentLinearEquiv (R := R) (A := H) (B := R)).map_smul _ x)

end Derivation

namespace TauCeti.SplitMaximalTorus

/-- The Lie algebra of a split maximal torus is the image of the differential of its inclusion. -/
theorem lieSubalgebra_definingIdeal {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r) :
    T.definingIdeal.lieSubalgebra (B := R) =
      (derivationCompLieHom (B := R) T.coordinateMap.hom).range := by
  rw [← HopfIdeal.lieSubalgebra_kerOfSurjective _ T.surjective]
  congr 1
  ext x
  simp

/-- The Lie algebra of a split maximal torus is abelian: two of its tangent vectors commute. -/
theorem lie_eq_zero_of_mem_lieSubalgebra_definingIdeal {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r)
    {x y : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hx : x ∈ T.definingIdeal.lieSubalgebra (B := R))
    (hy : y ∈ T.definingIdeal.lieSubalgebra (B := R)) : ⁅x, y⁆ = 0 := by
  rw [lieSubalgebra_definingIdeal, LieHom.mem_range] at hx hy
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  rw [← LieHom.map_lie, trivial_lie_zero, map_zero]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem map_mem_center {L L' : Type*} [LieRing L] [LieAlgebra k L] [LieRing L']
    [LieAlgebra k L'] (ψ : L ≃ₗ⁅k⁆ L') {z : L} (hz : z ∈ LieAlgebra.center k L) :
    ψ z ∈ LieAlgebra.center k L' := by
  rw [LieModule.mem_maxTrivSubmodule] at hz ⊢
  intro d
  rw [← ψ.apply_symm_apply d, ← LieEquiv.map_lie, hz, map_zero]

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
    obtain ⟨d, hd⟩ := (T.mem_toral_iff x).mp x.property
    obtain ⟨e, he⟩ := (T.mem_toral_iff y).mp y.property
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, hd, he, ← LieEquiv.map_lie, ← derivationCompLieHom_apply,
      ← derivationCompLieHom_apply, ← LieHom.map_lie, trivial_lie_zero, map_zero, map_zero]
    rfl

omit [IsAlgClosed k] in
/-- Some tangent vector of the torus centralizes only the zero weight space. -/
private theorem exists_regular (T : SplitMaximalTorus k H r) :
    ∃ e, ∀ x : Dual k (Bialgebra.CotangentSpace k H),
      ⁅Derivation.cotangentDualLieEquiv.symm
        (derivationComp (B := k) T.coordinateMap.hom e), x⁆ = 0 →
        x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1 := by
  let π := T.coordinateMap.hom
  obtain ⟨e, he⟩ := SplitTorus.exists_derivation_injOn (K := k)
    ((Derivation.finite_nontrivialAdjointWeights π).insert 1)
  refine ⟨e, fun x hx ↦ ?_⟩
  rw [Derivation.adjointWeightSpace_eq_weightSpace,
    DiagonalizableGroup.weightSpace_eq_eigenspace_differential_of_injOn _ π e (fun y hy ↦ ?_) he
      (Set.mem_insert 1 _), End.mem_eigenspace_iff, Derivation.differential_adjointComodule, hx,
    ← MonoidAlgebra.one_def, Derivation.map_one_eq_zero, map_zero, zero_smul]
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
  refine exists_isCartanSubalgebra_eq_comap ((Comodule.differential (R := k) (H := H) (M := V)).comp
    (Derivation.cotangentDualLieEquiv (R := k) (H := H)).toLieHom)
    (hV.differential_injective.comp (Derivation.cotangentDualLieEquiv (R := k) (H := H)).injective)
    (fun z hz ↦ ?_) T.toral (T.isSemisimple_ad e) fun x hx hss ↦ ?_
  · exact hH.isSemisimple_differential_of_mem_center V _ (map_mem_center _ hz)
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
    rw [Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace _ d hx,
      ← MonoidAlgebra.one_def, Derivation.map_one_eq_zero, map_zero, zero_smul]
    exact zero_mem _
  · intro hx
    obtain ⟨e, he⟩ := T.exists_regular
    refine he x ?_
    have ht := (T.mem_toral_iff _).mpr ⟨e, rfl⟩
    exact congrArg Subtype.val (trivial_lie_zero T.toral T.toral ⟨_, ht⟩ ⟨x, hx⟩)

/-- **Root spaces of a reductive group are one-dimensional.** -/
theorem finrank_adjointWeightSpace_eq_one
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (T : SplitMaximalTorus k H r) {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    (hα : α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom) :
    finrank k (Derivation.adjointWeightSpace T.coordinateMap.hom α) = 1 := by
  have := hH.hasCentralRadical_dual_cotangentSpace
  obtain ⟨C, hC, hTC⟩ := T.exists_cartan hH
  rw [Derivation.mem_nontrivialAdjointWeights] at hα
  obtain ⟨e, he⟩ := SplitTorus.exists_derivation_injOn (K := k) (s := {1, α}) (Set.toFinite _)
  refine le_antisymm (finrank_le_one_of_forall_exists_lie_eq_smul C _ (fun x hx ↦ ?_)
    (t := Derivation.cotangentDualLieEquiv.symm (derivationComp (B := k) T.coordinateMap.hom e))
    ?_ (fun h ↦ ?_) fun w hw ↦
      Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace _ e hw) ?_
  · rw [← hTC, mem_toral_iff] at hx
    obtain ⟨d, rfl⟩ := hx
    exact ⟨_, fun w hw ↦
      Derivation.lie_cotangentDualLieEquiv_symm_derivationComp_of_mem_adjointWeightSpace _ d hw⟩
  · rw [← hTC, mem_toral_iff]
    exact ⟨e, rfl⟩
  · refine hα.1 (he (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _) (h.trans ?_))
    exact (((congrArg (fun y ↦ Bialgebra.CounitAlgebra.algEquivSelf k _ k (e y))
      MonoidAlgebra.one_def.symm).trans (congrArg _ e.map_one_eq_zero)).trans (map_zero _)).symm
  · exact Submodule.one_le_finrank_iff.mpr hα.2

end TauCeti.SplitMaximalTorus
