/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# Detecting central cocharacters at a single point

For a connected affine group of finite type over a field, a cocharacter is central if its
value at one unit of infinite order acts trivially on the Lie algebra. Such a unit separates
all integer weights, so the criterion
`BialgHom.centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty` applies.
This allows a calculation on rational points to establish scheme-theoretic centrality.
-/

public section

open TauCeti WithConv

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

/-- A cocharacter of a connected affine group is central if its value at a unit of infinite
order fixes every vector in the adjoint representation. -/
theorem isCentralPoint_of_basePointsAdjointLieEquiv_eq_self
    (l : H →ₐc[k] LaurentPolynomial k) (t : kˣ)
    (ht : Function.Injective fun n : ℤ ↦ t ^ n)
    (h : ∀ x, Derivation.basePointsAdjointLieEquiv (Cocharacter.pointsHom k l t) x = x) :
    HopfAlgebra.IsCentralPoint (toConv l.toAlgHom) := by
  let := Derivation.adjointComodule (R := k) (H := H)
  let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ
  have hc : HopfAlgebra.IsCentralPoint (toConv (e.toBialgHom.comp l).toAlgHom) := by
    rw [← centralizerHopfIdeal_eq_bot_iff_isCentralPoint,
      centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]
    apply Set.eq_empty_of_forall_notMem
    intro χ hχ
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective χ
    obtain ⟨hne, hspace⟩ := Derivation.mem_nontrivialAdjointWeights.mp hχ
    rw [adjointWeightSpace_eq_cocharacterWeightSpace] at hspace
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hspace
    have heig := l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace t hv
    rw [← Derivation.basePointsAdjointLieEquiv_apply, h] at heig
    have hn : n = 0 := ht (by
      simp only [zpow_zero]
      exact Units.ext (smul_left_injective k hv0 (heig.symm.trans (one_smul k v).symm)))
    exact hne (by simp [hn])
  have he := hc.mapValue e.symm.toAlgEquiv.toAlgHom
  have hcancel : AlgHom.mapValue e.symm.toAlgEquiv.toAlgHom
      (toConv (e.toBialgHom.comp l).toAlgHom) = toConv l.toAlgHom := by
    -- The two projections of the bialgebra equivalence give the same underlying algebra map.
    simpa only [AlgEquiv.mapValueMulEquiv_symm_apply, AlgEquiv.mapValueMulEquiv_apply,
      AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom] using!
      e.toAlgEquiv.mapValueMulEquiv.symm_apply_apply (toConv l.toAlgHom)
  rwa [hcancel] at he

end BialgHom
