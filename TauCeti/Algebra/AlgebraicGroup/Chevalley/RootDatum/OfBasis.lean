/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.RootDatum.Realization
public import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.LinearAlgebra.Eigenspace.Binomial

/-!
# Realizations of a root datum from a basis of weight vectors

To give a realization of a root pairing `P` over `ℤ` with a table `c` of Chevalley constants, it is
enough to give a representation of the integral Chevalley Lie algebra of `c` on a rational vector
space `V`, and a basis of `V` over `ℚ` which consists of weight vectors with weights in the
character lattice, such that the divided powers of the root operators send every basis vector into
the integral span of the basis. The lattice is then this integral span. The binomial coefficients
of the Cartan operators preserve it automatically, because the weights are integral.

## Main definitions

* `RootPairing.ChevalleyConstants.Realization.ofBasis`: the realization on the integral span of a
  basis of weight vectors.
-/

public section

open Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace RootPairing.ChevalleyConstants.Realization

open ChevalleyLieAlgebra (cartan)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

variable {ι X Y J : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {c : P.ChevalleyConstants} (bY : Basis J ℤ Y)
  {V : Type} [AddCommGroup V] [Module ℚ V]
  (φ : ChevalleyLieAlgebra c →ₗ⁅ℤ⁆ Module.End ℚ V) {n : ℕ} (v : Basis (Fin n) ℚ V) (μ : Fin n → X)
  (hcartan : ∀ y a, φ (cartan c y) (v a) = P.toLinearMap (μ a) y • v a)
  (hroot : ∀ i k a, Associative.dividedPower k (φ (ChevalleyLieAlgebra.root c i)) (v a) ∈
    Submodule.span ℤ (Set.range v))

/-- **The realization on the integral span of a basis of weight vectors**: a representation `φ` of
the integral Chevalley Lie algebra on a rational vector space, with a basis `v` of weight vectors
with weights `μ`, such that the divided powers of the root operators preserve the integral span of
`v`.

The body is exposed because the types of the other fields depend on the representation space and
on the rank. -/
@[expose] noncomputable def ofBasis : Realization c bY where
  carrier := V
  representation := _root_.UniversalEnvelopingAlgebra.lift ℚ (φ.liftBaseChange ℚ)
  lattice := (Submodule.span ℤ (Set.range v)).toAddSubgroup
  representation_mem_lattice u hu m hm := by
    refine kostantForm_apply_mem _ _ _ (Submodule.span ℤ (Set.range v))
      (fun i k w hw ↦ ?_) (fun j k w hw ↦ ?_) u hu hm
    · rw [Associative.map_dividedPower, _root_.UniversalEnvelopingAlgebra.lift_ι_apply,
        LieHom.liftBaseChange_tmul, one_smul]
      induction hw using Submodule.span_induction with
      | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hroot i k a
      | zero => rw [map_zero]; exact zero_mem _
      | add w w' _ _ hw hw' => rw [map_add]; exact add_mem hw hw'
      | smul z w _ hw => rw [map_zsmul]; exact zsmul_mem hw z
    · rw [Ring.map_choose, _root_.UniversalEnvelopingAlgebra.lift_ι_apply,
        LieHom.liftBaseChange_tmul, one_smul]
      exact ringChoose_end_apply_mem_span_of_apply_eq_intCast_smul
        (fun a ↦ by rw [hcartan, Int.cast_smul_eq_zsmul]) k hw
  span_lattice_eq_top := by
    rw [Submodule.coe_toAddSubgroup, Submodule.span_span_of_tower, v.span_eq]
  dim := n
  basis := v.restrictScalars ℤ
  weight := μ
  representation_cartan_basis y a := by
    rw [_root_.UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.liftBaseChange_tmul, one_smul]
    exact (congrArg _ (v.restrictScalars_apply ℤ a)).trans
      ((hcartan y a).trans (congrArg _ (v.restrictScalars_apply ℤ a).symm))

/-- The representation of the realization on a basis of weight vectors is the given one. This is not
a `simp` lemma, because `simp` unfolds the canonical map into the enveloping algebra. -/
theorem ofBasis_representation_ι (x : ChevalleyLieAlgebra c) :
    (ofBasis bY φ v μ hcartan hroot).representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] x)) = φ x := by
  refine (_root_.UniversalEnvelopingAlgebra.lift_ι_apply ℚ (φ.liftBaseChange ℚ) _).trans ?_
  rw [LieHom.liftBaseChange_tmul, one_smul]

/-- The lattice of the realization on a basis of weight vectors is the integral span of the
basis. -/
@[simp]
theorem mem_ofBasis_lattice {w : V} :
    w ∈ (ofBasis bY φ v μ hcartan hroot).lattice ↔ w ∈ Submodule.span ℤ (Set.range v) :=
  Submodule.mem_toAddSubgroup _

/-- The lattice basis of the realization on a basis of weight vectors is the given basis. -/
@[simp]
theorem coe_ofBasis_basis (a : Fin n) :
    ((ofBasis bY φ v μ hcartan hroot).basis a :
      (ofBasis bY φ v μ hcartan hroot).carrier) = v a :=
  v.restrictScalars_apply ℤ a

/-- The weights of the realization on a basis of weight vectors are the given weights. -/
@[simp]
theorem ofBasis_weight (a : Fin n) : (ofBasis bY φ v μ hcartan hroot).weight a = μ a :=
  (rfl)

/-- The weight lattice of the realization on a basis of weight vectors is generated by the given
weights. -/
@[simp]
theorem weightLattice_ofBasis :
    (ofBasis bY φ v μ hcartan hroot).weightLattice = Submodule.span ℤ (Set.range μ) :=
  weightLattice_def _

end RootPairing.ChevalleyConstants.Realization
