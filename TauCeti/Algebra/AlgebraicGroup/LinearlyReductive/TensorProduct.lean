/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Isotypic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Image
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Decomposition
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Injective
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Tensor.Product
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Transport
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

/-!
# Tensor products of completely reducible representations in characteristic zero

Let `H` be a commutative Hopf algebra over a field `k` of characteristic zero, the coordinate ring
of an affine group which need not be of finite type. This file proves Chevalley's theorem: the
tensor product of two completely reducible `H`-comodules is completely reducible, with no finiteness
condition on the comodules.

For a finite-dimensional completely reducible comodule `V`, the image `A` of the group in `GL(V)` is
of finite type and `V` is a faithful completely reducible comodule of `A`. So `A` is linearly
reductive, and `V ⊗ V` is completely reducible. In terms of matrix coefficients this says that the
sum of the simple coefficient spaces of `H` is closed under multiplication, and a comodule is
completely reducible exactly when its matrix coefficients lie in that sum.

Characteristic zero is needed: in characteristic `2` the standard comodule of `SL₂` is simple, but
its tensor square is not completely reducible.

## Main results

* `TauCeti.Comodule.sSup_simpleCoefficientSubmodules_mul_le`: the sum of the simple coefficient
  spaces is closed under multiplication.
* `TauCeti.Comodule.IsCompletelyReducible.tensor`: **Chevalley's theorem**, the tensor product of
  two completely reducible comodules is completely reducible.

## References

* C. Chevalley, *Théorie des groupes de Lie*, Tome III (1955).
* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.23 and Lemma 2.27.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 22.43.
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w x

variable {k : Type u} [Field k] [CharZero k] {H : Type v} [CommRing H] [HopfAlgebra k H]

attribute [local instance] tensor Prod

/-- The tensor square of a finite-dimensional completely reducible comodule is completely reducible,
because it is a comodule of the coordinate ring of the image of the group in `GL(V)`. -/
private theorem isCompletelyReducible_tensor_self {V : Type u} [AddCommMonoid V] [Module k V]
    [ρ : Comodule k H V] [Module.Finite k V] (hV : IsCompletelyReducible k H V) :
    IsCompletelyReducible k H (V ⊗[k] V) := by
  obtain ⟨A, f, σ, hf, hfaith, rfl⟩ := exists_isFaithful_corestrict_eq (k := k) (H := H) (M := V)
  have hA := linearlyReductiveCommHopfAlgProperty_of_isFaithful_of_isCompletelyReducible A hfaith
    ((isCompletelyReducible_corestrict_iff_of_injective f.toCoalgHom hf).mp hV)
  have h := (isCompletelyReducible_corestrict_iff_of_injective (V := V ⊗[k] V) f.toCoalgHom hf).mpr
    ((linearlyReductiveCommHopfAlgProperty_iff k A.obj).mp hA).isCompletelyReducible
  rwa [f.corestrict_tensor] at h

/-- **The sum of the simple coefficient spaces is closed under multiplication.** Over a field of
characteristic zero, the product of two elements of a commutative Hopf algebra which are sums of
matrix coefficients of simple comodules is again such a sum. -/
theorem sSup_simpleCoefficientSubmodules_mul_le :
    sSup (simpleCoefficientSubmodules k H) * sSup (simpleCoefficientSubmodules k H) ≤
      sSup (simpleCoefficientSubmodules k H) := by
  rw [sSup_eq_iSup', Submodule.iSup_mul]
  refine iSup_le fun P ↦ ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun Q ↦ ?_
  obtain ⟨S, hS, hP⟩ := mem_simpleCoefficientSubmodules.mp P.property
  obtain ⟨T, hT, hQ⟩ := mem_simpleCoefficientSubmodules.mp Q.property
  have : Module.Finite k S := finite_of_isSimpleOrder (C := H)
  have : Module.Finite k T := finite_of_isSimpleOrder (C := H)
  -- Both spaces lie in the coefficient space of a copy `V` of `S × T` in the universe of `k`.
  let : AddCommGroup S := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup T := Module.addCommMonoidToAddCommGroup k
  let e := (Module.finBasis k (S × T)).equivFun
  let _ : Comodule k H (Fin (Module.finrank k (S × T)) → k) := Transport e
  have hST : IsCompletelyReducible k H (S × T) :=
    isCompletelyReducible_of_matrixCoefficientSubmodule_le_sSup <| by
      rw [matrixCoefficientSubmodule_prod, ← hP, ← hQ]
      exact sup_le (le_sSup P.property) (le_sSup Q.property)
  have hV := isCompletelyReducible_tensor_self
    ((isCompletelyReducible_transport_iff (C := H) k e).mpr hST)
  refine le_trans ?_ (hV.matrixCoefficientSubmodule_le_sSup.trans (sSup_eq_iSup' _).le)
  rw [matrixCoefficientSubmodule_tensor, matrixCoefficientSubmodule_transport,
    matrixCoefficientSubmodule_prod, hP, hQ]
  exact mul_le_mul' le_sup_left le_sup_right

/-- **Chevalley's theorem.** Over a field of characteristic zero, the tensor product of two
completely reducible comodules of a commutative Hopf algebra is completely reducible. The Hopf
algebra need not be of finite type, and the comodules need not be finite-dimensional. -/
theorem IsCompletelyReducible.tensor {M : Type w} [AddCommMonoid M] [Module k M] [Comodule k H M]
    {N : Type x} [AddCommMonoid N] [Module k N] [Comodule k H N]
    (hM : IsCompletelyReducible k H M) (hN : IsCompletelyReducible k H N) :
    IsCompletelyReducible k H (M ⊗[k] N) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup k
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup k
  refine isCompletelyReducible_of_matrixCoefficientSubmodule_le_sSup
    (matrixCoefficientSubmodule_le fun φ z ↦ ?_)
  -- The vectors whose coefficient against `φ` lies in the sum of the simple coefficient spaces.
  let P := (sSup (simpleCoefficientSubmodules k H)).comap
    (matrixCoefficientHom (R := k) (C := H) φ).toLinearMap
  suffices h : ⊤ ≤ P by simpa [P] using h (Submodule.mem_top (x := z))
  rw [← TensorProduct.map₂_mk_top_top_eq_top, ← Subcomodule.top_toSubmodule (C := H) (M := M),
    ← Subcomodule.top_toSubmodule (C := H) (M := N),
    ← isCompletelyReducible_iff_sSup_atoms_eq_top.mp hM,
    ← isCompletelyReducible_iff_sSup_atoms_eq_top.mp hN,
    Subcomodule.sSup_toSubmodule, Subcomodule.sSup_toSubmodule, Submodule.map₂_iSup_left]
  refine iSup_le fun S ↦ ?_
  rw [Submodule.map₂_iSup_right]
  refine iSup_le fun T ↦ Submodule.map₂_le.mpr fun s hs t ht ↦ ?_
  have := Subcomodule.isSimpleOrder_of_isAtom S.property
  have := Subcomodule.isSimpleOrder_of_isAtom T.property
  have : Module.Finite k S.val := finite_of_isSimpleOrder (C := H)
  -- Such a coefficient on `s ⊗ₜ t` is a coefficient of `S ⊗ T`.
  let i := Hom.tensorMap (Subcomodule.subtype S.val) (Subcomodule.subtype T.val)
  have hst : i ((⟨s, hs⟩ : S.val) ⊗ₜ[k] (⟨t, ht⟩ : T.val)) = s ⊗ₜ[k] t := by simp [i]
  rw [Submodule.mem_comap, Hom.coe_toLinearMap, matrixCoefficientHom_apply,
    TensorProduct.mk_apply, ← hst, matrixCoefficient_map]
  refine sSup_simpleCoefficientSubmodules_mul_le (mul_le_mul'
    (le_sSup (matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules (M := S.val)))
    (le_sSup (matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules (M := T.val))) ?_)
  rw [← matrixCoefficientSubmodule_tensor]
  exact matrixCoefficient_mem_submodule _ _

/-- Every comodule of the group algebra of a commutative group is completely reducible, so the
theorem applies to every pair of representations of a diagonalizable group. -/
example {X : Type v} [CommGroup X] {M : Type w} [AddCommMonoid M] [Module k M]
    [Comodule k (MonoidAlgebra k X) M] {N : Type x} [AddCommMonoid N] [Module k N]
    [Comodule k (MonoidAlgebra k X) N] : IsCompletelyReducible k (MonoidAlgebra k X) (M ⊗[k] N) :=
  (isCompletelyReducible_monoidAlgebra k X M).tensor (isCompletelyReducible_monoidAlgebra k X N)

end TauCeti.Comodule
