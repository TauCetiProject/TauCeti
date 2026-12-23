/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Hodge
public import TauCeti.Algebra.Coalgebra.Comodule.TensorAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorAlgebra.BaseChange
public import TauCeti.LinearAlgebra.TensorAlgebra.Grading

/-!
# Hodge components of the tensor algebra of a representation of the Deligne torus

Let the Deligne torus `S` act on a real algebra `B` by algebra automorphisms, that is, let `B` be
a comodule algebra over `O(S)`. Then Hodge types add under multiplication: the Hodge components
`B^{p,q}` grade the algebra `ℂ ⊗[ℝ] B`.

For a real representation `V` of `S` this applies to the tensor algebra `T(V)`. Under the
identification `ℂ ⊗[ℝ] T(V) ≃ T(ℂ ⊗[ℝ] V)` the Hodge component `T(V)^{p,q}` is spanned by the
products `v₁ ⊗ ⋯ ⊗ vₘ` of vectors `vᵢ ∈ V^{pᵢ,qᵢ}` with `∑ pᵢ = p` and `∑ qᵢ = q`. For `V = W × Wᵛ`
this describes the types of the mixed tensors of `W`.

## Main definitions

* `TauCeti.DeligneTorus.hodgeGrading V`: the grading of `ℂ ⊗[ℝ] V` by the Hodge components.

## Main results

* `TauCeti.DeligneTorus.map_mem_hodgeComponent`: morphisms of representations preserve Hodge types.
* `TauCeti.DeligneTorus.gradedMonoid_hodgeComponent`: Hodge types add under multiplication in a
  comodule algebra.
* `TauCeti.DeligneTorus.hodgeComponent_tensorAlgebra`: **the Hodge components of `T(V)`** are the
  pieces of the grading of `T(ℂ ⊗[ℝ] V)` induced by the Hodge decomposition of `V`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §2, *Hodge structures as representations of
  `S`*, pp. 26–27.
-/

public section

open TauCeti.Algebra
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-! ### Functoriality -/

section Map

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V]
  [AddCommGroup W] [Module ℝ W] [Comodule ℝ S W]

/-- **Morphisms of representations preserve Hodge types**: the complexification of a morphism
`V → W` of representations of `S` maps `V^{p,q}` into `W^{p,q}`. -/
theorem map_mem_hodgeComponent (f : Comodule.Hom ℝ S V W) {p q : ℤ} {v : ℂ ⊗[ℝ] V}
    (hv : v ∈ hodgeComponent V p q) :
    f.toLinearMap.baseChange ℂ v ∈ hodgeComponent W p q := by
  have hcomm (v : ℂ ⊗[ℝ] V) : LinearMap.rTensor W (IsScalarTower.toAlgHom ℝ ℂ
      (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap (f.toLinearMap.baseChange ℂ v) =
      f.toLinearMap.baseChange (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))
        (LinearMap.rTensor V (IsScalarTower.toAlgHom ℝ ℂ
          (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap v) := by
    induction v using TensorProduct.inductionOn with
    | tmul c x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [mem_hodgeComponent_iff] at hv ⊢
  have h := LinearMap.congr_fun (Comodule.baseChange_comp_endOfPoint f splittingPoint.ofConv)
    (LinearMap.rTensor V (IsScalarTower.toAlgHom ℝ ℂ
      (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap v)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_smul] at h
  rw [hcomm, ← h]

end Map

/-! ### Comodule algebras -/

section Algebra

variable {B : Type*} [Ring B] [Algebra ℝ B] [ρ : Comodule ℝ S B]

/-- **Hodge types add under multiplication.** If `S` acts on `B` by algebra automorphisms, the
Hodge components of `B` form a graded monoid in `ℂ ⊗[ℝ] B`: `1` has type `(0, 0)` and
`B^{p,q} B^{p',q'} ⊆ B^{p+p',q+q'}`. -/
theorem gradedMonoid_hodgeComponent (h : IsRightComoduleAlgebra ρ) :
    SetLike.GradedMonoid fun pq : ℤ × ℤ ↦ hodgeComponent B pq.1 pq.2 := by
  let φ : ℂ ⊗[ℝ] B →ₐ[ℝ] MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)) ⊗[ℝ] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℝ ℂ _) (AlgHom.id ℝ B)
  have hφ (x : ℂ ⊗[ℝ] B) : LinearMap.rTensor B (IsScalarTower.toAlgHom ℝ ℂ
      (MonoidAlgebra ℂ (Multiplicative (ℤ × ℤ)))).toLinearMap x = φ x := by
    induction x using TensorProduct.inductionOn with
    | tmul c x => simp [φ]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine { one_mem := ?_, mul_mem := fun pq pq' x y hx hy ↦ ?_ }
  · rw [mem_hodgeComponent_iff, hφ, map_one, h.endOfPoint_one, Prod.fst_zero, Prod.snd_zero,
      neg_zero, Prod.mk_zero_zero, ofAdd_zero, ← MonoidAlgebra.one_def, one_smul]
  · rw [mem_hodgeComponent_iff, hφ] at hx hy ⊢
    rw [map_mul, h.endOfPoint_mul, hx, hy, smul_mul_smul_comm, MonoidAlgebra.single_mul_single,
      mul_one, ← ofAdd_add, Prod.mk_add_mk, ← neg_add, ← neg_add, Prod.fst_add, Prod.snd_add]

end Algebra

/-! ### The tensor algebra -/

section TensorAlgebra

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [Comodule ℝ S V]

/-- The grading of the complexification `ℂ ⊗[ℝ] V` of a representation of `S` by its Hodge
components `V^{p,q}`. -/
noncomputable def hodgeGrading : InternalGrading ℂ (ℂ ⊗[ℝ] V) (ℤ × ℤ) :=
  ⟨fun pq ↦ hodgeComponent V pq.1 pq.2, isInternal_hodgeComponent V⟩

/-- The piece of degree `(p, q)` of `hodgeGrading V` is `V^{p,q}`. -/
@[simp]
theorem hodgeGrading_piece (pq : ℤ × ℤ) :
    (hodgeGrading V).piece pq = hodgeComponent V pq.1 pq.2 :=
  (rfl)

attribute [local instance] Comodule.tensorAlgebra

/-- **The Hodge components of the tensor algebra.** Under `ℂ ⊗[ℝ] T(V) ≃ T(ℂ ⊗[ℝ] V)`, the
component `T(V)^{p,q}` is the piece of degree `(p, q)` of the grading of `T(ℂ ⊗[ℝ] V)` induced by
the Hodge decomposition of `V`: it is spanned by the products of vectors `vᵢ ∈ V^{pᵢ,qᵢ}` with
`∑ pᵢ = p` and `∑ qᵢ = q` (`TauCeti.tensorAlgebraPiece_eq_span`). -/
theorem hodgeComponent_tensorAlgebra (p q : ℤ) :
    hodgeComponent (TensorAlgebra ℝ V) p q =
      (tensorAlgebraPiece (hodgeGrading V) (p, q)).map
        (TensorAlgebra.baseChangeEquiv ℝ V ℂ).symm.toLinearMap := by
  let e := (TensorAlgebra.baseChangeEquiv ℝ V ℂ).symm
  let T : InternalGrading ℂ (TensorAlgebra ℂ (ℂ ⊗[ℝ] V)) (ℤ × ℤ) :=
    ⟨tensorAlgebraPiece (hodgeGrading V), isInternal_tensorAlgebraPiece _⟩
  have _ := gradedMonoid_hodgeComponent (Comodule.isRightComoduleAlgebra_tensorAlgebra ℝ S V)
  have hle : (T.map e.toLinearEquiv).piece ≤
      fun pq ↦ hodgeComponent (TensorAlgebra ℝ V) pq.1 pq.2 := fun pq ↦ by
    rw [InternalGrading.map_piece, Submodule.map_le_iff_le_comap]
    refine tensorAlgebraPiece_le fun n d x hx hd ↦ ?_
    have hmem := SetLike.list_prod_ofFn_mem_graded
      (A := fun pq : ℤ × ℤ ↦ hodgeComponent (TensorAlgebra ℝ V) pq.1 pq.2) d
      (fun i ↦ e (TensorAlgebra.ι ℂ (x i))) fun i ↦ by
        simpa [e] using map_mem_hodgeComponent (Comodule.Hom.tensorAlgebraι ℝ S V) (hx i)
    rw [List.sum_ofFn, hd] at hmem
    simpa [TensorAlgebra.tprod_apply, List.map_ofFn, Function.comp_def, map_list_prod] using hmem
  have hpq := (congrFun (((isInternal_hodgeComponent (TensorAlgebra ℝ V)).submodule_iSupIndep
    |>.le_iff_eq_of_iSup_eq_top (T.map e.toLinearEquiv).isInternal.submodule_iSup_eq_top).mp hle)
      (p, q)).symm
  rwa [InternalGrading.map_piece] at hpq

/-- A tensor over `ℂ ⊗[ℝ] V` lies in the piece of degree `(p, q)` of the grading induced by the
Hodge decomposition exactly when it is of Hodge type `(p, q)` as an element of `ℂ ⊗[ℝ] T(V)`. -/
theorem baseChangeEquiv_mem_tensorAlgebraPiece_iff {p q : ℤ} {x : ℂ ⊗[ℝ] TensorAlgebra ℝ V} :
    TensorAlgebra.baseChangeEquiv ℝ V ℂ x ∈ tensorAlgebraPiece (hodgeGrading V) (p, q) ↔
      x ∈ hodgeComponent (TensorAlgebra ℝ V) p q := by
  rw [hodgeComponent_tensorAlgebra]
  exact (Submodule.mem_map_equiv (e := (TensorAlgebra.baseChangeEquiv ℝ V ℂ).symm.toLinearEquiv)
    _).symm

end TensorAlgebra

end TauCeti.DeligneTorus
