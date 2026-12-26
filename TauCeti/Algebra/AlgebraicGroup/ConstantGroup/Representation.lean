/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct

public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Representations of finite constant groups as comodules

Let `G` be a finite group and `R` a commutative ring. A representation `ρ` of the abstract group
`G` on an `R`-module `V` is the same thing as a representation of the constant group scheme
attached to `G`: the coaction is

`v ↦ ∑ g, ρ g v ⊗ δ_g`,

where `δ_g = TauCeti.ConstantGroup.delta R G g` is the indicator function of `g` in the
coordinate ring `G → R`. This file constructs this comodule and shows that the rational point `g`
of the constant group acts on `V` through `ρ g`. No finiteness or freeness is required of `V`.

## Main declarations

* `TauCeti.ConstantGroup.representationComodule`: the comodule over the coordinate ring attached
  to a representation of `G`.
* `TauCeti.ConstantGroup.basePointsRepresentation_toPoints`: the rational point `g` acts through
  `ρ g`.
* `TauCeti.ConstantGroup.IsRegularCoaction`: a comodule structure on the group algebra `R[G]`
  comes from the left regular representation, along a homomorphism to the constant group.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Section 3.3.
* J. S. Milne, *Algebraic Groups* (2017), Section 4.a.
-/

public section

open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u v w

section Comodule

variable (R : Type u) [CommRing R] {G : Type v} [Group G] [Fintype G]
variable {V : Type w} [AddCommMonoid V] [Module R V]

/-- The coaction `v ↦ ∑ g, ρ g v ⊗ δ_g` of the constant group attached to a representation. -/
private noncomputable def representationCoact (ρ : Representation R G V) :
    V →ₗ[R] V ⊗[R] coordinateRing R G :=
  ∑ g, (TensorProduct.mk R V (coordinateRing R G)).flip (delta R G g) ∘ₗ ρ g

private theorem representationCoact_apply (ρ : Representation R G V) (v : V) :
    representationCoact R ρ v = ∑ g, ρ g v ⊗ₜ[R] delta R G g := by
  simp [representationCoact]

/-- **A representation of a finite group is a representation of its constant group scheme.**
The coaction is `v ↦ ∑ g, ρ g v ⊗ δ_g`. -/
@[instance_reducible]
noncomputable def representationComodule (ρ : Representation R G V) :
    Comodule R (coordinateRing R G) V where
  coact := representationCoact R ρ
  coassoc := by
    ext v
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      representationCoact_apply, map_sum, LinearMap.rTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, comul_delta, TensorProduct.tmul_sum]
    -- Sum over the first coefficient index `h` outermost on both sides, then substitute
    -- `g ↦ h * g` on the right.
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun g h ↦ ρ g v ⊗ₜ[R] (delta R G h ⊗ₜ[R] delta R G (h⁻¹ * g)))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft h)
      (fun g ↦ ρ g v ⊗ₜ[R] (delta R G h ⊗ₜ[R] delta R G (h⁻¹ * g)))]
    simp
  lTensor_counit_comp_coact := by
    classical
    ext v
    simp only [LinearMap.coe_comp, Function.comp_apply, representationCoact_apply, map_sum,
      LinearMap.lTensor_tmul, ConvolutionDual.counit_apply, ofConv_delta_one,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single 1 (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp

/-- The coaction of `representationComodule` is `v ↦ ∑ g, ρ g v ⊗ δ_g`. -/
@[simp]
theorem representationComodule_coact_apply (ρ : Representation R G V) (v : V) :
    letI := representationComodule R ρ
    Comodule.coact (R := R) (C := coordinateRing R G) v = ∑ g, ρ g v ⊗ₜ[R] delta R G g :=
  representationCoact_apply R ρ v

/-- The rational point of the constant group given by `g` acts through `ρ g`. -/
@[simp]
theorem basePointsRepresentation_toPoints (ρ : Representation R G V) (g : G) (v : V) :
    letI := representationComodule R ρ
    Comodule.basePointsRepresentation (H := coordinateRing R G) V (toPoints R G g) v = ρ g v := by
  classical
  let := representationComodule R ρ
  rw [Comodule.basePointsRepresentation_apply, Comodule.endOfPoint_tmul, one_smul,
    TensorProduct.lid_comm, representationComodule_coact_apply]
  simp only [map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, toPoints_apply,
    eval_apply, functionAlgEquiv_apply, ofConv_delta_single, TensorProduct.rid_tmul, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Comodule

section Indicators

variable (R : Type u) [CommRing R] (G : Type v) [Fintype G]

variable (V : Type w) [AddCommMonoid V] [Module R V]

/-- The comodule of the trivial representation is the trivial comodule. -/
theorem representationComodule_trivial [Group G] :
    representationComodule R (Representation.trivial R G V) =
      Comodule.trivial (R := R) (C := coordinateRing R G) (M := V) := by
  classical
  apply Comodule.ext
  apply LinearMap.ext
  intro v
  rw [representationComodule_coact_apply, Comodule.trivial_coact_apply]
  have hsum : ∑ g : G, delta R G g = 1 := by
    simpa using (eq_sum_smul_delta R G 1).symm
  simp only [Representation.trivial_apply, ← TensorProduct.tmul_sum, hsum]

end Indicators

section Points

variable (R : Type u) [CommRing R] (G : Type v) [Group G] [Fintype G]
variable (V : Type w) [AddCommMonoid V] [Module R V] [Comodule R (coordinateRing R G) V]

/-- A comodule over the coordinate ring of a finite group is the comodule of its
base-point representation. -/
theorem representationComodule_basePointsRepresentation :
    representationComodule R
      ((Comodule.basePointsRepresentation (H := coordinateRing R G) V).comp (toPoints R G)) =
      (inferInstance : Comodule R (coordinateRing R G) V) := by
  classical
  apply Comodule.ext
  apply LinearMap.ext
  intro m
  rw [representationComodule_coact_apply]
  refine (Finset.sum_congr rfl fun g _ ↦ ?_).trans
    (LinearMap.sum_tensorComponent_tmul (delta R G) (fun g ↦ (eval R G g).toLinearMap)
      (fun x ↦ by
        simpa only [AlgHom.toLinearMap_apply, eval_apply] using (eq_sum_smul_delta R G x).symm)
      (Comodule.coact (R := R) (C := coordinateRing R G) m))
  congr 1
  simpa only [MonoidHom.comp_apply, toPoints_apply] using
    (Comodule.basePointsRepresentation_apply_eq_tensorComponent (toPoints R G g) m)

end Points

section Regular

open scoped MonoidAlgebra

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [Finite G]
  {C : Type w} [CommSemiring C] [Bialgebra R C]

/-- A coaction of `C` on the group algebra `R[G]` is the left regular representation of `G`,
inflated along the coordinate map `p` of a homomorphism to the constant group of `G`. -/
structure IsRegularCoaction (p : coordinateRing R G →ₐc[R] C) [Comodule R C R[G]] : Prop where
  /-- The coaction at an element `x` of the group is the sum of `g * x ⊗ p (δ_g)` over all `g`. -/
  coact_single [Fintype G] (x : G) :
    Comodule.coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R)) =
      ∑ g, MonoidAlgebra.single (g * x) (1 : R) ⊗ₜ[R] p (delta R G g)

variable (R G) in
/-- The comodule of the left regular representation has the regular coaction. -/
theorem isRegularCoaction_leftRegular [i : Fintype G] :
    letI := representationComodule R (Representation.leftRegular R G)
    IsRegularCoaction (BialgHom.id R (coordinateRing R G)) := by
  let := representationComodule R (Representation.leftRegular R G)
  refine ⟨fun {j} x ↦ ?_⟩
  obtain rfl := Subsingleton.elim i j
  rw [representationComodule_coact_apply]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [Representation.ofMulAction_single, smul_eq_mul, BialgHom.id_apply]

namespace IsRegularCoaction

variable {p : coordinateRing R G →ₐc[R] C} [Comodule R C R[G]] (hC : IsRegularCoaction p)
include hC

/-- A corestriction of a regular coaction is a regular coaction. -/
theorem corestrict {A : Type*} [CommSemiring A] [Bialgebra R A] (f : C →ₐc[R] A) :
    letI := Comodule.Corestrict (R := R) (M := R[G]) f.toCoalgHom
    IsRegularCoaction (f.comp p) := by
  let := Comodule.Corestrict (R := R) (M := R[G]) f.toCoalgHom
  refine ⟨fun x ↦ ?_⟩
  refine (Comodule.corestrict_coact_apply (R := R) f.toCoalgHom _).trans ?_
  rw [hC.coact_single, map_sum]
  rfl -- `LinearMap.lTensor` unfolds on pure tensors

/-- The counit `x ↦ 1` of the group algebra is equivariant. -/
theorem rTensor_counit_coact_single (x : G) :
    (Coalgebra.counit (R := R) (A := R[G])).rTensor C
        (Comodule.coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R))) =
      (1 : R) ⊗ₜ[R] (1 : C) := by
  let := Fintype.ofFinite G
  rw [hC.coact_single, map_sum]
  simp only [LinearMap.rTensor_tmul, MonoidAlgebra.counit_single, CommSemiring.counit_apply]
  rw [← TensorProduct.tmul_sum]
  exact congrArg _ (completeOrthogonalIdempotents_map_delta R G
    (p : coordinateRing R G →+* C)).complete

/-- The comultiplication `x ↦ x ⊗ x` of the group algebra is equivariant. -/
theorem rTensor_comul_coact_single (x : G) :
    (Coalgebra.comul (R := R) (A := R[G])).rTensor C
        (Comodule.coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R))) =
      Comodule.tensorCombine
        (Comodule.coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R)) ⊗ₜ[R]
          Comodule.coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R))) := by
  classical
  let := Fintype.ofFinite G
  have ho := completeOrthogonalIdempotents_map_delta (R := R) (G := G)
    (p : coordinateRing R G →+* C)
  rw [hC.coact_single, TensorProduct.sum_tmul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [LinearMap.rTensor_tmul, (MonoidAlgebra.isGroupLikeElem_single_one (g * x)).comul_eq_tmul_self]
  rw [TensorProduct.tmul_sum, map_sum, Finset.sum_eq_single g]
  · rw [Comodule.tensorCombine_tmul_tmul]
    exact (congrArg _ (ho.idem g)).symm
  · intro z _ hz
    rw [Comodule.tensorCombine_tmul_tmul]
    exact (congrArg _ (ho.ortho hz.symm)).trans (TensorProduct.tmul_zero _ _)
  · simp

/-- A point `g` of `C` over the element `y` of `G` takes `x` to `y * x`. -/
theorem lTensor_coact_single {A : Type*} [CommSemiring A] [Algebra R A] {g : C →ₐ[R] A} {y : G}
    (hg : ∀ f, g (p f) = algebraMap R A (eval R G y f)) (x : G) :
    g.toLinearMap.lTensor R[G] (Comodule.coact (R := R) (C := C) (MonoidAlgebra.single x (1 : R))) =
      MonoidAlgebra.single (y * x) (1 : R) ⊗ₜ[R] (1 : A) := by
  let := Fintype.ofFinite G
  rw [hC.coact_single, map_sum, Finset.sum_eq_single y]
  · rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hg, eval_delta_self, map_one]
  · intro z _ hz
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hg, eval_delta_of_ne _ _ hz.symm,
      map_zero, TensorProduct.tmul_zero]
  · simp

end IsRegularCoaction

end Regular

end TauCeti.ConstantGroup
