/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.EndOrder
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Adjoint
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Chain

/-!
# The involution of the order of endomorphisms preserving the lattices of a PEL datum

Let `E` be the order of `B`-linear endomorphisms of `V` which preserve the lattices of a PEL datum
over `O`. If `K` is the fraction field of `O` and the lattices are reflexive, the adjoint `f*` for
the form of an element `f` of `E` lies again in `E`: the set of lattices contains the dual of each
of its members. We construct the involution `f ↦ f*` of `E` from the adjoint for the polarization of
the system of lattices, and characterize it by `(f* v, w) = (v, f w)` for `v` and `w` in `V`. This
is an integral version of `TauCeti.RationalPELDatum.centralizerInvolution`.

The similitudes of `E` with this involution are the automorphisms `g` of `V` which map every lattice
onto itself and satisfy `(g v, g w) = c (v, w)` for a unit `c` of `O`.

## Main definitions

* `TauCeti.PELDatum.endOrderInvolution`: the involution of `E`.

## Main results

* `TauCeti.PELDatum.form_endOrderInvolution_left`,
  `TauCeti.PELDatum.eq_unop_endOrderInvolution_iff`: the characterization by the form.
* `TauCeti.PELDatum.mem_similitudes_endOrderInvolution_iff`: the similitudes of `E`.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Definition 3.18.
-/

public section

noncomputable section

namespace TauCeti.PELDatum

open ELDatum MulOpposite

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] (D : PELDatum O K B V) [IsFractionRing O K]
  [∀ Λ : D.Lattice, Module.IsReflexive O Λ.toSubmodule]

/-- **The involution** `f ↦ f*` of the order of `B`-linear endomorphisms of `V` preserving the
lattices of a PEL datum, given by the adjoint for the form (`form_endOrderInvolution_left`). It is
constructed from the adjoint for the polarization of the system of lattices. -/
def endOrderInvolution : D.endOrder ≃ₐ[O] D.endOrderᵐᵒᵖ :=
  (D.endOrderEquiv.trans D.latticePolarization.adjointAlgEquiv).trans
    (AlgEquiv.op D.endOrderEquiv.symm)

/-- On the system of lattices, the involution is the adjoint for the polarization. -/
@[simp]
theorem endOrderToHom_endOrderInvolution (f : D.endOrder) :
    D.endOrderToHom (D.endOrderInvolution f).unop =
      D.latticePolarization.adjoint (D.endOrderToHom f) := by
  simp [endOrderInvolution]

/-- The involution of `endOrder` is an involution: `f** = f`. -/
@[simp]
theorem endOrderInvolution_unop_endOrderInvolution (f : D.endOrder) :
    D.endOrderInvolution (D.endOrderInvolution f).unop = op f :=
  unop_injective <| D.endOrderToHom_injective <| by simp

/-- The inverse of the involution is the involution, read in the opposite algebra. -/
@[simp]
theorem endOrderInvolution_symm_apply (f : D.endOrderᵐᵒᵖ) :
    D.endOrderInvolution.symm f = (D.endOrderInvolution f.unop).unop := by
  rw [AlgEquiv.symm_apply_eq, endOrderInvolution_unop_endOrderInvolution, op_unop]

variable {D}

/-- **The involution of the order of endomorphisms preserving the lattices is the adjoint for the
form**: `(f* v, w) = (v, f w)` for all `v` and `w` in `V`. -/
@[simp]
theorem form_endOrderInvolution_left (f : D.endOrder) (v w : V) :
    D.form ((D.endOrderInvolution f).unop.val v) w = D.form v (f.val w) := by
  have := IsDomain.of_faithfulSMul O K
  obtain ⟨Λ⟩ := (inferInstance : Nonempty D.Lattice)
  -- the equation holds for multiples of `v` and `w` which lie in `Λ` and `Λ*`
  obtain ⟨a, ha, hav⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K Λ.toSubmodule
    Submodule.IsFullLattice.span_eq_top v
  obtain ⟨b, hb, hbw⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K (D.dual Λ).toSubmodule
    Submodule.IsFullLattice.span_eq_top w
  have h : D.form ((D.endOrderInvolution f).unop.val (a • v)) (b • w) =
      D.form (a • v) (f.val (b • w)) := by
    have key := D.latticePolarization.pairing_adjoint_hom_left (D.endOrderToHom f) Λ
      (⟨a • v, hav⟩ : Λ.toSubmodule) (⟨b • w, hbw⟩ : (D.dual Λ).toSubmodule)
    rw [← endOrderToHom_endOrderInvolution] at key
    -- the modules of `D.latticeSystem` are the lattices by definition
    have h' := (D.algebraMap_latticePolarization_pairing Λ _ _).symm.trans
      ((congrArg (algebraMap O K) key).trans (D.algebraMap_latticePolarization_pairing Λ _ _))
    rwa [coe_endOrderToHom_hom, coe_endOrderToHom_hom] at h'
  simp only [LinearMap.map_smul_of_tower, LinearMap.smul_apply] at h
  exact smul_right_injective K hb (smul_right_injective K ha (by simpa [smul_comm a b] using h))

/-- The involution can also be moved from the second argument of the form to the first:
`(v, f* w) = (f v, w)`. -/
theorem form_endOrderInvolution_right (f : D.endOrder) (v w : V) :
    D.form v ((D.endOrderInvolution f).unop.val w) = D.form (f.val v) w := by
  rw [← form_endOrderInvolution_left, endOrderInvolution_unop_endOrderInvolution, unop_op]

/-- The endomorphism `f*` is the only one with `(f* v, w) = (v, f w)` for all `v` and `w`. -/
theorem eq_unop_endOrderInvolution_iff {f g : D.endOrder} :
    g = (D.endOrderInvolution f).unop ↔ ∀ v w, D.form (g.val v) w = D.form v (f.val w) := by
  refine ⟨fun h v w ↦ h ▸ form_endOrderInvolution_left f v w, fun h ↦ ?_⟩
  ext v
  refine sub_eq_zero.1 (D.nondegenerate.1 _ fun w ↦ ?_)
  simp [h]

/-- The similitudes of the order of endomorphisms preserving the lattices are the pairs `(g, c)`
with `(g v, g w) = c (v, w)` for all `v` and `w` in `V`. -/
theorem mem_similitudes_endOrderInvolution_iff {x : D.endOrderˣ × Oˣ} :
    x ∈ D.endOrderInvolution.similitudes ↔ ∀ v w,
      D.form (x.1.val.val v) (x.1.val.val w) = (x.2 : O) • D.form v w := by
  rw [AlgEquiv.mem_similitudes_iff]
  refine ⟨fun h v w ↦ ?_, fun h ↦ ?_⟩
  · have := congr(D.form ($(h).val v) w)
    simpa [Module.algebraMap_end_apply] using this
  · ext v
    refine sub_eq_zero.1 (D.nondegenerate.1 _ fun w ↦ ?_)
    simp [h]

end TauCeti.PELDatum
