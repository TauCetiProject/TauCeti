/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Homology.DG.Module.Right.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Right.Hom.Complex

/-!
# Functorial cohomology of differential graded right modules

A morphism of DG right modules over `A` induces a right `H(A)`-linear map on cohomology.
The map is computed on cycle representatives and respects identities, composition, and addition.
Consequently cohomology defines an additive functor from DG right modules to right modules over
`H(A)`. This is the cohomology invariant used when inverting quasi-isomorphisms of DG modules.

The map on cohomology preserves the degrees of cohomology classes
(`TauCeti.DGRightModuleHom.cohomologyMap_mem_cohomologyGrading`), so it restricts to maps
`TauCeti.DGRightModuleHom.cohomologyGradingMap` in each degree, which respect identities and
composition. These maps intertwine the actions `TauCeti.IsDGRightModule.cohomologyAction` of the
cohomology algebra (`TauCeti.DGRightModuleHom.cohomologyMap_cohomologyAction`). A morphism that
is surjective in each degree of cohomology is surjective on
cohomology (`TauCeti.DGRightModuleHom.surjective_cohomologyMap_of_forall_mem_cohomologyGrading`).

Homotopic DG module maps induce the same map on cohomology. Here a homotopy is an ordinary
right-module linear map of degree minus one with `f - g = d s + s d`, in agreement with the
existing right-module Hom complex. The equality criterion on cycles also applies without choosing
such a homotopy.

The functor exposes its object construction so its values have the advertised cohomology
carriers.

The construction uses Mathlib's `Submodule.mapQ` for descent to the quotient and the existing
right `H(A)`-action on module cohomology.

## References

* B. Keller, *Deriving DG categories*, Section 2.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uN uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}
  {h : IsDGAlgebra 𝒜 d}

namespace DGRightModuleHom

variable {M : Type uM} {N : Type uN} {P : Type uP}
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
  [AddCommGroup P] [Module R P] [Module Aᵐᵒᵖ P] [IsScalarTower R Aᵐᵒᵖ P]
  {ℳ : ℤ → Submodule R M} {𝒩 : ℤ → Submodule R N} {ℳP : ℤ → Submodule R P}
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] [DirectSum.Decomposition ℳP]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece 𝒩]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳP]
  {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dP : P →ₗ[R] P}
  {hM : IsDGRightModule h ℳ dM} {hN : IsDGRightModule h 𝒩 dN}
  {hP : IsDGRightModule h ℳP dP}

/-- A DG module map restricts to a right-linear map over the algebra of cycles. -/
def cyclesMap (f : DGRightModuleHom hM hN) : hM.cycles →ₗ[(h.cycles)ᵐᵒᵖ] hN.cycles where
  toFun z := ⟨f z, by simp [hN.mem_cycles, f.map_d, hM.mem_cycles.mp z.property]⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' a z := Subtype.ext (f.toLinearMap.map_smul (op (a.unop : A)) z)

@[simp]
theorem cyclesMap_apply_coe (f : DGRightModuleHom hM hN) (z : hM.cycles) :
    (f.cyclesMap z : N) = f (z : M) := (rfl)

/-- Restriction to cycles preserves identity morphisms. -/
@[simp]
theorem cyclesMap_id : (DGRightModuleHom.id hM).cyclesMap = LinearMap.id := by
  ext z
  simp only [cyclesMap_apply_coe, LinearMap.id_apply, id_apply]

/-- Restriction to cycles preserves composition. -/
@[simp]
theorem cyclesMap_comp (g : DGRightModuleHom hN hP) (f : DGRightModuleHom hM hN) :
    (g.comp f).cyclesMap = g.cyclesMap.comp f.cyclesMap := by
  ext z
  simp only [cyclesMap_apply_coe, LinearMap.comp_apply, comp_apply]

/-- Restriction to cycles preserves addition. -/
@[simp]
theorem cyclesMap_add (f g : DGRightModuleHom hM hN) :
    (f + g).cyclesMap = f.cyclesMap + g.cyclesMap := by
  ext z
  simp only [cyclesMap_apply_coe, LinearMap.add_apply, Submodule.coe_add, add_apply]

/-- A DG module map sends boundaries to boundaries. -/
theorem cyclesMap_mem_boundaries (f : DGRightModuleHom hM hN) {z : hM.cycles}
    (hz : z ∈ hM.boundaries) : f.cyclesMap z ∈ hN.boundaries := by
  obtain ⟨x, hx⟩ := hM.mem_boundaries.mp hz
  exact hN.mem_boundaries.mpr ⟨f x, by simp [hx, cyclesMap_apply_coe]⟩

/-- The map on cohomology, initially linear over the opposite algebra of cycles. -/
private noncomputable def cohomologyCyclesMap (f : DGRightModuleHom hM hN) :
    hM.Cohomology →ₗ[(h.cycles)ᵐᵒᵖ] hN.Cohomology :=
  hM.boundaries.mapQ hN.boundaries f.cyclesMap (fun _ hz ↦ f.cyclesMap_mem_boundaries hz)

/-- A DG module morphism induces a right-linear map over the cohomology algebra. -/
noncomputable def cohomologyMap (f : DGRightModuleHom hM hN) :
    hM.Cohomology →ₗ[(h.Cohomology)ᵐᵒᵖ] hN.Cohomology where
  toFun := f.cohomologyCyclesMap
  map_add' := map_add _
  map_smul' a x := by
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective.comp MulOpposite.unop_surjective a.unop
    simp only [Function.comp_apply] at hw
    simp only [RingHom.id_apply]
    rw [← op_unop a, ← hw, hM.op_quotientMk_smul, hN.op_quotientMk_smul]
    exact f.cohomologyCyclesMap.map_smul w x

/-- Cohomology maps send the class of a cycle to the class of its image. -/
@[simp]
theorem cohomologyMap_mk (f : DGRightModuleHom hM hN) (z : hM.cycles) :
    f.cohomologyMap (Submodule.Quotient.mk z) = Submodule.Quotient.mk (f.cyclesMap z) :=
  (rfl)

/-- Cohomology maps are linear over the ground ring. -/
theorem cohomologyMap_smul (f : DGRightModuleHom hM hN) (r : R) (x : hM.Cohomology) :
    f.cohomologyMap (r • x) = r • f.cohomologyMap x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, cohomologyMap_mk, cohomologyMap_mk,
    ← Submodule.Quotient.mk_smul]
  congr 1
  ext1
  simp

/-- Taking cohomology preserves the identity module map. -/
@[simp]
theorem cohomologyMap_id : (DGRightModuleHom.id hM).cohomologyMap = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [cohomologyMap_mk, LinearMap.id_apply]
  simp only [cyclesMap_id, LinearMap.id_apply]

/-- Taking cohomology preserves composition of module maps. -/
@[simp]
theorem cohomologyMap_comp (g : DGRightModuleHom hN hP) (f : DGRightModuleHom hM hN) :
    (g.comp f).cohomologyMap = g.cohomologyMap.comp f.cohomologyMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, cohomologyMap_mk, cyclesMap_comp]

/-- **A morphism of DG right modules preserves the degrees of cohomology classes.** -/
theorem cohomologyMap_mem_cohomologyGrading (f : DGRightModuleHom hM hN) {p : ℤ}
    {x : hM.Cohomology} (hx : x ∈ hM.cohomologyGrading p) :
    f.cohomologyMap x ∈ hN.cohomologyGrading p := by
  obtain ⟨z, hz, rfl⟩ := hM.mem_cohomologyGrading.1 hx
  rw [cohomologyMap_mk]
  exact hN.quotientMk_mem_cohomologyGrading (by
    rw [cyclesMap_apply_coe]
    exact GradedFunLike.map_mem f hz)

/-- **A morphism is surjective on cohomology when it is surjective in each degree**: the classes
of degree `p` span the cohomology. -/
theorem surjective_cohomologyMap_of_forall_mem_cohomologyGrading (f : DGRightModuleHom hM hN)
    (hf : ∀ p, ∀ y ∈ hN.cohomologyGrading p, ∃ x, f.cohomologyMap x = y) :
    Function.Surjective f.cohomologyMap := fun y ↦ by
  classical
  have hy : y ∈ LinearMap.range f.cohomologyMap := by
    rw [← DirectSum.sum_support_decompose hN.cohomologyGrading y]
    exact Submodule.sum_mem _ fun p _ ↦ hf p _ (SetLike.coe_mem _)
  exact LinearMap.mem_range.1 hy

/-- The map induced on the cohomology of degree `p` by a morphism of DG right modules. -/
noncomputable def cohomologyGradingMap (f : DGRightModuleHom hM hN) (p : ℤ) :
    hM.cohomologyGrading p →ₗ[R] hN.cohomologyGrading p where
  toFun v := ⟨f.cohomologyMap v, f.cohomologyMap_mem_cohomologyGrading v.property⟩
  map_add' v w := Subtype.ext (map_add _ (v : hM.Cohomology) w)
  map_smul' r v := Subtype.ext (f.cohomologyMap_smul r v)

/-- The map induced on the cohomology of degree `p` is the map on cohomology. -/
@[simp]
theorem coe_cohomologyGradingMap_apply (f : DGRightModuleHom hM hN) (p : ℤ)
    (v : hM.cohomologyGrading p) :
    (f.cohomologyGradingMap p v : hN.Cohomology) = f.cohomologyMap v :=
  (rfl)

/-- The map induced on the cohomology of degree `p` by the identity is the identity. -/
@[simp]
theorem cohomologyGradingMap_id (p : ℤ) :
    (DGRightModuleHom.id hM).cohomologyGradingMap p = LinearMap.id :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [coe_cohomologyGradingMap_apply, cohomologyMap_id, LinearMap.id_apply, LinearMap.id_apply]

/-- The map induced on the cohomology of degree `p` by a composite is the composite of the maps. -/
@[simp]
theorem cohomologyGradingMap_comp (g : DGRightModuleHom hN hP) (f : DGRightModuleHom hM hN)
    (p : ℤ) :
    (g.comp f).cohomologyGradingMap p = g.cohomologyGradingMap p ∘ₗ f.cohomologyGradingMap p :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [coe_cohomologyGradingMap_apply, cohomologyMap_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, coe_cohomologyGradingMap_apply, coe_cohomologyGradingMap_apply]

/-- **Cohomology maps commute with the action of the cohomology algebra**: the map induced by a
morphism of DG right modules intertwines the actions of a class `c` of `H(A)` on `H(ℳ)` and on
`H(𝒩)`. -/
@[simp]
theorem cohomologyMap_cohomologyAction (f : DGRightModuleHom hM hN) (c : h.Cohomology)
    (x : hM.Cohomology) :
    f.cohomologyMap ((hM.cohomologyAction c).unop x) =
      (hN.cohomologyAction c).unop (f.cohomologyMap x) := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [IsDGRightModule.cohomologyAction_mk_quotientMk, cohomologyMap_mk, cohomologyMap_mk,
    IsDGRightModule.cohomologyAction_mk_quotientMk, map_smul]

/-- The map induced on the cohomology of degree `p` intertwines the actions of a class of
`H⁰(A)`. -/
@[simp]
theorem cohomologyGradingMap_cohomologyGradingAction (f : DGRightModuleHom hM hN)
    {c : h.Cohomology} (hc : c ∈ h.cohomologyGrading 0) (p : ℤ) (x : hM.cohomologyGrading p) :
    f.cohomologyGradingMap p (hM.cohomologyGradingAction hc p x) =
      hN.cohomologyGradingAction hc p (f.cohomologyGradingMap p x) :=
  Subtype.ext <| by
    rw [coe_cohomologyGradingMap_apply, IsDGRightModule.coe_cohomologyGradingAction_apply,
      cohomologyMap_cohomologyAction, IsDGRightModule.coe_cohomologyGradingAction_apply,
      coe_cohomologyGradingMap_apply]

/-- Taking cohomology preserves addition of module maps. -/
@[simp]
theorem cohomologyMap_add (f g : DGRightModuleHom hM hN) :
    (f + g).cohomologyMap = f.cohomologyMap + g.cohomologyMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.add_apply, cohomologyMap_mk, cyclesMap_add,
    Submodule.Quotient.mk_add]

/-- Two DG module maps induce the same cohomology map exactly when their difference sends
all cycles to boundaries. -/
@[simp]
theorem cohomologyMap_eq_iff (f g : DGRightModuleHom hM hN) :
    f.cohomologyMap = g.cohomologyMap ↔
      ∀ z : hM.cycles, f (z : M) - g (z : M) ∈ LinearMap.range dN := by
  constructor
  · intro hfg z
    have hz := LinearMap.congr_fun hfg (Submodule.Quotient.mk z)
    rw [cohomologyMap_mk, cohomologyMap_mk, Submodule.Quotient.eq] at hz
    exact hN.mem_boundaries.mp hz
  · intro hfg
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [cohomologyMap_mk, cohomologyMap_mk, Submodule.Quotient.eq]
    exact hN.mem_boundaries.mpr (hfg z)

/-- Homotopic DG module maps induce equal right `H(A)`-linear maps on cohomology. -/
theorem cohomologyMap_eq_of_homotopy (f g : DGRightModuleHom hM hN)
    (s : dgRightModuleCochains (R := R) (A := A) (ℳ := ℳ) (ℳN := 𝒩) (-1))
    (hs : ∀ x : M, f x - g x = dN (s.val x) + s.val (dM x)) :
    f.cohomologyMap = g.cohomologyMap := by
  apply (cohomologyMap_eq_iff f g).mpr
  intro z
  refine ⟨s.val z, ?_⟩
  simp [hs, hM.mem_cycles.mp z.property]

end DGRightModuleHom

namespace DGRightModuleCat

/-- Cohomology as a functor to right modules over the cohomology algebra. -/
@[expose]
noncomputable def cohomologyFunctor :
    DGRightModuleCat.{uR, uA, uM} h ⥤ ModuleCat.{uM} (h.Cohomology)ᵐᵒᵖ where
  obj M := ModuleCat.of _ M.isDGRightModule.Cohomology
  map f := ModuleCat.ofHom f.cohomologyMap
  map_id M := by
    apply ModuleCat.hom_ext
    exact DGRightModuleHom.cohomologyMap_id
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact DGRightModuleHom.cohomologyMap_comp g f

/-- The cohomology functor takes a DG module to its cohomology right module. -/
@[simp]
theorem cohomologyFunctor_obj (M : DGRightModuleCat.{uR, uA, uM} h) :
    (cohomologyFunctor (h := h)).obj M = ModuleCat.of _ M.isDGRightModule.Cohomology :=
  (rfl)

@[simp]
theorem cohomologyFunctor_map_hom {M N : DGRightModuleCat.{uR, uA, uM} h} (f : M ⟶ N) :
    ((cohomologyFunctor (h := h)).map f).hom = f.cohomologyMap := (rfl)

/-- Cohomology of DG right modules preserves addition of morphisms. -/
instance : (cohomologyFunctor.{uR, uA, uM} (h := h)).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    exact DGRightModuleHom.cohomologyMap_add f g

end DGRightModuleCat

end TauCeti
