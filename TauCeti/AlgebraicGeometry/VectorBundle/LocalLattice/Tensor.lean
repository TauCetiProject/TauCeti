/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.TensorSections
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Basic

/-!
# Local lattices of tensor products

The tensor comparison on generic fibers identifies the lattice of the tensor product
with the span over the local ring of pure tensors from the two lattices.

* `map_localLattice_tensor_eq_span` gives the comparison at each point.
* `existsUnique_genericFiber_map_eq_δ_comp_iff` tests extension of a generic pairing on
  pairs of lattice vectors.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped AlgebraicGeometry ChangeOfRings TensorProduct

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] (E F : FiniteLocallyFreeSheaf X)

/-- The tensor comparison on generic fibers takes pure tensors of generic values
to the generic value of the product section. The rule runs before `genericFiber_μ_hom`
expands the comparison. -/
@[simp↓] theorem genericFiber_μ_sectionsToGenericFiber_tmul (U : X.Opens) [Nonempty U]
    (s : Γ(E.obj, U)) (t : Γ(F.obj, U)) :
    (μ (genericFiber X) E F).hom.hom
        (E.sectionsToGenericFiber U s ⊗ₜ[X.functionField] F.sectionsToGenericFiber U t) =
      (E ⊗ F).sectionsToGenericFiber U (Scheme.Modules.tmulRight E.obj t s) := by
  rw [genericFiber_μ_hom]
  -- Compare the two sections on the spectrum of the generic stalk.
  let j := X.fromSpecStalk (genericPoint X)
  let N := (Scheme.Modules.pullback j).obj (E ⊗ F).obj
  have he (v : moduleSpecΓFunctor.obj N) :
      (eqToHom (genericFiber_obj_obj (E ⊗ F))).hom
        ((eqToHom (genericFiber_obj_obj (E ⊗ F)).symm).hom v) = v :=
    ModuleCat.hom_inv_apply (eqToIso (genericFiber_obj_obj (E ⊗ F))) v
  have hi : Function.Injective (eqToHom (genericFiber_obj_obj (E ⊗ F))).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, he]
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, moduleSpecΓFunctor_μ_tmul]
  apply N.moduleSpecΓAddEquiv.injective
  rw [sectionsToGenericFiber_apply]
  let P := Scheme.Modules.pullback j
  refine Eq.trans (b := (μ P E.obj F.obj).app ⊤
    (Scheme.Modules.tmulRight (P.obj E.obj)
      ((P.obj F.obj).moduleSpecΓAddEquiv
        ((eqToHom (genericFiber_obj_obj F)).hom (F.sectionsToGenericFiber U t)))
      ((P.obj E.obj).moduleSpecΓAddEquiv
        ((eqToHom (genericFiber_obj_obj E)).hom (E.sectionsToGenericFiber U s))))) ?_ ?_
  · rw [Scheme.Modules.tmulRight_apply]
    simp only [Scheme.Modules.moduleSpecΓAddEquiv_apply]
    -- The tensor map on sections is the component of the forgetful tensor map.
    rfl
  rw [sectionsToGenericFiber_apply, sectionsToGenericFiber_apply,
    ← j.δ_app_pullbackSectionsLE_tmulRight]
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app ⊤)
    (Functor.Monoidal.δ_μ P E.obj F.obj)) _

/-- The tensor comparison commutes with the maps from a stalk to the generic fiber.
The rule runs before `genericFiber_μ_hom` expands the comparison. -/
@[simp↓] theorem genericFiber_μ_stalkToGenericFiber_tmul (x : X)
    (v : E.obj.presheaf.stalk x) (w : F.obj.presheaf.stalk x) :
    (μ (genericFiber X) E F).hom.hom
        (E.stalkToGenericFiber x v ⊗ₜ[X.functionField] F.stalkToGenericFiber x w) =
      (E ⊗ F).stalkToGenericFiber x
        ((TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf E.obj F.obj x).symm
          (v ⊗ₜ[X.presheaf.stalk x] w)) := by
  obtain ⟨U, hx, s, rfl⟩ := E.obj.presheaf.exists_germ_eq v
  obtain ⟨V, hy, t, rfl⟩ := F.obj.presheaf.exists_germ_eq w
  let W : X.Opens := U ⊓ V
  have h : x ∈ W := ⟨hx, hy⟩
  have : Nonempty W := ⟨⟨x, h⟩⟩
  rw [← E.obj.presheaf.germ_res_apply (homOfLE inf_le_left) x h s,
    ← F.obj.presheaf.germ_res_apply (homOfLE inf_le_right) x h t]
  -- The stalk of the bundle tensor product unfolds to the tensor sheaf stalk.
  erw [← Scheme.Modules.tensorStalkEquiv_germ_tmulRight E.obj (N := F.obj) _ _ h,
    LinearEquiv.symm_apply_apply,
    stalkToGenericFiber_germ, stalkToGenericFiber_germ, stalkToGenericFiber_germ,
    genericFiber_μ_sectionsToGenericFiber_tmul]

/-- The inverse comparison separates the two stalk factors of a pure tensor. -/
@[simp↓] theorem genericFiber_δ_stalkToGenericFiber_tmul (x : X)
    (v : E.obj.presheaf.stalk x) (w : F.obj.presheaf.stalk x) :
    (δ (genericFiber X) E F).hom.hom ((E ⊗ F).stalkToGenericFiber x
        ((TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf E.obj F.obj x).symm
          (v ⊗ₜ[X.presheaf.stalk x] w))) =
      E.stalkToGenericFiber x v ⊗ₜ[X.functionField] F.stalkToGenericFiber x w := by
  rw [← genericFiber_μ_stalkToGenericFiber_tmul]
  exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom)
    (Functor.Monoidal.μ_δ (genericFiber X) E F)) _

/-- The lattice of a tensor product is generated over the local ring by pure tensors
of elements of the factor lattices, under the canonical generic fiber comparison. -/
theorem map_localLattice_tensor_eq_span (x : X) :
    ((E ⊗ F).localLattice x).map
        ((δ (genericFiber X) E F).hom.hom.restrictScalars (X.stalkSubring x)) =
      Submodule.span (X.stalkSubring x)
        (Set.image2 (fun u v ↦ u ⊗ₜ[X.functionField] v)
          (E.localLattice x) (F.localLattice x)) := by
  let e : E.obj.presheaf.stalk x ⊗[X.presheaf.stalk x] F.obj.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      (E ⊗ F).obj.presheaf.stalk x :=
    (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf E.obj F.obj x).symm
  have ht := LinearMap.range_eq_top.mpr e.surjective
  rw [localLattice_def, LinearMap.range_eq_map, ← ht, LinearMap.range_eq_map,
    ← TensorProduct.span_tmul_eq_top]
  simp only [Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_image2, localLattice_def,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨v, w, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, (genericFiber_δ_stalkToGenericFiber_tmul E F x v w).symm⟩
  · rintro ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨v, w, rfl⟩, rfl⟩, rfl⟩, genericFiber_δ_stalkToGenericFiber_tmul E F x v w⟩

/-- A pairing on generic fibers extends uniquely to the bundles exactly when it takes
pairs of local lattice vectors into the target lattice at every point. -/
theorem existsUnique_genericFiber_map_eq_δ_comp_iff (G : FiniteLocallyFreeSheaf X)
    (f : (genericFiber X).obj E ⊗ (genericFiber X).obj F ⟶ (genericFiber X).obj G) :
    (∃! φ : E ⊗ F ⟶ G, (genericFiber X).map φ = δ (genericFiber X) E F ≫ f) ↔
      ∀ x : X, ∀ u ∈ E.localLattice x, ∀ v ∈ F.localLattice x,
        f.hom.hom (u ⊗ₜ[X.functionField] v) ∈ G.localLattice x := by
  rw [existsUnique_genericFiber_map_eq_iff_forall_point]
  apply forall_congr'
  intro x
  let L := (G.localLattice x).comap (f.hom.hom.restrictScalars (X.stalkSubring x))
  -- Composition acts on vectors by applying the two underlying linear maps.
  change (E ⊗ F).localLattice x ≤
    L.comap ((δ (genericFiber X) E F).hom.hom.restrictScalars (X.stalkSubring x)) ↔ _
  rw [← Submodule.map_le_iff_le_comap, map_localLattice_tensor_eq_span,
    Submodule.span_le, Set.image2_subset_iff]
  -- Membership in the comap is membership of the image.
  rfl

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
