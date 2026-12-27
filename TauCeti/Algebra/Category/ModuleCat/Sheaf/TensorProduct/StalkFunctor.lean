/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-!
# Module-valued stalks of sheaves of modules

For a sheaf of commutative rings `R` on a space `X`, the stalk at `x` takes values in modules
over `R_x`. The stalk functor is additive and its tensor comparison is natural in both
arguments. The family of these functors detects acyclicity of unbounded cochain complexes.

The module structure matters for testing K-flatness: the tensor product at a point is taken
over the ring stalk, while exactness can be checked after forgetting the module structure.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped TensorProduct

universe u

namespace TauCeti.SheafOfModules

noncomputable section

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X)

/-- The stalk functor with values in modules over the stalk of the coefficient sheaf. -/
def stalkFunctor : SheafOfModules.{u} (ringCatSheaf R) ⥤
    ModuleCat.{u} ↑(TopCat.Presheaf.stalk R.obj x) where
  obj M := ModuleCat.of _ ↑(TopCat.Presheaf.stalk M.val.presheaf x)
  map f := ModuleCat.ofHom (PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val)
  map_id M := by
    apply ModuleCat.hom_ext
    exact PresheafOfModules.stalkMapCommRing_id (S := R.obj) x
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact PresheafOfModules.stalkMapCommRing_comp (S := R.obj) x f.val g.val

/-- Addition of morphisms acts on each germ by addition of its two images. -/
instance : (stalkFunctor R x).Additive where
  map_add {M N} f g := by
    ext s
    obtain ⟨U, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf s
    exact (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x (f + g).val U hx m).trans
      (((TopCat.Presheaf.germ N.val.presheaf U x hx).hom.map_add _ _).trans
        (congrArg₂ (· + ·)
          (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x f.val U hx m).symm
          (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x g.val U hx m).symm))

/-- The stalk of the tensor product is the tensor product over the ring stalk, naturally
in both sheaves. -/
def stalkFunctorTensorIso :
    (stalkFunctor R x).prod (stalkFunctor R x) ⋙ tensor _ ≅
      tensor _ ⋙ stalkFunctor R x :=
  NatIso.ofComponents (fun M ↦
    (tensorStalkEquivMonoidal R M.1 M.2 x).symm.toModuleIso) fun {M N} f ↦ by
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro m n
      exact (stalkMapCommRing_tensorHom_tensorStalkEquivMonoidal_symm_tmul
        R M.1 M.2 x f.1 f.2 m n).symm

/-- Exactness of a short complex of sheaves of modules is detected by its module stalks. -/
theorem exact_iff_forall_stalkFunctor_map_exact
    (S : ShortComplex (SheafOfModules.{u} (ringCatSheaf R))) :
    S.Exact ↔ ∀ y : X, (S.map (stalkFunctor R y)).Exact := by
  constructor
  · intro h y
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (_root_.SheafOfModules.exact_stalkMapCommRing_of_exact h y)
  · intro h
    rw [← ShortComplex.exact_map_iff_of_faithful _ (_root_.SheafOfModules.toSheaf _),
      TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
    intro y
    rw [ShortComplex.ab_exact_iff_function_exact]
    have hy := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h y)
    -- The maps are definitionally the linear stalk maps, with no rewrite lemma for this
    -- composite. Expose them to apply the comparison with the underlying abelian stalks.
    change Function.Exact (PresheafOfModules.stalkMapCommRing (S := R.obj) y S.f.val)
      (PresheafOfModules.stalkMapCommRing (S := R.obj) y S.g.val) at hy
    rw [PresheafOfModules.coe_stalkMapCommRing, PresheafOfModules.coe_stalkMapCommRing] at hy
    exact hy

/-- An unbounded cochain complex of sheaves of modules is acyclic if and only if all its
complexes of modules at points are acyclic. -/
theorem acyclic_iff_forall_stalkFunctor
    (K : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :
    K.Acyclic ↔ ∀ y : X, (((stalkFunctor R y).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  constructor
  · intro h y n
    exact (Functor.mapHomologicalComplex_obj_exactAt_iff _ _ _).2
      ((exact_iff_forall_stalkFunctor_map_exact R (K.sc n)).1 (h n) y)
  · intro h n
    exact (exact_iff_forall_stalkFunctor_map_exact R (K.sc n)).2 fun y ↦
      (Functor.mapHomologicalComplex_obj_exactAt_iff _ _ _).1 (h y n)

end

end TauCeti.SheafOfModules
