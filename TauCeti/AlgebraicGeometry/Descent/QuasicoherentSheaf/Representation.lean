/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Monoidal
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Monoidal
public import TauCeti.CategoryTheory.Sites.Descent.Representation.Preadditive

/-!
# Representations on quasi-coherent modules

Let `G` be a presheaf of groups on schemes over `S`, and let `V` and `W` be representations of `G`
on quasi-coherent modules on `S`. For `q : T ⟶ S`, a section of `G` over `T` acts on the pullback
`q^*(V ⊗ W)` by the tensor product of its actions on `q^*V` and `q^*W`. The general statement
`CategoryTheory.Pseudofunctor.Representation.tensorObj_action_hom` gives this for the quasi-coherent
modules. We state it for the underlying modules on `T`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.additive_forget_comp_toModules`: the functor sending a
  representation to its underlying module on `S` is additive.
* `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_tensorObj_action_hom_hom` and
  `TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_tensorObj_action_inv_hom`: the action on
  `q^*(V ⊗ W)` and its inverse, as morphisms of modules on `T`.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry.Descent

-- Composites and tensor products in the full subcategory of quasi-coherent modules are those of the
-- underlying morphisms by definition. The tensor product proofs use this.
variable {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
  (V W : qcohPseudofunctor.{u}.Representation G) {T : Scheme.{u}} (q : T ⟶ S)
  (g : G.obj (op (Over.mk q)))

/-- Forgetting the action and then including quasi-coherent modules into all modules is additive. -/
-- Instance search sees the target of the first functor as the fibre of `qcohPseudofunctor`,
-- whereas the additive instance for the inclusion has source `QuasicoherentSheaf S`.
instance additive_forget_comp_toModules :
    (Pseudofunctor.Representation.forget qcohPseudofunctor G ⋙
      QuasicoherentSheaf.toModules S).Additive :=
  @Functor.instAdditiveComp _ _ _ _ _ _
    (Pseudofunctor.Representation.forget qcohPseudofunctor G)
    inferInstance _ _ _ (QuasicoherentSheaf.toModules S)
    (inferInstanceAs (QuasicoherentSheaf.toModules S).Additive)

-- The two lemmas are not `simp` lemmas, since `simp` already rewrites their left sides by
-- `tensorObj_action_hom` and `tensorObj_action_inv`.
/-- A section of `G` over `q : T ⟶ S` acts on `q^*(V ⊗ W) ≅ q^*V ⊗ q^*W` by the tensor product of
its actions on `q^*V` and `q^*W`. -/
theorem qcohPseudofunctor_tensorObj_action_hom_hom :
    ((V ⊗ W).action q g).hom.hom =
      δ (Scheme.Modules.pullback q) V.obj.obj W.obj.obj ≫
        ((V.action q g).hom.hom ⊗ₘ (W.action q g).hom.hom) ≫
          μ (Scheme.Modules.pullback q) V.obj.obj W.obj.obj := by
  have hδ : δ (Scheme.Modules.pullback q) V.obj.obj W.obj.obj =
      (δ (qcohPseudofunctor.map q.op.toLoc).toFunctor V.obj W.obj).hom :=
    (qcohPseudofunctor_map_δ_hom q.op.toLoc V.obj W.obj).symm
  have hμ : μ (Scheme.Modules.pullback q) V.obj.obj W.obj.obj =
      (μ (qcohPseudofunctor.map q.op.toLoc).toFunctor V.obj W.obj).hom :=
    (qcohPseudofunctor_map_μ_hom q.op.toLoc V.obj W.obj).symm
  rw [hδ, hμ]
  exact congr(($(Pseudofunctor.Representation.tensorObj_action_hom V W q g)).hom)

/-- The inverse of the action of a section of `G` over `q : T ⟶ S` on `q^*(V ⊗ W) ≅ q^*V ⊗ q^*W` is
the tensor product of the inverses of its actions on `q^*V` and `q^*W`. -/
theorem qcohPseudofunctor_tensorObj_action_inv_hom :
    ((V ⊗ W).action q g).inv.hom =
      δ (Scheme.Modules.pullback q) V.obj.obj W.obj.obj ≫
        ((V.action q g).inv.hom ⊗ₘ (W.action q g).inv.hom) ≫
          μ (Scheme.Modules.pullback q) V.obj.obj W.obj.obj := by
  simpa only [Pseudofunctor.Representation.action_inv, Iso.symm_hom] using
    qcohPseudofunctor_tensorObj_action_hom_hom V W q g⁻¹

end TauCeti.AlgebraicGeometry.Descent
