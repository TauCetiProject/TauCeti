/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.HopfTorsor.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.Monoidal

/-!
# Tensor products of associated bundles

Let `P` be an fpqc torsor under the base change of an affine group scheme `G = Spec H` over
`Spec R` to an `R`-scheme `S`. For arbitrary `H`-comodules `V` and `W` we have
`(P ×^G V) ⊗ (P ×^G W) ≅ P ×^G (V ⊗ W)` and `𝒪_S ≅ P ×^G R`.

* `TauCeti.GroupScheme.HopfTorsor.monoidalBundle` gives the strong monoidal structure.
* `TauCeti.GroupScheme.HopfTorsor.isMonoidal_bundlePullbackIso_hom` identifies these comparisons
  in the tautological frame over `P` with the ordinary comparisons for pullback of modules.

The authors' tensor argument is descent in a frame. When `t` is replaced by `tg`, the forward
frame sends coordinates `v` to `g⁻¹ v`. On the tensor product the change is `g⁻¹ ⊗ g⁻¹`, so
the tensor comparison is unchanged. The unit action is trivial.
Here `TauCeti.GroupScheme.monoidalAssociatedCoefficient` and
`TauCeti.GroupScheme.isMonoidal_associatedCoefficientPullbackIso_hom` give these comparisons
and their frame equations before passing to modules.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace TauCeti.GroupScheme.HopfTorsor

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {S : Scheme.{u}} {s : S ⟶ Spec (.of R)} (P : HopfTorsor H s)

/-- The associated bundle functor of an fpqc torsor is strong monoidal. -/
@[no_expose]
instance monoidalBundle : P.bundle.Monoidal := by
  rw [P.bundle_def]
  infer_instance

-- Rewriting `P.bundle` alone under a comparison leaves the implicit structure indexed
-- by the old functor. Change both together. The proof of `bundle_def` is reflexive,
-- so transport in `monoidalBundle` computes to the composite monoidal structure.
/-- The unit comparison for bundles is the underlying map of the
unit comparison for associated coefficients. -/
@[simp]
theorem bundle_ε :
    ε P.bundle = (ε (associatedCoefficient P.property le_rfl)).hom := by
  change ε (associatedCoefficient P.property le_rfl ⋙ QuasicoherentSheaf.toModules S) = _
  rw [comp_ε, QuasicoherentSheaf.toModules_ε, QuasicoherentSheaf.toModules_map]
  exact Category.id_comp _

/-- The tensor comparison for bundles is the underlying map of the
tensor comparison for associated coefficients. -/
@[simp]
theorem bundle_μ (V W : ComoduleCat.{u, u, u} R H) :
    μ P.bundle V W = (μ (associatedCoefficient P.property le_rfl) V W).hom := by
  change μ (associatedCoefficient P.property le_rfl ⋙ QuasicoherentSheaf.toModules S) V W = _
  rw [comp_μ, QuasicoherentSheaf.toModules_μ, QuasicoherentSheaf.toModules_map]
  exact Category.id_comp _

-- The inclusion takes both components of an isomorphism to their underlying maps.
/-- The inverse unit comparison for bundles is the underlying map of the
inverse unit comparison for associated coefficients. -/
@[simp]
theorem bundle_η :
    η P.bundle = (η (associatedCoefficient P.property le_rfl)).hom :=
  congrArg Iso.inv (Iso.ext P.bundle_ε :
    εIso P.bundle =
      (QuasicoherentSheaf.toModules S).mapIso (εIso (associatedCoefficient P.property le_rfl)))

/-- The inverse tensor comparison for bundles is the underlying map of the
inverse tensor comparison for associated coefficients. -/
@[simp]
theorem bundle_δ (V W : ComoduleCat.{u, u, u} R H) :
    δ P.bundle V W = (δ (associatedCoefficient P.property le_rfl) V W).hom :=
  congrArg Iso.inv (Iso.ext (P.bundle_μ V W) :
    μIso P.bundle V W =
      (QuasicoherentSheaf.toModules S).mapIso (μIso (associatedCoefficient P.property le_rfl) V W))

-- Project the tensor comparison on the target of the frame. Pull back first along
-- `s`, then along the torsor projection. The last map is the image of the comparison
-- for `forget₂`, since the lift of tilde to quasi-coherent modules acts on underlying
-- maps by definition as `tilde.functor`.
private theorem bundlePullbackIso_target_μ (V W : ComoduleCat.{u, u, u} R H) :
    (((associatedCoefficientPullbackIso P.property le_rfl).hom.app V ⊗ₘ
        (associatedCoefficientPullbackIso P.property le_rfl).hom.app W) ≫
      μ ((forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙
        (tildeEquiv (R := .of R)).functor ⋙ (qcohPseudofunctor.map s.op.toLoc).toFunctor) ⋙
        (qcohPseudofunctor.map P.obj.X.hom.op.toLoc).toFunctor) V W).hom =
      (P.bundlePullbackIso.hom.app V ⊗ₘ P.bundlePullbackIso.hom.app W) ≫
        μ (forget₂ (ComoduleCat.{u, u, u} R H) (ModuleCat.{u} R) ⋙ tilde.functor (.of R) ⋙
          Scheme.Modules.pullback s ⋙ Scheme.Modules.pullback P.obj.X.hom) V W := by
  simp only [bundlePullbackIso_hom_app]
  rw [comp_μ]
  -- The inclusion takes composition and the tensor of maps to those in modules.
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg₂ (· ≫ ·) (qcohPseudofunctor_map_μ_hom P.obj.X.hom.op.toLoc _ _)
    (qcohPseudofunctor_map_toFunctor_map_hom P.obj.X.hom.op.toLoc _)).trans ?_
  simp only [comp_μ, comp_qcohPseudofunctor_map_μ, Functor.comp_map, Category.assoc]
  erw [← (Scheme.Modules.pullback P.obj.X.hom).map_comp,
    ← (Scheme.Modules.pullback P.obj.X.hom).map_comp]
  refine congrArg (_ ≫ ·) (congrArg (Scheme.Modules.pullback P.obj.X.hom).map ?_)
  refine congrArg₂ (· ≫ ·) (qcohPseudofunctor_map_μ_hom s.op.toLoc _ _) ?_
  exact congrArg₂ (· ≫ ·) ((qcohPseudofunctor_map_toFunctor_map_hom s.op.toLoc _).trans
    (congrArg (Scheme.Modules.pullback s).map (tildeEquiv_functor_μ_hom _ _))) rfl

/-- The tautological frame of the associated bundle is monoidal. -/
instance isMonoidal_bundlePullbackIso_hom :
    NatTrans.IsMonoidal P.bundlePullbackIso.hom :=
  NatTrans.IsMonoidal.of_tensor _ fun V W ↦ by
    have h := NatTrans.IsMonoidal.tensor
      (τ := (associatedCoefficientPullbackIso P.property le_rfl).hom) V W
    rw [comp_qcohPseudofunctor_map_μ] at h
    rw [P.bundlePullbackIso_hom_app (V ⊗ W)]
    rw [comp_μ, P.bundle_μ]
    refine (congrArg (· ≫ _) (congrArg₂ (· ≫ ·)
      (qcohPseudofunctor_map_μ_hom P.obj.X.hom.op.toLoc _ _).symm
      (qcohPseudofunctor_map_toFunctor_map_hom P.obj.X.hom.op.toLoc _).symm)).trans ?_
    exact (congrArg InducedCategory.Hom.hom h).trans (P.bundlePullbackIso_target_μ V W)

end TauCeti.GroupScheme.HopfTorsor
