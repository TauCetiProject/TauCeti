/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.ChangeOfGroup
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.HopfTorsor.Basic
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Torsor.Hom
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom

/-!
# Change of group for associated bundles

For a morphism of fpqc torsors over a change of base, the associated bundle of any comodule
pulls back to the bundle of the corestricted comodule. We compute both directions in the
frames on the total spaces.

For homogeneous spaces the comparison is inverse to the map of associated bundles in
J. C. Jantzen, *Representations of Algebraic Groups I* (1985), §5.16(1).
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Functor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Pseudofunctor LocallyDiscreteOpToCat

namespace TauCeti.GroupScheme

variable {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [HopfAlgebra R A] [CommRing B]
  [HopfAlgebra R B] {S X : Scheme.{u}} {s : S ⟶ Spec (.of R)} {x : X ⟶ Spec (.of R)}

namespace HopfTorsor

variable (P : HopfTorsor A s) (Q : HopfTorsor B x)

namespace Hom

variable {P Q} {π : A →ₐc[R] B} {f : X ⟶ S} (φ : Hom Q P π f)

/-- **Change of group** induced by `φ : Hom Q P π f`. The fpqc torsors `P` over `S` and `Q` over
`X` have acting groups `G = S ×_{Spec R} Spec A` and `H = X ×_{Spec R} Spec B`, respectively.
The morphism `φ` over `f : X ⟶ S` is equivariant along `Spec π : Spec B ⟶ Spec A`. It induces
`f^* (P ×^G V) ≅ Q ×^H V`, naturally in the comodule `V` over `A`, where `H` acts on `V`
through `Spec π`. -/
def bundleIso : P.bundle ⋙ Scheme.Modules.pullback f ≅
    ComoduleCat.corestrict π.toCoalgHom ⋙ Q.bundle :=
  isoWhiskerRight (associatedCoefficientChangeOfGroupIso P.property le_rfl Q.property le_rfl
    φ.isEquivariantAlong) (QuasicoherentSheaf.toModules X)

-- Leave both components intact for cancellation and the frame equations.
/-- The forward component is the underlying map of the forward coefficient comparison. -/
theorem bundleIso_hom_app (V : ComoduleCat.{u, u, u} R A) :
    φ.bundleIso.hom.app V =
      ((associatedCoefficientChangeOfGroupIso P.property le_rfl Q.property le_rfl
        φ.isEquivariantAlong).hom.app V).hom := by
  rw [bundleIso]
  -- The component is given by `Functor.isoWhiskerRight_hom` and `Functor.whiskerRight_app`.
  exact QuasicoherentSheaf.toModules_map _
    ((associatedCoefficientChangeOfGroupIso P.property le_rfl Q.property le_rfl
      φ.isEquivariantAlong).hom.app V)

/-- The inverse component is the underlying map of the inverse coefficient comparison. -/
theorem bundleIso_inv_app (V : ComoduleCat.{u, u, u} R A) :
    φ.bundleIso.inv.app V =
      ((associatedCoefficientChangeOfGroupIso P.property le_rfl Q.property le_rfl
        φ.isEquivariantAlong).inv.app V).hom := by
  rw [bundleIso]
  -- The component is given by `Functor.isoWhiskerRight_inv` and `Functor.whiskerRight_app`.
  exact QuasicoherentSheaf.toModules_map _
    ((associatedCoefficientChangeOfGroupIso P.property le_rfl Q.property le_rfl
      φ.isEquivariantAlong).inv.app V)

/-- After pullback to `Q`, the comparison followed by the frame of `Q` gives the frame of `P`
pulled back along the map of total spaces, up to the square and triangle of pullbacks. -/
@[reassoc (attr := simp↓)]
theorem map_bundleIso_hom_app_comp (V : ComoduleCat.{u, u, u} R A) :
    (Scheme.Modules.pullback Q.obj.X.hom).map (φ.bundleIso.hom.app V) ≫
      Q.bundlePullbackIso.hom.app ((ComoduleCat.corestrict π.toCoalgHom).obj V) =
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨φ.w⟩).inv.app (P.bundle.obj V) ≫
        (Scheme.Modules.pullback φ.map).map (P.bundlePullbackIso.hom.app V) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨φ.w⟩).hom.app
          ((Scheme.Modules.pullback s).obj (tilde (ModuleCat.of R V))) ≫
        (Scheme.Modules.pullback Q.obj.X.hom).map
          ((Scheme.Modules.pullbackCompIsoOfEq φ.base).hom.app (tilde (ModuleCat.of R V))) := by
  -- Identify the two presentations of the base map before comparing the frames.
  obtain rfl := φ.base
  have e := map_associatedCoefficientChangeOfGroupIso_hom_app_comp P.property le_rfl
    Q.property le_rfl φ.isEquivariantAlong V
  rw [Pseudofunctor.compIso_inv] at e
  have proj := congrArg InducedCategory.Hom.hom e
  -- The equation is in the fibre of `qcohPseudofunctor`, presented here as an induced category.
  erw [InducedCategory.comp_hom, InducedCategory.comp_hom] at proj
  erw [qcohPseudofunctor_map_toFunctor_map_hom, qcohPseudofunctor_map_toFunctor_map_hom] at proj
  have square := qcohPseudofunctor_pullHomMapObj_hom_eq φ.w φ.w
    (M := (associatedCoefficient P.property le_rfl).obj V)
    (N := ((ComoduleCat.qcohRepresentationOver A s).obj V).obj)
    ((associatedCoefficientPullbackIso P.property le_rfl).hom.app V)
  have triangle := qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom s f _ φ.base
    ((ComoduleCat.qcohRepresentation R A).obj V).obj
  rw [bundleIso_hom_app, Q.bundlePullbackIso_hom_app, P.bundlePullbackIso_hom_app,
    Scheme.Modules.pullbackCompIsoOfEq_hom_app]
  -- The left side of the goal is that of `proj`. In `proj` the maps are composed in a fibre of
  -- `modulesPseudofunctor`, between objects written through `qcohPseudofunctor`. This agrees by
  -- definition with the composite of sheaves of modules in the goal, but `rw` does not match them.
  refine proj.trans ?_
  rw [square, triangle]
  -- The representation over the ground scheme has underlying module `V~` by definition.
  dsimp only [bundle_obj, ComoduleCat.qcohRepresentationOver_obj_obj,
    qcohPseudofunctor_map_toFunctor_obj_obj]
  -- Only the bracketing differs now. The outer composition is still the one from `proj`, and the
  -- inner compositions are those of sheaves of modules. For this reason neither `rw` nor `simp`
  -- applies `Category.assoc` here.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- After pullback to `Q`, the inverse comparison followed by the transported frame of `P`
gives the frame of `Q`. -/
@[reassoc (attr := simp↓)]
theorem map_bundleIso_inv_app_comp (V : ComoduleCat.{u, u, u} R A) :
    (Scheme.Modules.pullback Q.obj.X.hom).map (φ.bundleIso.inv.app V) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq ⟨φ.w⟩).inv.app (P.bundle.obj V) ≫
        (Scheme.Modules.pullback φ.map).map (P.bundlePullbackIso.hom.app V) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨φ.w⟩).hom.app
          ((Scheme.Modules.pullback s).obj (tilde (ModuleCat.of R V))) ≫
        (Scheme.Modules.pullback Q.obj.X.hom).map
          ((Scheme.Modules.pullbackCompIsoOfEq φ.base).hom.app (tilde (ModuleCat.of R V))) =
      Q.bundlePullbackIso.hom.app ((ComoduleCat.corestrict π.toCoalgHom).obj V) := by
  -- The same cancellation as in `map_associatedCoefficientChangeOfGroupIso_inv_app_comp`.
  rw [← φ.map_bundleIso_hom_app_comp V]
  -- The components of `φ.bundleIso.app V` are those of `φ.bundleIso` at `V`, by definition.
  exact (φ.bundleIso.app V).inv_hom_id_map_assoc (Scheme.Modules.pullback Q.obj.X.hom) _

end Hom

end HopfTorsor

end TauCeti.GroupScheme
