/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Base change of finite locally free sheaves on affine schemes

Global sections of a pulled-back bundle identify with extension of scalars of its global
sections. In particular a basis of the extended module trivializes the pulled-back bundle.

Every bundle on the spectrum of a local ring is trivial. So if a bundle on `X` is a pullback along
`f : X ⟶ Y`, it is trivial on the base change of `f` to the spectrum of a local ring, and in
particular on the fibres of `f` (`exists_iso_free_of_mem_essImage_pullback`).
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ChangeOfRings TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

/-- The affine base-change comparison for the global sections of finite locally free sheaves. -/
def moduleSpecΓPullbackFiniteLocallyFreeIso {R S : CommRingCat.{u}} (f : R ⟶ S) :
    ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙ moduleSpecΓFunctor) ⋙
        ModuleCat.extendScalars f.hom ≅
      (FiniteLocallyFreeSheaf.pullback (Spec.map f) ⋙
        (Scheme.Modules.isFiniteLocallyFree (Spec S)).ι) ⋙ moduleSpecΓFunctor :=
  (NatIso.ofComponents
    (G := ((Scheme.Modules.isFiniteLocallyFree (Spec R)).ι ⋙
      Scheme.Modules.pullback (Spec.map f)) ⋙ moduleSpecΓFunctor)
    (fun E ↦ f.moduleSpecΓPullbackIso E.obj) fun {E F} g ↦ by
      simpa only [Functor.comp_map, ObjectProperty.ι_map,
        CommRingCat.Hom.moduleSpecΓPullbackIso_hom] using f.moduleSpecΓPullback.naturality g.hom) ≪≫
    Functor.isoWhiskerRight (pullbackCompιIso (Spec.map f)).symm moduleSpecΓFunctor

/-- The component is the affine section comparison followed by the underlying pullback
identification. -/
lemma moduleSpecΓPullbackFiniteLocallyFreeIso_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).app E =
      f.moduleSpecΓPullbackIso E.obj ≪≫
        moduleSpecΓFunctor.mapIso (eqToIso (pullback_obj_obj (Spec.map f) E).symm) := by
  ext1
  simp only [moduleSpecΓPullbackFiniteLocallyFreeIso, Iso.trans_hom, Iso.app_hom,
    NatTrans.comp_app, NatIso.ofComponents_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, pullbackCompιIso_inv_app,
    Functor.mapIso_hom, eqToIso.hom]

/-- The forward map uses the affine section comparison and transports to the bundle pullback. -/
@[simp]
lemma moduleSpecΓPullbackFiniteLocallyFreeIso_hom_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).hom.app E =
      (f.moduleSpecΓPullbackIso E.obj).hom ≫
        moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj (Spec.map f) E).symm) := by
  rw [← Iso.app_hom, moduleSpecΓPullbackFiniteLocallyFreeIso_app, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom]

/-- The inverse transports to the module pullback before undoing the affine section comparison. -/
@[simp]
lemma moduleSpecΓPullbackFiniteLocallyFreeIso_inv_app {R S : CommRingCat.{u}} (f : R ⟶ S)
    (E : FiniteLocallyFreeSheaf (Spec R)) :
    (moduleSpecΓPullbackFiniteLocallyFreeIso f).inv.app E =
      moduleSpecΓFunctor.map (eqToHom (pullback_obj_obj (Spec.map f) E)) ≫
        (f.moduleSpecΓPullbackIso E.obj).inv := by
  rw [← Iso.app_inv, moduleSpecΓPullbackFiniteLocallyFreeIso_app, Iso.trans_inv,
    Functor.mapIso_inv, eqToIso.inv]

/-- A basis over `S` of `S ⊗[R] Γ(E)`, for an `R`-algebra `S`, identifies the pullback of a finite
locally free sheaf `E` on `Spec R` to `Spec S` with a free sheaf. -/
def pullbackSpecMapIsoFreeOfBasis {R : CommRingCat.{u}} (S : Type u) [CommRing S]
    [Algebra R S] (E : FiniteLocallyFreeSheaf (Spec R)) {I : Type u} [Finite I]
    (b : Module.Basis I S (S ⊗[R] moduleSpecΓFunctor.obj E.obj)) :
    (pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj E ≅ free _ I :=
  let φ := CommRingCat.ofHom (algebraMap R S)
  isoFreeOfBasis _ (b.map ((moduleSpecΓFunctor.obj E.obj).extendScalarsAlgebraMapIso.symm ≪≫
    (moduleSpecΓPullbackFiniteLocallyFreeIso φ).app E).toLinearEquiv)

/-- `pullbackSpecMapIsoFreeOfBasis` is `isoFreeOfBasis` for the basis of the global sections of the
pullback which corresponds to `b` under the base change comparison
`moduleSpecΓPullbackFiniteLocallyFreeIso`. -/
lemma pullbackSpecMapIsoFreeOfBasis_def {R : CommRingCat.{u}} (S : Type u) [CommRing S]
    [Algebra R S] (E : FiniteLocallyFreeSheaf (Spec R)) {I : Type u} [Finite I]
    (b : Module.Basis I S (S ⊗[R] moduleSpecΓFunctor.obj E.obj)) :
    pullbackSpecMapIsoFreeOfBasis S E b =
      isoFreeOfBasis ((pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj E)
        (b.map ((moduleSpecΓFunctor.obj E.obj).extendScalarsAlgebraMapIso.symm ≪≫
          (moduleSpecΓPullbackFiniteLocallyFreeIso
            (CommRingCat.ofHom (algebraMap R S))).app E).toLinearEquiv) :=
  (rfl)

/-- **A bundle which descends is trivial on the fibres.** If a finite locally free sheaf `E` on `X`
is a pullback along `f : X ⟶ Y`, it becomes free on every scheme `T` over `X` whose map to `Y`
factors through the spectrum of a local ring. This applies to the fibres of `f`, the local ring
then being a field, and to the base change of `f` to the local ring of `Y` at a point. -/
theorem exists_iso_free_of_mem_essImage_pullback {X Y : Scheme.{u}} {f : X ⟶ Y}
    {E : FiniteLocallyFreeSheaf X} (hE : (pullback f).essImage E)
    {R : CommRingCat.{u}} [IsLocalRing R] {T : Scheme.{u}} {g' : T ⟶ X} {t : T ⟶ Spec R}
    {g : Spec R ⟶ Y} (sq : CommSq g' t f g) :
    ∃ n : ℕ, Nonempty ((pullback g').obj E ≅ free T (ULift.{u} (Fin n))) := by
  obtain ⟨F, ⟨e⟩⟩ := mem_essImage_pullback_of_commSq sq hE
  exact ⟨_, ⟨e.symm ≪≫ (pullback t).mapIso (isoFreeOfIsLocalRing F rfl) ≪≫ pullbackFreeIso t _⟩⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
