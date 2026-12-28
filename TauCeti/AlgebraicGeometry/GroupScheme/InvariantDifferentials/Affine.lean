/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.RingTheory.Kaehler.Section

/-!
# The conormal module at the identity of an affine chart

Let `G` be a monoid scheme over `Spec R`, and let `chart : Spec B ⟶ G` be an affine open chart
through the identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section.
Then the conormal module `ker ε / (ker ε)²` is the module of global sections of the invariant
differentials `ω_{G/S}`.

## Main declarations

* `TauCeti.GroupScheme.affineColieSectionsIso`: the comparison of the global sections of the
  module of invariant differentials with the pulled-back relative differentials of the chart.
* `TauCeti.GroupScheme.affineColie`: the identification of the conormal module at the identity
  with `ω_{G/S}`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj TensorProduct
open KaehlerDifferential

namespace TauCeti.GroupScheme

universe u

noncomputable section

/-- The identification of the global sections of the invariant differentials of a monoid scheme
over an affine base with the affine global-sections module of pulled-back relative
differentials of an affine chart through the identity section. -/
noncomputable def affineColieSectionsIso {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [IsOpenImmersion chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (invariantDifferentials G) ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde (ModuleCat.of B Ω[B⁄R]))) := by
  let ΩG := G.hom.relativeDifferentials
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let u : Spec (.of R) ⟶ Spec (.of B) := Spec.map εR
  let stB : Spec (.of B) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R B))
  let idR : Spec (.of R) ⟶ Spec (.of R) := 𝟙 (Spec (.of R))
  let sq : CommSq chart stB G.hom idR :=
    CommSq.mk (by rw [hchart, Category.comp_id])
  have hzero : IsZero idR.relativeDifferentials :=
    Scheme.Hom.isZero_relativeDifferentials_of_isOpenImmersion idR
  let chartIso : (Scheme.Modules.pullback chart).obj ΩG ≅ stB.relativeDifferentials :=
    @asIso _ _ _ _ sq.relativeDifferentialsPullbackHom
      (CommSq.isIso_relativeDifferentialsPullbackHom_of_isOpenImmersion sq hzero)
  let specIso : stB.relativeDifferentials ≅ tilde ΩB :=
    AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso (Spec (.of B)) R ≪≫
      AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)
  let p1 : invariantDifferentials G ≅
      (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback chart).obj ΩG) :=
    (invariantDifferentialsIso G).symm ≪≫
      (Scheme.Modules.pullbackCompIsoOfEq hu).symm.app ΩG
  let p2 : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback chart).obj ΩG) ≅
      (Scheme.Modules.pullback u).obj (tilde ΩB) :=
    (Scheme.Modules.pullback u).mapIso (chartIso ≪≫ specIso)
  exact (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).mapIso (p1 ≪≫ p2)

/-- **The conormal module at the identity is the invariant-differential lattice.** Let `G` be a
monoid scheme over `Spec R` and let `chart : Spec B ⟶ G` be an affine open chart through the
identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section. Then the
conormal module `ker ε / (ker ε)²` is the module of global sections of `ω_{G/S}`. The chart is an
arbitrary affine open, not necessarily a group scheme. -/
noncomputable def affineColie {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [IsOpenImmersion chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    (RingHom.ker (ε : B →+* R)).Cotangent ≃ₗ[R]
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (invariantDifferentials G) := by
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let Ψ := affineColieSectionsIso G chart hchart ε hu
  letI : Algebra B R := (ε : B →+* R).toAlgebra
  haveI : IsScalarTower R B R :=
    IsScalarTower.of_algebraMap_eq' (by ext r; exact (ε.commutes r).symm)
  let tildeIso : ΩB ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of B)).obj (tilde ΩB) :=
    (AlgebraicGeometry.tilde.toTildeΓNatIso (R := CommRingCat.of B)).app ΩB
  let Ωiso : ModuleCat.of R (R ⊗[B] Ω[B⁄R]) ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde ΩB)) :=
    (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := R) ΩB).symm ≪≫
      (ModuleCat.extendScalars (ε : B →+* R)).mapIso tildeIso ≪≫
      CommRingCat.Hom.moduleSpecΓPullbackIso εR (tilde ΩB)
  exact ε.kerCotangentEquivTensorKaehler ≪≫ₗ
    (Ωiso ≪≫ Ψ.symm).toLinearEquiv

end

end TauCeti.GroupScheme
