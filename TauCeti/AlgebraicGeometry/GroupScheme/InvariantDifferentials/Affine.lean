/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Etale
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
public import TauCeti.RingTheory.Kaehler.Section

/-!
# The conormal module at the identity of an affine chart

Let `G` be a monoid scheme over `Spec R`, and let `chart : Spec B ⟶ G` be a formally étale affine
chart through the identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section.
Then the conormal module `ker ε / (ker ε)²` is the module of global sections of the invariant
differentials `ω_{G/S}`.

## Main declarations

* `TauCeti.GroupScheme.affineColieChartIso`: the comparison of the differentials of the chart
  with those of `Spec B` over `Spec R`.
* `TauCeti.GroupScheme.affineColieSectionsIso`: the comparison of the global sections of the
  module of invariant differentials with the pulled-back relative differentials of the chart.
* `TauCeti.GroupScheme.affineColiePullbackIso`: the comparison of `R ⊗[B] Ω[B⁄R]` with the global
  sections of the pulled-back relative differentials of the chart.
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

/-- The comparison `chart^* Ω_{G/S} ≅ Ω_{Spec B/Spec R}` of a formally étale affine chart
`chart : Spec B ⟶ G` over `Spec R`. -/
noncomputable def affineColieChartIso {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (G : Over (Spec (.of R)))
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    (Scheme.Modules.pullback chart).obj G.hom.relativeDifferentials ≅
      (Spec.map (CommRingCat.ofHom (algebraMap R B))).relativeDifferentials := by
  letI : G.left.Over (Spec (.of R)) := ⟨G.hom⟩
  letI : (Spec (.of B)).Over (Spec (.of R)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R B))⟩
  haveI : chart.IsOver (Spec (.of R)) := ⟨hchart⟩
  exact (Scheme.Modules.pullback chart).mapIso
      (G.left.relativeDifferentialsOverSpecIso R) ≪≫
    @asIso _ _ _ _
      (TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackHom
        (chart.commSq_specMap_algebraMap_self R))
      (TauCeti.AlgebraicGeometry.isIso_relativeDifferentialsPullbackHom_of_formallyEtale R chart) ≪≫
    ((Spec (.of B)).relativeDifferentialsOverSpecIso R).symm

/-- The identification of the global sections of the invariant differentials of a monoid scheme
over an affine base with the affine global-sections module of pulled-back relative
differentials of an affine chart through the identity section. -/
noncomputable def affineColieSectionsIso {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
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
  let chartIso := affineColieChartIso G chart hchart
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

/-- On underlying modules, `affineColieSectionsIso` is the chart comparison followed by the
comparison of the relative differentials of `Spec B` with the Kähler differentials `Ω[B⁄R]`. -/
@[simp]
theorem affineColieSectionsIso_hom {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    (affineColieSectionsIso G chart hchart ε hu).hom =
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).map
        ((invariantDifferentialsIso G).inv ≫
          (Scheme.Modules.pullbackCompIsoOfEq hu).inv.app G.hom.relativeDifferentials ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).map
            ((affineColieChartIso G chart hchart).hom ≫
              (AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso
                (Spec (.of B)) R).hom ≫
              (AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)).hom)) := by
  rfl

/-- The comparison of `R ⊗[B] Ω[B⁄R]` with the global sections of the pulled-back relative
differentials of an affine chart along its augmentation. -/
noncomputable def affineColiePullbackIso {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (ε : B →ₐ[R] R) :
    letI : Algebra B R := (ε : B →+* R).toAlgebra
    ModuleCat.of R (R ⊗[B] Ω[B⁄R]) ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde (ModuleCat.of B Ω[B⁄R]))) := by
  letI : Algebra B R := (ε : B →+* R).toAlgebra
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let tildeIso : ΩB ≅
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of B)).obj (tilde ΩB) :=
    (AlgebraicGeometry.tilde.toTildeΓNatIso (R := CommRingCat.of B)).app ΩB
  exact (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := R) ΩB).symm ≪≫
      (ModuleCat.extendScalars (ε : B →+* R)).mapIso tildeIso ≪≫
      CommRingCat.Hom.moduleSpecΓPullbackIso εR (tilde ΩB)

/-- **The conormal module at the identity is the module of invariant differentials.** Let `G` be
a monoid scheme over `Spec R` and let `chart : Spec B ⟶ G` be a formally étale affine chart
through the identity section, with augmentation `ε : B →ₐ[R] R` given by the identity section.
Then the conormal module `ker ε / (ker ε)²` is the module of global sections of `ω_{G/S}`. The
chart is an arbitrary affine chart, not necessarily a group scheme. -/
noncomputable def affineColie {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    (RingHom.ker (ε : B →+* R)).Cotangent ≃ₗ[R]
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (invariantDifferentials G) := by
  letI : Algebra B R := (ε : B →+* R).toAlgebra
  haveI : IsScalarTower R B R := IsScalarTower.of_algHom ε
  let Ψ := affineColieSectionsIso G chart hchart ε hu
  exact ε.kerCotangentEquivTensorKaehler ≪≫ₗ
    (affineColiePullbackIso ε ≪≫ Ψ.symm).toLinearEquiv

/-- The conormal comparison is the composite of the conormal-to-Kähler comparison, the pullback
comparison of affine differentials, and the chart comparison. -/
theorem affineColie_eq {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    letI : Algebra B R := (ε : B →+* R).toAlgebra
    affineColie G chart hchart ε hu =
      ε.kerCotangentEquivTensorKaehler ≪≫ₗ
        (affineColiePullbackIso ε ≪≫
          (affineColieSectionsIso G chart hchart ε hu).symm).toLinearEquiv :=
  (rfl)

/-- The conormal class of an element of `ker ε` maps under `affineColie` to the chart comparison
of its Kähler differential. -/
@[simp]
theorem affineColie_toCotangent {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left)
    (x : RingHom.ker (ε : B →+* R)) :
    letI : Algebra B R := (ε : B →+* R).toAlgebra
    affineColie G chart hchart ε hu ((RingHom.ker (ε : B →+* R)).toCotangent x) =
      (affineColieSectionsIso G chart hchart ε hu).inv
        ((affineColiePullbackIso ε).hom
          (1 ⊗ₜ[B] KaehlerDifferential.D R B (x : B))) := by
  let _ : Algebra B R := (ε : B →+* R).toAlgebra
  rw [affineColie]
  -- Expose the composite's action on the conormal class through the Kähler differential.
  change (affineColiePullbackIso ε ≪≫
      (affineColieSectionsIso G chart hchart ε hu).symm).toLinearEquiv
    (ε.kerCotangentEquivTensorKaehler ((RingHom.ker (ε : B →+* R)).toCotangent x)) = _
  rw [ε.kerCotangentEquivTensorKaehler_toCotangent]
  rfl

end

end TauCeti.GroupScheme
