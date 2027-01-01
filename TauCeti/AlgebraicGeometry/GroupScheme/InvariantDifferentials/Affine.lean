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

* `TauCeti.GroupScheme.affineColieSectionsIso`: the comparison of the global sections of the
  module of invariant differentials with the pulled-back relative differentials of the chart.
* `TauCeti.GroupScheme.affineColie`: the identification of the conormal module at the identity
  with `ω_{G/S}`.

The chart comparison is
`TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackIsoOfFormallyEtale` in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Etale`, and the pullback of Kähler differentials
is `CommRingCat.Hom.moduleSpecΓPullbackTildeIso` in
`TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections`.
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
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        (invariantDifferentials G) ≅
    (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).obj
          (tilde (ModuleCat.of B Ω[B⁄R]))) := by
  letI : G.left.Over (Spec (.of R)) := ⟨G.hom⟩
  haveI : chart.IsOver (Spec (.of R)) := ⟨hchart⟩
  let ΩG := G.hom.relativeDifferentials
  let ΩB := (ModuleCat.of B Ω[B⁄R])
  let εR : CommRingCat.of B ⟶ CommRingCat.of R := CommRingCat.ofHom (ε : B →+* R)
  let u : Spec (.of R) ⟶ Spec (.of B) := Spec.map εR
  let stB : Spec (.of B) ⟶ Spec (.of R) := Spec (.of B) ↘ Spec (.of R)
  let chartIso : (Scheme.Modules.pullback chart).obj G.hom.relativeDifferentials ≅
      stB.relativeDifferentials :=
    TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackIsoOfFormallyEtale (R := R) chart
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

/-- The hom of `affineColieSectionsIso` is the image under `moduleSpecΓFunctor` of the
identification `ω_G ≅ ε^* chart^* Ω_G`, followed by the pullback along `ε` of the chart
comparison and the comparison of the relative differentials of `Spec B` with the Kähler
differentials `Ω[B⁄R]`. -/
theorem affineColieSectionsIso_hom {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    letI : G.left.Over (Spec (.of R)) := ⟨G.hom⟩
    letI : chart.IsOver (Spec (.of R)) := ⟨hchart⟩
    (affineColieSectionsIso G chart hchart ε hu).hom =
      (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).map
        ((invariantDifferentialsIso G).inv ≫
          (Scheme.Modules.pullbackCompIsoOfEq hu).inv.app G.hom.relativeDifferentials ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).map
            ((TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackIsoOfFormallyEtale
                (R := R) chart).hom ≫
              (AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso
                (Spec (.of B)) R).hom ≫
              (AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)).hom)) := by
  -- These local instances make `G.left ↘ Spec R` definitionally equal to `G.hom` and
  -- `Spec B ↘ Spec R` to `Spec.map (algebraMap R B)`.
  let _ : G.left.Over (Spec (.of R)) := ⟨G.hom⟩
  have _ : chart.IsOver (Spec (.of R)) := ⟨hchart⟩
  simp only [affineColieSectionsIso, Functor.mapIso_hom, Iso.app_hom, Iso.trans_hom,
    Iso.symm_hom]
  rw [Category.assoc]
  -- The source of the composite isomorphism is written using
  -- `(G.left ↘ Spec R).relativeDifferentials`, which is definitionally but not syntactically
  -- `G.hom.relativeDifferentials` (it uses the local `Over` instance `⟨G.hom⟩`). Hence
  -- `simp only [Iso.trans_hom]` cannot rewrite the composite inside the functor map, and
  -- `hcomp` states the splitting in the expected type before `congrArg` applies it.
  have hcomp :
      (TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackIsoOfFormallyEtale
          (R := R) chart ≪≫
        AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso (Spec (.of B)) R ≪≫
        AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)).hom =
      (TauCeti.AlgebraicGeometry.relativeDifferentialsPullbackIsoOfFormallyEtale
          (R := R) chart).hom ≫
        (AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso (Spec (.of B)) R).hom ≫
        (AlgebraicGeometry.relativeDifferentialsSpecIso R (CommRingCat.of B)).hom := by
    simp only [Iso.trans_hom]
  exact congrArg
    (fun m ↦ (AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of R)).map
      ((invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackCompIsoOfEq hu).inv.app G.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (ε : B →+* R)))).map m))
    hcomp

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
    ((CommRingCat.ofHom (ε : B →+* R)).moduleSpecΓPullbackTildeIso
        (ModuleCat.of B Ω[B⁄R]) ≪≫ Ψ.symm).toLinearEquiv

/-- The conormal comparison is the composite of the conormal-to-Kähler comparison, the pullback
comparison of affine differentials, and the chart comparison. -/
theorem affineColie_def {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (G : Over (Spec (.of R))) [MonObj G]
    (chart : Spec (.of B) ⟶ G.left) [TauCeti.AlgebraicGeometry.FormallyEtale chart]
    (hchart : chart ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (ε : B →ₐ[R] R)
    (hu : Spec.map (CommRingCat.ofHom (ε : B →+* R)) ≫ chart = η[G].left) :
    letI : Algebra B R := (ε : B →+* R).toAlgebra
    affineColie G chart hchart ε hu =
      ε.kerCotangentEquivTensorKaehler ≪≫ₗ
        ((CommRingCat.ofHom (ε : B →+* R)).moduleSpecΓPullbackTildeIso
            (ModuleCat.of B Ω[B⁄R]) ≪≫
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
        (((CommRingCat.ofHom (ε : B →+* R)).moduleSpecΓPullbackTildeIso
            (ModuleCat.of B Ω[B⁄R])).hom
          (1 ⊗ₜ[B] KaehlerDifferential.D R B (x : B))) := by
  let _ : Algebra B R := (ε : B →+* R).toAlgebra
  -- Unfold `affineColie` into its composite linear equivalence: the conormal module
  -- `ker ε / (ker ε)²`, identified with `R ⊗[B] Ω[B⁄R]` by `kerCotangentEquivTensorKaehler`,
  -- maps through `moduleSpecΓPullbackTildeIso` and the inverse of `affineColieSectionsIso`.
  -- The two sides agree by evaluating the composite linear equivalence and the composite
  -- isomorphisms in `moduleSpecΓPullbackTildeIso` and `affineColieSectionsIso`.
  have hlin : ∀ y : (RingHom.ker (ε : B →+* R)).Cotangent,
      affineColie G chart hchart ε hu y =
        (affineColieSectionsIso G chart hchart ε hu).inv
          (((CommRingCat.ofHom (ε : B →+* R)).moduleSpecΓPullbackTildeIso
            (ModuleCat.of B Ω[B⁄R])).hom
            (ε.kerCotangentEquivTensorKaehler y)) := by
    intro y
    rw [affineColie_def]
    let isoA := (CommRingCat.ofHom (ε : B →+* R)).moduleSpecΓPullbackTildeIso
      (ModuleCat.of B Ω[B⁄R])
    let isoB := (affineColieSectionsIso G chart hchart ε hu).symm
    -- `moduleSpecΓPullbackTildeIso` states its source using the `CommRingCat` coercions and
    -- the algebra instance `(CommRingCat.ofHom ε).hom.toAlgebra`, while
    -- `kerCotangentEquivTensorKaehler` uses `R ⊗[B] Ω[B⁄R]` with the local
    -- `Algebra B R := (ε : B →+* R).toAlgebra`. The two carriers agree only after unfolding
    -- these wrappers, so name the two local composites first.
    change (ε.kerCotangentEquivTensorKaehler ≪≫ₗ (isoA ≪≫ isoB).toLinearEquiv) y =
      (affineColieSectionsIso G chart hchart ε hu).inv
        (isoA.hom (ε.kerCotangentEquivTensorKaehler y))
    calc
      (ε.kerCotangentEquivTensorKaehler ≪≫ₗ (isoA ≪≫ isoB).toLinearEquiv) y
          = (isoA ≪≫ isoB).toLinearEquiv (ε.kerCotangentEquivTensorKaehler y) :=
            LinearEquiv.trans_apply y
      _ = (isoA ≪≫ isoB).hom (ε.kerCotangentEquivTensorKaehler y) :=
            Iso.toLinearEquiv_apply (isoA ≪≫ isoB) _
      _ = (isoA.hom ≫ isoB.hom) (ε.kerCotangentEquivTensorKaehler y) := by
            rw [Iso.trans_hom]
      _ = isoB.hom (isoA.hom (ε.kerCotangentEquivTensorKaehler y)) :=
            ModuleCat.comp_apply isoA.hom isoB.hom _
      _ = (affineColieSectionsIso G chart hchart ε hu).inv
            (isoA.hom (ε.kerCotangentEquivTensorKaehler y)) := by
            rw [Iso.symm_hom]
  rw [hlin, ε.kerCotangentEquivTensorKaehler_toCotangent]
  -- Both sides are now the same element up to unfolding the local `Algebra B R` instance
  -- `(ε : B →+* R).toAlgebra`, so `rfl` closes the goal.
  rfl

end

end TauCeti.GroupScheme
