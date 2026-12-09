/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.CoefficientBiduality.Basic
public import TauCeti.Algebra.Homology.LinearHomComplex.Biduality
public import TauCeti.Algebra.Module.Injective.Bidual

import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Localization.Opposite
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cohomology and bounds of the derived coefficient dual

Over a self-injective commutative ring, the cohomology of the derived coefficient dual
in degree `n` is the linear dual of cohomology in degree `-n`. In particular, duality
reverses cohomological bounds. Over a Noetherian self-injective ring it also preserves
finite generation of cohomology. Thus the coefficient dual preserves bounded complexes
with finite cohomology, even when their cohomology modules are not projective.

`derivedCoefficientDualHomologyEquiv` descends the Kronecker equivalence on cochain
complexes to the derived category. The bound equivalences for objects with reflexive cohomology
use the existing derived biduality map; no finite Tor dimension is required.

## References

* SGA 4½, [Dualité], 1.1–1.4, for the coefficient calculation in constructible biduality.
-/

public section

open CategoryTheory DerivedCategory HomologicalComplex Limits Opposite

noncomputable section

namespace TauCeti

universe u v

variable (R : Type u) [CommRing R] [Module.Injective R R]
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

local notation "C" => ModuleCat R
local notation "D" => DerivedCategory C
local notation "G" => derivedCoefficientDual R
local notation "H" => DerivedCategory.homologyFunctor C
local notation "q" => HomotopyCategory.quotient C (ComplexShape.up ℤ)
local notation "coeff" => Functor.obj (CochainComplex.singleFunctor C 0) (ModuleCat.of R R)
local notation "F" => Functor.obj (linearYoneda R C) (ModuleCat.of R R)

private abbrev homologyQhComparison (n : ℤ) :
    (q ⋙ Qh) ⋙ H n ≅ HomologicalComplex.homologyFunctor C (.up ℤ) n :=
  Functor.isoWhiskerRight (quotientCompQhIso C) (H n) ≪≫ homologyFunctorFactors C n

private def coefficientDualHomotopyHomologyIsoApp (n : ℤ)
    (K : (HomotopyCategory C (.up ℤ))ᵒᵖ) :
    (Qh.op ⋙ (G ⋙ H n)).obj K ≅ (Qh.op ⋙ ((H (-n)).op ⋙ F)).obj K :=
  let e := (H n).mapIso (derivedCoefficientDualQhObjIso R K.unop.as) ≪≫
    (homologyQhComparison R n).app (CochainComplex.linearDual R K.unop.as)
  let d := CochainComplex.linearDualHomologyEquiv K.unop.as (-n) n (neg_add_cancel n)
  let b : Module.Dual R (K.unop.as.homology (-n)) ≃ₗ[R]
      Module.Dual R ((H (-n)).obj (Qh.obj K.unop)) :=
    ((homologyQhComparison R (-n)).app K.unop.as).toLinearEquiv.dualMap
  let c := (ModuleCat.homLinearEquiv (R := R) (S := R)
    (M := (H (-n)).obj (Qh.obj K.unop)) (N := ModuleCat.of R R)).symm
  (e.toLinearEquiv.trans (d.trans (b.trans c))).toModuleIso

private def coefficientDualHomotopyHomologyIso (n : ℤ) :
    Qh.op ⋙ (G ⋙ H n) ≅ Qh.op ⋙ ((H (-n)).op ⋙ F) :=
  NatIso.ofComponents (coefficientDualHomotopyHomologyIsoApp R n)
    (fun {K L} f ↦ by
      obtain ⟨g, hg⟩ := (q).map_surjective f.unop
      have hg' : ((q).map g).op = f := Quiver.Hom.unop_inj hg
      subst f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let dual (A : CochainComplex C ℤ) := CochainComplex.linearDual R A
      let hd (A : CochainComplex C ℤ) := (homologyQhComparison R n).hom.app (dual A)
      let hx (A : CochainComplex C ℤ) := (homologyQhComparison R (-n)).hom.app A
      let compare (A : CochainComplex C ℤ) :=
        (H n).map (derivedCoefficientDualQhObjIso R A).hom
      let pair (A : CochainComplex C ℤ) :=
        CochainComplex.linearDualHomologyEquiv A (-n) n (neg_add_cancel n)
      -- Evaluate the component on both arguments to use the cochain pairing formula.
      change pair _ (hd _ (compare _ ((H n).map ((G).map (Qh.map ((q).map g)).op) a)))
          (hx _ x) =
        pair _ (hd _ (compare _ a)) (hx _ ((H (-n)).map (Qh.map ((q).map g)) x))
      have hdual := congrArg ((H n).map) (derivedCoefficientDualQhObjIso_hom_naturality R g)
      simp only [Functor.map_comp] at hdual
      have hcoh (i : ℤ) {A B : CochainComplex C ℤ} (f : A ⟶ B)
          (z : (H i).obj (Qh.obj ((q).obj A))) :
          (homologyQhComparison R i).hom.app B ((H i).map (Qh.map ((q).map f)) z) =
            homologyMap f i ((homologyQhComparison R i).hom.app A z) :=
        ConcreteCategory.congr_hom ((homologyQhComparison R i).hom.naturality f) z
      have hmap : compare _ ((H n).map ((G).map (Qh.map ((q).map g)).op) a) =
          (H n).map (Qh.map ((q).map (linearHomComplexPrecomp R g coeff))) (compare _ a) :=
        ConcreteCategory.congr_hom hdual a
      rw [hmap, hcoh n (linearHomComplexPrecomp R g coeff) (compare _ a), hcoh (-n) g x]
      obtain ⟨φ, hφ⟩ := (dual K.unop.as).moduleCat_homologyπ_surjective n (hd _ (compare _ a))
      obtain ⟨y, hy⟩ := L.unop.as.moduleCat_homologyπ_surjective (-n) (hx _ x)
      dsimp only [pair]
      -- On cocycle representatives, the dual cochain map acts by precomposition.
      rw [← hφ, ← hy, moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ,
        CochainComplex.linearDualHomologyEquiv_homologyπ,
        CochainComplex.linearDualHomologyEquiv_homologyπ,
        moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply,
        CochainComplex.linearDualXEquiv_linearHomComplexPrecomp_f_apply])

private def coefficientDualHomologyIso (n : ℤ) : G ⋙ H n ≅ (H (-n)).op ⋙ F :=
  (Localization.fullyFaithfulWhiskeringLeft Qh.op
    (HomotopyCategory.quasiIso C (.up ℤ)).op C).preimageIso
      (coefficientDualHomotopyHomologyIso R n)

/-- Cohomology of the derived coefficient dual is naturally the dual of cohomology in the
opposite degree. -/
def derivedCoefficientDualHomologyEquiv (X : D) (n : ℤ) :
    (H n).obj ((G).obj (op X)) ≃ₗ[R] Module.Dual R ((H (-n)).obj X) :=
  ((coefficientDualHomologyIso R n).app (op X)).toLinearEquiv.trans ModuleCat.homLinearEquiv

/-- On the image of a cochain complex, the derived cohomology equivalence is the
cochain Kronecker equivalence under the canonical cohomology comparisons. -/
theorem derivedCoefficientDualHomologyEquiv_Qh (K : CochainComplex C ℤ) (n : ℤ) :
    let comparison (i : ℤ) :=
      Functor.isoWhiskerRight (quotientCompQhIso C) (H i) ≪≫ homologyFunctorFactors C i
    derivedCoefficientDualHomologyEquiv R (Qh.obj ((q).obj K)) n =
      ((H n).mapIso (derivedCoefficientDualQhObjIso R K) ≪≫
        (comparison n).app (CochainComplex.linearDual R K)).toLinearEquiv.trans
          ((CochainComplex.linearDualHomologyEquiv K (-n) n (neg_add_cancel n)).trans
            ((comparison (-n)).app K).toLinearEquiv.dualMap) := by
  have h := NatTrans.congr_app ((Localization.fullyFaithfulWhiskeringLeft Qh.op
    (HomotopyCategory.quasiIso C (.up ℤ)).op C).map_preimage
      (coefficientDualHomotopyHomologyIso R n).hom) (op ((q).obj K))
  -- The preimage under whiskering recovers the component on the original homotopy object.
  change (coefficientDualHomologyIso R n).hom.app (op (Qh.obj ((q).obj K))) = _ at h
  apply LinearEquiv.ext
  intro a
  apply LinearMap.ext
  intro x
  -- Evaluate through the module morphism so the comparison of components can rewrite it.
  change ((coefficientDualHomologyIso R n).hom.app (op (Qh.obj ((q).obj K))) a).hom x = _
  rw [h]
  rfl

/-- Under the cohomology equivalence, the derived dual of a morphism acts by
precomposition with its map on cohomology in the opposite degree. -/
@[simp]
theorem derivedCoefficientDualHomologyEquiv_naturality {X Y : D} (f : X ⟶ Y) (n : ℤ)
    (a : (H n).obj ((G).obj (op Y))) :
    derivedCoefficientDualHomologyEquiv R X n ((H n).map ((G).map f.op) a) =
      ((H (-n)).map f).hom.dualMap (derivedCoefficientDualHomologyEquiv R Y n a) := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun g ↦ (g a).hom x) ((coefficientDualHomologyIso R n).hom.naturality f.op)

private theorem isZero_homology_derivedCoefficientDual_of_isZero (X : D) (i : ℤ)
    (h : IsZero ((H (-i)).obj X)) : IsZero ((H i).obj ((G).obj (op X))) := by
  have := ModuleCat.subsingleton_of_isZero h
  have := (derivedCoefficientDualHomologyEquiv R X i).toEquiv.subsingleton_congr.mpr
    inferInstance
  exact ModuleCat.isZero_of_subsingleton _

/-- The derived coefficient dual sends a lower cohomological bound to the opposite
upper bound, without any finiteness assumption on cohomology. -/
theorem isLE_derivedCoefficientDual (X : D) (n : ℤ) [X.IsGE n] :
    ((G).obj (op X)).IsLE (-n) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  exact isZero_homology_derivedCoefficientDual_of_isZero R X i
    (DerivedCategory.isZero_of_isGE X n (-i) (by omega))

/-- The derived coefficient dual sends an upper cohomological bound to the opposite
lower bound, without any finiteness assumption on cohomology. -/
theorem isGE_derivedCoefficientDual (X : D) (n : ℤ) [X.IsLE n] :
    ((G).obj (op X)).IsGE (-n) := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  exact isZero_homology_derivedCoefficientDual_of_isZero R X i
    (DerivedCategory.isZero_of_isLE X n (-i) (by omega))

/-- The coefficient dual restricts to a contravariant functor on the bounded derived
category of modules over a self-injective ring. -/
def derivedCoefficientDualBounded :
    (DerivedCategory.Bounded C)ᵒᵖ ⥤ DerivedCategory.Bounded C :=
  DerivedCategory.TStructure.t.bounded.lift
    (DerivedCategory.Bounded.ι.op ⋙ G) fun X ↦ by
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := X.unop.property
      exact ⟨⟨-b, isGE_derivedCoefficientDual R X.unop.obj b⟩,
        ⟨-a, isLE_derivedCoefficientDual R X.unop.obj a⟩⟩

/-- On underlying objects, bounded coefficient duality is the derived coefficient dual. -/
@[simp]
theorem derivedCoefficientDualBounded_obj (X : (DerivedCategory.Bounded C)ᵒᵖ) :
    ((derivedCoefficientDualBounded R).obj X).obj = (G).obj (op X.unop.obj) :=
  (rfl)

/-- On underlying morphisms, bounded coefficient duality is the derived coefficient dual,
transported along the identifications of underlying objects. -/
@[simp]
theorem derivedCoefficientDualBounded_map {X Y : (DerivedCategory.Bounded C)ᵒᵖ}
    (f : X ⟶ Y) :
    ((derivedCoefficientDualBounded R).map f).hom =
      eqToHom (derivedCoefficientDualBounded_obj R X) ≫ (G).map f.unop.hom.op ≫
        eqToHom (derivedCoefficientDualBounded_obj R Y).symm := by
  -- The object transports are reflexive after unfolding the lift inside this proof.
  change (G).map f.unop.hom.op =
    eqToHom (rfl : _ = _) ≫ (G).map f.unop.hom.op ≫ eqToHom (rfl : _ = _)
  simp

private local instance isIso_derivedCoefficientBidual_app_of_reflexive (X : D)
    [∀ i : ℤ, Module.IsReflexive R ((H i).obj X)] :
    IsIso ((derivedCoefficientBidual R).app X) :=
  (isIso_derivedCoefficientBidual_app_iff R X).2 fun _ ↦ inferInstance

/-- For an object with reflexive cohomology, an upper bound on its coefficient dual is
equivalent to the opposite lower bound on the original object. -/
theorem isLE_derivedCoefficientDual_iff (X : D) (n : ℤ)
    [∀ i : ℤ, Module.IsReflexive R ((H i).obj X)] :
    ((G).obj (op X)).IsLE (-n) ↔ X.IsGE n := by
  constructor
  · intro h
    have : (((G).rightOp ⋙ G).obj X).IsGE n := by
      simpa only [Functor.comp_obj, Functor.rightOp_obj, neg_neg] using
        isGE_derivedCoefficientDual R ((G).obj (op X)) (-n)
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (asIso ((derivedCoefficientBidual R).app X)).symm n
  · intro h
    exact isLE_derivedCoefficientDual R X n

/-- For an object with reflexive cohomology, a lower bound on its coefficient dual is
equivalent to the opposite upper bound on the original object. -/
theorem isGE_derivedCoefficientDual_iff (X : D) (n : ℤ)
    [∀ i : ℤ, Module.IsReflexive R ((H i).obj X)] :
    ((G).obj (op X)).IsGE (-n) ↔ X.IsLE n := by
  constructor
  · intro h
    have : (((G).rightOp ⋙ G).obj X).IsLE n := by
      simpa only [Functor.comp_obj, Functor.rightOp_obj, neg_neg] using
        isLE_derivedCoefficientDual R ((G).obj (op X)) (-n)
    exact DerivedCategory.TStructure.t.isLE_of_iso
      (asIso ((derivedCoefficientBidual R).app X)).symm n
  · intro h
    exact isGE_derivedCoefficientDual R X n

variable [IsNoetherianRing R]

/-- Over a Noetherian self-injective ring, finite generation in degree `-n` implies
finite generation of the derived dual's cohomology in degree `n`. -/
instance finite_homology_derivedCoefficientDual (X : D) (n : ℤ)
    [Module.Finite R ((H (-n)).obj X)] :
    Module.Finite R ((H n).obj ((G).obj (op X))) :=
  Module.Finite.equiv (derivedCoefficientDualHomologyEquiv R X n).symm

end TauCeti
