/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import Mathlib.RepresentationTheory.Basic

/-!
# Pullback of differential forms

For a morphism `f : X ⟶ Y` of schemes over `Spec R`, the cotangent map
`f^* Ω_{Y/R} ⟶ Ω_{X/R}` induces on `p`-th exterior powers the morphism of `𝒪_X`-modules

`differentialFormsPullbackHom R f p : f^* Ωᵖ_{Y/R} ⟶ Ωᵖ_{X/R}`,

the exterior-power comparison `f^* (⋀ᵖ Ω_{Y/R}) ⟶ ⋀ᵖ (f^* Ω_{Y/R})` followed by `⋀ᵖ` of the
cotangent map. In degree one it is the cotangent map itself. It is the identity for `f = 𝟙 X`
and is contravariantly functorial: the pullback along `f ≫ g` is the pullback along `g` followed
by the pullback along `f`.

If the cotangent map of `f` is an isomorphism, as it is for an open immersion,
`differentialFormsPullbackHom R f p` is also an isomorphism. Its adjoint
`differentialFormsToPushforward R f p : Ωᵖ_{Y/R} ⟶ f_* Ωᵖ_{X/R}` is the identity for
`f = 𝟙 X` and respects composition via the pushforward comparison. On global sections
this adjoint induces the same pullback as `differentialFormsPullback`.

On global sections it gives the `R`-linear pullback of global differential forms

`differentialFormsPullback R f p : Γ(Y, Ωᵖ_{Y/R}) →ₗ[R] Γ(X, Ωᵖ_{X/R})`,

again functorial, `(𝟙 X)^* = id` and `(f ≫ g)^* = f^* ∘ g^*`. Consequently the automorphism group
of a scheme over `Spec R` acts on its global `p`-forms. As automorphisms compose as maps and
pullback reverses composition, the left action is by inverse pullback,
`differentialFormsRepresentation R X p g = (g⁻¹)^*`. Its kernel is the group of automorphisms whose
pullback fixes every global `p`-form (`mem_ker_differentialFormsRepresentation_iff`). For the
global two-forms on a surface this is the condition defining symplectic automorphisms. An
isomorphism `e : X ≅ Y` over `Spec R` intertwines the two representations through the pullback
equivalence along `e` (`differentialFormsPullbackEquiv`), so conjugation by `e` carries one kernel
onto the other
(`map_ker_differentialFormsRepresentation_autMulEquivOfIso`).

On smooth schemes, the canonical line `det Ω_{X/R}` pulls back along any `f` whose cotangent map is
an isomorphism, such as an open immersion: `f^* det Ω_{Y/R} ≅ det Ω_{X/R}`, the pullback comparison
of determinants followed by the determinant of the cotangent map. It also commutes with base change
along any ring homomorphism `R → S`: `g^* det Ω_{X/R} ≅ det Ω_{X'/S}` for
`X' = X ×_{Spec R} Spec S`.

## Main declarations

* `TauCeti.AlgebraicGeometry.differentialFormsPullbackHom`: the morphism `f^* Ωᵖ_{Y/R} ⟶ Ωᵖ_{X/R}`,
  with `differentialFormsPullbackHom_id`, `differentialFormsPullbackHom_comp` and its degree-one
  case `differentialFormsPullbackHom_one`;
* `TauCeti.AlgebraicGeometry.differentialFormsToPushforward`: the adjoint, with
  `differentialFormsToPushforward_id`, `differentialFormsToPushforward_comp` and
  `differentialFormsToPushforward_app_top`;
* `TauCeti.AlgebraicGeometry.differentialFormsPullback`: the `R`-linear pullback of global
  `p`-forms, with `differentialFormsPullback_id` and `differentialFormsPullback_comp`;
* `TauCeti.AlgebraicGeometry.differentialFormsPullbackEquiv`: pullback of global `p`-forms along
  an isomorphism over `Spec R`, as a linear equivalence;
* `TauCeti.AlgebraicGeometry.differentialFormsRepresentation`: the representation of the
  automorphism group of `X` over `Spec R` on global `p`-forms by inverse pullback, with
  `map_ker_differentialFormsRepresentation_autMulEquivOfIso` for its kernel under conjugation;
* `TauCeti.AlgebraicGeometry.pullbackDetRelativeDifferentialsIso`: the isomorphism
  `f^* det Ω_{Y/R} ≅ det Ω_{X/R}` along a morphism with invertible cotangent map;
* `TauCeti.AlgebraicGeometry.detRelativeDifferentialsBaseChangeIso`: the isomorphism
  `g^* det Ω_{X/R} ≅ det Ω_{X'/S}` for a base change `X' = X ×_{Spec R} Spec S`;
* `TauCeti.AlgebraicGeometry.pullbackCanonicalSheafIso` and
  `TauCeti.AlgebraicGeometry.canonicalSheafBaseChangeIso`: the same two isomorphisms for the
  canonical sheaf `AlgebraicGeometry.Scheme.canonicalSheaf`.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.8.
* D. Huybrechts, *Lectures on K3 Surfaces*, Chapter 15, Definition 1.1.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

section Sheaf

variable (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]

/-- The **pullback of differential `p`-forms** `f^* Ωᵖ_{Y/R} ⟶ Ωᵖ_{X/R}` along a morphism
`f : X ⟶ Y` over `Spec R`: the exterior-power comparison `f^* (⋀ᵖ Ω_{Y/R}) ⟶ ⋀ᵖ (f^* Ω_{Y/R})`
followed by the `p`-th exterior power of the cotangent map `f^* Ω_{Y/R} ⟶ Ω_{X/R}`, read through
the identifications `differentialForms_def`. -/
def differentialFormsPullbackHom (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (p : ℕ) :
    (Scheme.Modules.pullback f).obj (differentialForms R (Y ↘ Spec (.of R)) p) ⟶
      differentialForms R (X ↘ Spec (.of R)) p :=
  (Scheme.Modules.pullback f).map (eqToHom (differentialForms_def R Y p)) ≫
    (Scheme.Modules.pullbackExteriorPowerComparison f p).app (Y.relativeDifferentials R) ≫
      (SheafOfModules.exteriorPower X.sheaf p).map (cotangentMap R f) ≫
        eqToHom (differentialForms_def R X p).symm

/-- The pullback of differential forms is the exterior-power comparison followed by the exterior
power of the cotangent map. -/
lemma differentialFormsPullbackHom_def (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (p : ℕ) :
    differentialFormsPullbackHom R f p =
      (Scheme.Modules.pullback f).map (eqToHom (differentialForms_def R Y p)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f p).app (Y.relativeDifferentials R) ≫
          (SheafOfModules.exteriorPower X.sheaf p).map (cotangentMap R f) ≫
            eqToHom (differentialForms_def R X p).symm :=
  (rfl)

/-- The pullback of differential forms along the identity is the canonical identification
`(𝟙 X)^* Ωᵖ_{X/R} ≅ Ωᵖ_{X/R}`. -/
@[simp]
theorem differentialFormsPullbackHom_id (p : ℕ) :
    differentialFormsPullbackHom R (𝟙 X) p =
      (Scheme.Modules.pullbackId X).hom.app (differentialForms R (X ↘ Spec (.of R)) p) := by
  have h := pullbackExteriorPowerComparison_id p (X.relativeDifferentials R)
  have n := (Scheme.Modules.pullbackId X).hom.naturality (eqToHom (differentialForms_def R X p))
  rw [differentialFormsPullbackHom_def, cotangentMap_id]
  -- `rw` and `simp` cannot use `h` or `n` here: the implicit objects of the composites in the goal
  -- differ from theirs by `Functor.comp_obj` and `differentialForms_def`, and these cannot be
  -- normalized since `X.Modules` is not reducibly the category of sheaves of modules that
  -- `SheafOfModules.exteriorPower` expects. So compose the squares as terms.
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((eqToHom_trans (differentialForms_def R X p) (differentialForms_def R X p).symm).trans
        (eqToHom_refl _ _))).trans (Category.comp_id _)))))

/-- The exterior power of the cotangent map of `f ≫ g`, after the exterior-power comparison,
factors through the corresponding maps for `g` and `f`; this is
`differentialFormsPullbackHom_comp` before the identifications `differentialForms_def`. -/
private lemma pullbackExteriorPowerComparison_comp_map_cotangentMap (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] (p : ℕ) :
    (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) p).app (Z.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X.sheaf p).map (cotangentMap R (f ≫ g)) =
      (Scheme.Modules.pullbackComp f g).inv.app
          ((SheafOfModules.exteriorPower Z.sheaf p).obj (Z.relativeDifferentials R)) ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackExteriorPowerComparison g p).app (Z.relativeDifferentials R) ≫
            (SheafOfModules.exteriorPower Y.sheaf p).map (cotangentMap R g)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f p).app (Y.relativeDifferentials R) ≫
          (SheafOfModules.exteriorPower X.sheaf p).map (cotangentMap R f) := by
  -- The exterior power as an endofunctor of `X.Modules`, so that compositions are taken there.
  let W : X.Modules ⥤ X.Modules := SheafOfModules.exteriorPower X.sheaf p
  have h₁ : (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) p).app
        (Z.relativeDifferentials R) ≫
        W.map ((Scheme.Modules.pullbackComp f g).inv.app (Z.relativeDifferentials R)) =
      (Scheme.Modules.pullbackComp f g).inv.app
          ((SheafOfModules.exteriorPower Z.sheaf p).obj (Z.relativeDifferentials R)) ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackExteriorPowerComparison g p).app (Z.relativeDifferentials R)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f p).app
          ((Scheme.Modules.pullback g).obj (Z.relativeDifferentials R)) :=
    pullbackExteriorPowerComparison_comp f g p _
  have h₂ : (Scheme.Modules.pullbackExteriorPowerComparison f p).app
        ((Scheme.Modules.pullback g).obj (Z.relativeDifferentials R)) ≫
        W.map ((Scheme.Modules.pullback f).map (cotangentMap R g)) =
      (Scheme.Modules.pullback f).map
          ((SheafOfModules.exteriorPower Y.sheaf p).map (cotangentMap R g)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f p).app (Y.relativeDifferentials R) :=
    ((Scheme.Modules.pullbackExteriorPowerComparison f p).naturality (cotangentMap R g)).symm
  have e : (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) p).app
          (Z.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X.sheaf p).map (cotangentMap R (f ≫ g)) =
      (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) p).app
            (Z.relativeDifferentials R) ≫
          W.map ((Scheme.Modules.pullbackComp f g).inv.app (Z.relativeDifferentials R)) ≫
          W.map ((Scheme.Modules.pullback f).map (cotangentMap R g)) ≫
          W.map (cotangentMap R f) := by
    rw [← W.map_comp, ← W.map_comp, ← cotangentMap_comp]
  rw [e, reassoc_of% h₁]
  -- Rewriting under the comparison morphisms fails at reducible transparency, since their types
  -- mix `X.Modules` with the underlying category of sheaves of modules; compose terms instead.
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((reassoc_of% h₂) _)).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((Scheme.Modules.pullback f).map_comp _ _).symm)))

/-- The pullback of differential forms is contravariantly functorial: along `f ≫ g` it is the
pullback along `g`, pulled back along `f`, followed by the pullback along `f`. -/
@[reassoc]
theorem differentialFormsPullbackHom_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] (p : ℕ) :
    differentialFormsPullbackHom R (f ≫ g) p =
      (Scheme.Modules.pullbackComp f g).inv.app (differentialForms R (Z ↘ Spec (.of R)) p) ≫
        (Scheme.Modules.pullback f).map (differentialFormsPullbackHom R g p) ≫
          differentialFormsPullbackHom R f p := by
  -- Move the identification `differentialForms_def` for `Z` across the composition comparison.
  have n : (Scheme.Modules.pullback (f ≫ g)).map (eqToHom (differentialForms_def R Z p)) ≫
        (Scheme.Modules.pullbackComp f g).inv.app
          ((SheafOfModules.exteriorPower Z.sheaf p).obj (Z.relativeDifferentials R)) =
      (Scheme.Modules.pullbackComp f g).inv.app (differentialForms R (Z ↘ Spec (.of R)) p) ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback g).map (eqToHom (differentialForms_def R Z p))) :=
    (Scheme.Modules.pullbackComp f g).inv.naturality _
  -- The identifications for `Y` cancel between the pullbacks along `g` and along `f`.
  have r : (Scheme.Modules.pullback f).map (differentialFormsPullbackHom R g p) ≫
        (Scheme.Modules.pullback f).map (eqToHom (differentialForms_def R Y p)) =
      (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback g).map (eqToHom (differentialForms_def R Z p))) ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullbackExteriorPowerComparison g p).app (Z.relativeDifferentials R) ≫
            (SheafOfModules.exteriorPower Y.sheaf p).map (cotangentMap R g)) := by
    rw [differentialFormsPullbackHom_def]
    refine ((Scheme.Modules.pullback f).map_comp _ _).symm.trans
      ((congrArg (Scheme.Modules.pullback f).map ?_).trans
        ((Scheme.Modules.pullback f).map_comp _ _))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
        (Category.comp_id _))))))
    exact (eqToHom_trans (differentialForms_def R Y p).symm (differentialForms_def R Y p)).trans
      (eqToHom_refl _ _)
  rw [differentialFormsPullbackHom_def R (f ≫ g) p, differentialFormsPullbackHom_def R f p]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ?_
  rw [pullbackExteriorPowerComparison_comp_map_cotangentMap, reassoc_of% r, ← reassoc_of% n]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

/-- In degree one, the pullback of differential forms is the cotangent map, read through the
identifications `Ω¹ ≅ Ω`. -/
@[reassoc]
theorem differentialFormsPullbackHom_one (f : X ⟶ Y) [f.IsOver (Spec (.of R))] :
    differentialFormsPullbackHom R f 1 ≫ (differentialFormsOneIso R X).hom =
      (Scheme.Modules.pullback f).map (differentialFormsOneIso R Y).hom ≫ cotangentMap R f := by
  have h := (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.naturality (cotangentMap R f)
  have h' := Scheme.Modules.pullbackExteriorPowerComparison_app_comp_exteriorPowerOneIso f
    (Y.relativeDifferentials R)
  -- As in `pullbackExteriorPowerComparison_comp_map_cotangentMap`, compose the squares as terms.
  have core : (Scheme.Modules.pullbackExteriorPowerComparison f 1).app (Y.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower X.sheaf 1).map (cotangentMap R f) ≫
          (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.app (X.relativeDifferentials R) =
      (Scheme.Modules.pullback f).map
          ((SheafOfModules.exteriorPowerOneIso Y.sheaf).hom.app (Y.relativeDifferentials R)) ≫
        cotangentMap R f :=
    (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h'))
  rw [differentialFormsOneIso_hom, differentialFormsOneIso_hom, differentialFormsPullbackHom_def]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))) |>.trans
    ((congrArg (_ ≫ ·) core).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) ((Scheme.Modules.pullback f).map_comp _ _).symm)))
  exact (eqToHom_trans_assoc (differentialForms_def R X 1).symm
    (differentialForms_def R X 1) _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _))

instance isIso_differentialFormsPullbackHom (j : X ⟶ Y)
    [j.IsOver (Spec (.of R))] [IsIso (cotangentMap R j)] (p : ℕ) :
    IsIso (differentialFormsPullbackHom R j p) := by
  rw [differentialFormsPullbackHom_def]
  -- The factorization is the underlying morphism of this composite of isomorphisms.
  let e := asIso (cotangentMap R j)
  exact ((Scheme.Modules.pullback j).mapIso (eqToIso (differentialForms_def R Y p)) ≪≫
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison j p).app (Y.relativeDifferentials R)) ≪≫
    (SheafOfModules.exteriorPower X.sheaf p).mapIso e ≪≫
    eqToIso (differentialForms_def R X p).symm).isIso_hom

end Sheaf

section CanonicalLine

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] [Smooth (X ↘ Spec (.of R))] [Smooth (Y ↘ Spec (.of R))]

variable (R) in
/-- **Pullback of the canonical line.** Along a morphism `f : X ⟶ Y` over `Spec R` whose cotangent
map `f^* Ω_{Y/R} ⟶ Ω_{X/R}` is an isomorphism, such as an open immersion, the canonical line
pulls back to the canonical line: `f^* det Ω_{Y/R} ≅ det Ω_{X/R}`, the determinant
(`FiniteLocallyFreeSheaf.pullbackDetIsoOfIso`) of the cotangent map. -/
def pullbackDetRelativeDifferentialsIso (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [IsIso (cotangentMap R f)] :
    (InvertibleSheaf.pullback f).obj (FiniteLocallyFreeSheaf.relativeDifferentials R Y).det ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials R X).det :=
  FiniteLocallyFreeSheaf.pullbackDetIsoOfIso f
    (ObjectProperty.isoMk _
      (eqToIso (by
          rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
            FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
        asIso (cotangentMap R f) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X).symm))

variable (R) in
/-- `pullbackDetRelativeDifferentialsIso` is the determinant of the cotangent map, regarded as an
isomorphism of finite locally free sheaves. -/
lemma pullbackDetRelativeDifferentialsIso_def (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [IsIso (cotangentMap R f)] :
    pullbackDetRelativeDifferentialsIso R f =
      FiniteLocallyFreeSheaf.pullbackDetIsoOfIso f
        (ObjectProperty.isoMk _
          (eqToIso (by
              rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
                FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
            asIso (cotangentMap R f) ≪≫
            eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X).symm)) :=
  (rfl)

variable (R) in
/-- **Pullback of the canonical sheaf.** Along a morphism `f : X ⟶ Y` over `Spec R` whose cotangent
map is an isomorphism, such as an isomorphism or an open immersion, `f^* ω_{Y/R} ≅ ω_{X/R}`. -/
def pullbackCanonicalSheafIso (f : X ⟶ Y) [f.IsOver (Spec (.of R))] [IsIso (cotangentMap R f)] :
    (InvertibleSheaf.pullback f).obj (Y.canonicalSheaf R) ≅ X.canonicalSheaf R :=
  eqToIso (by rw [Scheme.canonicalSheaf_def]) ≪≫ pullbackDetRelativeDifferentialsIso R f ≪≫
    eqToIso (Scheme.canonicalSheaf_def R X).symm

variable (R) in
/-- `pullbackCanonicalSheafIso` is `pullbackDetRelativeDifferentialsIso`, read through
`AlgebraicGeometry.Scheme.canonicalSheaf_def`. -/
lemma pullbackCanonicalSheafIso_def (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [IsIso (cotangentMap R f)] :
    pullbackCanonicalSheafIso R f =
      eqToIso (by rw [Scheme.canonicalSheaf_def]) ≪≫ pullbackDetRelativeDifferentialsIso R f ≪≫
        eqToIso (Scheme.canonicalSheaf_def R X).symm :=
  (rfl)

variable {S : Type u} [CommRing S] [Algebra R S] {X' : Scheme.{u}} [X'.Over (Spec (.of S))]
  [Smooth (X' ↘ Spec (.of S))] {g : X' ⟶ X}

/-- **The determinant of the relative differentials commutes with base change.** For a cartesian
square `X' = X ×_{Spec R} Spec S`, the isomorphism `g^* det Ω_{X/R} ≅ det Ω_{X'/S}` given by the
determinant of `relativeDifferentialsBaseChangeIso`. -/
def detRelativeDifferentialsBaseChangeIso
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (InvertibleSheaf.pullback g).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X).det ≅
      (FiniteLocallyFreeSheaf.relativeDifferentials S X').det :=
  FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g (ObjectProperty.isoMk _
    (eqToIso (by
        rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
          FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
      relativeDifferentialsBaseChangeIso H ≪≫
      eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S X').symm))

/-- `detRelativeDifferentialsBaseChangeIso` is the determinant of
`relativeDifferentialsBaseChangeIso`, regarded as an isomorphism of finite locally free sheaves. -/
lemma detRelativeDifferentialsBaseChangeIso_def
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    detRelativeDifferentialsBaseChangeIso H =
      FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g (ObjectProperty.isoMk _
        (eqToIso (by
            rw [FiniteLocallyFreeSheaf.pullback_obj_obj,
              FiniteLocallyFreeSheaf.relativeDifferentials_obj]) ≪≫
          relativeDifferentialsBaseChangeIso H ≪≫
          eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj S X').symm)) :=
  (rfl)

/-- **The canonical sheaf commutes with base change.** For a cartesian square
`X' = X ×_{Spec R} Spec S`, `g^* ω_{X/R} ≅ ω_{X'/S}`. -/
def canonicalSheafBaseChangeIso
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    (InvertibleSheaf.pullback g).obj (X.canonicalSheaf R) ≅ X'.canonicalSheaf S :=
  eqToIso (by rw [Scheme.canonicalSheaf_def]) ≪≫ detRelativeDifferentialsBaseChangeIso H ≪≫
    eqToIso (Scheme.canonicalSheaf_def S X').symm

/-- `canonicalSheafBaseChangeIso` is `detRelativeDifferentialsBaseChangeIso`, read through
`AlgebraicGeometry.Scheme.canonicalSheaf_def`. -/
lemma canonicalSheafBaseChangeIso_def
    (H : IsPullback g (X' ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    canonicalSheafBaseChangeIso H =
      eqToIso (by rw [Scheme.canonicalSheaf_def]) ≪≫ detRelativeDifferentialsBaseChangeIso H ≪≫
        eqToIso (Scheme.canonicalSheaf_def S X').symm :=
  (rfl)

end CanonicalLine

section GlobalSections

open Scheme.Modules

variable (R : Type u) [CommRing R] {X Y Z : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]

/-- The **pullback of global differential `p`-forms** `Γ(Y, Ωᵖ_{Y/R}) →ₗ[R] Γ(X, Ωᵖ_{X/R})` along a
morphism `f : X ⟶ Y` over `Spec R`: pull a global section back to `f^* Ωᵖ_{Y/R}` and apply
`differentialFormsPullbackHom R f p`. -/
def differentialFormsPullback (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (p : ℕ) :
    Γ(differentialForms R (Y ↘ Spec (.of R)) p, ⊤) →ₗ[R]
      Γ(differentialForms R (X ↘ Spec (.of R)) p, ⊤) where
  -- `f ⁻¹ᵁ ⊤` is `⊤` by definition, as in `Scheme.Hom.appTop`.
  toFun s := (differentialFormsPullbackHom R f p).app ⊤ (f.pullbackSections _ ⊤ s)
  map_add' s t := by
    rw [map_add]
    exact map_add _ _ _
  map_smul' r s := by
    rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul,
      base_smul_globalSections_eq_baseRingToStructurePresheaf_smul, map_smulₛₗ,
      app_baseRingToStructurePresheaf R f ⊤ r]
    exact Scheme.Modules.Hom.app_smul _ _ _

/-- The pullback of a global form is the sheaf pullback applied to the pulled-back section. -/
lemma differentialFormsPullback_apply (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (p : ℕ)
    (s : Γ(differentialForms R (Y ↘ Spec (.of R)) p, ⊤)) :
    differentialFormsPullback R f p s =
      (differentialFormsPullbackHom R f p).app ⊤ (f.pullbackSections _ ⊤ s) :=
  (rfl)

/-- The pullback of global forms along the identity is the identity. -/
@[simp]
theorem differentialFormsPullback_id (p : ℕ) :
    differentialFormsPullback R (𝟙 X) p = LinearMap.id := by
  ext s
  rw [differentialFormsPullback_apply, differentialFormsPullbackHom_id,
    Scheme.Hom.pullbackSections_id, LinearMap.id_apply]

/-- The pullback of global forms is contravariantly functorial: `(f ≫ g)^* = f^* ∘ g^*`. -/
theorem differentialFormsPullback_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] (p : ℕ) :
    differentialFormsPullback R (f ≫ g) p =
      differentialFormsPullback R f p ∘ₗ differentialFormsPullback R g p := by
  ext s
  rw [differentialFormsPullback_apply, differentialFormsPullbackHom_comp]
  -- `(f ≫ g) ⁻¹ᵁ ⊤` and `f ⁻¹ᵁ (g ⁻¹ᵁ ⊤)` are `⊤` by definition.
  exact pullbackComp_inv_comp_app_pullbackSections f g _ _ ⊤ s

/-- Equal morphisms over `Spec R` induce the same pullback of global forms. -/
lemma differentialFormsPullback_congr {f f' : X ⟶ Y} [f.IsOver (Spec (.of R))]
    [f'.IsOver (Spec (.of R))] (h : f = f') (p : ℕ) :
    differentialFormsPullback R f p = differentialFormsPullback R f' p := by
  subst h
  rfl

/-- Pullback of global forms along a composite, applied to a form. -/
@[simp]
lemma differentialFormsPullback_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] (p : ℕ)
    (s : Γ(differentialForms R (Z ↘ Spec (.of R)) p, ⊤)) :
    differentialFormsPullback R (f ≫ g) p s =
      differentialFormsPullback R f p (differentialFormsPullback R g p s) := by
  rw [differentialFormsPullback_comp, LinearMap.comp_apply]

/-- Pullback of global `p`-forms along an isomorphism `e : X ≅ Y` over `Spec R` is a linear
equivalence `Γ(Y, Ωᵖ_{Y/R}) ≃ₗ[R] Γ(X, Ωᵖ_{X/R})`, with inverse the pullback along `e⁻¹`. -/
def differentialFormsPullbackEquiv
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R))) (p : ℕ) :
    Γ(differentialForms R (Y ↘ Spec (.of R)) p, ⊤) ≃ₗ[R]
      Γ(differentialForms R (X ↘ Spec (.of R)) p, ⊤) :=
  LinearEquiv.ofLinearMap (differentialFormsPullback R (X := X) (Y := Y) e.hom.left p)
    (differentialFormsPullback R (X := Y) (Y := X) e.inv.left p)
    (by
      rw [← differentialFormsPullback_comp]
      exact (differentialFormsPullback_congr R (Over.hom_left_inv_left e) p).trans
        (differentialFormsPullback_id R p))
    (by
      rw [← differentialFormsPullback_comp]
      exact (differentialFormsPullback_congr R (Over.inv_left_hom_left e) p).trans
        (differentialFormsPullback_id R p))

/-- The linear equivalence `differentialFormsPullbackEquiv R e p` is pullback along `e`. -/
@[simp]
lemma toLinearMap_differentialFormsPullbackEquiv
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R))) (p : ℕ) :
    (differentialFormsPullbackEquiv R e p).toLinearMap =
      differentialFormsPullback R (X := X) (Y := Y) e.hom.left p :=
  (rfl)

/-- The inverse of `differentialFormsPullbackEquiv R e p` is pullback along `e⁻¹`. -/
@[simp]
lemma toLinearMap_differentialFormsPullbackEquiv_symm
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R))) (p : ℕ) :
    (differentialFormsPullbackEquiv R e p).symm.toLinearMap =
      differentialFormsPullback R (X := Y) (Y := X) e.inv.left p :=
  (rfl)

/-- Applying `differentialFormsPullbackEquiv R e p` to a form is pulling it back along `e`. -/
@[simp]
lemma differentialFormsPullbackEquiv_apply
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R))) (p : ℕ)
    (s : Γ(differentialForms R (Y ↘ Spec (.of R)) p, ⊤)) :
    differentialFormsPullbackEquiv R e p s =
      differentialFormsPullback R (X := X) (Y := Y) e.hom.left p s :=
  (rfl)

/-- Applying the inverse of `differentialFormsPullbackEquiv R e p` to a form is pulling it back
along `e⁻¹`. -/
@[simp]
lemma differentialFormsPullbackEquiv_symm_apply
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R))) (p : ℕ)
    (s : Γ(differentialForms R (X ↘ Spec (.of R)) p, ⊤)) :
    (differentialFormsPullbackEquiv R e p).symm s =
      differentialFormsPullback R (X := Y) (Y := X) e.inv.left p s :=
  (rfl)

section Pushforward

open Opposite

variable {U : Scheme.{u}} [U.Over (Spec (.of R))] (j : U ⟶ X) [j.IsOver (Spec (.of R))]

/-- The pullback-of-forms morphism `Ωᵖ_{X/R} ⟶ j_* Ωᵖ_{U/R}` along a morphism
`j : U ⟶ X` over `Spec R`. It is adjoint to `differentialFormsPullbackHom` and gives restriction
when `j` is an open immersion. -/
def differentialFormsToPushforward (p : ℕ) :
    differentialForms R (X ↘ Spec (.of R)) p ⟶
      (Scheme.Modules.pushforward j).obj (differentialForms R (U ↘ Spec (.of R)) p) :=
  (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
    (differentialFormsPullbackHom R j p)

theorem differentialFormsToPushforward_def (p : ℕ) :
    differentialFormsToPushforward R j p =
      (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _
        (differentialFormsPullbackHom R j p) := (rfl)

@[simp] theorem pullbackPushforwardAdjunction_homEquiv_symm_differentialFormsToPushforward
    (p : ℕ) :
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
      (differentialFormsToPushforward R j p) = differentialFormsPullbackHom R j p := by
  rw [differentialFormsToPushforward_def, Equiv.symm_apply_apply]

theorem differentialFormsToPushforward_app_apply (p : ℕ) (W : X.Opens)
    (s : Γ(differentialForms R (X ↘ Spec (.of R)) p, W)) :
    (differentialFormsToPushforward R j p).app W s =
      (differentialFormsPullbackHom R j p).app (j ⁻¹ᵁ W) (j.pullbackSections _ W s) := by
  rw [differentialFormsToPushforward_def,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]

/-- Pullback along the identity is the canonical identification
`Ωᵖ_{X/R} ⟶ (𝟙 X)_* Ωᵖ_{X/R}`. -/
@[simp] theorem differentialFormsToPushforward_id (p : ℕ) :
    differentialFormsToPushforward R (𝟙 X) p =
      (pushforwardId X).inv.app (differentialForms R (X ↘ Spec (.of R)) p) := by
  ext W s
  rw [differentialFormsToPushforward_app_apply, differentialFormsPullbackHom_id,
    Scheme.Modules.pushforwardId_inv_app_app]
  exact (Scheme.Hom.pullbackSections_id _ W s).trans (ConcreteCategory.id_apply s).symm

/-- Pullback of forms along a composite is successive pullback via `pushforwardComp`. -/
theorem differentialFormsToPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [f.IsOver (Spec (.of R))] [g.IsOver (Spec (.of R))] (p : ℕ) :
    differentialFormsToPushforward R (f ≫ g) p =
      differentialFormsToPushforward R g p ≫
        (pushforward g).map (differentialFormsToPushforward R f p) ≫
          (pushforwardComp f g).hom.app (differentialForms R (X ↘ Spec (.of R)) p) := by
  rw [differentialFormsToPushforward_def, differentialFormsPullbackHom_comp,
    differentialFormsToPushforward_def, differentialFormsToPushforward_def]
  simpa only [Category.comp_id, (pushforward f).map_id, Category.assoc] using
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_comp
      (differentialFormsPullbackHom R g p) (differentialFormsPullbackHom R f p) (𝟙 _)

/-- On global sections, the pullback-of-forms morphism agrees with `differentialFormsPullback`. -/
theorem differentialFormsToPushforward_app_top (p : ℕ)
    (s : Γ(differentialForms R (X ↘ Spec (.of R)) p, ⊤)) :
    (differentialFormsToPushforward R j p).app ⊤ s = differentialFormsPullback R j p s := by
  rw [differentialFormsToPushforward_app_apply, differentialFormsPullback_apply]
  -- The inverse image of the top open is definitionally the top open.
  rfl

/-- Pullback sends the exterior-power generator of exact forms to that of their pullbacks. -/
@[simp↓] lemma differentialFormsToPushforward_app_exteriorPowerSections_mk_d (W : X.Opens) (p : ℕ)
    (v : Fin p → Γ(X, W)) :
    (differentialFormsToPushforward R j p).app W
      ((eqToHom (differentialForms_def R X p).symm).app W
        ((X.relativeDifferentials R).exteriorPowerSections W p
          (ModuleCat.exteriorPower.mk (fun k ↦ (X.universalDerivation R).d (X := op W) (v k))))) =
      (eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W)
        ((U.relativeDifferentials R).exteriorPowerSections (j ⁻¹ᵁ W) p
          (ModuleCat.exteriorPower.mk (fun k ↦ (U.universalDerivation R).d (X := op (j ⁻¹ᵁ W))
            (j.app W (v k))))) := by
  rw [differentialFormsToPushforward_app_apply, differentialFormsPullbackHom_def]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  let M := X.relativeDifferentials R
  let m := fun i ↦ (X.universalDerivation R).d (X := op W) (v i)
  let t := M.exteriorPowerSections W p (ModuleCat.exteriorPower.mk m)
  let e := differentialForms_def R X p
  have hn := (j.pullbackSections_naturality _ W (eqToHom e)
    ((eqToHom e.symm).app W t)).trans (congrArg (j.pullbackSections _ W)
      (Scheme.Modules.eqToHom_app_eqToHom_symm_app e W t))
  have hw := (congrArg (((Scheme.Modules.pullbackExteriorPowerComparison j p).app M).app
    (j ⁻¹ᵁ W)) hn).trans
      (Scheme.Modules.pullbackExteriorPowerComparison_app_pullbackSections_mk M j W m)
  refine congrArg ((eqToHom (differentialForms_def R U p).symm).app (j ⁻¹ᵁ W)) ?_
  refine (congrArg (Scheme.Modules.Hom.app (X := U)
    ((SheafOfModules.exteriorPower U.sheaf p).map (cotangentMap R j)) (j ⁻¹ᵁ W)) hw).trans ?_
  refine (Scheme.Modules.exteriorPower_map_app_exteriorPowerSections_mk _
    (cotangentMap R j) (j ⁻¹ᵁ W) (j.pullbackSections M W ∘ m)).trans ?_
  exact congrArg (fun w ↦ (U.relativeDifferentials R).exteriorPowerSections (j ⁻¹ᵁ W) p
    (ModuleCat.exteriorPower.mk w)) (funext fun k ↦ cotangentMap_app_pullbackSections_d R j W (v k))

end Pushforward

end GlobalSections

section Automorphisms

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The **representation of the automorphism group** of `X` over `Spec R` on global differential
`p`-forms, by inverse pullback `g ↦ (g⁻¹)^*`. Automorphisms compose as maps and pullback reverses
composition, so inverse pullback is the left action. -/
def differentialFormsRepresentation (p : ℕ) :
    Representation R (Aut (Over.mk (X ↘ Spec (.of R))))
      Γ(differentialForms R (X ↘ Spec (.of R)) p, ⊤) where
  toFun g := differentialFormsPullback R (X := X) (Y := X) g.asIso.inv.left p
  map_one' := (differentialFormsPullback_congr R (X := X) (Y := X)
    (by simp [Aut.one_asIso]) p).trans
      (differentialFormsPullback_id R p)
  map_mul' g h := (differentialFormsPullback_congr R (X := X) (Y := X)
    (by rw [Aut.mul_asIso, Iso.trans_inv, Over.comp_left]) p).trans
      (differentialFormsPullback_comp R (X := X) (Y := X) (Z := X) _ _ p)

/-- The automorphism `g` acts on global forms by pullback along its inverse. -/
@[simp]
lemma differentialFormsRepresentation_apply (p : ℕ) (g : Aut (Over.mk (X ↘ Spec (.of R)))) :
    differentialFormsRepresentation R X p g =
      differentialFormsPullback R (X := X) (Y := X) g.asIso.inv.left p :=
  (rfl)

/-- The inverse of `g` acts on global forms by pullback along `g`. -/
lemma differentialFormsRepresentation_inv_apply (p : ℕ) (g : Aut (Over.mk (X ↘ Spec (.of R)))) :
    differentialFormsRepresentation R X p g⁻¹ =
      differentialFormsPullback R (X := X) (Y := X) g.asIso.hom.left p := by
  rw [differentialFormsRepresentation_apply, Aut.inv_asIso, Iso.symm_inv]

/-- An automorphism acts trivially on global `p`-forms exactly when its pullback fixes every global
`p`-form: pullback and inverse pullback have the same fixed forms. -/
theorem mem_ker_differentialFormsRepresentation_iff (p : ℕ)
    (g : Aut (Over.mk (X ↘ Spec (.of R)))) :
    g ∈ (differentialFormsRepresentation R X p).ker ↔
      ∀ s, differentialFormsPullback R (X := X) (Y := X) g.asIso.hom.left p s = s := by
  rw [← inv_mem_iff, MonoidHom.mem_ker, differentialFormsRepresentation_inv_apply,
    LinearMap.ext_iff]
  simp only [one_apply_eq_self]

variable {X} {Y : Scheme.{u}} [Y.Over (Spec (.of R))]

/-- Conjugating an automorphism `g` of `X` by an isomorphism `e : X ≅ Y` over `Spec R` conjugates
its action on global `p`-forms by the pullback equivalence along `e`: the automorphism
`e ∘ g ∘ e⁻¹` of `Y` acts as `(e⁻¹)^* ∘ (g⁻¹)^* ∘ e^*`. -/
theorem differentialFormsRepresentation_autMulEquivOfIso (p : ℕ)
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R)))
    (g : Aut (Over.mk (X ↘ Spec (.of R)))) :
    differentialFormsRepresentation R Y p (Aut.autMulEquivOfIso e g) =
      (differentialFormsPullbackEquiv R e p).symm.conj
        (differentialFormsRepresentation R X p g) := by
  simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm,
    toLinearMap_differentialFormsPullbackEquiv, toLinearMap_differentialFormsPullbackEquiv_symm,
    differentialFormsRepresentation_apply]
  rw [← differentialFormsPullback_comp, ← differentialFormsPullback_comp]
  exact differentialFormsPullback_congr R (by simp) p

/-- Conjugation by an isomorphism `e : X ≅ Y` over `Spec R` carries the automorphisms of `X` acting
trivially on global `p`-forms onto those of `Y`. -/
theorem map_ker_differentialFormsRepresentation_autMulEquivOfIso (p : ℕ)
    (e : Over.mk (X ↘ Spec (.of R)) ≅ Over.mk (Y ↘ Spec (.of R))) :
    (differentialFormsRepresentation R X p).ker.map (Aut.autMulEquivOfIso e).toMonoidHom =
      (differentialFormsRepresentation R Y p).ker := by
  ext g'
  obtain ⟨g, rfl⟩ := (Aut.autMulEquivOfIso e).surjective g'
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, MonoidHom.mem_ker, MonoidHom.mem_ker,
    differentialFormsRepresentation_autMulEquivOfIso]
  exact ((differentialFormsPullbackEquiv R e p).symm.conj.injective.eq_iff'
    (LinearEquiv.conj_id _)).symm

end Automorphisms

end

end TauCeti.AlgebraicGeometry
