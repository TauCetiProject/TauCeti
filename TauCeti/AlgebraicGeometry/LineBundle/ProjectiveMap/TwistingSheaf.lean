/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import TauCeti.CategoryTheory.Thin
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Recovery of a line bundle from its morphism to projective space

The morphism defined by a generating family of sections pulls the twisting sheaf `𝒪(1)`
back to the original line bundle. The comparison carries every homogeneous coordinate
section to the section defining that coordinate.

The semilinear map `evalProjectiveLinearForm` sends each variable `Xᵢ` to the section `sᵢ` and
acts on coefficients by `c`. With `map_sum`, `LinearMap.map_smulₛₗ` and
`evalProjectiveLinearForm_X`, this computes a linear combination of the variables as the
corresponding combination of the sections. For a generating family, evaluation agrees with
pullback followed by the recovery isomorphism (`evalProjectiveLinearForm_apply`).

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.1.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I R : Type u} [CommRing R]
  (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
  (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

private abbrev grading := MvPolynomial.homogeneousSubmodule I R

private abbrev coordinateOpen (i : I) : (Proj (grading (I := I) (R := R))).Opens :=
  Proj.basicOpen (grading (I := I) (R := R)) (MvPolynomial.X i)

private abbrev twist : (Proj (grading (I := I) (R := R))).Modules :=
  Proj.twistingSheaf (grading (I := I) (R := R)) 1

private abbrev target : (Proj (grading (I := I) (R := R))).Modules :=
  (pushforward (L.projectiveMap s c hcover)).obj L.obj

local notation "coordinateSection" => Proj.polynomialCoordinateSection (R := R) (I := I)

private def sectionOver (V : (Proj (grading (I := I) (R := R))).Opens) (i : I) :
    Γ(L.target s c hcover, V) :=
  L.obj.presheaf.map (homOfLE le_top).op (s i)

private theorem map_sectionOver {V W : (Proj (grading (I := I) (R := R))).Opens}
    (j : V ⟶ W) (i : I) :
    (L.target s c hcover).presheaf.map j.op (L.sectionOver s c hcover W i) =
      L.sectionOver s c hcover V i := by
  exact L.obj.presheaf.map_map_apply _ _ _ (s i)

private def localTwistMap (i : I) :
    (twist (I := I) (R := R)).over (coordinateOpen i) ⟶
    (L.target s c hcover).over (coordinateOpen i) :=
  Proj.twistingSheaf.chartHom 1 (MvPolynomial.X i)
    (MvPolynomial.X_mem_homogeneousSubmodule i) (coordinateOpen i) le_rfl
    (L.sectionOver s c hcover (coordinateOpen i) i)

private theorem localTwistMap_app (i : I)
    (V : (Proj (grading (I := I) (R := R))).Opens) (hi : V ≤ coordinateOpen i)
    (m : Γ(twist (I := I) (R := R), V)) :
    (L.localTwistMap s c hcover i).val.app (op (Over.mk (homOfLE hi))) m =
      (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i)
        (MvPolynomial.X_mem_homogeneousSubmodule i) V hi).symm m •
        L.sectionOver s c hcover V i := by
  refine (Proj.twistingSheaf.chartHom_app 1 (MvPolynomial.X i)
    (MvPolynomial.X_mem_homogeneousSubmodule i) (coordinateOpen i) le_rfl
    (L.sectionOver s c hcover (coordinateOpen i) i) (Over.mk (homOfLE hi)) m).trans ?_
  exact congrArg (fun z : Γ(L.target s c hcover, V) ↦
    (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i)
      (MvPolynomial.X_mem_homogeneousSubmodule i) V hi).symm m • z)
    (L.map_sectionOver s c hcover (homOfLE hi) i)

private theorem localTwistMap_self (i : I)
    (V : (Proj (grading (I := I) (R := R))).Opens) (hi : V ≤ coordinateOpen i) :
    (L.localTwistMap s c hcover i).val.app (op (Over.mk (homOfLE hi)))
        (coordinateSection V i) = L.sectionOver s c hcover V i := by
  rw [Proj.polynomialCoordinateSection_def,
    Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (hU := hi)]
  exact (Proj.twistingSheaf.chartHom_app_chartGenerator 1 (MvPolynomial.X i)
    (MvPolynomial.X_mem_homogeneousSubmodule i) (coordinateOpen i) le_rfl
    (L.sectionOver s c hcover (coordinateOpen i) i) (Over.mk (homOfLE hi))).trans
      (L.map_sectionOver s c hcover (homOfLE hi) i)

private theorem localTwistMap_coordinate (i j : I)
    (V : (Proj (grading (I := I) (R := R))).Opens) (hi : V ≤ coordinateOpen i) :
    (L.localTwistMap s c hcover i).val.app (op (Over.mk (homOfLE hi)))
        (coordinateSection V j) = L.sectionOver s c hcover V j := by
  let ratio := Proj.awayToSection (grading (I := I) (R := R)) (MvPolynomial.X i)
    (TauCeti.MvPolynomial.awayXRatio i j)
  have hratio : ratio • L.sectionOver s c hcover (coordinateOpen i) i =
      L.sectionOver s c hcover (coordinateOpen i) j :=
    L.projectiveMap_app_awayToSection_smul s c hcover i j
  have hcoordinate : coordinateSection (coordinateOpen (R := R) i) j = ratio •
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
        (MvPolynomial.X_mem_homogeneousSubmodule i) (coordinateOpen i) le_rfl := by
    rw [← Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (hU := le_rfl),
      ← Proj.polynomialCoordinateSection_def]
    exact (Proj.awayXRatio_smul_polynomialCoordinateSection (R := R) i j).symm
  have hcoordinate_restrict : coordinateSection V j =
      (Proj (grading (I := I) (R := R))).presheaf.map (homOfLE hi).op
        ratio •
        Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i)
          (MvPolynomial.X_mem_homogeneousSubmodule i) V hi := by
    rw [← Proj.res_polynomialCoordinateSection (homOfLE hi) j, hcoordinate, Scheme.Modules.map_smul,
      Proj.twistingSheaf.res_chartGenerator]
  rw [L.localTwistMap_app, hcoordinate_restrict,
    ← Proj.twistingSheaf.chartSectionsLinearEquiv_apply, LinearEquiv.symm_apply_apply]
  rw [← L.map_sectionOver s c hcover (homOfLE hi) i, ← Scheme.Modules.map_smul, hratio,
    L.map_sectionOver]

private theorem localTwistMap_compatible (i j : I)
    (V : (Proj (grading (I := I) (R := R))).Opens)
    (hi : V ≤ coordinateOpen i) (hj : V ≤ coordinateOpen j)
    (m : Γ(twist (I := I) (R := R), V)) :
    (L.localTwistMap s c hcover i).val.app (op (Over.mk (homOfLE hi))) m =
      (L.localTwistMap s c hcover j).val.app (op (Over.mk (homOfLE hj))) m := by
  let e := Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i)
    (MvPolynomial.X_mem_homogeneousSubmodule i) V hi
  have hm : e.symm m • coordinateSection V i = m := by
    rw [Proj.polynomialCoordinateSection_def,
      Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (hU := hi)]
    exact (Proj.twistingSheaf.chartSectionsLinearEquiv_apply ..).symm.trans
      (e.apply_symm_apply m)
  let f : Γ(twist (I := I) (R := R), V) →ₗ[Γ(Proj (grading (I := I) (R := R)), V)]
      Γ(L.target s c hcover, V) :=
    ((L.localTwistMap s c hcover i).val.app (op (Over.mk (homOfLE hi)))).hom
  let g : Γ(twist (I := I) (R := R), V) →ₗ[Γ(Proj (grading (I := I) (R := R)), V)]
      Γ(L.target s c hcover, V) :=
    ((L.localTwistMap s c hcover j).val.app (op (Over.mk (homOfLE hj)))).hom
  -- The two slice morphisms act on the same sections over the common open.
  change f m = g m
  rw [← hm, _root_.map_smul, _root_.map_smul]
  exact congrArg (e.symm m • ·)
    ((L.localTwistMap_self s c hcover i V hi).trans
      (L.localTwistMap_coordinate s c hcover j i V hj).symm)

private def twistMap : twist (I := I) (R := R) ⟶ L.target s c hcover :=
  SheafOfModules.glueOfOpenCover (X := (Proj (grading (I := I) (R := R))).toTopCat)
    (twist (I := I) (R := R)) (L.target s c hcover) coordinateOpen
    (Proj.iSup_basicOpen_X_eq_top R I) (L.localTwistMap s c hcover)
    (L.localTwistMap_compatible s c hcover)

private theorem twistMap_app (i : I)
    (V : (Proj (grading (I := I) (R := R))).Opens) (hi : V ≤ coordinateOpen i)
    (m : Γ(twist (I := I) (R := R), V)) :
    (L.twistMap s c hcover).app V m =
      (L.localTwistMap s c hcover i).val.app (op (Over.mk (homOfLE hi))) m :=
  SheafOfModules.glueOfOpenCover_app (X := (Proj (grading (I := I) (R := R))).toTopCat)
    (twist (I := I) (R := R)) (L.target s c hcover) coordinateOpen
    (Proj.iSup_basicOpen_X_eq_top R I) (L.localTwistMap s c hcover)
    (L.localTwistMap_compatible s c hcover) i V hi m

private theorem twistMap_coordinate
    (V : (Proj (grading (I := I) (R := R))).Opens) (j : I) :
    (L.twistMap s c hcover).app V (coordinateSection V j) =
      L.sectionOver s c hcover V j := by
  apply (L.target s c hcover).isSheaf.section_ext
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((Proj.iSup_basicOpen_X_eq_top R I).ge
    (Opens.mem_top x))
  let W := V ⊓ coordinateOpen (R := R) i
  let p : W ⟶ V := homOfLE inf_le_left
  refine ⟨W, inf_le_left, ⟨hx, hi⟩, ?_⟩
  have hn : (L.target s c hcover).presheaf.map p.op
      ((L.twistMap s c hcover).app V (coordinateSection V j)) =
      (L.twistMap s c hcover).app W
        ((twist (I := I) (R := R)).presheaf.map p.op (coordinateSection V j)) :=
    ((L.twistMap s c hcover).mapPresheaf.naturality_apply p.op (coordinateSection V j)).symm
  rw [hn, Proj.res_polynomialCoordinateSection, L.map_sectionOver,
    L.twistMap_app s c hcover i W inf_le_right,
    L.localTwistMap_coordinate s c hcover i j W inf_le_right]

private def pullbackTwistMap :
    (Scheme.Modules.pullback (L.projectiveMap s c hcover)).obj (twist (I := I) (R := R)) ⟶ L.obj :=
  ((pullbackPushforwardAdjunction (L.projectiveMap s c hcover)).homEquiv _ _).symm
    (L.twistMap s c hcover)

private theorem pullbackTwistMap_coordinate
    (V : (Proj (grading (I := I) (R := R))).Opens) (j : I) :
    (L.pullbackTwistMap s c hcover).app (L.projectiveMap s c hcover ⁻¹ᵁ V)
        ((L.projectiveMap s c hcover).pullbackSections (twist (I := I) (R := R)) V
          (coordinateSection V j)) =
      L.obj.presheaf.map (homOfLE le_top).op (s j) := by
  rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  have he : (pullbackPushforwardAdjunction (L.projectiveMap s c hcover)).homEquiv _ _
      (L.pullbackTwistMap s c hcover) = L.twistMap s c hcover :=
    Equiv.apply_symm_apply _ _
  exact (congrArg (fun f : twist (I := I) (R := R) ⟶ L.target s c hcover ↦
    f.app V (coordinateSection V j)) he).trans (L.twistMap_coordinate s c hcover V j)

private theorem isIso_pullbackTwistMap : IsIso (L.pullbackTwistMap s c hcover) := by
  refine Scheme.Modules.isIso_of_forall_exists_bijective_smul
    (L.pullbackTwistMap s c hcover) fun x ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Opens.mem_top x))
  let V := L.projectiveMap s c hcover ⁻¹ᵁ coordinateOpen (R := R) i
  have hV : V = L.obj.nonvanishingLocus (s i) := L.projectiveMap_preimage_basicOpen s c hcover i
  refine ⟨V, hV.symm ▸ hi,
    (L.projectiveMap s c hcover).pullbackSections (twist (I := I) (R := R))
      (coordinateOpen i) (coordinateSection (coordinateOpen i) i), fun W j ↦ ?_⟩
  rw [L.pullbackTwistMap_coordinate]
  have h := (Scheme.Modules.le_nonvanishingLocus_iff (s i) V.leTop).mp hV.le W j
  simpa only [← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (j ≫ V.leTop) (j ≫ homOfLE (le_top : V ≤ ⊤))] using h

/-- Pulling `𝒪(1)` back along the morphism defined by a generating family of sections
recovers the original line bundle. -/
def projectiveMapPullbackTwistingSheafIso :
    (Scheme.Modules.pullback (L.projectiveMap s c hcover)).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) ≅ L.obj :=
  have := L.isIso_pullbackTwistMap s c hcover
  asIso (L.pullbackTwistMap s c hcover)

/-- The recovery isomorphism carries each coordinate to its defining section after pullback
and restriction to any open lying over the original domain of the coordinate. This rule
runs before simp rewrites pullback to a full inverse image to its unrestricted form. -/
@[simp↓]
theorem projectiveMapPullbackTwistingSheafIso_hom_coordinate
    (U : (Proj (MvPolynomial.homogeneousSubmodule I R)).Opens) {V : X.Opens}
    (hV : V ≤ L.projectiveMap s c hcover ⁻¹ᵁ U) (j : I) :
    (L.projectiveMapPullbackTwistingSheafIso s c hcover).hom.app V
        ((L.projectiveMap s c hcover).pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) U V hV
          (coordinateSection U j)) =
      L.obj.presheaf.map V.leTop.op (s j) := by
  simp only [projectiveMapPullbackTwistingSheafIso, asIso_hom]
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Modules.Hom.naturality_apply,
    L.pullbackTwistMap_coordinate, ← Functor.map_comp_apply, ← op_comp,
    Subsingleton.elim (homOfLE hV ≫ homOfLE le_top) V.leTop]

/-- On a full inverse image, the recovery isomorphism sends the pulled-back coordinate
to the restriction of its defining section. -/
@[simp]
theorem projectiveMapPullbackTwistingSheafIso_hom_pullbackSections_coordinate
    (U : (Proj (MvPolynomial.homogeneousSubmodule I R)).Opens) (j : I) :
    (L.projectiveMapPullbackTwistingSheafIso s c hcover).hom.app
        (L.projectiveMap s c hcover ⁻¹ᵁ U)
        ((L.projectiveMap s c hcover).pullbackSections
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) U
          (coordinateSection U j)) =
      L.obj.presheaf.map (L.projectiveMap s c hcover ⁻¹ᵁ U).leTop.op (s j) := by
  simpa only [Scheme.Hom.pullbackSectionsLE_self] using
    L.projectiveMapPullbackTwistingSheafIso_hom_coordinate s c hcover U le_rfl j

/-- On global sections, the recovery isomorphism carries each pulled-back coordinate to its
defining section. The rule runs before simp normalizes the inverse image of the top open
in the dependent section types. -/
@[simp↓]
theorem projectiveMapPullbackTwistingSheafIso_hom_coordinate_top (j : I) :
    (L.projectiveMapPullbackTwistingSheafIso s c hcover).hom.app ⊤
        ((L.projectiveMap s c hcover).pullbackSections
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) ⊤
          (coordinateSection ⊤ j)) =
      s j := by
  simpa only [Scheme.Hom.pullbackSectionsLE_top, Functor.map_apply_eq_self] using
    L.projectiveMapPullbackTwistingSheafIso_hom_coordinate s c hcover ⊤
      (L.projectiveMap s c hcover).preimage_top.ge j

section LinearForm

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "g" => L.projectiveMap s c hcover
local notation "e" => L.projectiveMapPullbackTwistingSheafIso s c hcover

private def linearFormBasis : Module.Basis I R (𝒜 1) :=
  (Module.Basis.span (MvPolynomial.linearIndependent_X I R)).map
    (LinearEquiv.ofEq _ _ MvPolynomial.homogeneousSubmodule_one_eq_span_X.symm)

private theorem linearFormBasis_apply (i : I) :
    linearFormBasis i = (⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ : 𝒜 1) := by
  apply Subtype.ext
  rw [linearFormBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply]

/-- Evaluate a homogeneous linear form on a family of sections by sending each variable to
its section and mapping coefficients along `c`. -/
def evalProjectiveLinearForm : 𝒜 1 →ₛₗ[c] Γ(L.obj, ⊤) :=
  letI : Module R Γ(L.obj, ⊤) := Module.compHom _ c
  let f := (linearFormBasis (R := R) (I := I)).constr R s
  { f.toAddHom with map_smul' := f.map_smul }

/-- Evaluating a variable gives the section assigned to its coordinate. -/
@[simp]
theorem evalProjectiveLinearForm_X (i : I) :
    L.evalProjectiveLinearForm s c
      ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩ = s i := by
  rw [← linearFormBasis_apply]
  let : Module R Γ(L.obj, ⊤) := Module.compHom _ c
  exact Module.Basis.constr_basis _ R s i

/-- For a generating family, evaluation pulls back the section of `𝒪(1)` along the
projective map and identifies it with a section of the line bundle by the recovery isomorphism. -/
theorem evalProjectiveLinearForm_apply (p : 𝒜 1) :
    L.evalProjectiveLinearForm s c p =
      (e).hom.app ⊤ ((g).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (g).preimage_top.ge
        (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤ p)) := by
  let pullbackForm := ((e).hom.app ⊤).hom.comp
    (((g).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (g).preimage_top.ge).toAddMonoidHom.comp
      (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤))
  have htop : (g).appLE ⊤ ⊤ (g).preimage_top.ge = (g).appTop := (g).appLE_eq_app
  have hc (r : R) : (g).appLE ⊤ ⊤ (g).preimage_top.ge
      ((Proj.toSpecCoeff 𝒜).appTop ((Scheme.ΓSpecIso (.of R)).inv r)) = c r := by
    rw [htop, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
      L.projectiveMap_toSpecCoeff s c hcover, ← ConcreteCategory.comp_apply]
    exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(X, ⊤) ↦ φ r)
      (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom c))
  let pullbackLinearForm : 𝒜 1 →ₛₗ[c] Γ(L.obj, ⊤) :=
    { pullbackForm.toAddHom with
      map_smul' := fun r q ↦ by
        -- The additive part is the composite of the three section maps.
        change pullbackForm (r • q) = c r • pullbackForm q
        simp only [pullbackForm, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
        rw [← Proj.toSpecCoeff_appTop_smul_toTwistingSheaf, map_smulₛₗ, Hom.app_smul, hc] }
  have heval : L.evalProjectiveLinearForm s c = pullbackLinearForm :=
    (linearFormBasis (R := R) (I := I)).ext fun i ↦ by
      rw [linearFormBasis_apply, evalProjectiveLinearForm_X]
      -- On a basis variable the comparison pulls back its coordinate section.
      change s i = (e).hom.app ⊤
        ((g).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (g).preimage_top.ge
          (Proj.toTwistingSheaf 𝒜 (n := (1 : ℤ)) (j := 1) rfl ⊤
            ⟨MvPolynomial.X i, MvPolynomial.X_mem_homogeneousSubmodule i⟩))
      rw [← Proj.polynomialCoordinateSection_def, Scheme.Hom.pullbackSectionsLE_top,
        projectiveMapPullbackTwistingSheafIso_hom_coordinate_top]
  exact LinearMap.congr_fun heval p

end LinearForm

end TauCeti.AlgebraicGeometry.InvertibleSheaf
