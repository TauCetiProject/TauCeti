/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Scalars
public import TauCeti.AlgebraicGeometry.Modules.LocallyBijective
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.Localization
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.CategoryTheory.Thin

/-!
# Higher direct images of quasi-coherent modules

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes and `M` a
quasi-coherent `𝒪_X`-module. Then every higher direct image `Rⁿ f_* M` is quasi-coherent
(`AlgebraicGeometry.Scheme.Hom.isQuasicoherent_higherDirectImage`), and over every affine open `V`
of `Y` its sections are the cohomology `Hⁿ(f⁻¹ V, M)`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv`). The base `Y` need not be
affine. As a module over `Γ(Y, V)`, these sections are the sections over `V` of the presheaf of
modules `V ↦ Hⁿ(f⁻¹ V, M)` whose sheafification is `Rⁿ f_* M`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafSectionsLinearEquiv`). Both
identifications are natural in the quasi-coherent module `M`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv_naturality` and
`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafSectionsLinearEquiv_naturality`).

The higher direct image is the sheafification of the presheaf of `𝒪_Y`-modules
`V ↦ Hⁿ(f⁻¹ V, M)` (`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheaf`). Let `W` be an open
of `Y` with `f⁻¹ W` quasi-compact and quasi-separated. The restriction of this presheaf from `W` to
the basic open `D(s)` of a function `s` on `W` is the localization at the powers of `s`
(`AlgebraicGeometry.Scheme.Hom.isLocalizedModule_higherDirectImagePresheaf_map_basicOpen`). For
`W = Y` its underlying map is the restriction `Hⁿ(X, M) ⟶ Hⁿ(X_{f^* s}, M)`, which is a
localization because cohomology of quasi-coherent modules commutes with localization
(`AlgebraicGeometry.Scheme.Modules.isLocalizedModule_cohomologyOnResLinear_inf_basicOpen`), and its
scalar action is the action through pullback of functions
(`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafToPresheafIso_hom_app_smul`). For general
`W`, the function `s` acts on `Hⁿ(f⁻¹ W, M)` only through the module structure of the presheaf.
Restricting the presheaf to the open subscheme `W` gives the presheaf of `f ∣_ W`
(`AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafRestrictIso`), on which `s` is a global
function, so the case `W = Y` applies
(`Scheme.PresheafOfModules.isLocalizedModule_map_basicOpen_of_restrictFunctor_obj_iso`). When
the restrictions of a presheaf of modules from an affine open to its basic opens are
localizations, the presheaf has the same sections over that affine open as its sheafification
(`AlgebraicGeometry.IsAffineOpen.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule`),
and when this holds on an affine open cover, here all affine opens of `Y`, the sheafification is
quasi-coherent
(`AlgebraicGeometry.Scheme.Modules.isQuasicoherent_sheafification_of_isLocalizedModule`).

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.isLocalizedModule_higherDirectImagePresheaf_map_basicOpen`: for
  `f⁻¹ W` quasi-compact and quasi-separated and `M` quasi-coherent, the restriction of
  `V ↦ Hⁿ(f⁻¹ V, M)` from `W` to `D(s)` is the localization at the powers of `s`;
* `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_higherDirectImage`: the higher direct images of a
  quasi-coherent module along a quasi-compact quasi-separated morphism are quasi-coherent;
* `AlgebraicGeometry.Scheme.Hom.higherDirectImagePresheafSectionsLinearEquiv` and
  `AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv`: over an affine open `V` of the
  target, the sections of `Rⁿ f_* M` are those of the presheaf `V ↦ Hⁿ(f⁻¹ V, M)`, linearly over
  `Γ(Y, V)`, hence are `Hⁿ(f⁻¹ V, M)`;
  the corresponding `OfBijective` equivalences require only bijectivity of the sheafification
  unit on `V`.
* `AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv_naturality`: this identification
  is natural in the quasi-coherent module `M`;
* `AlgebraicGeometry.Scheme.Hom.higherDirectImageSectionsAddEquiv_cohomologyOnRes`: it commutes
  with restriction;
* `AlgebraicGeometry.Scheme.Hom.cohomologyOnRes_eq_zero_of_forall_hom_eq_zero`: if `Rⁿ f_* M` has
  no nonzero global section, every class of `Hⁿ(X, M)` restricts to zero over the inverse image of
  an affine open of the target;
* `AlgebraicGeometry.Scheme.Hom.cohomologyHigherDirectImageGlobalSectionsLinearEquiv`: over an
  affine base `Y` with `f : X ⟶ Y` a morphism over `Spec R`, the `R`-linear equivalence
  `Hⁿ(X, M) ≃ₗ[R] Γ(Rⁿ f_* M, ⊤)`;
* `AlgebraicGeometry.Scheme.Hom.isIso_higherDirectImage_map_iff`: for a quasi-compact,
  quasi-separated morphism `f` to an affine scheme, a map of quasi-coherent modules induces an
  isomorphism on `Rⁿ f_*` exactly when it induces a bijection on `Hⁿ`;
* `AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_of_subsingleton_cohomology`: over an
  affine base `Y`, vanishing of `H^q(X, M)` implies `R^q f_* M = 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Proposition III.8.5.
* The Stacks Project, Lemma 30.4.5 (tag 01XJ).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The case `W = ⊤` of `isLocalizedModule_higherDirectImagePresheaf_map_basicOpen`, where the
action of global functions on cohomology is known. -/
private lemma isLocalizedModule_higherDirectImagePresheaf_map_basicOpen_top [CompactSpace X]
    [QuasiSeparatedSpace X] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) (g : Γ(Y, ⊤)) :
    IsLocalizedModule (.powers g) (PresheafOfModulesOfCommRing.map (R := Y.presheaf)
      ((f.higherDirectImagePresheaf n).obj M) (homOfLE (Y.basicOpen_le g)).op).hom := by
  let e := f.higherDirectImagePresheafToPresheafIso M n
  have hW : f ⁻¹ᵁ Y.basicOpen g = f ⁻¹ᵁ ⊤ ⊓ X.basicOpen (f.appTop g) := by
    rw [Scheme.preimage_basicOpen]
    exact (inf_eq_right.2 (X.basicOpen_le _)).symm
  have : IsLocalizedModule ((Submonoid.powers g).map f.appTop.hom)
      (cohomologyOnResLinear M n (f.preimage_mono (Y.basicOpen_le g))) := by
    rw [Submonoid.map_powers]
    exact isLocalizedModule_cohomologyOnResLinear_inf_basicOpen M _
      (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) _ hW n
  -- Identify the restriction map with restriction in cohomology, semilinearly along `f^*`.
  refine Iff.mpr (IsLocalizedModule.iff_of_bijective_semilinearMap (.powers g) _
    (cohomologyOnResLinear M n (f.preimage_mono (Y.basicOpen_le g)))
    { toFun := e.hom.app (.op ⊤)
      map_add' := map_add _
      map_smul' := fun r x ↦ ?_ }
    { toFun := e.hom.app (.op (Y.basicOpen g))
      map_add' := map_add _
      map_smul' := fun r x ↦
        f.higherDirectImagePresheafToPresheafIso_hom_app_smul M n r (Y.basicOpen g) x }
    (ConcreteCategory.bijective_of_isIso (e.hom.app (.op ⊤)))
    (ConcreteCategory.bijective_of_isIso (e.hom.app (.op (Y.basicOpen g)))) fun x ↦ ?_)
    inferInstance
  · refine (congrArg _ ?_).trans (f.higherDirectImagePresheafToPresheafIso_hom_app_smul M n r ⊤ x)
    -- the inclusion of `⊤` into itself is the identity, as morphisms of a preorder are unique
    rw [show (⊤ : Y.Opens).leTop = 𝟙 _ from rfl, op_id, CategoryTheory.Functor.map_id]
    rfl
  · rw [cohomologyOnResLinear_apply]
    exact ConcreteCategory.congr_hom (e.hom.naturality (homOfLE (Y.basicOpen_le g)).op) x

/-- **Higher direct image presheaves commute with localization.** Let `W` be an open of `Y` whose
preimage `f⁻¹ W` is quasi-compact and quasi-separated, `M` a quasi-coherent module on `X` and `s` a
function on `W`. Then the restriction of the presheaf of modules `V ↦ Hⁿ(f⁻¹ V, M)` from `W` to
the basic open `D(s)` is the localization at the powers of `s`. The function `s` need not extend
to `Y`. -/
theorem isLocalizedModule_higherDirectImagePresheaf_map_basicOpen (M : X.Modules)
    [M.IsQuasicoherent] (n : ℕ) {W : Y.Opens} (hc : IsCompact (f ⁻¹ᵁ W : Set X))
    (hqs : IsQuasiSeparated (f ⁻¹ᵁ W : Set X)) (s : Γ(Y, W)) :
    IsLocalizedModule (.powers s) (PresheafOfModulesOfCommRing.map (R := Y.presheaf)
      ((f.higherDirectImagePresheaf n).obj M) (homOfLE (Y.basicOpen_le s)).op).hom := by
  have : CompactSpace (f ⁻¹ᵁ W) := isCompact_iff_compactSpace.mp hc
  have : QuasiSeparatedSpace (f ⁻¹ᵁ W) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (f ⁻¹ᵁ W).isOpen).mp hqs
  -- The presheaf restricted to `W` is that of `f ∣_ W`, on which `s` is a global function.
  exact Scheme.PresheafOfModules.isLocalizedModule_map_basicOpen_of_restrictFunctor_obj_iso
    ((f.higherDirectImagePresheafRestrictIso W n).app M) s
    (isLocalizedModule_higherDirectImagePresheaf_map_basicOpen_top (f ∣_ W) _ n (W.topIso.inv s))

section BijectiveUnit

variable (M : X.Modules) (n : ℕ) {V : Y.Opens}
  (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op V)))

/-- The higher direct image comparison on any open where the sheafification unit is bijective. -/
def higherDirectImagePresheafSectionsLinearEquivOfBijective :
    PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((f.higherDirectImagePresheaf n).obj M)
      (.op V) ≃ₗ[Γ(Y, V)] Γ((f.higherDirectImage n).obj M, V) :=
  LinearEquiv.ofBijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op V) ≫
        ((f.higherDirectImagePresheafSheafificationIso n).app M).hom.val.app (.op V)).hom
    ((ConcreteCategory.bijective_of_isIso ((PresheafOfModules.evaluation _ (.op V)).mapIso
      ((SheafOfModules.forget _).mapIso
        ((f.higherDirectImagePresheafSheafificationIso n).app M))).hom).comp h)

/-- The linear comparison sends a presheaf section to its section in the sheafification. -/
@[simp]
lemma higherDirectImagePresheafSectionsLinearEquivOfBijective_apply
    (x : ((f.higherDirectImagePresheaf n).obj M).obj (.op V)) :
    f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h x =
      ((f.higherDirectImagePresheafSheafificationIso n).app M).hom.val.app _
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          ((f.higherDirectImagePresheaf n).obj M)).app _ x) :=
  -- `ofBijective` keeps the given composite linear map as its forward function.
  (rfl)

/-- The inverse linear comparison of a section is characterized by its image under the
sheafification unit. -/
lemma higherDirectImagePresheafSectionsLinearEquivOfBijective_symm_spec
    (y : Γ((f.higherDirectImage n).obj M, V)) :
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
      ((f.higherDirectImagePresheaf n).obj M)).app (.op V)
        ((f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h).symm y) =
      ((f.higherDirectImagePresheafSheafificationIso n).app M).inv.val.app (.op V) y := by
  let e := (f.higherDirectImagePresheafSheafificationIso n).app M
  have he := (f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h).apply_symm_apply y
  rw [higherDirectImagePresheafSectionsLinearEquivOfBijective_apply] at he
  exact (Iso.hom_inv_id_apply ((PresheafOfModules.evaluation _ (.op V)).mapIso
    ((SheafOfModules.forget _).mapIso e)) _).symm.trans
      (congrArg (e.inv.val.app (.op V)) he)

/-- When the sheafification comparison is bijective, it identifies the cohomology over the
preimage of the open with sections of the higher direct image. -/
def higherDirectImageSectionsAddEquivOfBijective :
    cohomologyOn M n (f ⁻¹ᵁ V) ≃+ Γ((f.higherDirectImage n).obj M, V) :=
  ((f.higherDirectImagePresheafToPresheafIso M n).app (.op V)).symm.addCommGroupIsoToAddEquiv.trans
    (f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h).toAddEquiv

/-- The additive comparison evaluates by transporting a cohomology class to the presheaf and
applying the linear comparison. -/
lemma higherDirectImageSectionsAddEquivOfBijective_apply
    (x : cohomologyOn M n (f ⁻¹ᵁ V)) :
    f.higherDirectImageSectionsAddEquivOfBijective M n h x =
      f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h
        ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (.op V) x) :=
  -- The forward function of the composite additive equivalence is the inverse isomorphism
  -- followed by the linear comparison, whose underlying function `toAddEquiv` preserves.
  (rfl)

/-- Evaluation on a class represented by a section of the cohomology presheaf. -/
-- Apply before simp normalizes the cohomology presheaf section type.
@[simp↓]
lemma higherDirectImageSectionsAddEquivOfBijective_presheafToPresheafIso_hom_app
    (x : ((f.higherDirectImagePresheaf n).obj M).obj (.op V)) :
    f.higherDirectImageSectionsAddEquivOfBijective M n h
        ((f.higherDirectImagePresheafToPresheafIso M n).hom.app _ x) =
      f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h x :=
  congrArg (f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h)
    (Iso.hom_inv_id_apply ((f.higherDirectImagePresheafToPresheafIso M n).app _) x)

/-- The inverse additive comparison transports the inverse linear comparison back to
cohomology. -/
@[simp]
lemma higherDirectImageSectionsAddEquivOfBijective_symm_apply
    (y : Γ((f.higherDirectImage n).obj M, V)) :
    (f.higherDirectImageSectionsAddEquivOfBijective M n h).symm y =
      (f.higherDirectImagePresheafToPresheafIso M n).hom.app (.op V)
        ((f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h).symm y) :=
  -- The inverse of the composite first uses the inverse linear comparison and then the
  -- original isomorphism; forgetting linearity preserves the inverse function as well.
  (rfl)

/-- The comparison on an open with bijective sheafification unit respects the global
functions of the target, acting on cohomology by pullback and on sections by restriction. -/
@[simp]
lemma higherDirectImageSectionsAddEquivOfBijective_appTop_smul
    (r : Γ(Y, ⊤)) (c : cohomologyOn M n (f ⁻¹ᵁ V)) :
    f.higherDirectImageSectionsAddEquivOfBijective M n h (f.appTop r • c) =
      Y.presheaf.map V.leTop.op r • f.higherDirectImageSectionsAddEquivOfBijective M n h c := by
  obtain ⟨x, rfl⟩ : ∃ x : ((f.higherDirectImagePresheaf n).obj M).obj (op V),
      (f.higherDirectImagePresheafToPresheafIso M n).hom.app (op V) x = c :=
    ⟨_, Iso.inv_hom_id_apply ((f.higherDirectImagePresheafToPresheafIso M n).app _) c⟩
  refine (congrArg (f.higherDirectImageSectionsAddEquivOfBijective M n h)
    (f.higherDirectImagePresheafToPresheafIso_hom_app_smul M n r V x).symm).trans ?_
  refine (f.higherDirectImageSectionsAddEquivOfBijective_presheafToPresheafIso_hom_app
    M n h _).trans
    (((f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h).map_smul _ x).trans
      (congrArg _
        (f.higherDirectImageSectionsAddEquivOfBijective_presheafToPresheafIso_hom_app
          M n h x).symm))

end BijectiveUnit

/-- When the sheafification unit is bijective on the top open, the global sections of the
higher direct image are linearly equivalent to cohomology over the base ring. -/
def cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective (M : X.Modules) (n : ℕ)
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [f.IsOver (Spec (.of R))]
    (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op ⊤))) :
    Cohomology M n ≃ₗ[R] Γ((f.higherDirectImage n).obj M, ⊤) :=
  let e := f.higherDirectImageSectionsAddEquivOfBijective M n h
  let e' : cohomologyOn M n (f ⁻¹ᵁ ⊤) ≃ₗ[R] Γ((f.higherDirectImage n).obj M, ⊤) :=
    e.toLinearEquiv fun r x ↦ by
      rw [base_smul_cohomologyOn, ← f.appTop_baseRingToGlobalSections r,
        higherDirectImageSectionsAddEquivOfBijective_appTop_smul, Functor.map_apply_eq_self,
        base_smul_globalSections]
  (cohomologyOnTopBaseLinearEquiv M R n).symm.trans e'

/-- Evaluation of the global sections comparison via the additive comparison on the top open. -/
@[simp]
theorem cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_apply (M : X.Modules)
    (n : ℕ) (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [f.IsOver (Spec (.of R))]
    (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op ⊤)))
    (x : Cohomology M n) :
    f.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective M n R h x =
      f.higherDirectImageSectionsAddEquivOfBijective M n h
        ((cohomologyOnTopBaseLinearEquiv M R n).symm x) :=
  -- `toLinearEquiv` equips the additive comparison with its scalar law, preserving its
  -- forward function. The composite therefore evaluates by the two displayed functions.
  (rfl)

/-- Evaluation of the inverse global sections comparison via the inverse additive comparison. -/
@[simp]
theorem cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_symm_apply
    (M : X.Modules) (n : ℕ) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op ⊤)))
    (y : Γ((f.higherDirectImage n).obj M, ⊤)) :
    (f.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective M n R h).symm y =
      cohomologyOnTopBaseLinearEquiv M R n
        ((f.higherDirectImageSectionsAddEquivOfBijective M n h).symm y) :=
  -- `toLinearEquiv` also preserves the inverse function, and the inverse composite
  -- applies the two inverse functions in reverse order.
  (rfl)

section QuasiCompactQuasiSeparated

variable [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)

/-- **Higher direct images over affine opens.** For a quasi-compact quasi-separated morphism `f` and
a quasi-coherent module `M`, the presheaf of modules `V ↦ Hⁿ(f⁻¹ V, M)` has the same sections as
its sheafification `Rⁿ f_* M` over every affine open of the target. -/
theorem bijective_higherDirectImagePresheaf_sheafificationAdjunction_unit_app {V : Y.Opens}
    (hV : IsAffineOpen V) : Function.Bijective
      (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
        ((f.higherDirectImagePresheaf n).obj M)).app (.op V)) :=
  hV.bijective_sheafificationAdjunction_unit_app_of_isLocalizedModule _ fun s ↦
    f.isLocalizedModule_higherDirectImagePresheaf_map_basicOpen M n
      (f.isCompact_preimage hV.isCompact) (f.isQuasiSeparated_preimage hV.isQuasiSeparated) s

/-- **Higher direct images over affine opens, as modules.** For a quasi-compact quasi-separated
morphism `f`, a quasi-coherent module `M` and an affine open `V` of the target, the sections of
`Rⁿ f_* M` over `V` are, as a module over `Γ(Y, V)`, the sections over `V` of the presheaf of
modules `V ↦ Hⁿ(f⁻¹ V, M)` whose sheafification it is. -/
def higherDirectImagePresheafSectionsLinearEquiv {V : Y.Opens} (hV : IsAffineOpen V) :
    PresheafOfModulesOfCommRing.obj (R := Y.presheaf) ((f.higherDirectImagePresheaf n).obj M)
      (.op V) ≃ₗ[Γ(Y, V)] Γ((f.higherDirectImage n).obj M, V) :=
  f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n
    (f.bijective_higherDirectImagePresheaf_sheafificationAdjunction_unit_app M n hV)

/-- The affine presheaf comparison agrees with the comparison using any proof of bijectivity. -/
theorem higherDirectImagePresheafSectionsLinearEquivOfBijective_eq {V : Y.Opens}
    (hV : IsAffineOpen V)
    (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op V))) :
    f.higherDirectImagePresheafSectionsLinearEquivOfBijective M n h =
      f.higherDirectImagePresheafSectionsLinearEquiv M n hV := by
  -- The two arguments witnessing bijectivity are proof-irrelevant.
  rfl

/-- The equivalence `higherDirectImagePresheafSectionsLinearEquiv` sends a section of the presheaf
`V ↦ Hⁿ(f⁻¹ V, M)` to the section of its sheafification `Rⁿ f_* M` that it defines. -/
@[simp]
lemma higherDirectImagePresheafSectionsLinearEquiv_apply {V : Y.Opens} (hV : IsAffineOpen V)
    (x : ((f.higherDirectImagePresheaf n).obj M).obj (.op V)) :
    f.higherDirectImagePresheafSectionsLinearEquiv M n hV x =
      ((f.higherDirectImagePresheafSheafificationIso n).app M).hom.val.app _
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          ((f.higherDirectImagePresheaf n).obj M)).app _ x) :=
  f.higherDirectImagePresheafSectionsLinearEquivOfBijective_apply M n _ x

/-- **Higher direct images over affine opens, as cohomology.** For a quasi-compact quasi-separated
morphism `f`, a quasi-coherent module `M` and an affine open `V` of the target, the sections of the
higher direct image `Rⁿ f_* M` over `V` are the cohomology `Hⁿ(f⁻¹ V, M)`. The equivalence sends a
class to the section of the sheafification of `V ↦ Hⁿ(f⁻¹ V, M)` that it defines
(`higherDirectImageSectionsAddEquiv_higherDirectImagePresheafToPresheafIso_hom_app`). -/
def higherDirectImageSectionsAddEquiv {V : Y.Opens} (hV : IsAffineOpen V) :
    cohomologyOn M n (f ⁻¹ᵁ V) ≃+ Γ((f.higherDirectImage n).obj M, V) :=
  f.higherDirectImageSectionsAddEquivOfBijective M n
    (f.bijective_higherDirectImagePresheaf_sheafificationAdjunction_unit_app M n hV)

/-- The affine and bijective-unit comparisons agree for any proof of bijectivity. -/
theorem higherDirectImageSectionsAddEquivOfBijective_eq {V : Y.Opens} (hV : IsAffineOpen V)
    (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op V))) :
    f.higherDirectImageSectionsAddEquivOfBijective M n h =
      f.higherDirectImageSectionsAddEquiv M n hV := by
  -- Both equivalences differ only in the proof of bijectivity of the unit.
  rfl

/-- The equivalence `higherDirectImageSectionsAddEquiv` sends the class in `Hⁿ(f⁻¹ V, M)` of a
section `x` of the presheaf `V ↦ Hⁿ(f⁻¹ V, M)` to the section of its sheafification `Rⁿ f_* M`
defined by `x`. -/
-- Apply before simp normalizes the cohomology presheaf section type.
@[simp↓]
lemma higherDirectImageSectionsAddEquiv_higherDirectImagePresheafToPresheafIso_hom_app
    {V : Y.Opens} (hV : IsAffineOpen V)
    (x : ((f.higherDirectImagePresheaf n).obj M).obj (.op V)) :
    f.higherDirectImageSectionsAddEquiv M n hV
        ((f.higherDirectImagePresheafToPresheafIso M n).hom.app _ x) =
      f.higherDirectImagePresheafSectionsLinearEquiv M n hV x :=
  f.higherDirectImageSectionsAddEquivOfBijective_presheafToPresheafIso_hom_app M n _ x

/-- The identification `higherDirectImagePresheafSectionsLinearEquiv` of the sections of the
presheaf `V ↦ Hⁿ(f⁻¹ V, M)` over an affine open with those of `Rⁿ f_* M` is natural in the
quasi-coherent module `M`. -/
lemma higherDirectImagePresheafSectionsLinearEquiv_naturality {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (ψ : M ⟶ N) {V : Y.Opens} (hV : IsAffineOpen V)
    (x : ((f.higherDirectImagePresheaf n).obj M).obj (.op V)) :
    f.higherDirectImagePresheafSectionsLinearEquiv N n hV
        (((f.higherDirectImagePresheaf n).map ψ).app _ x) =
      ((f.higherDirectImage n).map ψ).app V
        (f.higherDirectImagePresheafSectionsLinearEquiv M n hV x) := by
  simp only [higherDirectImagePresheafSectionsLinearEquiv_apply]
  have h₁ := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app (op V))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.naturality
      ((f.higherDirectImagePresheaf n).map ψ))) x
  have h₂ := congrArg (fun g ↦ Scheme.Modules.Hom.app g V)
    ((f.higherDirectImagePresheafSheafificationIso n).hom.naturality ψ)
  simp only [PresheafOfModules.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, Functor.id_map] at h₁ h₂
  rw [h₁]
  exact ConcreteCategory.congr_hom h₂ _

/-- **Naturality of the sections of higher direct images over affine opens.** The identification
`higherDirectImageSectionsAddEquiv` of the sections of `Rⁿ f_* M` over an affine open `V` with
`Hⁿ(f⁻¹ V, M)` is natural in the quasi-coherent module `M`. -/
lemma higherDirectImageSectionsAddEquiv_naturality {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (ψ : M ⟶ N) {V : Y.Opens} (hV : IsAffineOpen V)
    (x : cohomologyOn M n (f ⁻¹ᵁ V)) :
    f.higherDirectImageSectionsAddEquiv N n hV (cohomologyOnMap ψ n (f ⁻¹ᵁ V) x) =
      ((f.higherDirectImage n).map ψ).app V (f.higherDirectImageSectionsAddEquiv M n hV x) := by
  obtain ⟨y, rfl⟩ : ∃ y, (f.higherDirectImagePresheafToPresheafIso M n).hom.app (op V) y = x :=
    ⟨_, Iso.inv_hom_id_apply ((f.higherDirectImagePresheafToPresheafIso M n).app _) x⟩
  have h := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app (op V))
    (f.higherDirectImagePresheafToPresheafIso_naturality ψ n)) y
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app,
    Functor.op_obj] at h
  rw [← h]
  refine (f.higherDirectImageSectionsAddEquiv_higherDirectImagePresheafToPresheafIso_hom_app
    N n hV _).trans ((f.higherDirectImagePresheafSectionsLinearEquiv_naturality n ψ hV y).trans ?_)
  exact congrArg _
    (f.higherDirectImageSectionsAddEquiv_higherDirectImagePresheafToPresheafIso_hom_app
      M n hV y).symm

/-- The identification `higherDirectImageSectionsAddEquiv` of `Hⁿ(f⁻¹ V, M)` with the sections of
`Rⁿ f_* M` over an affine open `V` is linear over the global functions of `Y`, acting on
`Hⁿ(f⁻¹ V, M)` through their pullbacks along `f` and on sections through restriction to `V`. -/
@[simp]
lemma higherDirectImageSectionsAddEquiv_appTop_smul {V : Y.Opens} (hV : IsAffineOpen V)
    (r : Γ(Y, ⊤)) (c : cohomologyOn M n (f ⁻¹ᵁ V)) :
    f.higherDirectImageSectionsAddEquiv M n hV (f.appTop r • c) =
      Y.presheaf.map V.leTop.op r • f.higherDirectImageSectionsAddEquiv M n hV c :=
  f.higherDirectImageSectionsAddEquivOfBijective_appTop_smul M n _ r c

/-- Over an affine open `V`, the identification of `Hⁿ(f⁻¹ V, M)` with the sections of
`Rⁿ f_* M` sends a class to the section defined by the corresponding section of the presheaf
`V ↦ Hⁿ(f⁻¹ V, M)`. -/
lemma higherDirectImageSectionsAddEquiv_eq_presheafToSheaf {V : Y.Opens} (hV : IsAffineOpen V)
    (c : cohomologyOn M n (f ⁻¹ᵁ V)) :
    f.higherDirectImageSectionsAddEquiv M n hV c =
      ((f.higherDirectImagePresheafToSheaf n).app M).app (op V)
        ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (op V) c) := by
  have e := f.higherDirectImageSectionsAddEquiv_higherDirectImagePresheafToPresheafIso_hom_app
    M n hV ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (op V) c)
  simp only [Iso.inv_hom_id_app_apply] at e
  refine e.trans ((f.higherDirectImagePresheafSectionsLinearEquiv_apply M n hV _).trans ?_)
  rw [higherDirectImagePresheafToSheaf_app]
  -- Both sides are the sheafification unit followed by the identification with `Rⁿ f_* M`;
  -- restricting scalars along the identity leaves the underlying maps of sections unchanged.
  rfl

/-- The identification of `Hⁿ(f⁻¹ V, M)` with the sections of `Rⁿ f_* M` over an affine open `V`
sends the restriction of a class over `f⁻¹ U`, for any open `U ≥ V`, to the restriction to `V` of
the section over `U` defined by that class. -/
lemma higherDirectImageSectionsAddEquiv_cohomologyOnRes {U V : Y.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ U) (c : cohomologyOn M n (f ⁻¹ᵁ U)) :
    f.higherDirectImageSectionsAddEquiv M n hV (cohomologyOnRes M n (f.preimage_mono hVU) c) =
      ((f.higherDirectImage n).obj M).presheaf.map (homOfLE hVU).op
        (((f.higherDirectImagePresheafToSheaf n).app M).app (op U)
          ((f.higherDirectImagePresheafToPresheafIso M n).inv.app (op U) c)) := by
  rw [higherDirectImageSectionsAddEquiv_eq_presheafToSheaf]
  exact (congrArg _ (NatTrans.naturality_apply
    (f.higherDirectImagePresheafToPresheafIso M n).inv (homOfLE hVU).op c)).trans
      (PresheafOfModules.naturality_apply
        ((f.higherDirectImagePresheafToSheaf n).app M) (homOfLE hVU).op _)

/-- If `Rⁿ f_* M` has no nonzero global section, then every class of `Hⁿ(X, M)` restricts to zero
over the inverse image of every affine open of the target. -/
theorem cohomologyOnRes_eq_zero_of_forall_hom_eq_zero
    (h : ∀ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
      (f.higherDirectImage n).obj M, φ = 0)
    (c : cohomologyOn M n ⊤) {V : Y.Opens} (hV : IsAffineOpen V) :
    cohomologyOnRes M n (le_top : f ⁻¹ᵁ V ≤ ⊤) c = 0 := by
  apply (f.higherDirectImageSectionsAddEquiv M n hV).injective
  have hS (S : Γ((f.higherDirectImage n).obj M, ⊤)) : S = 0 :=
    ((Equiv.symm_apply_eq _).mp (h (((f.higherDirectImage n).obj M).unitHomEquivTop.symm S))).trans
      (unitHomEquivTop_zero _)
  refine (f.higherDirectImageSectionsAddEquiv_cohomologyOnRes M n hV le_top c).trans ?_
  rw [map_zero]
  exact (congrArg _ (hS _)).trans (map_zero _)

/-- **Higher direct images of quasi-coherent modules are quasi-coherent.** For a quasi-compact
quasi-separated morphism `f : X ⟶ Y` and a quasi-coherent `𝒪_X`-module `M`, every higher direct
image `Rⁿ f_* M` is quasi-coherent. -/
instance isQuasicoherent_higherDirectImage :
    ((f.higherDirectImage n).obj M).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((f.higherDirectImagePresheafSheafificationIso n).app M)
    (Scheme.Modules.isQuasicoherent_sheafification_of_isLocalizedModule _
      (fun V : Y.affineOpens ↦ V.val) (fun V ↦ V.property) (iSup_affineOpens_eq_top Y) fun V s ↦
        f.isLocalizedModule_higherDirectImagePresheaf_map_basicOpen M n
          (f.isCompact_preimage V.property.isCompact)
              (f.isQuasiSeparated_preimage V.property.isQuasiSeparated)
          s)

end QuasiCompactQuasiSeparated

section Affine

variable [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]

section

variable (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)

/-- Over an affine base `Y`, the global-sections identification `Hⁿ(f⁻¹ ⊤, M) ≃+ Γ(Rⁿ f_* M, ⊤)`
carries the action of `f^* r` on cohomology to multiplication by `r` on global sections. -/
theorem higherDirectImageSectionsAddEquiv_top_smul (r : Γ(Y, ⊤))
    (x : cohomologyOn M n (f ⁻¹ᵁ ⊤)) :
    f.higherDirectImageSectionsAddEquiv M n (isAffineOpen_top Y) (f.appTop r • x) =
      r • f.higherDirectImageSectionsAddEquiv M n (isAffineOpen_top Y) x := by
  refine (f.higherDirectImageSectionsAddEquiv_appTop_smul M n (isAffineOpen_top Y) r x).trans ?_
  rw [Functor.map_apply_eq_self]

/-- For a quasi-compact quasi-separated morphism `f : X ⟶ Y` over `Spec R` with affine target `Y`
and a quasi-coherent `𝒪_X`-module `M`, the cohomology `Hⁿ(X, M)` is `R`-linearly equivalent to the
global sections `Γ(Rⁿ f_* M, ⊤)`. -/
def cohomologyHigherDirectImageGlobalSectionsLinearEquiv (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))] :
    Cohomology M n ≃ₗ[R] Γ((f.higherDirectImage n).obj M, ⊤) :=
  f.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective M n R
    (f.bijective_higherDirectImagePresheaf_sheafificationAdjunction_unit_app M n
      (isAffineOpen_top Y))

/-- The affine global comparison agrees with the comparison using any proof of bijectivity. -/
theorem cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_eq
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [f.IsOver (Spec (.of R))]
    (h : Function.Bijective (((PresheafOfModules.sheafificationAdjunction
      (𝟙 Y.ringCatSheaf.obj)).unit.app ((f.higherDirectImagePresheaf n).obj M)).app (.op ⊤))) :
    f.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective M n R h =
      f.cohomologyHigherDirectImageGlobalSectionsLinearEquiv M n R := by
  -- The two arguments witnessing bijectivity are proof-irrelevant.
  rfl

/-- Evaluation of `cohomologyHigherDirectImageGlobalSectionsLinearEquiv` via
`higherDirectImageSectionsAddEquiv` on `⊤`. -/
@[simp]
theorem cohomologyHigherDirectImageGlobalSectionsLinearEquiv_apply (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (x : Cohomology M n) :
    f.cohomologyHigherDirectImageGlobalSectionsLinearEquiv M n R x =
      f.higherDirectImageSectionsAddEquiv M n (isAffineOpen_top Y)
        ((cohomologyOnTopBaseLinearEquiv M R n).symm x) :=
  f.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_apply M n R _ x

/-- Evaluation of the inverse of `cohomologyHigherDirectImageGlobalSectionsLinearEquiv` via the
inverse of `higherDirectImageSectionsAddEquiv` on `⊤`. -/
@[simp]
theorem cohomologyHigherDirectImageGlobalSectionsLinearEquiv_symm_apply (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [f.IsOver (Spec (.of R))]
    (y : Γ((f.higherDirectImage n).obj M, ⊤)) :
    (f.cohomologyHigherDirectImageGlobalSectionsLinearEquiv M n R).symm y =
      cohomologyOnTopBaseLinearEquiv M R n
        ((f.higherDirectImageSectionsAddEquiv M n (isAffineOpen_top Y)).symm y) :=
  f.cohomologyHigherDirectImageGlobalSectionsLinearEquivOfBijective_symm_apply M n R _ y

end

/-- `cohomologyHigherDirectImageGlobalSectionsLinearEquiv` is natural in morphisms `φ : M₁ ⟶ M₂`
of quasi-coherent `𝒪_X`-modules, intertwining `cohomologyMapBaseLinear` with the map induced by
`Rⁿ f_* φ` on global sections. -/
theorem cohomologyHigherDirectImageGlobalSectionsLinearEquiv_naturality
    {M₁ M₂ : X.Modules} [M₁.IsQuasicoherent] [M₂.IsQuasicoherent] (φ : M₁ ⟶ M₂) (n : ℕ)
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [f.IsOver (Spec (.of R))] (x : Cohomology M₁ n) :
    f.cohomologyHigherDirectImageGlobalSectionsLinearEquiv M₂ n R
        (cohomologyMapBaseLinear R X φ n x) =
      ((f.higherDirectImage n).map φ).app ⊤
        (f.cohomologyHigherDirectImageGlobalSectionsLinearEquiv M₁ n R x) := by
  let x₀ : cohomologyOn M₁ n ⊤ := (cohomologyOnTopBaseLinearEquiv M₁ R n).symm x
  have htop : (cohomologyOnTopBaseLinearEquiv M₂ R n).symm (cohomologyMapBaseLinear R X φ n x) =
      cohomologyOnMap φ n ⊤ x₀ := by
    apply (cohomologyOnTopBaseLinearEquiv M₂ R n).injective
    rw [LinearEquiv.apply_symm_apply, cohomologyMapBaseLinear_apply,
      cohomologyOnTopBaseLinearEquiv_apply, cohomologyOnTopIso_hom_cohomologyOnMap,
      ← cohomologyOnTopBaseLinearEquiv_apply M₁ R n, LinearEquiv.apply_symm_apply]
  exact (congrArg (f.higherDirectImageSectionsAddEquiv M₂ n (isAffineOpen_top Y)) htop).trans
    (f.higherDirectImageSectionsAddEquiv_naturality n φ (isAffineOpen_top Y) x₀)

/-- Let `f : X ⟶ Y` be a quasi-compact, quasi-separated morphism with `Y` affine. A morphism of
quasi-coherent modules on `X` induces an isomorphism on `Rⁿ f_*` exactly when it induces a bijection
on `Hⁿ`. -/
@[simp]
theorem isIso_higherDirectImage_map_iff {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (φ : M ⟶ N) (n : ℕ) :
    IsIso ((f.higherDirectImage n).map φ) ↔ Function.Bijective ((cohomologyFunctor X n).map φ) := by
  let g := (f.higherDirectImage n).map φ
  have h : IsIso g ↔ Function.Bijective (g.app ⊤) := by
    have happ : ⇑((sectionsFunctor ⊤).map g).hom = g.app ⊤ :=
      funext (sectionsFunctor_map_hom_apply ⊤ g)
    rw [← happ]
    exact ⟨fun _ ↦ ConcreteCategory.bijective_of_isIso ((sectionsFunctor ⊤).map g),
      isIso_of_bijective_sectionsFunctor_map_top g⟩
  -- Compare both maps with the action of φ on the cohomology of the top open.
  let e (P : X.Modules) [P.IsQuasicoherent] :=
    f.higherDirectImageSectionsAddEquiv P n (isAffineOpen_top Y)
  have hb (P : X.Modules) := ConcreteCategory.bijective_of_isIso (cohomologyOnTopIso P n).hom
  calc IsIso g
    _ ↔ Function.Bijective (g.app ⊤) := h
    _ ↔ Function.Bijective (g.app ⊤ ∘ e M) :=
      (Function.Bijective.of_comp_iff _ (e M).bijective).symm
    _ ↔ Function.Bijective (e N ∘ cohomologyOnMap φ n ⊤) :=
      iff_of_eq (congrArg Function.Bijective
        (funext (f.higherDirectImageSectionsAddEquiv_naturality n φ (isAffineOpen_top Y))).symm)
    _ ↔ Function.Bijective (cohomologyOnMap φ n ⊤) := (e N).bijective.of_comp_iff' _
    _ ↔ Function.Bijective ((cohomologyOnTopIso N n).hom ∘ cohomologyOnMap φ n ⊤) :=
      ((hb N).of_comp_iff' _).symm
    _ ↔ Function.Bijective ((cohomologyFunctor X n).map φ ∘ (cohomologyOnTopIso M n).hom) :=
      iff_of_eq (congrArg Function.Bijective
        (funext (cohomologyOnTopIso_hom_cohomologyOnMap M φ n)))
    _ ↔ Function.Bijective ((cohomologyFunctor X n).map φ) :=
      Function.Bijective.of_comp_iff _ (hb M)

/-- For a quasi-compact quasi-separated morphism `f : X ⟶ Y` to an affine scheme and a
quasi-coherent `𝒪_X`-module `M`, if `H^q(X, M)` is subsingleton then `R^q f_* M` is zero. -/
theorem isZero_higherDirectImage_of_subsingleton_cohomology (M : X.Modules) [M.IsQuasicoherent]
    (q : ℕ) [Subsingleton (Cohomology M q)] :
    Limits.IsZero ((f.higherDirectImage q).obj M) := by
  have : Subsingleton (cohomologyOn M q ⊤) :=
    (cohomologyOnTopIso M q).addCommGroupIsoToAddEquiv.injective.subsingleton
  have : Subsingleton (cohomologyOn M q (f ⁻¹ᵁ ⊤)) :=
    (eqToIso (congrArg (cohomologyOn M q) f.preimage_top)).addCommGroupIsoToAddEquiv
      |>.injective.subsingleton
  have : Subsingleton Γ((f.higherDirectImage q).obj M, ⊤) :=
    (f.higherDirectImageSectionsAddEquiv M q (isAffineOpen_top Y)).symm.injective.subsingleton
  exact ((f.higherDirectImage q).obj M).isZero_of_subsingleton_sections_top

end Affine

end AlgebraicGeometry.Scheme.Hom
