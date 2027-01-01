/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-!
# The sheaf of relative differentials

Let `X` be a scheme over a commutative ring `R`, that is, over `Spec R`. The sheaf of relative
Kähler differentials `Ω_{X/R}` is the sheaf of `𝒪_X`-modules associated to the presheaf
`U ↦ Ω[Γ(X, U)⁄R]`, and it carries the universal `R`-derivation `d : 𝒪_X ⟶ Ω_{X/R}`. For a smooth
curve over a field `k`, `Ω_{X/k}` is the relative dualizing sheaf `ω_{X/k}` of Serre duality; in
general it is the first object of the cotangent formalism of `X` over `R`.

The construction follows Mathlib's presheaf of relative differentials
`PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'` of a morphism of
presheaves of commutative rings, applied to the morphism `Scheme.baseRingToStructurePresheaf`
from the constant presheaf `R` to the structure presheaf `𝒪_X`, followed by sheafification of
presheaves of modules. Since sheafification is left adjoint to the inclusion of sheaves of
modules, the universal property of the presheaf of differentials passes to the sheaf: morphisms
`Ω_{X/R} ⟶ M` to a sheaf of `𝒪_X`-modules correspond to `R`-derivations `𝒪_X ⟶ M`, by
composition with `d`.

The construction and universal property are stated for an arbitrary presheaf morphism
`φ : S ⟶ 𝒪_X`, then specialised to the case of a base ring `R`. The version over a general
base scheme uses `AlgebraicGeometry.Scheme.Hom.relativeDifferentials` in
`TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Basic`, built from
`Scheme.relativeDifferentialsOfPresheaf` using the inverse image of the base structure presheaf.

## Main declarations

* `AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheaf`: the sheaf of differentials
  for a morphism of presheaves of rings on a scheme;
* `AlgebraicGeometry.Scheme.universalDerivationOfPresheaf`: its universal derivation;
* `AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv`: its universal property;
* `AlgebraicGeometry.Scheme.Modules.Derivation R M`: the `R`-derivations of `𝒪_X` with values in
  a sheaf of `𝒪_X`-modules `M`;
* `AlgebraicGeometry.Scheme.relativeDifferentials R X`: the sheaf `Ω_{X/R}` of relative
  differentials;
* `AlgebraicGeometry.Scheme.universalDerivation R X`: the universal derivation
  `d : 𝒪_X ⟶ Ω_{X/R}`;
* `AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv R X M`: the universal property
  `(Ω_{X/R} ⟶ M) ≃ M.Derivation R`, with `AlgebraicGeometry.Scheme.relativeDifferentials_hom_ext`
  the corresponding uniqueness statement.

* `TauCeti.AlgebraicGeometry.globalDerivation R A`: the global
  component of a derivation on `Spec A`, viewed as an `R`-derivation of `A`.

## References

* The Stacks Project, Tag 01UM (differentials of a morphism of ringed spaces), in particular
  Lemma 01UP describing them as the sheafification of `U ↦ Ω_{𝒪_X(U)/R}`.
* R. Hartshorne, *Algebraic Geometry*, Section II.8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

open _root_.PresheafOfModulesOfCommRing.DifferentialsConstruction in
/-- The sheaf of differentials relative to a morphism of presheaves of rings on `X`. -/
def _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheaf {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf) : X.Modules :=
  (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
    (relativeDifferentials' φ)

open _root_.PresheafOfModulesOfCommRing.DifferentialsConstruction in
/-- Relative differentials for a presheaf morphism are obtained by sheafifying the
sectionwise differentials. -/
theorem _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheaf_def {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf) :
    X.relativeDifferentialsOfPresheaf φ =
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).obj
        (relativeDifferentials' φ) :=
  (rfl)

open _root_.PresheafOfModulesOfCommRing.DifferentialsConstruction in
/-- The universal derivation for the sheafification of presheaf differentials. -/
def _root_.AlgebraicGeometry.Scheme.universalDerivationOfPresheaf {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf) :
    _root_.PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
      (X.relativeDifferentialsOfPresheaf φ).val φ :=
  (derivation' φ).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (relativeDifferentials' φ))

open _root_.PresheafOfModulesOfCommRing.DifferentialsConstruction in
/-- The universal derivative of a section is the image of its presheaf derivative under
the unit of sheafification. -/
lemma _root_.AlgebraicGeometry.Scheme.universalDerivationOfPresheaf_d {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    {U : X.Opensᵒᵖ} (b : X.presheaf.obj U) :
    (X.universalDerivationOfPresheaf φ).d b =
      (eqToHom (X.relativeDifferentialsOfPresheaf_def φ).symm).val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (relativeDifferentials' φ)).app U ((derivation' φ).d b)) := by
  -- In this module the two models agree definitionally, so the transport is the identity.
  rfl

open _root_.PresheafOfModulesOfCommRing.DifferentialsConstruction in
/-- The universal property of sheafified differentials for a presheaf morphism. -/
def _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf) (M : X.Modules) :
    (X.relativeDifferentialsOfPresheaf φ ⟶ M) ≃
      _root_.PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val φ :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv _ _).trans
    ((isUniversal' φ).homEquiv _)

/-- The universal property acts by postcomposition on the universal derivation. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv_apply
    {X : Scheme.{u}} {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    {M : X.Modules} (f : X.relativeDifferentialsOfPresheaf φ ⟶ M) :
    X.relativeDifferentialsOfPresheafHomEquiv φ M f =
      (X.universalDerivationOfPresheaf φ).postcomp f.val := by
  unfold Scheme.relativeDifferentialsOfPresheafHomEquiv
  -- Rewriting directly is not type-correct across the `TopCat.Sheaf` and `Sheaf` presentations.
  refine (Equiv.trans_apply _ _ _).trans ?_
  refine (_root_.PresheafOfModulesOfCommRing.Derivation.Universal.homEquiv_apply _ _).trans ?_
  refine (congrArg _ (Adjunction.homEquiv_unit _ _ _ _)).trans ?_
  -- Restriction of scalars along the identity morphism gives back `f.val`.
  rfl

open _root_.PresheafOfModulesOfCommRing in
/-- The universal derivation followed by the morphism corresponding to `D` equals `D`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_fac
    {X : Scheme.{u}} {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    {M : X.Modules} (D : Derivation' (R := X.presheaf) M.val φ) :
    (X.universalDerivationOfPresheaf φ).postcomp
      ((X.relativeDifferentialsOfPresheafHomEquiv φ M).symm D).val = D :=
  (X.relativeDifferentialsOfPresheafHomEquiv_apply φ
    ((X.relativeDifferentialsOfPresheafHomEquiv φ M).symm D)).symm.trans
      ((X.relativeDifferentialsOfPresheafHomEquiv φ M).apply_symm_apply D)

/-- The universal property of sheafified differentials is natural in the target module. -/
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv_comp
    {X : Scheme.{u}} {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    {M N : X.Modules} (g : X.relativeDifferentialsOfPresheaf φ ⟶ M) (h : M ⟶ N) :
    X.relativeDifferentialsOfPresheafHomEquiv φ N (g ≫ h) =
      (X.relativeDifferentialsOfPresheafHomEquiv φ M g).postcomp h.val := by
  refine (X.relativeDifferentialsOfPresheafHomEquiv_apply φ (g ≫ h)).trans ?_
  refine ((X.universalDerivationOfPresheaf φ).postcomp_comp g.val h.val).trans ?_
  exact (congrArg (·.postcomp h.val) (X.relativeDifferentialsOfPresheafHomEquiv_apply φ g)).symm

open _root_.PresheafOfModulesOfCommRing in
/-- The universal morphism sends the universal differential to the specified derivative. -/
@[simp↓]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_app_d
    {X : Scheme.{u}} {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    {M : X.Modules} (D : Derivation' (R := X.presheaf) M.val φ)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    ((X.relativeDifferentialsOfPresheafHomEquiv φ M).symm D).val.app U
      ((X.universalDerivationOfPresheaf φ).d a) = D.d a := by
  exact Derivation.congr_d (X.relativeDifferentialsOfPresheafHomEquiv_symm_fac φ D) a

/-- Morphisms from the sheaf of differentials agree if they agree on every universal
differential of a local section. -/
@[ext]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheaf_hom_ext {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf) {M : X.Modules}
    {g h : X.relativeDifferentialsOfPresheaf φ ⟶ M}
    (he : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      g.val.app U ((X.universalDerivationOfPresheaf φ).d a) =
        h.val.app U ((X.universalDerivationOfPresheaf φ).d a)) : g = h := by
  apply (X.relativeDifferentialsOfPresheafHomEquiv φ M).injective
  rw [Scheme.relativeDifferentialsOfPresheafHomEquiv_apply,
    Scheme.relativeDifferentialsOfPresheafHomEquiv_apply]
  ext U a
  exact he U a

/-- A pair of maps preserving differential generators composes to the identity when
endomorphisms of the source are determined on those generators. -/
private lemma comp_eq_id_of_preserves_differentials
    {X : Scheme.{u}} {M N : X.Modules} {f : M ⟶ N} {g : N ⟶ M}
    {dM : ∀ U : X.Opensᵒᵖ, X.presheaf.obj U → M.val.obj U}
    {dN : ∀ U : X.Opensᵒᵖ, X.presheaf.obj U → N.val.obj U}
    (hext : ∀ {h k : M ⟶ M},
      (∀ U a, h.val.app U (dM U a) = k.val.app U (dM U a)) → h = k)
    (hf : ∀ U a, f.val.app U (dM U a) = dN U a)
    (hg : ∀ U a, g.val.app U (dN U a) = dM U a) : f ≫ g = 𝟙 M :=
  hext fun U a ↦ (Scheme.Modules.Hom.comp_val_app_apply_of_eq U.unop (hf U a) (hg U a)).trans
    (Scheme.Modules.Hom.id_val_app_apply U.unop _).symm

section IsoOfPreservesDifferentials

variable {X : Scheme.{u}} {M N : X.Modules} {f : M ⟶ N} {g : N ⟶ M}
    {dM : ∀ U : X.Opensᵒᵖ, X.presheaf.obj U → M.val.obj U}
    {dN : ∀ U : X.Opensᵒᵖ, X.presheaf.obj U → N.val.obj U}
    (hextM : ∀ {h k : M ⟶ M},
      (∀ U a, h.val.app U (dM U a) = k.val.app U (dM U a)) → h = k)
    (hextN : ∀ {h k : N ⟶ N},
      (∀ U a, h.val.app U (dN U a) = k.val.app U (dN U a)) → h = k)
    (hf : ∀ U a, f.val.app U (dM U a) = dN U a)
    (hg : ∀ U a, g.val.app U (dN U a) = dM U a)

/-- Maps preserving the differential generators in both directions identify two sheaves of
differentials, since the generators determine their endomorphisms. -/
def _root_.AlgebraicGeometry.Scheme.Modules.Hom.isoOfPreservesDifferentials : M ≅ N where
  hom := f
  inv := g
  hom_inv_id := comp_eq_id_of_preserves_differentials hextM hf hg
  inv_hom_id := comp_eq_id_of_preserves_differentials hextN hg hf

/-- The comparison sends each generator to the corresponding generator. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.Hom.isoOfPreservesDifferentials_hom_app_d
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (Scheme.Modules.Hom.isoOfPreservesDifferentials hextM hextN hf hg).hom.val.app U (dM U a) =
      dN U a :=
  hf U a

/-- The inverse comparison sends each generator back to the original generator. -/
lemma _root_.AlgebraicGeometry.Scheme.Modules.Hom.isoOfPreservesDifferentials_inv_app_d
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (Scheme.Modules.Hom.isoOfPreservesDifferentials hextM hextN hf hg).inv.val.app U (dN U a) =
      dM U a :=
  hg U a

end IsoOfPreservesDifferentials

open _root_.PresheafOfModulesOfCommRing in
/-- Pull back the argument of a derivation to obtain a derivation into a pushforward
module, provided the chosen base sections have derivative zero. -/
def _root_.AlgebraicGeometry.Scheme.Hom.pushforwardDerivationOfPresheaf
    {X Y : Scheme.{u}} (f : X ⟶ Y) {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}}
    {T : Y.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ : S ⟶ X.presheaf} (ψ : T ⟶ Y.presheaf)
    {M : X.Modules} (D : Derivation' (R := X.presheaf) M.val φ)
    (h : ∀ (U : Y.Opensᵒᵖ) (r : T.obj U), D.d (f.app U.unop (ψ.app U r)) = 0) :
    Derivation' (R := Y.presheaf) ((Scheme.Modules.pushforward f).obj M).val ψ where
  d {U} := D.d.comp (f.app U.unop).hom.toAddMonoidHom
  d_mul a b := by
    -- The scalar action on a pushforward is restricted along `f.app`.
    change D.d (f.app _ (a * b)) = f.app _ a • D.d (f.app _ b) +
      f.app _ b • D.d (f.app _ a)
    rw [map_mul, D.d_mul]
  d_map {U V} i a := by
    -- The pushforward module restricts along preimages of the opens.
    change D.d (f.app V.unop (Y.presheaf.map i a)) =
      M.val.map ((TopologicalSpace.Opens.map f.base).map i.unop).op (D.d (f.app U.unop a))
    rw [← ConcreteCategory.comp_apply, f.naturality i, ConcreteCategory.comp_apply, D.d_map]
  d_app r := by
    -- Evaluate the composite additive hom and the identity functor on the base sections.
    change D.d (f.app _ (ψ.app _ r)) = 0
    exact h _ r

open _root_.PresheafOfModulesOfCommRing in
/-- The pushforward derivation differentiates the pullback of each section. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.Hom.pushforwardDerivationOfPresheaf_d
    {X Y : Scheme.{u}} (f : X ⟶ Y) {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}}
    {T : Y.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ : S ⟶ X.presheaf} (ψ : T ⟶ Y.presheaf)
    {M : X.Modules} (D : Derivation' (R := X.presheaf) M.val φ)
    (h : ∀ (U : Y.Opensᵒᵖ) (r : T.obj U), D.d (f.app U.unop (ψ.app U r)) = 0)
    (U : Y.Opens) (a : Γ(Y, U)) :
    (f.pushforwardDerivationOfPresheaf ψ D h).d a = D.d (f.app U a) := by
  unfold Scheme.Hom.pushforwardDerivationOfPresheaf
  rfl

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

variable {X} in
/-- The `R`-derivations of the structure sheaf of a scheme `X` over `R` with values in a sheaf
of `𝒪_X`-modules `M`: compatible families of `R`-linear derivations `Γ(X, U) → Γ(M, U)`. -/
abbrev _root_.AlgebraicGeometry.Scheme.Modules.Derivation (M : X.Modules) : Type u :=
  PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf) M.val
    (X.baseRingToStructurePresheaf R)

section Pushforward

variable {X} {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

/-- A derivation of the structure sheaf of `X` induces a derivation into its pushforward on
`Y`, by differentiating the pullbacks of local functions. -/
def pushforwardDerivation {M : X.Modules} (d : M.Derivation R) :
    ((Scheme.Modules.pushforward f).obj M).Derivation R :=
  f.pushforwardDerivationOfPresheaf (Y.baseRingToStructurePresheaf R) d fun U r ↦ by
    rw [Scheme.Modules.app_baseRingToStructurePresheaf]
    exact d.d_app r

/-- The pushed derivation differentiates the pullback of a local function. -/
@[simp]
lemma pushforwardDerivation_d {M : X.Modules} (d : M.Derivation R)
    (U : Y.Opens) (a : Γ(Y, U)) :
    (pushforwardDerivation R f d).d a = d.d (f.app U a) := by
  unfold pushforwardDerivation
  exact f.pushforwardDerivationOfPresheaf_d _ d _ U a

end Pushforward

/-- The presheaf `U ↦ Ω[Γ(X, U)⁄R]` of relative differentials of a scheme `X` over `R`, as a
presheaf of `𝒪_X`-modules. Its sheafification is `Scheme.relativeDifferentials R X`. -/
def _root_.AlgebraicGeometry.Scheme.presheafRelativeDifferentials :
    PresheafOfModulesOfCommRing.{u} X.presheaf :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    (X.baseRingToStructurePresheaf R)

/-- The **sheaf of relative differentials** `Ω_{X/R}` of a scheme `X` over a commutative ring
`R`: the sheafification of the presheaf `U ↦ Ω[Γ(X, U)⁄R]` of Kähler differentials. -/
def _root_.AlgebraicGeometry.Scheme.relativeDifferentials : X.Modules :=
  X.relativeDifferentialsOfPresheaf (X.baseRingToStructurePresheaf R)

/-- The universal `R`-derivation `d : 𝒪_X ⟶ Ω_{X/R}`: on sections over `U`, the Kähler
differential `Γ(X, U) → Ω[Γ(X, U)⁄R]` followed by the sheafification map. -/
def _root_.AlgebraicGeometry.Scheme.universalDerivation :
    (X.relativeDifferentials R).Derivation R :=
  X.universalDerivationOfPresheaf (X.baseRingToStructurePresheaf R)

/-- The **universal property of the sheaf of relative differentials**: morphisms
`Ω_{X/R} ⟶ M` of sheaves of `𝒪_X`-modules correspond to `R`-derivations of `𝒪_X` with values
in `M`, by composition with the universal derivation. -/
def _root_.AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv (M : X.Modules) :
    (X.relativeDifferentials R ⟶ M) ≃ M.Derivation R :=
  X.relativeDifferentialsOfPresheafHomEquiv (X.baseRingToStructurePresheaf R) M

/-- The derivation corresponding to a morphism `f : Ω_{X/R} ⟶ M` is the universal derivation
followed by `f`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv_apply {M : X.Modules}
    (f : X.relativeDifferentials R ⟶ M) :
    X.relativeDifferentialsHomEquiv R M f = (X.universalDerivation R).postcomp f.val :=
  X.relativeDifferentialsOfPresheafHomEquiv_apply (X.baseRingToStructurePresheaf R) f

/-- Every `R`-derivation of `𝒪_X` with values in `M` is the universal derivation followed by
the corresponding morphism `Ω_{X/R} ⟶ M`. -/
@[simp]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv_symm_fac
    {M : X.Modules} (D : M.Derivation R) :
    (X.universalDerivation R).postcomp ((X.relativeDifferentialsHomEquiv R M).symm D).val = D :=
  X.relativeDifferentialsOfPresheafHomEquiv_symm_fac (X.baseRingToStructurePresheaf R) D

/-- The morphism corresponding to an `R`-derivation sends each universal differential to
its derivative. -/
@[simp↓]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv_symm_app_d
    {M : X.Modules} (D : M.Derivation R) {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    ((X.relativeDifferentialsHomEquiv R M).symm D).val.app U
      ((X.universalDerivation R).d a) = D.d a :=
  X.relativeDifferentialsOfPresheafHomEquiv_symm_app_d (X.baseRingToStructurePresheaf R) D a

/-- The universal property of `Ω_{X/R}` is natural in the target module. -/
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv_comp {M N : X.Modules}
    (f : X.relativeDifferentials R ⟶ M) (g : M ⟶ N) :
    X.relativeDifferentialsHomEquiv R N (f ≫ g) =
      (X.relativeDifferentialsHomEquiv R M f).postcomp g.val :=
  X.relativeDifferentialsOfPresheafHomEquiv_comp (X.baseRingToStructurePresheaf R) f g

/-- Two morphisms out of `Ω_{X/R}` agree as soon as they agree on the differentials `d a` of all
local sections `a` of `𝒪_X`. -/
@[ext]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentials_hom_ext {M : X.Modules}
    {f g : X.relativeDifferentials R ⟶ M}
    (h : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      f.val.app U ((X.universalDerivation R).d a) = g.val.app U ((X.universalDerivation R).d a)) :
    f = g :=
  X.relativeDifferentialsOfPresheaf_hom_ext (X.baseRingToStructurePresheaf R) h

section Affine

variable (A : CommRingCat.{u}) [Algebra R A]

/-- The `R`-derivation `A → Γ(M, ⊤)` given by the global component of a derivation of
`𝒪_{Spec A}`. -/
def globalDerivation {M : (Spec A).Modules} (d : M.Derivation R) :
    Derivation R A Γ(M, ⊤) :=
  Derivation.mk'
    { toFun a := d.d (X := op ⊤) (algebraMap A Γ(Spec A, ⊤) a)
      map_add' a b := (congrArg d.d (map_add _ a b)).trans (map_add _ _ _)
      map_smul' r a := by
        have h₀ : d.d (X := op ⊤) (algebraMap A Γ(Spec A, ⊤) (algebraMap R A r)) = 0 := by
          rw [← Scheme.baseRingToStructurePresheaf_Spec_app_apply]
          exact d.d_app r
        rw [Algebra.smul_def, map_mul, d.d_mul, h₀, smul_zero, add_zero, RingHom.id_apply]
        exact algebraMap_smul (A := A) (M := Γ(M, ⊤)) r _ }
    fun a b ↦ (congrArg d.d (map_mul _ a b)).trans (d.d_mul _ _)

/-- Evaluating the global component of a sheaf derivation at `a : A` amounts to evaluating
that derivation on the corresponding global function. -/
@[simp]
lemma globalDerivation_apply {M : (Spec A).Modules}
    (d : M.Derivation R) (a : A) :
    globalDerivation R A d a =
      d.d (X := op ⊤) (algebraMap A Γ(Spec A, ⊤) a) :=
  (rfl)

end Affine

end

end AlgebraicGeometry

end TauCeti
