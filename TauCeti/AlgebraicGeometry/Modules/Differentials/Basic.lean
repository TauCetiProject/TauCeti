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
/-- The universal derivation for the sheafification of presheaf differentials. -/
def _root_.AlgebraicGeometry.Scheme.universalDerivationOfPresheaf {X : Scheme.{u}}
    {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf) :
    _root_.PresheafOfModulesOfCommRing.Derivation' (R := X.presheaf)
      (X.relativeDifferentialsOfPresheaf φ).val φ :=
  (derivation' φ).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (relativeDifferentials' φ))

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
/-- The universal morphism sends the universal differential to the specified derivative. -/
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_app_d
    {X : Scheme.{u}} {S : X.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ X.presheaf)
    {M : X.Modules} (D : Derivation' (R := X.presheaf) M.val φ)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    ((X.relativeDifferentialsOfPresheafHomEquiv φ M).symm D).val.app U
      ((X.universalDerivationOfPresheaf φ).d a) = D.d a := by
  have h := (X.relativeDifferentialsOfPresheafHomEquiv φ M).apply_symm_apply D
  rw [Scheme.relativeDifferentialsOfPresheafHomEquiv_apply] at h
  exact Derivation.congr_d h a

open _root_.PresheafOfModulesOfCommRing in
/-- Mutually compatible universal derivations identify the two sheaves of differentials. -/
def _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafIso
    {X : Scheme.{u}} {S T : X.Opensᵒᵖ ⥤ CommRingCat.{u}}
    {φ : S ⟶ X.presheaf} {ψ : T ⟶ X.presheaf}
    (D : Derivation' (R := X.presheaf) (X.relativeDifferentialsOfPresheaf ψ).val φ)
    (E : Derivation' (R := X.presheaf) (X.relativeDifferentialsOfPresheaf φ).val ψ)
    (hD : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      D.d a = (X.universalDerivationOfPresheaf ψ).d a)
    (hE : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      E.d a = (X.universalDerivationOfPresheaf φ).d a) :
    X.relativeDifferentialsOfPresheaf φ ≅ X.relativeDifferentialsOfPresheaf ψ where
  hom := (X.relativeDifferentialsOfPresheafHomEquiv φ _).symm D
  inv := (X.relativeDifferentialsOfPresheafHomEquiv ψ _).symm E
  hom_inv_id := by
    apply (X.relativeDifferentialsOfPresheafHomEquiv φ _).injective
    rw [Scheme.relativeDifferentialsOfPresheafHomEquiv_apply,
      Scheme.relativeDifferentialsOfPresheafHomEquiv_apply]
    ext U a
    -- Postcomposition of derivations evaluates the sheaf morphism on the same open.
    change (((X.relativeDifferentialsOfPresheafHomEquiv φ _).symm D) ≫
      ((X.relativeDifferentialsOfPresheafHomEquiv ψ _).symm E)).val.app U
      ((X.universalDerivationOfPresheaf φ).d a) =
      (𝟙 _ : X.relativeDifferentialsOfPresheaf φ ⟶ X.relativeDifferentialsOfPresheaf φ).val.app U
        ((X.universalDerivationOfPresheaf φ).d a)
    rw [Scheme.Modules.Hom.comp_val_app_apply _ _ U.unop,
      Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_app_d, hD,
      Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_app_d, hE,
      Scheme.Modules.Hom.id_val_app_apply]
  inv_hom_id := by
    apply (X.relativeDifferentialsOfPresheafHomEquiv ψ _).injective
    rw [Scheme.relativeDifferentialsOfPresheafHomEquiv_apply,
      Scheme.relativeDifferentialsOfPresheafHomEquiv_apply]
    ext U a
    -- Evaluate the postcomposition of derivations sectionwise in the opposite direction.
    change (((X.relativeDifferentialsOfPresheafHomEquiv ψ _).symm E) ≫
      ((X.relativeDifferentialsOfPresheafHomEquiv φ _).symm D)).val.app U
      ((X.universalDerivationOfPresheaf ψ).d a) =
      (𝟙 _ : X.relativeDifferentialsOfPresheaf ψ ⟶ X.relativeDifferentialsOfPresheaf ψ).val.app U
        ((X.universalDerivationOfPresheaf ψ).d a)
    rw [Scheme.Modules.Hom.comp_val_app_apply _ _ U.unop,
      Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_app_d, hE,
      Scheme.relativeDifferentialsOfPresheafHomEquiv_symm_app_d, hD,
      Scheme.Modules.Hom.id_val_app_apply]

open _root_.PresheafOfModulesOfCommRing in
/-- Evaluation of the comparison of compatible differential sheaves on a differential. -/
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafIso_hom_app_d
    {X : Scheme.{u}} {S T : X.Opensᵒᵖ ⥤ CommRingCat.{u}}
    {φ : S ⟶ X.presheaf} {ψ : T ⟶ X.presheaf}
    (D : Derivation' (R := X.presheaf) (X.relativeDifferentialsOfPresheaf ψ).val φ)
    (E : Derivation' (R := X.presheaf) (X.relativeDifferentialsOfPresheaf φ).val ψ)
    (hD : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U), D.d a = (X.universalDerivationOfPresheaf ψ).d a)
    (hE : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U), E.d a = (X.universalDerivationOfPresheaf φ).d a)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (X.relativeDifferentialsOfPresheafIso D E hD hE).hom.val.app U
      ((X.universalDerivationOfPresheaf φ).d a) = (X.universalDerivationOfPresheaf ψ).d a := by
  unfold Scheme.relativeDifferentialsOfPresheafIso
  exact (X.relativeDifferentialsOfPresheafHomEquiv_symm_app_d φ D a).trans (hD U a)

open _root_.PresheafOfModulesOfCommRing in
/-- Evaluation of the inverse comparison of compatible differential sheaves. -/
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsOfPresheafIso_inv_app_d
    {X : Scheme.{u}} {S T : X.Opensᵒᵖ ⥤ CommRingCat.{u}}
    {φ : S ⟶ X.presheaf} {ψ : T ⟶ X.presheaf}
    (D : Derivation' (R := X.presheaf) (X.relativeDifferentialsOfPresheaf ψ).val φ)
    (E : Derivation' (R := X.presheaf) (X.relativeDifferentialsOfPresheaf φ).val ψ)
    (hD : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U), D.d a = (X.universalDerivationOfPresheaf ψ).d a)
    (hE : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U), E.d a = (X.universalDerivationOfPresheaf φ).d a)
    {U : X.Opensᵒᵖ} (a : X.presheaf.obj U) :
    (X.relativeDifferentialsOfPresheafIso D E hD hE).inv.val.app U
      ((X.universalDerivationOfPresheaf ψ).d a) = (X.universalDerivationOfPresheaf φ).d a := by
  unfold Scheme.relativeDifferentialsOfPresheafIso
  exact (X.relativeDifferentialsOfPresheafHomEquiv_symm_app_d ψ E a).trans (hE U a)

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
  d_app := h _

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

/-- The presheaf `U ↦ Ω[Γ(X, U)⁄R]` of relative differentials of a scheme `X` over `R`, as a
presheaf of `𝒪_X`-modules. Its sheafification is `Scheme.relativeDifferentials R X`. -/
def _root_.AlgebraicGeometry.Scheme.presheafRelativeDifferentials :
    PresheafOfModulesOfCommRing.{u} X.presheaf :=
  PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
    (X.baseRingToStructurePresheaf R)

/-- The **sheaf of relative differentials** `Ω_{X/R}` of a scheme `X` over a commutative ring
`R`: the sheafification of the presheaf `U ↦ Ω[Γ(X, U)⁄R]` of Kähler differentials. -/
@[expose] def _root_.AlgebraicGeometry.Scheme.relativeDifferentials : X.Modules :=
  X.relativeDifferentialsOfPresheaf (X.baseRingToStructurePresheaf R)

/-- The universal `R`-derivation `d : 𝒪_X ⟶ Ω_{X/R}`: on sections over `U`, the Kähler
differential `Γ(X, U) → Ω[Γ(X, U)⁄R]` followed by the sheafification map. -/
@[expose] def _root_.AlgebraicGeometry.Scheme.universalDerivation :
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
    (X.universalDerivation R).postcomp ((X.relativeDifferentialsHomEquiv R M).symm D).val = D := by
  rw [← Scheme.relativeDifferentialsHomEquiv_apply, Equiv.apply_symm_apply]

/-- The universal property of `Ω_{X/R}` is natural in the target module. -/
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentialsHomEquiv_comp {M N : X.Modules}
    (f : X.relativeDifferentials R ⟶ M) (g : M ⟶ N) :
    X.relativeDifferentialsHomEquiv R N (f ≫ g) =
      (X.relativeDifferentialsHomEquiv R M f).postcomp g.val := by
  -- As above, `rw` would produce a goal that is not type-correct, so rewrite by transitivity.
  refine (Scheme.relativeDifferentialsHomEquiv_apply R X (f ≫ g)).trans ?_
  refine Eq.trans ?_
    (congrArg (·.postcomp g.val) (Scheme.relativeDifferentialsHomEquiv_apply R X f)).symm
  exact (X.universalDerivation R).postcomp_comp f.val g.val

/-- Two morphisms out of `Ω_{X/R}` agree as soon as they agree on the differentials `d a` of all
local sections `a` of `𝒪_X`. -/
@[ext]
lemma _root_.AlgebraicGeometry.Scheme.relativeDifferentials_hom_ext {M : X.Modules}
    {f g : X.relativeDifferentials R ⟶ M}
    (h : ∀ (U : X.Opensᵒᵖ) (a : X.presheaf.obj U),
      f.val.app U ((X.universalDerivation R).d a) = g.val.app U ((X.universalDerivation R).d a)) :
    f = g := by
  refine (X.relativeDifferentialsHomEquiv R M).injective ?_
  rw [Scheme.relativeDifferentialsHomEquiv_apply, Scheme.relativeDifferentialsHomEquiv_apply]
  ext U a
  exact h U a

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
