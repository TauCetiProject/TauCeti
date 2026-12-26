/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Forget
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Tilde

/-!
# Flags of the sheaf associated to a module

For any module `M` over a commutative ring `R`, the relative flag bundle of `M~` over
`Spec R` is the flag scheme of `M`. This isomorphism
(`ModuleCat.flagBundleTildeIso`) identifies the projection to each
relative Grassmannian with the projection to the Grassmannian of `M` via
`AlgebraicGeometry.Scheme.Modules.grassmannianTildeIso`. It commutes with forgetting steps.
The list of quotient ranks may be empty and repetitions are allowed.

`ModuleCat.flagBundleTildeSectionEquiv` identifies sections over the identity of `Spec R`
with flags of kernels in `M` whose quotients are finite projective of the prescribed ranks.
This correspondence respects retaining any monotone list of steps. For a tuple of quotient
points in `M`, `ModuleCat.existsUnique_flagBundleTildeSection_iff` gives the exact condition
for a unique section with those projections. In rank three, for example, a line and a plane
lift together precisely when the line lies in the plane.

The comparison adapts the single-quotient construction in
`TauCeti.AlgebraicGeometry.Grassmannian.Relative.Tilde`.
For quotient flags with nested kernels and representability see A. Grothendieck and
J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), (9.9.2)–(9.9.3),
pp. 396–398. See (9.9.8) for forgetting a subsequence. EGA orders quotient ranks
increasingly. Here kernels grow with the index, so for increasing subbundle dimensions
`a i` in a rank `N` bundle we use decreasing quotient ranks `N - a i`. We compare the
two existing schemes over an affine base. The forgetful formulas also allow repeating
an index.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry Module.Grassmannian
open scoped Module.Grassmannian

namespace ModuleCat

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) {n : ℕ} (q : Fin n → ℕ)

/-- Changing rings along `R ≅ Γ(Spec R, ⊤)` gives an isomorphism of flag schemes. -/
instance isIso_flagSchemeHom_tildeToTop :
    IsIso ((isBaseChange_tildeToTop M).flagSchemeHom q) :=
  (isBaseChange_tildeToTop M).isIso_flagSchemeHom q bijective_algebraMap_Spec_top

/-- The flag bundle of the associated sheaf of `M` is the flag scheme of `M`. -/
noncomputable def flagBundleTildeIso :
    (tilde M).flagBundle q ≅ (flagScheme R M q).left :=
  (asIso ((tilde M).flagBundleι q ⟨⊤, isAffineOpen_top _⟩)).symm ≪≫
    asIso ((isBaseChange_tildeToTop M).flagSchemeHom q)

/-- On the chart over the whole base the comparison is induced by `M → Γ(M~, ⊤)`. -/
@[reassoc (attr := simp)]
theorem flagBundleι_flagBundleTildeIso_hom :
    (tilde M).flagBundleι q ⟨⊤, isAffineOpen_top _⟩ ≫ (flagBundleTildeIso M q).hom =
      (isBaseChange_tildeToTop M).flagSchemeHom q := by
  simp [flagBundleTildeIso]

/-- The comparison is over `Spec R`. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeIso_hom_toSpec :
    (flagBundleTildeIso M q).hom ≫ (flagScheme R M q).hom = (tilde M).flagBundleToBase q := by
  rw [← cancel_epi ((tilde M).flagBundleι q ⟨⊤, isAffineOpen_top _⟩),
    flagBundleι_flagBundleTildeIso_hom_assoc, IsBaseChange.flagSchemeHom_toSpec,
    flagBundleι_toBase, Spec.algebraMap, Spec_map_algebraMap_Spec_top]
  -- The chart uses the projections of the bundled top open. The flag scheme of `M` uses
  -- `CommRingCat.of R`, which is `R` by structure eta.
  rfl

/-- The inverse comparison is over `Spec R`. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeIso_inv_toBase :
    (flagBundleTildeIso M q).inv ≫ (tilde M).flagBundleToBase q = (flagScheme R M q).hom := by
  rw [Iso.inv_comp_eq, flagBundleTildeIso_hom_toSpec]

/-- The comparison identifies each projected quotient with the same step of the flag of `M`. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeIso_hom_flagSchemeπ (i : Fin n) :
    (flagBundleTildeIso M q).hom ≫ flagSchemeπ R M q i =
      (tilde M).flagBundleπ q i ≫ (grassmannianTildeIso M (q i)).hom := by
  rw [← cancel_epi ((tilde M).flagBundleι q ⟨⊤, isAffineOpen_top _⟩),
    flagBundleι_flagBundleTildeIso_hom_assoc, IsBaseChange.flagSchemeHom_π,
    flagBundleι_flagBundleπ_assoc, grassmannianι_grassmannianTildeIso_hom]

/-- The inverse comparison takes each step to the corresponding relative quotient. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeIso_inv_flagBundleπ (i : Fin n) :
    (flagBundleTildeIso M q).inv ≫ (tilde M).flagBundleπ q i =
      flagSchemeπ R M q i ≫ (grassmannianTildeIso M (q i)).inv := by
  rw [Iso.inv_comp_eq]
  simp

/-- Passing to the flag scheme of `M` commutes with retaining any monotone list of steps. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeIso_hom_flagSchemeForget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    (flagBundleTildeIso M q).hom ≫ (flagSchemeForget R M q he).left =
      (tilde M).flagBundleForget q he ≫ (flagBundleTildeIso M (q ∘ e)).hom := by
  rw [← cancel_epi ((tilde M).flagBundleι q ⟨⊤, isAffineOpen_top _⟩),
    flagBundleι_flagBundleTildeIso_hom_assoc, IsBaseChange.flagSchemeHom_comp_flagSchemeForget,
    flagBundleι_flagBundleForget_assoc, flagBundleι_flagBundleTildeIso_hom]

/-- Passing back to the relative flag bundle commutes with retaining steps. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeIso_inv_flagBundleForget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    (flagBundleTildeIso M q).inv ≫ (tilde M).flagBundleForget q he =
      (flagSchemeForget R M q he).left ≫ (flagBundleTildeIso M (q ∘ e)).inv := by
  rw [Iso.inv_comp_eq]
  simp

/-- Sections of the flag bundle of `M~` are flags of kernels in `M` with quotient ranks `q`. -/
noncomputable def flagBundleTildeSectionEquiv :
    (Over.mk (𝟙 (Spec R)) ⟶ Over.mk ((tilde M).flagBundleToBase q)) ≃
      GrassmannianFlag R M q :=
  have w : Spec.algebraMap R R = 𝟙 (Spec (.of R)) := by
    rw [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  -- The algebra structure map to itself is the identity, and `CommRingCat.of R` is `R`
  -- by structure eta. The source of the affine point can thus be identified over the base.
  let e : Over.mk (𝟙 (Spec R)) ≅ Over.mk (Spec.algebraMap R R) :=
    Over.isoMk (Iso.refl (Spec R)) ((Category.id_comp (Spec.algebraMap R R)).trans w)
  let h : Over.mk ((tilde M).flagBundleToBase q) ≅ flagScheme R M q :=
    Over.isoMk (flagBundleTildeIso M q) (flagBundleTildeIso_hom_toSpec M q)
  ((Iso.homCongr e h).trans (flagSchemeHomEquiv (A := R))).trans
    (GrassmannianFlag.baseChangeSelfEquiv q).symm

/-- A section obtained from a flag is its classifying map over `Spec R` followed by the
inverse comparison. -/
theorem flagBundleTildeSectionEquiv_symm_apply_left (F : GrassmannianFlag R M q) :
    ((flagBundleTildeSectionEquiv M q).symm F).left =
      (flagSchemeHomEquiv.symm (F.baseChange R)).left ≫ (flagBundleTildeIso M q).inv := by
  simp [flagBundleTildeSectionEquiv]

/-- The map classifying a flag projects to the map classifying its `i`th quotient. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeSectionEquiv_symm_apply_flagBundleπ (F : GrassmannianFlag R M q)
    (i : Fin n) :
    ((flagBundleTildeSectionEquiv M q).symm F).left ≫ (tilde M).flagBundleπ q i =
      toSchemeHom ((F.val i).baseChange R) ≫ (grassmannianTildeIso M (q i)).inv := by
  -- Keep `algebraMap R R` in the source of the affine point until projecting it.
  simp only [flagBundleTildeSectionEquiv_symm_apply_left, Category.assoc,
    flagBundleTildeIso_inv_flagBundleπ, flagSchemeHomEquiv_symm_apply_π_assoc,
    GrassmannianFlag.baseChange_val]

/-- Projecting a section to the Grassmannian of `M` classifies its `i`th quotient. -/
@[simp]
theorem toSchemeHom_baseChange_flagBundleTildeSectionEquiv_apply
    (x : Over.mk (𝟙 (Spec R)) ⟶ Over.mk ((tilde M).flagBundleToBase q)) (i : Fin n) :
    toSchemeHom (((flagBundleTildeSectionEquiv M q x).val i).baseChange R) =
      x.left ≫ (tilde M).flagBundleπ q i ≫ (grassmannianTildeIso M (q i)).hom := by
  obtain ⟨F, rfl⟩ := (flagBundleTildeSectionEquiv M q).symm.surjective x
  simp

/-- Forgetting steps of the section induced by a flag gives the section of the restricted flag. -/
@[reassoc (attr := simp)]
theorem flagBundleTildeSectionEquiv_symm_apply_flagBundleForget (F : GrassmannianFlag R M q)
    {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    ((flagBundleTildeSectionEquiv M q).symm F).left ≫ (tilde M).flagBundleForget q he =
      ((flagBundleTildeSectionEquiv M (q ∘ e)).symm (F.restrict he)).left := by
  rw [flagBundleTildeSectionEquiv_symm_apply_left, Category.assoc,
    flagBundleTildeIso_inv_flagBundleForget, flagBundleTildeSectionEquiv_symm_apply_left,
    ← Category.assoc, ← Over.comp_left]
  -- Both maps out of `Spec R` are followed by the same inverse comparison.
  congr 2
  apply flagSchemeHomEquiv.injective
  simp

/-- A section has step `P` if and only if its projection to the Grassmannian of `M` is the
classifying morphism of `P` extended along the identity of `R`. -/
theorem flagBundleTildeSectionEquiv_apply_val_eq_iff
    (x : Over.mk (𝟙 (Spec R)) ⟶ Over.mk ((tilde M).flagBundleToBase q))
    (i : Fin n) (P : G(q i, M; R)) :
    (flagBundleTildeSectionEquiv M q x).val i = P ↔
      x.left ≫ (tilde M).flagBundleπ q i ≫ (grassmannianTildeIso M (q i)).hom =
        toSchemeHom (P.baseChange R) := by
  rw [← toSchemeHom_baseChange_flagBundleTildeSectionEquiv_apply, toSchemeHom_injective.eq_iff]
  exact (Function.LeftInverse.injective grassmannianCongr_lid_baseChange).eq_iff.symm

/-- A tuple of quotient points comes from a unique section with the prescribed projections
if and only if the kernels are nested. -/
theorem existsUnique_flagBundleTildeSection_iff (W : ∀ i, G(q i, M; R)) :
    (∃! x : Over.mk (𝟙 (Spec R)) ⟶ Over.mk ((tilde M).flagBundleToBase q),
      ∀ i, x.left ≫ (tilde M).flagBundleπ q i ≫ (grassmannianTildeIso M (q i)).hom =
        toSchemeHom ((W i).baseChange R)) ↔
      ∀ ⦃i j⦄, i < j → (W i).toSubmodule ≤ (W j).toSubmodule := by
  rw [(flagBundleTildeSectionEquiv M q).existsUnique_congr_left]
  simp only [← flagBundleTildeSectionEquiv_apply_val_eq_iff, Equiv.apply_symm_apply, ← funext_iff]
  rw [Subtype.val_injective.existsUnique_iff_exists]
  simp [Subtype.exists]

/-- Composing a section with a forgetful map restricts its flag to the retained steps. -/
@[simp]
theorem flagBundleTildeSectionEquiv_comp_flagBundleForget
    (x : Over.mk (𝟙 (Spec R)) ⟶ Over.mk ((tilde M).flagBundleToBase q))
    {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    flagBundleTildeSectionEquiv M (q ∘ e)
      (x ≫ Over.homMk ((tilde M).flagBundleForget q he) (flagBundleForget_toBase _ _ _)) =
        (flagBundleTildeSectionEquiv M q x).restrict he := by
  rw [← Equiv.eq_symm_apply]
  ext1
  simp only [Over.comp_left, Over.homMk_left,
    ← flagBundleTildeSectionEquiv_symm_apply_flagBundleForget, Equiv.symm_apply_apply]

end ModuleCat
