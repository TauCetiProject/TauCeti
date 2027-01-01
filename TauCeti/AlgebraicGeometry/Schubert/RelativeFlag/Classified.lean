/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Classified
public import TauCeti.AlgebraicGeometry.Modules.Pullback.AffineSubmodule
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.CompatibleFlags
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Family
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import TauCeti.AlgebraicGeometry.Modules.Epi
import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Product
import TauCeti.AlgebraicGeometry.VectorBundle.Epimorphism

/-!
# Morphisms to the flag bundle and nested families of quotients

Let `E` be a quasi-coherent sheaf on a scheme `X`, let `q : Fin n → ℕ` be a list of quotient
ranks, and let `g : T ⟶ X` be any morphism. This file describes the morphisms
`F : T ⟶ E.flagBundle q` over `g` in terms of families of quotients `p i : g^* E ⟶ Q i`, where
`Q i` is finite locally free of constant rank `q i`. The family is *nested* if `p j` factors
through `p i` whenever `i ≤ j`. Equivalently, the kernels of the `p i` increase with `i`.

A nested family is classified by a unique morphism `F` over `g`, whose projection to the relative
Grassmannian of the `i`th step is the morphism classifying `p i`. Conversely, if such an `F`
exists, then the family is nested. Every morphism over `g` arises in this way from the quotients
classified by its projections. So, for each fixed `g`, morphisms `T ⟶ E.flagBundle q` over `g`
correspond to nested families of quotients of `g^* E` of ranks `q i`, up to isomorphism under
`g^* E`.

For any `h : T' ⟶ T`, the kernels of the family `h ≫ F` are the pullbacks of those of `F` along the
canonical isomorphism `h^* g^* E ≅ (h ≫ g)^* E`. So the quotients of `g^* E` by the kernels, and the
kernels themselves, commute with base change, by
`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.IsPullbackAlong.quotientIso` and
`AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData.IsPullbackAlong.isIso_sheafHom`. This file
does not state the corresponding result for classifying morphisms, that
`h ≫ flagBundleClassifyingHom p hq hp` classifies the pullback of the family `p` along `h`.

The list of ranks may be empty or have repeated entries. If `T` is nonempty, the ranks `q i` of a
nested family are weakly decreasing. So the flag bundle is empty unless `q` is antitone. If `E` is
finite locally free, its rank below a point of the flag bundle is at least each `q i`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.CompatibleFlags.ofQuotients`: the flags of kernels on affine
  opens given by a nested family of quotients of `E` itself.
* `AlgebraicGeometry.Scheme.Modules.flagBundleClassifyingHom`: the morphism `T ⟶ E.flagBundle q`
  classifying a nested family of quotients of `g^* E`.
* `AlgebraicGeometry.Scheme.Modules.flagQuotient`, `AlgebraicGeometry.Scheme.Modules.flagQuotientπ`:
  the tautological quotients on the flag bundle, and the projections of the pullback of `E` onto
  them.
* `AlgebraicGeometry.Scheme.Modules.flagQuotientPullbackIso`: the tautological quotient of step
  `e l` is the pullback, along the forgetful morphism, of the `l`th tautological quotient of the
  flags with steps `e`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.existsUnique_flagBundle_hom_iff`: a family of quotients is
  nested if and only if there is a unique morphism over `g` whose projections classify its members.
* `AlgebraicGeometry.Scheme.Modules.eq_flagBundleClassifyingHom_iff`: the classifying morphism is
  characterised by its projections to the relative Grassmannians.
* `AlgebraicGeometry.Scheme.Hom.exists_grassmannianClassifiedQuotientπ_comp_eq`: the quotients
  classified by the projections of a morphism to the flag bundle are nested.
* `AlgebraicGeometry.Scheme.Modules.flagBundleClassifyingHom_grassmannianClassifiedQuotientπ`: the
  morphism classifying those quotients is the original morphism.
* `AlgebraicGeometry.Scheme.Modules.flagBundleClassifyingHom_flagBundleForget`: forgetting steps
  of the flag corresponds to selecting members of the family of quotients.
* `AlgebraicGeometry.Scheme.Hom.isPullbackAlong_flagKernelData`: the kernels of a family of flags
  commute with base change.
* `AlgebraicGeometry.Scheme.Modules.antitone_of_nonempty_flagBundle`: the ranks of a nonempty flag
  bundle are weakly decreasing.
* `TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.le_rank_flagBundleToBase`: the ranks of a flag
  are at most the rank of the vector bundle.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I* (Springer, 1971), 9.9.1 to
  9.9.3 for the flag functor and its representability, (9.9.4.1), p. 398, for base change of the
  flag bundle, and 9.9.8 for forgetting steps. There the kernels decrease along the list, so the
  quotient ranks run in the opposite order.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry Module.Grassmannian

namespace AlgebraicGeometry.Scheme

variable {X T : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent] {n : ℕ} {q : Fin n → ℕ}

namespace Hom

open Modules

/-- On an affine open, the Grassmannian point of the `i`th projection of a section of the flag
bundle is the `i`th member of the affine flag of the section. -/
@[simp]
theorem grassmannianSectionPoint_comp_flagBundleπ (s : X ⟶ E.flagBundle q) (i : Fin n)
    (hi : (s ≫ E.flagBundleπ q i) ≫ E.grassmannianToBase (q i) = 𝟙 X) (U : X.affineOpens) :
    grassmannianSectionPoint (s ≫ E.flagBundleπ q i) hi U =
      (s.sectionsFlag (by rwa [Category.assoc, flagBundleπ_toBase] at hi) U).val i :=
  (grassmannianSectionPoint_eq_iff _ _ U _).mpr
    (s.toSchemeHom_baseChange_sectionsFlag_grassmannianι _ U i)

/-- Let `F` be a family of flags over `g`. The section of the Grassmannian of `g^* E` associated
to the `i`th projection of `F` is the `i`th projection of the section of the flag bundle of
`g^* E` associated to `F`. -/
@[simp]
theorem grassmannianPullbackSection_comp_flagBundleπ (g : T ⟶ X) (F : T ⟶ E.flagBundle q)
    (i : Fin n) (hi : (F ≫ E.flagBundleπ q i) ≫ E.grassmannianToBase (q i) = g) :
    g.grassmannianPullbackSection (F ≫ E.flagBundleπ q i) hi =
      g.flagBundleSection F (by rwa [Category.assoc, flagBundleπ_toBase] at hi) ≫
        flagBundleπ ((Modules.pullback g).obj E) q i :=
  (g.isPullback_pullbackGrassmannianHom E (q i)).hom_ext (by simp) (by simp)

end Hom

namespace Modules

/-- The `i`th step of a morphism `F` to the flag bundle over `g` is a morphism to the relative
Grassmannian over `g`. -/
theorem comp_flagBundleπ_toBase {g : T ⟶ X} {F : T ⟶ E.flagBundle q}
    (hF : F ≫ E.flagBundleToBase q = g) (i : Fin n) :
    (F ≫ E.flagBundleπ q i) ≫ E.grassmannianToBase (q i) = g := by
  rw [Category.assoc, flagBundleπ_toBase, hF]

section Section

variable {Q : Fin n → FiniteLocallyFreeSheaf X} (p : ∀ i, E ⟶ (Q i).obj) [∀ i, Epi (p i)]
  (hq : ∀ i x, (Q i).rank x = q i) (hp : ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j)

/-- The flags on affine opens given by a nested family of finite locally free quotients
`p i : E ⟶ Q i` of constant ranks `q i`. On an affine open `U`, the `i`th member is the kernel of
`p i` on sections over `U`. -/
def CompatibleFlags.ofQuotients : E.CompatibleFlags q where
  flag U := ⟨fun i ↦ (p i).grassmannianQuotientPoint (hq i) U, fun i j h ↦ by
    simpa using (Hom.exists_comp_eq_iff_ker_appₗ_le_of_isBasis (p i) (p j)
      X.isBasis_range_affineOpens).mp (hp i j h.le) U⟩
  isCompatibleFlagStep i U V h := by
    simpa using toSubmodule_grassmannianSectionPoint_eq_span _
      ((p i).grassmannianSection_toBase (hq i)) h

/-- The `i`th member of the affine flag given by a nested family is the Grassmannian point of the
`i`th quotient. -/
@[simp]
theorem CompatibleFlags.ofQuotients_flag_val (U : X.affineOpens) (i : Fin n) :
    ((ofQuotients p hq hp).flag U).val i = (p i).grassmannianQuotientPoint (hq i) U :=
  (rfl)

/-- The morphism to the flag bundle given by a nested family of quotients is a section. -/
@[reassoc (attr := simp)]
theorem flagBundleSectionEquiv_symm_ofQuotients_toBase :
    ((E.flagBundleSectionEquiv q).symm (.ofQuotients p hq hp)).left ≫ E.flagBundleToBase q =
      𝟙 X :=
  Over.w _

/-- The `i`th projection of the section of the flag bundle given by a nested family of quotients
is the section of the relative Grassmannian defined by the `i`th quotient. -/
@[reassoc (attr := simp)]
theorem flagBundleSectionEquiv_symm_ofQuotients_flagBundleπ (i : Fin n) :
    ((E.flagBundleSectionEquiv q).symm (.ofQuotients p hq hp)).left ≫ E.flagBundleπ q i =
      (p i).grassmannianSection (hq i) :=
  Scheme.hom_ext_of_fromSpec fun U ↦ by simp

end Section

variable {g : T ⟶ X} {Q : Fin n → FiniteLocallyFreeSheaf T}
  (p : ∀ i, (pullback g).obj E ⟶ (Q i).obj) [∀ i, Epi (p i)]
  (hq : ∀ i x, (Q i).rank x = q i)

section ClassifyingHom

variable (hp : ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j)

/-- The **morphism classifying a nested family of quotients** `p i : g^* E ⟶ Q i` onto finite
locally free sheaves of constant ranks `q i`, for `g : T ⟶ X`. It is the section of the flag bundle
of `g^* E` given by the kernels of the `p i`, followed by the projection to `E.flagBundle q`. -/
def flagBundleClassifyingHom : T ⟶ E.flagBundle q :=
  ((flagBundleSectionEquiv _ q).symm (.ofQuotients p hq hp)).left ≫ g.pullbackFlagBundleHom E q

/-- The morphism classifying a nested family of quotients of `g^* E` lies over `g`. -/
@[reassoc (attr := simp)]
theorem flagBundleClassifyingHom_toBase :
    flagBundleClassifyingHom p hq hp ≫ E.flagBundleToBase q = g := by
  simp [flagBundleClassifyingHom]

/-- The section of the flag bundle of `g^* E` associated to the morphism classifying a nested
family of quotients is the one given by the kernels of the quotients. -/
@[simp]
theorem flagBundleSection_flagBundleClassifyingHom :
    g.flagBundleSection (flagBundleClassifyingHom p hq hp)
        (flagBundleClassifyingHom_toBase p hq hp) =
      ((flagBundleSectionEquiv _ q).symm (.ofQuotients p hq hp)).left :=
  (g.isPullback_pullbackFlagBundleHom E q).hom_ext (by simp)
    (by simp [flagBundleClassifyingHom])

/-- The `i`th projection of the morphism classifying a nested family of quotients is the morphism
classifying the `i`th quotient. -/
@[reassoc (attr := simp)]
theorem flagBundleClassifyingHom_flagBundleπ (i : Fin n) :
    flagBundleClassifyingHom p hq hp ≫ E.flagBundleπ q i =
      (p i).grassmannianClassifyingHom (hq i) := by
  rw [← g.grassmannianPullbackSection_pullbackGrassmannianHom _
    ((p i).grassmannianClassifyingHom_toBase (hq i))]
  simp [flagBundleClassifyingHom]

/-- **Uniqueness of the classifying morphism.** A morphism to the flag bundle over `g` is the
morphism classifying a nested family of quotients if and only if each of its projections is the
morphism classifying the corresponding quotient. -/
theorem eq_flagBundleClassifyingHom_iff (F : T ⟶ E.flagBundle q)
    (hF : F ≫ E.flagBundleToBase q = g) :
    F = flagBundleClassifyingHom p hq hp ↔
      ∀ i, F ≫ E.flagBundleπ q i = (p i).grassmannianClassifyingHom (hq i) :=
  ⟨by rintro rfl i; simp, fun h ↦ flagBundle_hom_ext_of_flagBundleπ (by simp [hF]) (by simp [h])⟩

/-- Forgetting steps of the flag classified by a nested family of quotients selects the
corresponding members of the family. -/
@[reassoc (attr := simp)]
theorem flagBundleClassifyingHom_flagBundleForget {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) :
    flagBundleClassifyingHom p hq hp ≫ E.flagBundleForget q he =
      flagBundleClassifyingHom (fun i ↦ p (e i)) (fun i ↦ hq (e i))
        (fun _ _ h ↦ hp _ _ (he h)) :=
  (eq_flagBundleClassifyingHom_iff _ _ _ _ (by simp)).mpr (by simp)

end ClassifyingHom

variable {p hq} in
/-- If the projections of a morphism to the flag bundle classify the members of a family of
quotients, then the family is nested. -/
theorem exists_comp_eq_of_comp_flagBundleπ_eq {F : T ⟶ E.flagBundle q}
    (hF : ∀ i, F ≫ E.flagBundleπ q i = (p i).grassmannianClassifyingHom (hq i))
    {i j : Fin n} (h : i ≤ j) : ∃ r, p i ≫ r = p j := by
  have hg : F ≫ E.flagBundleToBase q = g := by
    rw [← E.flagBundleπ_toBase q i, reassoc_of% hF i, Hom.grassmannianClassifyingHom_toBase]
  -- On an affine open the kernel of `p k` is the `k`th kernel of the affine flag of `F`.
  have key (k : Fin n) (U : T.affineOpens) : LinearMap.ker ((p k).appₗ U) =
      (((g.flagBundleSection F hg).sectionsFlag (g.flagBundleSection_toBase F hg) U).val
        k).toSubmodule := by
    have hk : g.flagBundleSection F hg ≫ flagBundleπ _ q k = (p k).grassmannianSection (hq k) := by
      rw [← g.grassmannianPullbackSection_comp_flagBundleπ F k (by simp [hg])]
      simp only [hF, Hom.grassmannianPullbackSection_grassmannianClassifyingHom]
    rw [← Hom.toSubmodule_grassmannianQuotientPoint (p k) (hq k),
      ← Hom.grassmannianSectionPoint_grassmannianSection]
    simp only [← hk, Hom.grassmannianSectionPoint_comp_flagBundleπ]
  refine (Hom.exists_comp_eq_iff_ker_appₗ_le_of_isBasis _ _
    T.isBasis_range_affineOpens).mpr fun U ↦ ?_
  simpa only [key] using GrassmannianFlag.mono _ h

/-- **Morphisms to the flag bundle are nested families of quotients.** Let `p i : g^* E ⟶ Q i` be
epimorphisms onto finite locally free sheaves of constant ranks `q i`. There is a unique morphism
`T ⟶ E.flagBundle q` over `g` whose `i`th projection classifies `p i` for every `i` if and only if
`p j` factors through `p i` whenever `i ≤ j`. -/
theorem existsUnique_flagBundle_hom_iff :
    (∃! F : T ⟶ E.flagBundle q, F ≫ E.flagBundleToBase q = g ∧
      ∀ i, F ≫ E.flagBundleπ q i = (p i).grassmannianClassifyingHom (hq i)) ↔
    ∀ i j, i ≤ j → ∃ r, p i ≫ r = p j :=
  ⟨fun ⟨_, ⟨_, hF⟩, _⟩ _ _ ↦ exists_comp_eq_of_comp_flagBundleπ_eq hF,
    fun hp ↦ ⟨flagBundleClassifyingHom p hq hp, by simp, fun F hF ↦
      (eq_flagBundleClassifyingHom_iff p hq hp F hF.1).mpr hF.2⟩⟩

end Modules

namespace Hom

open Modules

/-- **Base change of the kernels of a flag.** Let `F` be a family of flags in `E` over
`g : T ⟶ X`, and let `h : T' ⟶ T`. For each `i`, the `i`th kernel of the family `F' = h ≫ F` is
the pullback of the `i`th kernel of `F`, for the canonical isomorphism `h^* g^* E ≅ g'^* E`. -/
theorem isPullbackAlong_flagKernelData {T' : Scheme.{u}} (h : T' ⟶ T) {g : T ⟶ X} {g' : T' ⟶ X}
    (hg : h ≫ g = g') {F : T ⟶ E.flagBundle q} (w : F ≫ E.flagBundleToBase q = g)
    {F' : T' ⟶ E.flagBundle q} (w' : F' ≫ E.flagBundleToBase q = g') (hF : h ≫ F = F')
    (i : Fin n) :
    AffineSubmoduleData.IsPullbackAlong ((pullbackComp h g ≪≫ pullbackCongr hg).hom.app E)
      ((g.flagBundleSection F w).flagKernelData (g.flagBundleSection_toBase F w) i)
      ((g'.flagBundleSection F' w').flagKernelData (g'.flagBundleSection_toBase F' w') i) := by
  subst hg
  have hi : (F ≫ E.flagBundleπ q i) ≫ E.grassmannianToBase (q i) = g := by simp [w]
  have hi' : (F' ≫ E.flagBundleπ q i) ≫ E.grassmannianToBase (q i) = h ≫ g := by simp [w']
  have hπ : h ≫ F ≫ E.flagBundleπ q i = F' ≫ E.flagBundleπ q i := by rw [← hF, Category.assoc]
  -- The `i`th kernels are the kernels of the quotients classified by the `i`th projections.
  refine .of_ker_appₗ_eq (p := g.grassmannianClassifiedQuotientπ _ hi)
    (p' := (h ≫ g).grassmannianClassifiedQuotientπ _ hi') (by simp) (by simp)
    (grassmannianClassifiedQuotientPullbackIso h rfl _ hi hi' hπ).inv ?_
  simp [Iso.comp_inv_eq]

variable (g : T ⟶ X) (F : T ⟶ E.flagBundle q)

/-- **The quotients classified by a family of flags are nested.** Let `F : T ⟶ E.flagBundle q` lie
over `g`. For `i ≤ j`, the quotient of `g^* E` classified by the `j`th projection of `F` factors
through the quotient classified by the `i`th projection. -/
theorem exists_grassmannianClassifiedQuotientπ_comp_eq (hF : F ≫ E.flagBundleToBase q = g)
    {i j : Fin n} (h : i ≤ j) :
    ∃ r, g.grassmannianClassifiedQuotientπ (F ≫ E.flagBundleπ q i)
        (by rw [Category.assoc, flagBundleπ_toBase, hF]) ≫ r =
      g.grassmannianClassifiedQuotientπ (F ≫ E.flagBundleπ q j)
        (by rw [Category.assoc, flagBundleπ_toBase, hF]) :=
  exists_comp_eq_of_comp_flagBundleπ_eq
    (p := fun k ↦ g.grassmannianClassifiedQuotientπ (F ≫ E.flagBundleπ q k) (by simp [hF]))
    (hq := fun k ↦ g.rank_grassmannianClassifiedQuotient _ _) (F := F) (by simp) h

end Hom

/-- **The morphism classifying the quotients classified by `F` is `F`.** Here `F` is a morphism to
the flag bundle over `g`, and the `i`th quotient of `g^* E` is the one classified by the `i`th
projection of `F`. -/
@[simp]
theorem Modules.flagBundleClassifyingHom_grassmannianClassifiedQuotientπ (g : T ⟶ X)
    (F : T ⟶ E.flagBundle q) (hF : F ≫ E.flagBundleToBase q = g) :
    flagBundleClassifyingHom (fun i ↦ g.grassmannianClassifiedQuotientπ (F ≫ E.flagBundleπ q i)
        (by rw [Category.assoc, flagBundleπ_toBase, hF]))
      (fun _ ↦ g.rank_grassmannianClassifiedQuotient _ _)
      (fun _ _ ↦ g.exists_grassmannianClassifiedQuotientπ_comp_eq F hF) = F :=
  ((eq_flagBundleClassifyingHom_iff _ _ _ F hF).mpr (by simp)).symm

/-- **The quotient ranks of a flag decrease.** If the flag bundle has a point, then `q` is
antitone. -/
theorem Modules.antitone_of_nonempty_flagBundle (h : Nonempty (E.flagBundle q)) :
    Antitone q := fun i j hij ↦ by
  obtain ⟨r, hr⟩ :=
    (E.flagBundleToBase q).exists_grassmannianClassifiedQuotientπ_comp_eq (𝟙 _) (by simp) hij
  have := epi_of_epi_fac hr
  obtain ⟨y⟩ := h
  simpa using r.rank_le_of_epi y

namespace Modules

variable (E) (q)

/-- The `i`th tautological quotient on the flag bundle of `E`, of rank `q i`. For a morphism `F` to
the flag bundle, the quotient classified by `F ≫ E.flagBundleπ q i` is the pullback of this one
along `F`, by `AlgebraicGeometry.Scheme.Hom.grassmannianClassifiedQuotientPullbackIso`. -/
abbrev flagQuotient (i : Fin n) : FiniteLocallyFreeSheaf (E.flagBundle q) :=
  (E.flagBundleToBase q).grassmannianClassifiedQuotient (E.flagBundleπ q i)
    (E.flagBundleπ_toBase q i)

/-- The projection of the pullback of `E` onto the `i`th tautological quotient. -/
abbrev flagQuotientπ (i : Fin n) :
    (pullback (E.flagBundleToBase q)).obj E ⟶ (E.flagQuotient q i).obj :=
  (E.flagBundleToBase q).grassmannianClassifiedQuotientπ (E.flagBundleπ q i)
    (E.flagBundleπ_toBase q i)

/-- The tautological quotients on a flag bundle are nested. -/
theorem exists_flagQuotientπ_comp_eq {i j : Fin n} (h : i ≤ j) :
    ∃ s, E.flagQuotientπ q i ≫ s = E.flagQuotientπ q j :=
  exists_comp_eq_of_comp_flagBundleπ_eq (F := 𝟙 (E.flagBundle q))
    (p := E.flagQuotientπ q)
    (hq := fun _ ↦ Hom.rank_grassmannianClassifiedQuotient _ _ _) (by simp) h

/-- The tautological quotient of step `e l` is the pullback, along the forgetful morphism, of the
`l`th tautological quotient of the flags with steps `e`. The monotone map `e` may leave out steps
and may repeat them. -/
def flagQuotientPullbackIso {m : ℕ} {e : Fin m → Fin n} (he : Monotone e) (l : Fin m) :
    (E.flagQuotient q (e l)).obj ≅
      (pullback (E.flagBundleForget q he)).obj (E.flagQuotient (q ∘ e) l).obj :=
  Hom.grassmannianClassifiedQuotientPullbackIso (E.flagBundleForget q he)
    (E.flagBundleForget_toBase q he) (E.flagBundleπ (q ∘ e) l) (E.flagBundleπ_toBase _ l)
    (E.flagBundleπ_toBase q (e l)) (E.flagBundleForget_flagBundleπ q he l)

/-- The projection onto a tautological quotient, followed by `flagQuotientPullbackIso`, is the
pullback along the forgetful morphism of the corresponding projection. -/
@[reassoc (attr := simp)]
theorem flagQuotientπ_flagQuotientPullbackIso_hom {m : ℕ} {e : Fin m → Fin n} (he : Monotone e)
    (l : Fin m) :
    E.flagQuotientπ q (e l) ≫ (E.flagQuotientPullbackIso q he l).hom =
      (pullbackCongr (E.flagBundleForget_toBase q he).symm).hom.app E ≫
        (pullbackComp (E.flagBundleForget q he) (E.flagBundleToBase (q ∘ e))).inv.app E ≫
        (pullback (E.flagBundleForget q he)).map (E.flagQuotientπ (q ∘ e) l) := by
  rw [flagQuotientPullbackIso,
    Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom]

end Modules

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

/-- At a point of the flag bundle, the rank of `E` is at least each of the quotient ranks. -/
theorem le_rank_flagBundleToBase {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) {n : ℕ}
    {q : Fin n → ℕ} (y : E.obj.flagBundle q) (i : Fin n) :
    q i ≤ E.rank (E.obj.flagBundleToBase q y) := by
  simpa [← Scheme.Hom.comp_apply] using E.le_rank_grassmannianToBase (E.obj.flagBundleπ q i y)

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
