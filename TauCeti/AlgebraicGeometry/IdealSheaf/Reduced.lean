/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Reduced closed subschemes and radical ideal sheaves

A closed subscheme is reduced exactly when its defining ideal sheaf is radical. Equivalently,
its ideal on every affine open is radical. This permits reducedness of a divisor to be checked
on its local equations, rather than on the local rings of the closed subscheme. In particular a
scheme is reduced exactly when its nilradical vanishes
(`AlgebraicGeometry.Scheme.nilradical_eq_bot_iff`). On a Noetherian scheme the nilradical is
nilpotent (`AlgebraicGeometry.Scheme.isNilpotent_nilradical`), so every ideal sheaf whose
vanishing locus is the whole scheme is nilpotent.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, §3, reduced induced subscheme structures.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Proposition 7.15:
  the nilradical of a Noetherian ring is nilpotent.
* The nilpotence results are adapted from
  [QPainleve's nilpotence of ideal sheaves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Nilpotence.lean)
  (Apache-2.0).
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} (I : X.IdealSheafData)

/-- A closed subscheme is reduced exactly when its ideal sheaf equals its radical. -/
theorem isReduced_subscheme_iff_radical_eq : IsReduced I.subscheme ↔ I.radical = I := by
  constructor
  · intro h
    have := vanishingIdeal_le_ker_of_range_subset I.subschemeι
      (Z := I.support) (by rw [range_subschemeι])
    rw [ker_subschemeι, vanishingIdeal_support] at this
    exact le_antisymm this I.le_radical
  · intro h
    have heq : I = vanishingIdeal I.support := by rw [vanishingIdeal_support, h]
    rw [heq]
    infer_instance

/-- A reduced closed subscheme is defined by the vanishing ideal of its support. -/
theorem vanishingIdeal_support_of_isReduced [IsReduced I.subscheme] :
    vanishingIdeal I.support = I :=
  vanishingIdeal_support.trans (I.isReduced_subscheme_iff_radical_eq.mp inferInstance)

/-- A closed subscheme is reduced exactly when its ideal on each affine open is radical. -/
theorem isReduced_subscheme_iff_isRadical_ideal :
    IsReduced I.subscheme ↔ ∀ U : X.affineOpens, (I.ideal U).IsRadical := by
  rw [isReduced_subscheme_iff_radical_eq]
  constructor
  · intro h U
    exact Ideal.radical_eq_iff.mp (congrArg (fun J : X.IdealSheafData ↦ J.ideal U) h)
  · intro h
    exact IdealSheafData.ext (funext fun U ↦ Ideal.radical_eq_iff.mpr (h U))

open CategoryTheory in
/-- Mapping the radical of an ideal sheaf's ideal on an affine open to a stalk commutes with
 taking the radical. -/
theorem map_radical_ideal_germ (U : X.affineOpens) (x : X) (hx : x ∈ U.val) :
    (I.ideal U).radical.map (X.presheaf.germ U.val x hx).hom =
      ((I.ideal U).map (X.presheaf.germ U.val x hx).hom).radical := by
  let := (X.presheaf.germ U.val x hx).hom.toAlgebra
  have := U.property.isLocalization_stalk ⟨x, hx⟩
  simpa only [RingHom.algebraMap_toAlgebra] using
    IsLocalization.map_radical (U.property.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) (I.ideal U)

open CategoryTheory in
/-- The zero scheme of a global function is reduced exactly when all of its germs are radical
elements, that is, generate radical principal ideals. -/
theorem isReduced_subscheme_ofIdealTop_span_singleton_iff (f : Γ(X, ⊤)) :
    IsReduced (ofIdealTop (Ideal.span {f})).subscheme ↔
      ∀ x : X, IsRadical (X.presheaf.germ ⊤ x trivial f) := by
  let I := ofIdealTop (Ideal.span {f})
  have hmap (U : X.affineOpens) (x : X) (hx : x ∈ U.val) :
      (I.ideal U).map (X.presheaf.germ U.val x hx).hom =
        Ideal.span {X.presheaf.germ ⊤ x trivial f} := by
    rw [ofIdealTop_ideal, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      ← CommRingCat.hom_comp, TopCat.Presheaf.germ_res]
  rw [isReduced_subscheme_iff_isRadical_ideal]
  constructor
  · intro h x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hrad : (Ideal.span {X.presheaf.germ ⊤ x trivial f}).IsRadical := by
      apply Ideal.radical_eq_iff.mp
      rw [← hmap ⟨U, hU⟩ x hxU, ← I.map_radical_ideal_germ ⟨U, hU⟩ x hxU,
        Ideal.radical_eq_iff.mpr (h ⟨U, hU⟩)]
    exact isRadical_iff_span_singleton.mpr hrad
  · intro h U
    apply Ideal.radical_eq_iff.mp
    apply U.property.ideal_ext_iff.mpr
    intro x hxU
    rw [I.map_radical_ideal_germ U x hxU, hmap U x hxU]
    exact Ideal.radical_eq_iff.mpr (isRadical_iff_span_singleton.mp (h x))

open CategoryTheory in
/-- An ideal defining a reduced closed subscheme of an affine spectrum is radical. -/
theorem isRadical_of_isReduced_subscheme_ofIdealSpec {R : CommRingCat} (J : Ideal R)
    (h : IsReduced (ofIdealSpec J).subscheme) : J.IsRadical := by
  have htop := (isReduced_subscheme_iff_isRadical_ideal (ofIdealSpec J)).mp h
    ⟨⊤, isAffineOpen_top _⟩
  simp only [ofIdealSpec, ofIdealTop_ideal, homOfLE_refl, op_id, (Spec R).presheaf.map_id,
    CommRingCat.hom_id, Ideal.map_id] at htop
  rw [← Ideal.comap_map_of_bijective (Scheme.ΓSpecIso R).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv) (I := J)]
  exact htop.comap (Scheme.ΓSpecIso R).inv.hom

/-- **A scheme is reduced exactly when its nilradical vanishes.** -/
theorem _root_.AlgebraicGeometry.Scheme.nilradical_eq_bot_iff {X : Scheme} :
    X.nilradical = ⊥ ↔ IsReduced X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ nilradical_eq_bot⟩
  have : IsReduced (⊥ : X.IdealSheafData).subscheme :=
    (isReduced_subscheme_iff_radical_eq ⊥).mpr (by rwa [radical_bot])
  have : CategoryTheory.IsIso (⊥ : X.IdealSheafData).subschemeι :=
    (isIso_subschemeι_iff_eq_bot _).mpr rfl
  exact isReduced_of_isOpenImmersion (CategoryTheory.inv (⊥ : X.IdealSheafData).subschemeι)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme

open TopologicalSpace

/-- Over an affine open `U`, the nilradical of `X` is the nilradical of `Γ(X, U)`. -/
@[simp]
theorem nilradical_ideal {X : Scheme} (U : X.affineOpens) :
    X.nilradical.ideal U = _root_.nilradical Γ(X, U) := by
  ext a
  rw [← IdealSheafData.radical_bot, IdealSheafData.radical_ideal, IdealSheafData.ideal_bot,
    Pi.bot_apply, Ideal.mem_radical_iff, mem_nilradical]
  simp only [Ideal.mem_bot, IsNilpotent]

variable {X : Scheme} [IsNoetherian X]

/-- **The nilradical of a Noetherian scheme is nilpotent.** -/
theorem isNilpotent_nilradical : IsNilpotent X.nilradical := by
  classical
  -- A finite affine cover of the quasi-compact `X`.
  obtain ⟨s, _, _, hs⟩ := X.exists_finite_affineOpens_cover (U := ⊤)
    (by simpa using isCompact_univ)
  let := Fintype.ofFinite s
  -- On each affine open of the cover the nilradical of the Noetherian ring of sections is
  -- nilpotent.
  have hnil (U : s) : ∃ n : ℕ, (X.nilradical.ideal U.val) ^ n = ⊥ := by
    have := IsLocallyNoetherian.component_noetherian (X := X) U.val
    obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical Γ(X, U.val)
    exact ⟨n, (congrArg (· ^ n) (nilradical_ideal U.val)).trans hn⟩
  choose n hn using hnil
  refine ⟨Finset.univ.sup n,
    IdealSheafData.ext_of_iSup_eq_top (fun U : s ↦ U.val) (top_unique hs) fun U ↦ ?_⟩
  rw [← bot_eq_zero, IdealSheafData.ideal_bot, IdealSheafData.ideal_pow, Pi.pow_apply]
  have hone : X.nilradical.ideal U.val ≤ 1 := by rw [Ideal.one_eq_top]; exact le_top
  exact le_bot_iff.mp ((pow_le_pow_right_of_le_one hone
    (Finset.le_sup (f := n) (Finset.mem_univ U))).trans_eq (hn U))

/-- **Ideal sheaves vanishing everywhere are nilpotent.** On a Noetherian scheme, an ideal sheaf
whose vanishing locus is the whole scheme is nilpotent. -/
theorem IdealSheafData.isNilpotent_of_support_eq_top (I : X.IdealSheafData) (hI : I.support = ⊤) :
    IsNilpotent I := by
  have hle : I ≤ X.nilradical := by
    rw [← vanishingIdeal_top, ← hI]
    exact I.le_radical.trans_eq vanishingIdeal_support.symm
  obtain ⟨n, hn⟩ := isNilpotent_nilradical (X := X)
  exact ⟨n, le_bot_iff.mp ((pow_le_pow_left hle n).trans_eq hn)⟩

end AlgebraicGeometry.Scheme
