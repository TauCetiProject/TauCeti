/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.RingTheory.MvPolynomial.CutOut

/-!
# Ideals cut out at a point by linear systems

Let `Z ⊆ K ^ J` be a set of vectors over a field `K`, with its ideal `TauCeti.chartIdeal Z c` in
the chart `c ∈ J`. Let `X` be a scheme with linear systems: line bundles `L a` with global sections
`s a j`, `j ∈ J`, and let `t` be a `K`-point of `X`. The ideals of `Z` are *cut out at `t` by the
linear systems*, with ranks `n` up to `i` in the degrees `r ^ j`
(`AlgebraicGeometry.Scheme.Hom.IsCutOutAt`), if `t` is not a base point of any `L a`, and for
every choice of homogeneous coordinates `w a` of `t` for the sections `s a`, of charts `l a`
containing `t` (that is, with `w a (l a) ≠ 0`), and of a chart `c`, the ideal of `Z` in the chart
`c` is cut out (`TauCeti.IsCutOut`) in that chart by the affine coordinates `w a / w a (l a)` of
the linear systems at `t`. Homogeneous coordinates at a point with values in a field exist and
are unique up to a unit, which does not change the affine coordinates, so one choice suffices.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Hom.IsCutOutAt`: the ideals of a set are cut out at a point by linear
  systems.
* `AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff`,
  `AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff_forall_isCutOut`,
  `AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff_exists`: it suffices to test one choice of
  homogeneous coordinates, and without dividing by a chart coordinate.
* `AlgebraicGeometry.Scheme.Hom.IsCutOutAt.isCutOut`: base change along `φ : R → K`; at a `K`-point
  `Spec φ ≫ x`, the ideals are cut out by the images under `φ` of the affine coordinates at `x`.

## Attribution

Adapted from `New.Variety.ThetaNull.IsCutOutAt` and `New.Variety.ThetaNull.isCutOut_of_isCutOutAt`
in `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` of `lsernau/grh-lean`, commit `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/FlatClosure.lean
There the linear systems are maps to projective space with transition functions; here they are
global sections of line bundles, read at the point through homogeneous coordinates
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates`).
-/

public section

noncomputable section

open CategoryTheory MvPolynomial TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X : Scheme.{u}} {K : Type u} [Field K] {ι J : Type*}

/-- The ideals of `Z ⊆ K ^ J` are *cut out at the `K`-point `t` by the linear systems* `(L a, s a)`,
with ranks `n` up to `i` in the degrees `r ^ j`: `t` is not a base point of any of them (for
homogeneous coordinates `w a` of `t` for the sections `s a`, some chart `l a` has
`w a (l a) ≠ 0`), and for all homogeneous coordinates `w a`, all charts `l a` containing `t` and
every chart `c`, the ideal of `Z` in the chart `c` is cut out in the chart `c` by the affine
coordinates `w a / w a (l a)` of the linear systems at `t`, with ranks `n` up to `i`. -/
def IsCutOutAt (r i : ℕ) (n : ℕ → ℕ) (L : ι → InvertibleSheaf X) (s : ∀ a, J → Γ((L a).obj, ⊤))
    (t : Spec (.of K) ⟶ X) (Z : Set (J → K)) : Prop :=
  (∀ w : ι → J → Γ(Spec (.of K), ⊤), (∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) →
    ∃ l : ι → J, ∀ a, (ΓSpecIso (.of K)).hom (w a (l a)) ≠ 0) ∧
  ∀ (w : ι → J → Γ(Spec (.of K), ⊤)) (l : ι → J),
    (∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) →
    (∀ a, (ΓSpecIso (.of K)).hom (w a (l a)) ≠ 0) →
    ∀ c, IsCutOut r i n c
      (fun a j ↦ (ΓSpecIso (.of K)).hom (w a j) / (ΓSpecIso (.of K)).hom (w a (l a)))
      (chartIdeal Z c)

variable {r i : ℕ} {n : ℕ → ℕ} {L : ι → InvertibleSheaf X} {s : ∀ a, J → Γ((L a).obj, ⊤)}
  {t : Spec (.of K) ⟶ X} {Z : Set (J → K)}

/-- To check that the ideals of `Z` are cut out at `t` by linear systems, it suffices to use one
choice `w` of homogeneous coordinates of `t`: the others are unit multiples of it, with the same
charts and the same affine coordinates. -/
theorem isCutOutAt_iff {w : ι → J → Γ(Spec (.of K), ⊤)}
    (hw : ∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) :
    t.IsCutOutAt r i n L s Z ↔ (∃ l : ι → J, ∀ a, (ΓSpecIso (.of K)).hom (w a (l a)) ≠ 0) ∧
      ∀ l : ι → J, (∀ a, (ΓSpecIso (.of K)).hom (w a (l a)) ≠ 0) → ∀ c, IsCutOut r i n c
        (fun a j ↦ (ΓSpecIso (.of K)).hom (w a j) / (ΓSpecIso (.of K)).hom (w a (l a)))
        (chartIdeal Z c) := by
  set ev := (ΓSpecIso (.of K)).hom
  have hrel (w' : ι → J → Γ(Spec (.of K), ⊤))
      (hw' : ∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w' a)) :
      ∃ e : ι → K, (∀ a, e a ≠ 0) ∧ ∀ a j, ev (w' a j) = e a * ev (w a j) := by
    choose u hu using fun a ↦ (hw a).exists_units_eq_mul (hw' a)
    exact ⟨fun a ↦ ev (u a), fun a ↦ ((u a).isUnit.map ev.hom).ne_zero,
      fun a j ↦ by rw [hu, map_mul]⟩
  refine ⟨fun h ↦ ⟨h.1 w hw, fun l hl c ↦ h.2 w l hw hl c⟩,
    fun h ↦ ⟨fun w' hw' ↦ ?_, fun w' l hw' hl' c ↦ ?_⟩⟩
  · obtain ⟨e, he, hwe⟩ := hrel w' hw'
    obtain ⟨l, hl⟩ := h.1
    exact ⟨l, fun a ↦ by rw [hwe]; exact mul_ne_zero (he a) (hl a)⟩
  · obtain ⟨e, he, hwe⟩ := hrel w' hw'
    have hl (a : ι) : ev (w a (l a)) ≠ 0 := by
      have := hl' a
      rw [hwe] at this
      exact right_ne_zero_of_mul this
    have heq : (fun a j ↦ ev (w' a j) / ev (w' a (l a))) =
        fun a j ↦ ev (w a j) / ev (w a (l a)) := by
      funext a j
      rw [hwe, hwe, mul_div_mul_left _ _ (he a)]
    rw [heq]
    exact h.2 l hl c

/-- For homogeneous coordinates `w` of `t`, the ideals of `Z` are cut out at `t` by the linear
systems iff `t` is not a base point of any of them and the ideal of `Z` in every chart `c` is cut
out by the coordinates `w` directly (without dividing by a chart coordinate). -/
theorem isCutOutAt_iff_forall_isCutOut {w : ι → J → Γ(Spec (.of K), ⊤)}
    (hw : ∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) :
    t.IsCutOutAt r i n L s Z ↔ (∀ a, ∃ j, (ΓSpecIso (.of K)).hom (w a j) ≠ 0) ∧
      ∀ c, IsCutOut r i n c (fun a j ↦ (ΓSpecIso (.of K)).hom (w a j)) (chartIdeal Z c) := by
  set ev := (ΓSpecIso (.of K)).hom
  have hscale (l : ι → J) (hl : ∀ a, ev (w a (l a)) ≠ 0) (c : J) :
      IsCutOut r i n c (fun a j ↦ ev (w a j) / ev (w a (l a))) (chartIdeal Z c) ↔
        IsCutOut r i n c (fun a j ↦ ev (w a j)) (chartIdeal Z c) := by
    have hfun : (fun a j ↦ ev (w a j) / ev (w a (l a))) =
        fun a ↦ (ev (w a (l a)))⁻¹ • fun j ↦ ev (w a j) := by
      ext a j
      simp [div_eq_inv_mul]
    rw [hfun, isCutOut_smul_iff (fun a ↦ inv_ne_zero (hl a))]
  rw [isCutOutAt_iff hw]
  constructor
  · rintro ⟨⟨l, hl⟩, hcut⟩
    exact ⟨fun a ↦ ⟨l a, hl a⟩, fun c ↦ (hscale l hl c).mp (hcut l hl c)⟩
  · rintro ⟨hnon, hcut⟩
    choose l hl using hnon
    exact ⟨⟨l, hl⟩, fun l' hl' c ↦ (hscale l' hl' c).mpr (hcut c)⟩

/-- The ideals of `Z` are cut out at `t` by linear systems iff they are so for some choice of
homogeneous coordinates of `t`, which exist since `t` has values in a field. -/
theorem isCutOutAt_iff_exists : t.IsCutOutAt r i n L s Z ↔
    ∃ w : ι → J → Γ(Spec (.of K), ⊤), (∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) ∧
      (∃ l : ι → J, ∀ a, (ΓSpecIso (.of K)).hom (w a (l a)) ≠ 0) ∧
      ∀ l : ι → J, (∀ a, (ΓSpecIso (.of K)).hom (w a (l a)) ≠ 0) → ∀ c, IsCutOut r i n c
        (fun a j ↦ (ΓSpecIso (.of K)).hom (w a j) / (ΓSpecIso (.of K)).hom (w a (l a)))
        (chartIdeal Z c) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, h⟩ ↦ (isCutOutAt_iff hw).2 h⟩
  choose w hw using fun a ↦ exists_isHomogeneousCoordinates_of_isLocalRing t (L a) (s a)
  exact ⟨w, hw, (isCutOutAt_iff hw).1 h⟩

/-- **Base change of cut-out ideals.** Let `x` be an `R`-point of `X` with homogeneous coordinates
`w a` for the sections `s a`, and `φ : R → K` a ring map such that the images under `φ` of the
coordinates `w a (l a)` are nonzero. If the ideals of `Z` are cut out at the `K`-point
`Spec φ ≫ x` by the linear systems, then in each chart `c` they are cut out by the images under
`φ` of the affine coordinates `w a / w a (l a)` of the linear systems at `x`. -/
theorem IsCutOutAt.isCutOut {R : Type u} [CommRing R] (φ : R →+* K) {x : Spec (.of R) ⟶ X}
    {w : ι → J → Γ(Spec (.of R), ⊤)} (hw : ∀ a, x.IsHomogeneousCoordinates (L a).obj (s a) (w a))
    {l : ι → J} (hl : ∀ a, φ ((ΓSpecIso (.of R)).hom (w a (l a))) ≠ 0)
    (h : (Spec.map (CommRingCat.ofHom φ) ≫ x).IsCutOutAt r i n L s Z) (c : J) :
    IsCutOut r i n c
      (fun a j ↦ φ ((ΓSpecIso (.of R)).hom (w a j)) / φ ((ΓSpecIso (.of R)).hom (w a (l a))))
      (chartIdeal Z c) := by
  have key (f : Γ(Spec (.of R), ⊤)) :
      (ΓSpecIso (.of K)).hom ((Spec.map (CommRingCat.ofHom φ)).appTop f) =
        φ ((ΓSpecIso (.of R)).hom f) := by
    rw [← sectionValue_top, sectionValue_specMap, CommRingCat.ofHom_apply]
  have := h.2 _ l (fun a ↦ (hw a).comp _) (fun a ↦ by rw [key]; exact hl a) c
  simpa only [key] using this

end AlgebraicGeometry.Scheme.Hom
