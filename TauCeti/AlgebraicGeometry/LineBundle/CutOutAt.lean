/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.RingTheory.MvPolynomial.CutOut

/-!
# Ideals cut out at a point by linear systems

Let `Z ⊆ K ^ J` be a set of vectors over a field `K`, with its ideal `TauCeti.chartIdeal Z c` in
the chart `c ∈ J`. Let `X` be a scheme with linear systems: line bundles `L a` with global sections
`s a j`, `j ∈ J`, and let `t` be a `K`-point of `X`. The ideals of `Z` are *cut out at `t` by the
linear systems*, with ranks `n` up to `i` in the degrees `r ^ j`
(`AlgebraicGeometry.Scheme.Hom.IsCutOutAt`), if for every choice of homogeneous coordinates
`w a` of `t` for the sections `s a` and of charts `l a` containing `t` (that is, with
`w a (l a) ≠ 0`), and for every chart `c`, the ideal of `Z` in the chart `c` is cut out
(`TauCeti.IsCutOut`) in that chart by the affine coordinates `w a / w a (l a)` of the linear
systems at `t`. Homogeneous coordinates at a point with values in a field exist and are unique up
to a unit, which does not change the affine coordinates, so one choice suffices.

## Main definitions and results

* `AlgebraicGeometry.Scheme.ΓSpecEval`: global functions on `Spec R` as elements of `R`.
* `AlgebraicGeometry.Scheme.Hom.IsCutOutAt`: the ideals of a set are cut out at a point by linear
  systems.
* `AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff`,
  `AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff_exists`: it suffices to test one choice of
  homogeneous coordinates.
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

namespace AlgebraicGeometry.Scheme

/-- The global functions on `Spec R` read as elements of `R`, through `Scheme.ΓSpecIso`. -/
abbrev ΓSpecEval (R : Type u) [CommRing R] : Γ(Spec (.of R), ⊤) →+* R :=
  (Scheme.ΓSpecIso (.of R)).hom.hom

namespace Hom

variable {X : Scheme.{u}} {K : Type u} [Field K] {ι J : Type*}

/-- The ideals of `Z ⊆ K ^ J` are *cut out at the `K`-point `t` by the linear systems* `(L a, s a)`,
with ranks `n` up to `i` in the degrees `r ^ j`: for all homogeneous coordinates `w a` of `t` for
the sections `s a`, all charts `l a` containing `t` (`w a (l a) ≠ 0`) and every chart `c`, the
ideal of `Z` in the chart `c` is cut out in the chart `c` by the affine coordinates
`w a / w a (l a)` of the linear systems at `t`, with ranks `n` up to `i`. -/
def IsCutOutAt (r i : ℕ) (n : ℕ → ℕ) (L : ι → InvertibleSheaf X) (s : ∀ a, J → Γ((L a).obj, ⊤))
    (t : Spec (.of K) ⟶ X) (Z : Set (J → K)) : Prop :=
  ∀ (w : ι → J → Γ(Spec (.of K), ⊤)) (l : ι → J),
    (∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) →
    (∀ a, ΓSpecEval K (w a (l a)) ≠ 0) →
    ∀ c, IsCutOut r i n c (fun a j ↦ ΓSpecEval K (w a j) / ΓSpecEval K (w a (l a)))
      (chartIdeal Z c)

variable {r i : ℕ} {n : ℕ → ℕ} {L : ι → InvertibleSheaf X} {s : ∀ a, J → Γ((L a).obj, ⊤)}
  {t : Spec (.of K) ⟶ X} {Z : Set (J → K)}

/-- To check that the ideals of `Z` are cut out at `t` by linear systems, it suffices to use one
choice `w` of homogeneous coordinates of `t`: the others are unit multiples of it, with the same
affine coordinates. -/
theorem isCutOutAt_iff {w : ι → J → Γ(Spec (.of K), ⊤)}
    (hw : ∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) :
    t.IsCutOutAt r i n L s Z ↔ ∀ l : ι → J, (∀ a, ΓSpecEval K (w a (l a)) ≠ 0) →
      ∀ c, IsCutOut r i n c (fun a j ↦ ΓSpecEval K (w a j) / ΓSpecEval K (w a (l a)))
        (chartIdeal Z c) := by
  refine ⟨fun h l hl c ↦ h w l hw hl c, fun h w' l hw' hl' c ↦ ?_⟩
  choose u hu using fun a ↦ (hw a).exists_units_eq_mul (hw' a)
  have hu0 (a : ι) : ΓSpecEval K (u a : Γ(Spec (.of K), ⊤)) ≠ 0 := ((u a).isUnit.map _).ne_zero
  have hl (a : ι) : ΓSpecEval K (w a (l a)) ≠ 0 := by
    have := hl' a
    rw [hu, map_mul] at this
    exact right_ne_zero_of_mul this
  have heq : (fun a j ↦ ΓSpecEval K (w' a j) / ΓSpecEval K (w' a (l a))) =
      fun a j ↦ ΓSpecEval K (w a j) / ΓSpecEval K (w a (l a)) := by
    funext a j
    rw [hu, hu, map_mul, map_mul, mul_div_mul_left _ _ (hu0 a)]
  rw [heq]
  exact h l hl c

/-- The ideals of `Z` are cut out at `t` by linear systems iff they are so for some choice of
homogeneous coordinates of `t`, which exist since `t` has values in a field. -/
theorem isCutOutAt_iff_exists : t.IsCutOutAt r i n L s Z ↔
    ∃ w : ι → J → Γ(Spec (.of K), ⊤), (∀ a, t.IsHomogeneousCoordinates (L a).obj (s a) (w a)) ∧
      ∀ l : ι → J, (∀ a, ΓSpecEval K (w a (l a)) ≠ 0) →
        ∀ c, IsCutOut r i n c (fun a j ↦ ΓSpecEval K (w a j) / ΓSpecEval K (w a (l a)))
        (chartIdeal Z c) := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, h⟩ ↦ (isCutOutAt_iff hw).2 h⟩
  choose w hw using fun a ↦ exists_isHomogeneousCoordinates_of_isLocalRing t (L a) (s a)
  exact ⟨w, hw, (isCutOutAt_iff hw).1 h⟩

/-- **Base change of cut-out ideals.** Let `x` be an `R`-point of `X` with homogeneous coordinates
`w a` for the sections `s a`, and charts `l a` containing `x` (`w a (l a)` a unit). If the ideals
of `Z` are cut out at the `K`-point `Spec φ ≫ x` by the linear systems, for a ring map
`φ : R → K`, then in each chart `c` they are cut out by the images under `φ` of the affine
coordinates `w a / w a (l a)` of the linear systems at `x`. -/
theorem IsCutOutAt.isCutOut {R : Type u} [CommRing R] (φ : R →+* K) {x : Spec (.of R) ⟶ X}
    {w : ι → J → Γ(Spec (.of R), ⊤)} (hw : ∀ a, x.IsHomogeneousCoordinates (L a).obj (s a) (w a))
    {l : ι → J} (hl : ∀ a, IsUnit (w a (l a)))
    (h : (Spec.map (CommRingCat.ofHom φ) ≫ x).IsCutOutAt r i n L s Z) (c : J) :
    IsCutOut r i n c (fun a j ↦ φ (ΓSpecEval R (w a j)) / φ (ΓSpecEval R (w a (l a))))
      (chartIdeal Z c) := by
  have key (f : Γ(Spec (.of R), ⊤)) :
      ΓSpecEval K ((Spec.map (CommRingCat.ofHom φ)).appTop f) = φ (ΓSpecEval R f) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))) f
  have := h _ l (fun a ↦ (hw a).comp _)
    (fun a ↦ by rw [key]; exact (((hl a).map (ΓSpecEval R)).map φ).ne_zero) c
  simpa only [key] using this

end Hom

end AlgebraicGeometry.Scheme
