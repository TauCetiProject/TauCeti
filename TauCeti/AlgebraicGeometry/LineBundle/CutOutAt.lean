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

Let `Z ⊆ K ^ J` be a set of vectors over a field `K`. In the chart `c ∈ J`, the ideal of `Z`
(`TauCeti.chartIdeal Z c`) is the ideal of the polynomials vanishing at all the vectors
`v / v c`, `v ∈ Z` with `v c ≠ 0`; it contains `X c - 1`.

Let `X` be a scheme with linear systems: sheaves of modules `M a` with global sections `s a j`,
`j ∈ J`, and let `t` be a `K`-point of `X`. The ideals of `Z` are *cut out at `t` by the linear
systems*, with ranks `n` up to `i` in the degrees `r ^ j`
(`AlgebraicGeometry.Scheme.Hom.IsCutOutAt`), if for every choice of homogeneous coordinates
`w a` of `t` for the sections `s a` and of charts `l a` containing `t` (that is, with
`w a (l a) ≠ 0`), and for every chart `c`, the ideal of `Z` in the chart `c` is cut out
(`TauCeti.IsCutOut`) in that chart by the affine coordinates `w a / w a (l a)` of the linear
systems at `t`. Since homogeneous coordinates are unique up to a unit, and the affine coordinates
do not change under a unit, one choice of homogeneous coordinates suffices
(`AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff`).

## Main definitions and results

* `TauCeti.chartIdeal`: the ideal of a set of vectors in a chart.
* `TauCeti.mem_chartIdeal`, `TauCeti.X_sub_one_mem_chartIdeal`, `TauCeti.chartIdeal_antitone`:
  membership, the chart equation, and antitonicity in the set.
* `AlgebraicGeometry.Scheme.Hom.IsCutOutAt`: the ideals of a set are cut out at a point by linear
  systems.
* `AlgebraicGeometry.Scheme.Hom.isCutOutAt_iff`: it suffices to test one choice of homogeneous
  coordinates.

## Attribution

Adapted from `New.Variety.ThetaNull.IsCutOutAt` in `src/Lib/Shimura/ThetaModuli/FlatClosure.lean`
of `lsernau/grh-lean`, commit `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC):
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaModuli/FlatClosure.lean
There the linear systems are maps to projective space with transition functions; here they are
global sections of sheaves of modules, read at the point through homogeneous coordinates
(`AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates`).
-/

public section

noncomputable section

open MvPolynomial

namespace TauCeti

variable {σ k : Type*} [Field k]

/-- The ideal of a set `Z ⊆ k ^ σ` in the chart `c`: the polynomials vanishing at `v / v c` for
every `v ∈ Z` with `v c ≠ 0`. -/
def chartIdeal (Z : Set (σ → k)) (c : σ) : Ideal (MvPolynomial σ k) :=
  ⨅ v ∈ {v ∈ Z | v c ≠ 0}, RingHom.ker (eval fun j ↦ v j / v c)

variable {Z Z' : Set (σ → k)} {c : σ}

/-- A polynomial lies in the ideal of `Z` in the chart `c` iff it vanishes at `v / v c` for every
`v ∈ Z` with `v c ≠ 0`. -/
theorem mem_chartIdeal {f : MvPolynomial σ k} :
    f ∈ chartIdeal Z c ↔ ∀ v ∈ Z, v c ≠ 0 → eval (fun j ↦ v j / v c) f = 0 := by
  simp only [chartIdeal, Set.mem_ofPred_eq, Submodule.mem_iInf, RingHom.mem_ker, and_imp]

/-- The ideal of a set in the chart `c` contains `X c - 1`. -/
theorem X_sub_one_mem_chartIdeal : X c - 1 ∈ chartIdeal Z c :=
  mem_chartIdeal.2 fun v _ hv ↦ by simp [div_self hv]

/-- The ideal of a set in a chart is antitone in the set. -/
theorem chartIdeal_antitone (h : Z ⊆ Z') : chartIdeal Z' c ≤ chartIdeal Z c :=
  fun _ hf ↦ mem_chartIdeal.2 fun v hv ↦ mem_chartIdeal.1 hf v (h hv)

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] {ι J : Type*}

/-- The ideals of `Z ⊆ K ^ J` are *cut out at the `K`-point `t` by the linear systems* `(M a, s a)`,
with ranks `n` up to `i` in the degrees `r ^ j`: for all homogeneous coordinates `w a` of `t` for
the sections `s a`, all charts `l a` containing `t` (`w a (l a) ≠ 0`) and every chart `c`, the
ideal of `Z` in the chart `c` is cut out in the chart `c` by the affine coordinates
`w a / w a (l a)` of the linear systems at `t`, with ranks `n` up to `i`. -/
def IsCutOutAt (r i : ℕ) (n : ℕ → ℕ) (M : ι → X.Modules) (s : ∀ a, J → Γ(M a, ⊤))
    (t : Spec (.of K) ⟶ X) (Z : Set (J → K)) : Prop :=
  ∀ (w : ι → J → Γ(Spec (.of K), ⊤)) (l : ι → J),
    (∀ a, t.IsHomogeneousCoordinates (M a) (s a) (w a)) →
    (∀ a, (Scheme.ΓSpecIso (.of K)).hom.hom (w a (l a)) ≠ 0) →
    ∀ c, IsCutOut r i n c (fun a j ↦ (Scheme.ΓSpecIso (.of K)).hom.hom (w a j) /
      (Scheme.ΓSpecIso (.of K)).hom.hom (w a (l a))) (chartIdeal Z c)

variable {r i : ℕ} {n : ℕ → ℕ} {M : ι → X.Modules} {s : ∀ a, J → Γ(M a, ⊤)}
  {t : Spec (.of K) ⟶ X} {Z : Set (J → K)}

/-- To check that the ideals of `Z` are cut out at `t` by linear systems, it suffices to use one
choice `w` of homogeneous coordinates of `t`: the others are unit multiples of it, with the same
affine coordinates. -/
theorem isCutOutAt_iff {w : ι → J → Γ(Spec (.of K), ⊤)}
    (hw : ∀ a, t.IsHomogeneousCoordinates (M a) (s a) (w a)) :
    t.IsCutOutAt r i n M s Z ↔ ∀ l : ι → J,
      (∀ a, (Scheme.ΓSpecIso (.of K)).hom.hom (w a (l a)) ≠ 0) →
      ∀ c, IsCutOut r i n c (fun a j ↦ (Scheme.ΓSpecIso (.of K)).hom.hom (w a j) /
        (Scheme.ΓSpecIso (.of K)).hom.hom (w a (l a))) (chartIdeal Z c) := by
  refine ⟨fun h l hl c ↦ h w l hw hl c, fun h w' l hw' hl' c ↦ ?_⟩
  set ev := (Scheme.ΓSpecIso (.of K)).hom.hom
  choose u hu using fun a ↦ (hw a).exists_units_eq_mul (hw' a)
  have hu0 (a : ι) : ev (u a : Γ(Spec (.of K), ⊤)) ≠ 0 := ((u a).isUnit.map ev).ne_zero
  have hl (a : ι) : ev (w a (l a)) ≠ 0 := by
    have := hl' a
    rw [hu, map_mul] at this
    exact right_ne_zero_of_mul this
  have heq : (fun a j ↦ ev (w' a j) / ev (w' a (l a))) = fun a j ↦ ev (w a j) / ev (w a (l a)) := by
    funext a j
    rw [hu, hu, map_mul, map_mul, mul_div_mul_left _ _ (hu0 a)]
  rw [heq]
  exact h l hl c

end AlgebraicGeometry.Scheme.Hom
