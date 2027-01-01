/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Sublevel
public import TauCeti.AlgebraicTopology.SimplicialComplex.CechRips.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.FacePoints
public import TauCeti.AlgebraicTopology.SimplicialComplex.Sublevel
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.AlgebraicTopology.SimplicialComplex.CechRips.Jung

/-!
# Persistent homology of simplicial filtrations

A filtration of simplicial complexes on a vertex type `ι` is a monotone family `t ↦ L t` of
precomplexes (complexes in which not every element of `ι` has to be a vertex). Its persistent
homology is computed inside one space, the realization of the full simplex `⊤` on `ι`: the points
lying in a face of `L t` form a closed subset `(L t).facePoints`, the realization of `L t`, these
subsets grow with `t`, and their singular homology is a persistence module.

Three filtrations are treated: the sublevel complexes `{σ ∈ K | f σ ≤ t}` of a function `f` on the
faces of `K` that is monotone for inclusion (Dey–Wang, *Computational Topology for Data Analysis*,
2022, Defs 3.1 and 3.3, pp. 64 and 67), and the Vietoris–Rips and Čech complexes of a family of
points, at scale `t` (Dey–Wang, Defs 2.9 and 2.10, p. 32).

Inclusions of complexes `L t ≤ L' (t + δ)` and `L' t ≤ L (t + δ)` interleave the modules of `L` and
`L'`. So the modules depend on the function `f`, or on the points, in a `1`-Lipschitz way. The
inclusions `Čech(r) ⊆ Rips(r) ⊆ Čech(2 r)`, where the scale is multiplied and not shifted, give
`1`-interleaved modules on the logarithmic scale `t ↦ 2 ^ t`, and inequalities between rank
invariants on the original scale. In a real inner product space `2` improves to `√2`.

## Main definitions

* `TauCeti.complexFiltrationModule R L hL p`: the degree-`p` persistent homology of a monotone
  family `L` of precomplexes.
* `TauCeti.simplicialModule R K f hf p`: the persistent homology of the sublevel complexes of a
  monotone function on the faces of `K`.
* `TauCeti.ripsModule R x p`, `TauCeti.cechModule R x p`: the persistent homology of the
  Vietoris–Rips and Čech complexes of a family `x` of points.

## Main results

* `TauCeti.isInterleaved_complexFiltrationModule`, `TauCeti.rankInv_complexFiltrationModule_le`:
  interleaved families have interleaved modules, and the comparison of rank invariants.
* `TauCeti.isInterleaved_simplicialModule`, `TauCeti.isInterleaved_ripsModule`,
  `TauCeti.isInterleaved_cechModule`: stability under a change of the function or of the points by
  at most `δ`.
* `TauCeti.isInterleaved_ripsComplex_cechComplex_two_rpow_of_le`,
  `TauCeti.isInterleaved_ripsComplex_cechComplex_two_rpow`,
  `TauCeti.isInterleaved_ripsComplex_cechComplex_two_rpow_of_innerProductSpace`,
  `TauCeti.rankInv_ripsModule_le_rankInv_cechModule_of_le`,
  `TauCeti.rankInv_cechModule_le_rankInv_ripsModule_of_le`,
  `TauCeti.rankInv_ripsModule_le_rankInv_cechModule`,
  `TauCeti.rankInv_cechModule_le_rankInv_ripsModule`,
  `TauCeti.rankInv_ripsModule_le_rankInv_cechModule_of_innerProductSpace`,
  `TauCeti.rankInv_cechModule_le_rankInv_ripsModule_of_innerProductSpace`: comparison of the Rips
  and Čech modules, from an inclusion `Rips(r) ⊆ Čech(c r)`, for `c = 2` and, in a real inner
  product space, for `c = √2`.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.AbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex
open scoped NNReal

namespace TauCeti

variable (R : Type) [Ring R] {ι : Type}

/-! ### Monotone families of complexes -/

section Family

variable {L L' : ℝ → PreAbstractSimplicialComplex ι}

/-- The persistent homology of a monotone family `L` of precomplexes on `ι`: the module
`t ↦ H_p((L t).facePoints; R)` of the realizations of the `L t` inside the realization of the full
simplex, with the maps induced by the inclusions. -/
def complexFiltrationModule (L : ℝ → PreAbstractSimplicialComplex ι) (hL : Monotone L) (p : ℕ) :
    PersistenceModule R :=
  setFiltrationModule R (fun t ↦ (L t).facePoints) (facePoints_mono.comp hL) p

theorem complexFiltrationModule_def (hL : Monotone L) (p : ℕ) :
    complexFiltrationModule R L hL p =
      setFiltrationModule R (fun t ↦ (L t).facePoints) (facePoints_mono.comp hL) p :=
  (rfl)

/-- The homology vanishes at a level at which the complex has no faces. -/
theorem isZero_complexFiltrationModule_obj (hL : Monotone L) (p : ℕ) {t : ℝ} (ht : L t = ⊥) :
    IsZero ((complexFiltrationModule R L hL p).obj t) :=
  isZero_setFiltrationModule_obj R _ p (by simp [ht])

/-- Families with `L t ≤ L' (t + δ)` and `L' t ≤ L (t + δ)` for all `t` have `δ`-interleaved
persistent homology in every degree. -/
theorem isInterleaved_complexFiltrationModule (hL : Monotone L) (hL' : Monotone L') {δ : ℝ≥0}
    (h : ∀ t, L t ≤ L' (t + δ)) (h' : ∀ t, L' t ≤ L (t + δ)) (p : ℕ) :
    IsInterleaved (complexFiltrationModule R L hL p) (complexFiltrationModule R L' hL' p) δ :=
  isInterleaved_setFiltrationModule R _ _ (fun t ↦ facePoints_mono (h t))
    (fun t ↦ facePoints_mono (h' t)) p

/-- If `L s ≤ L' s'` and `L' t' ≤ L t` with `s' ≤ t'`, the rank invariant of `L` at `(s, t)`
is at most that of `L'` at `(s', t')`. When `s ≤ t`, the first structure map factors through
the second. When `t < s`, the left rank invariant is zero. -/
theorem rankInv_complexFiltrationModule_le (hL : Monotone L) (hL' : Monotone L') {s s' t t' : ℝ}
    (hs : L s ≤ L' s') (hst : s' ≤ t') (ht : L' t' ≤ L t) (p : ℕ) :
    rankInv (complexFiltrationModule R L hL p) s t ≤
      rankInv (complexFiltrationModule R L' hL' p) s' t' :=
  rankInv_setFiltrationModule_le R _ _ (facePoints_mono hs) hst (facePoints_mono ht) p

end Family

/-! ### Sublevel complexes of a monotone function on the faces -/

section Sublevel

/-- The persistent homology of the sublevel complexes of a monotone function `f` on the faces of
`K` (Dey–Wang, Def 3.3, p. 67). -/
def simplicialModule (K : PreAbstractSimplicialComplex ι) (f : Finset ι → ℝ)
    (hf : K.IsMonotoneOn f) (p : ℕ) : PersistenceModule R :=
  complexFiltrationModule R (K.sublevelComplex f hf) (sublevelComplex_mono hf) p

variable {K : PreAbstractSimplicialComplex ι} {f g : Finset ι → ℝ}

theorem simplicialModule_def (hf : K.IsMonotoneOn f) (p : ℕ) :
    simplicialModule R K f hf p =
      complexFiltrationModule R (K.sublevelComplex f hf) (sublevelComplex_mono hf) p :=
  (rfl)

/-- Below the values of `f` on the faces of `K` the sublevel complex has no faces, and the
homology vanishes. -/
theorem isZero_simplicialModule_obj (hf : K.IsMonotoneOn f) (p : ℕ) {t : ℝ}
    (ht : ∀ σ ∈ K, t < f σ) : IsZero ((simplicialModule R K f hf p).obj t) :=
  isZero_complexFiltrationModule_obj R _ p <|
    eq_bot_iff.2 fun σ hσ ↦
      let h := mem_sublevelComplex.mp hσ
      ((ht σ h.1).not_ge h.2).elim

/-- **Stability of simplicial filtrations.** Monotone functions that differ by at most `δ` on every
face of `K` have `δ`-interleaved modules in every degree. -/
theorem isInterleaved_simplicialModule (hf : K.IsMonotoneOn f) (hg : K.IsMonotoneOn g) {δ : ℝ≥0}
    (h : ∀ σ ∈ K, |f σ - g σ| ≤ δ) (p : ℕ) :
    IsInterleaved (simplicialModule R K f hf p) (simplicialModule R K g hg p) δ :=
  isInterleaved_complexFiltrationModule R _ _
    (sublevelComplex_le_sublevelComplex_add hf hg fun σ hσ ↦ by linarith [(abs_le.1 (h σ hσ)).1])
    (sublevelComplex_le_sublevelComplex_add hg hf fun σ hσ ↦ by linarith [(abs_le.1 (h σ hσ)).2]) p

end Sublevel

/-! ### Vietoris–Rips and Čech filtrations -/

section RipsCech

variable {E : Type*} [PseudoMetricSpace E]

/-- The persistent homology of the Vietoris–Rips complexes of a family of points. -/
def ripsModule (x : ι → E) (p : ℕ) : PersistenceModule R :=
  complexFiltrationModule R (ripsComplex x) (ripsComplex_mono x) p

/-- The persistent homology of the (ambient) Čech complexes of a family of points. -/
def cechModule (x : ι → E) (p : ℕ) : PersistenceModule R :=
  complexFiltrationModule R (cechComplex x) (cechComplex_mono x) p

theorem ripsModule_def (x : ι → E) (p : ℕ) :
    ripsModule R x p = complexFiltrationModule R (ripsComplex x) (ripsComplex_mono x) p :=
  (rfl)

theorem cechModule_def (x : ι → E) (p : ℕ) :
    cechModule R x p = complexFiltrationModule R (cechComplex x) (cechComplex_mono x) p :=
  (rfl)

/-- The Rips module vanishes at negative scales. -/
theorem isZero_ripsModule_obj (x : ι → E) (p : ℕ) {r : ℝ} (hr : r < 0) :
    IsZero ((ripsModule R x p).obj r) :=
  isZero_complexFiltrationModule_obj R _ p (ripsComplex_eq_bot hr)

/-- The Čech module vanishes at negative scales. -/
theorem isZero_cechModule_obj (x : ι → E) (p : ℕ) {r : ℝ} (hr : r < 0) :
    IsZero ((cechModule R x p).obj r) :=
  isZero_complexFiltrationModule_obj R _ p (cechComplex_eq_bot hr)

/-- Two families indexed by the same vertices, possibly in different spaces, have
`δ`-interleaved Rips modules if their pairwise distances differ by at most `2 * δ`. -/
theorem isInterleaved_ripsModule_of_distortion_le {F : Type*} [PseudoMetricSpace F]
    {x : ι → E} {y : ι → F} {δ : ℝ≥0}
    (h : ∀ i j, |dist (x i) (x j) - dist (y i) (y j)| ≤ 2 * δ) (p : ℕ) :
    IsInterleaved (ripsModule R x p) (ripsModule R y p) δ :=
  isInterleaved_complexFiltrationModule R _ _
    (ripsComplex_le_ripsComplex_add_of_dist_le fun i j ↦ by linarith [(abs_le.mp (h i j)).1])
    (ripsComplex_le_ripsComplex_add_of_dist_le fun i j ↦ by linarith [(abs_le.mp (h i j)).2]) p

/-- **Stability of the Rips module.** Moving every point by at most `δ` changes the Rips module by a
`δ`-interleaving. -/
theorem isInterleaved_ripsModule {x y : ι → E} {δ : ℝ≥0} (h : ∀ i, dist (x i) (y i) ≤ δ) (p : ℕ) :
    IsInterleaved (ripsModule R x p) (ripsModule R y p) δ :=
  isInterleaved_ripsModule_of_distortion_le R (fun i j ↦ by
    rw [← Real.dist_eq, two_mul]
    exact (dist_dist_dist_le _ _ _ _).trans (add_le_add (h i) (h j))) p

/-- **Stability of the Čech module.** Moving every point by at most `δ` changes the Čech module by a
`δ`-interleaving. -/
theorem isInterleaved_cechModule {x y : ι → E} {δ : ℝ≥0} (h : ∀ i, dist (x i) (y i) ≤ δ) (p : ℕ) :
    IsInterleaved (cechModule R x p) (cechModule R y p) δ :=
  isInterleaved_complexFiltrationModule R _ _ (cechComplex_le_cechComplex_add h)
    (cechComplex_le_cechComplex_add fun i ↦ (dist_comm _ _).trans_le (h i)) p

/-- If `Rips(r) ⊆ Čech(2 ^ δ r)` for every `r`, the Rips and Čech modules of a family of points are
`δ`-interleaved on the scale `t ↦ 2 ^ t`; the other inclusion `Čech(r) ⊆ Rips(r)` always holds. -/
theorem isInterleaved_ripsComplex_cechComplex_two_rpow_of_le (x : ι → E) (p : ℕ) {δ : ℝ≥0}
    (h : ∀ r, ripsComplex x r ≤ cechComplex x ((2 : ℝ) ^ (δ : ℝ) * r)) :
    IsInterleaved
      (complexFiltrationModule R (fun t : ℝ ↦ ripsComplex x ((2 : ℝ) ^ t))
        ((ripsComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p)
      (complexFiltrationModule R (fun t : ℝ ↦ cechComplex x ((2 : ℝ) ^ t))
        ((cechComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p) δ := by
  refine isInterleaved_complexFiltrationModule R _ _ (fun t ↦ ?_) (fun t ↦ ?_) p
  · rw [Real.rpow_add two_pos, mul_comm]
    exact h _
  · exact (cechComplex_le_ripsComplex_le x _).1.trans (ripsComplex_mono x
      (Real.rpow_le_rpow_of_exponent_le one_le_two (le_add_of_nonneg_right δ.coe_nonneg)))

/-- On the scale `t ↦ 2 ^ t` the Rips and Čech modules of a family of points in a pseudometric space
are `1`-interleaved, by the inclusions `Čech(r) ⊆ Rips(r) ⊆ Čech(2 r)`. -/
theorem isInterleaved_ripsComplex_cechComplex_two_rpow (x : ι → E) (p : ℕ) :
    IsInterleaved
      (complexFiltrationModule R (fun t : ℝ ↦ ripsComplex x ((2 : ℝ) ^ t))
        ((ripsComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p)
      (complexFiltrationModule R (fun t : ℝ ↦ cechComplex x ((2 : ℝ) ^ t))
        ((cechComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p) 1 :=
  isInterleaved_ripsComplex_cechComplex_two_rpow_of_le R x p fun r ↦ by
    rw [NNReal.coe_one, Real.rpow_one]
    exact (cechComplex_le_ripsComplex_le x r).2

/-- In a real inner product space the Rips and Čech modules are `1/2`-interleaved on the scale
`t ↦ 2 ^ t`, by the inclusion `Rips(r) ⊆ Čech(√2 r)`. -/
theorem isInterleaved_ripsComplex_cechComplex_two_rpow_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) (p : ℕ) :
    IsInterleaved
      (complexFiltrationModule R (fun t : ℝ ↦ ripsComplex x ((2 : ℝ) ^ t))
        ((ripsComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p)
      (complexFiltrationModule R (fun t : ℝ ↦ cechComplex x ((2 : ℝ) ^ t))
        ((cechComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p) (1 / 2) := by
  have h : (2 : ℝ) ^ ((1 / 2 : ℝ≥0) : ℝ) = √2 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  refine isInterleaved_ripsComplex_cechComplex_two_rpow_of_le R x p fun r ↦ ?_
  rw [h]
  exact ripsComplex_le_cechComplex_sqrt_two x r

/-- If `Rips(r) ⊆ Čech(c r)` and `c r ≤ t`, the Rips rank invariant at `(r, t)`
is at most the Čech rank invariant at `(c r, t)`. -/
theorem rankInv_ripsModule_le_rankInv_cechModule_of_le (x : ι → E) (p : ℕ) {c r t : ℝ}
    (h : ripsComplex x r ≤ cechComplex x (c * r)) (hct : c * r ≤ t) :
    rankInv (ripsModule R x p) r t ≤ rankInv (cechModule R x p) (c * r) t :=
  rankInv_complexFiltrationModule_le R _ _ h hct (cechComplex_le_ripsComplex_le x t).1 p

/-- If `Rips(t) ⊆ Čech(c t)` and `r ≤ t`, the Čech rank invariant at `(r, c t)`
is at most the Rips rank invariant at `(r, t)`. -/
theorem rankInv_cechModule_le_rankInv_ripsModule_of_le (x : ι → E) (p : ℕ) {c r t : ℝ}
    (h : ripsComplex x t ≤ cechComplex x (c * t)) (hrt : r ≤ t) :
    rankInv (cechModule R x p) r (c * t) ≤ rankInv (ripsModule R x p) r t :=
  rankInv_complexFiltrationModule_le R _ _ (cechComplex_le_ripsComplex_le x r).1 hrt h p

/-- If `2 r ≤ t`, the Rips rank invariant at `(r, t)`
is at most the Čech rank invariant at `(2 r, t)`. -/
theorem rankInv_ripsModule_le_rankInv_cechModule (x : ι → E) (p : ℕ) {r t : ℝ} (h : 2 * r ≤ t) :
    rankInv (ripsModule R x p) r t ≤ rankInv (cechModule R x p) (2 * r) t :=
  rankInv_ripsModule_le_rankInv_cechModule_of_le R x p (cechComplex_le_ripsComplex_le x r).2 h

/-- If `r ≤ t`, the Čech rank invariant at `(r, 2 t)`
is at most the Rips rank invariant at `(r, t)`. -/
theorem rankInv_cechModule_le_rankInv_ripsModule (x : ι → E) (p : ℕ) {r t : ℝ} (h : r ≤ t) :
    rankInv (cechModule R x p) r (2 * t) ≤ rankInv (ripsModule R x p) r t :=
  rankInv_cechModule_le_rankInv_ripsModule_of_le R x p (cechComplex_le_ripsComplex_le x t).2 h

/-- In a real inner product space, if `√2 r ≤ t`, the Rips rank invariant at `(r, t)`
is at most the Čech rank invariant at `(√2 r, t)`. -/
theorem rankInv_ripsModule_le_rankInv_cechModule_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) (p : ℕ) {r t : ℝ}
    (h : √2 * r ≤ t) :
    rankInv (ripsModule R x p) r t ≤ rankInv (cechModule R x p) (√2 * r) t :=
  rankInv_ripsModule_le_rankInv_cechModule_of_le R x p (ripsComplex_le_cechComplex_sqrt_two x r) h

/-- In a real inner product space, if `r ≤ t`, the Čech rank invariant at `(r, √2 t)`
is at most the Rips rank invariant at `(r, t)`. -/
theorem rankInv_cechModule_le_rankInv_ripsModule_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) (p : ℕ) {r t : ℝ} (h : r ≤ t) :
    rankInv (cechModule R x p) r (√2 * t) ≤ rankInv (ripsModule R x p) r t :=
  rankInv_cechModule_le_rankInv_ripsModule_of_le R x p (ripsComplex_le_cechComplex_sqrt_two x t) h

end RipsCech

end TauCeti
