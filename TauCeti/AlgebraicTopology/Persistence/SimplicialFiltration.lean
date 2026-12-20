/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Sublevel
public import TauCeti.AlgebraicTopology.SimplicialComplex.CechRips.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.AlgebraicTopology.SimplicialComplex.CechRips.Jung

/-!
# Persistent homology of simplicial filtrations

A filtration of simplicial complexes on a vertex type `ι` is a monotone family `t ↦ L t` of
precomplexes (complexes in which not every element of `ι` has to be a vertex). Its persistent
homology is computed inside one space, the realization of the full simplex `⊤` on `ι`: the points
lying in a face of `L t` form a closed subset `facePoints (L t)`, the realization of `L t`, these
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

* `TauCeti.facePoints L`: the points of the realization of the full simplex in a face of `L`.
* `TauCeti.complexFiltrationModule R L hL p`: the degree-`p` persistent homology of a monotone
  family `L` of precomplexes.
* `TauCeti.IsMonotoneOn K f`, `TauCeti.sublevelComplex K f hf t`,
  `TauCeti.simplicialModule R K f hf p`: monotone functions on the faces of `K`, their sublevel
  complexes and the persistent homology of these.
* `TauCeti.ripsModule R x p`, `TauCeti.cechModule R x p`: the persistent homology of the
  Vietoris–Rips and Čech complexes of a family `x` of points.

## Main results

* `TauCeti.mem_facePoints_iff_exists_convexHull`, `TauCeti.isClosed_facePoints`,
  `TauCeti.facePoints_subset_facePoints_iff`, `TauCeti.realizationHomeomorphFacePoints`: the set
  `facePoints L` is the union of the closed simplices of the faces of `L`, it is closed, it
  determines `L`, and for a complex `K` it is homeomorphic to the realization of `K`.
* `TauCeti.isInterleaved_complexFiltrationModule`, `TauCeti.rankInv_complexFiltrationModule_le`:
  interleaved families have interleaved modules, and the comparison of rank invariants.
* `TauCeti.isInterleaved_simplicialModule`, `TauCeti.isInterleaved_ripsModule`,
  `TauCeti.isInterleaved_cechModule`: stability under a change of the function or of the points by
  at most `δ`.
* `TauCeti.isInterleaved_ripsComplex_cechComplex_two_rpow`,
  `TauCeti.isInterleaved_ripsComplex_cechComplex_two_rpow_of_innerProductSpace`,
  `TauCeti.rankInv_ripsModule_le_rankInv_cechModule`,
  `TauCeti.rankInv_cechModule_le_rankInv_ripsModule`: comparison of the Rips and Čech modules.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.AbstractSimplicialComplex
open scoped NNReal

namespace TauCeti

/-! ### The points of a subcomplex of the full simplex -/

section FacePoints

variable {ι : Type*} {L L' : PreAbstractSimplicialComplex ι}

/-- The points of the realization of the full simplex on `ι` lying in a face of `L`: those whose
barycentric coordinates are supported on a face of `L`. It is the realization of `L` inside that
of the full simplex. -/
def facePoints (L : PreAbstractSimplicialComplex ι) :
    Set (Realization (⊤ : AbstractSimplicialComplex ι)) :=
  {x | x.val.support ∈ L}

@[simp]
theorem mem_facePoints {x : Realization (⊤ : AbstractSimplicialComplex ι)} :
    x ∈ facePoints L ↔ x.val.support ∈ L :=
  Iff.rfl

/-- A point lies in `facePoints L` exactly when it lies in the closed simplex, the convex hull of
the vertices, of some face of `L`. -/
theorem mem_facePoints_iff_exists_convexHull
    {x : Realization (⊤ : AbstractSimplicialComplex ι)} :
    x ∈ facePoints L ↔
      ∃ σ ∈ L, x.val ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (σ : Set ι)) := by
  classical
  have hx := support_mem _ x
  obtain ⟨τ, -, hτ⟩ := mem_realization_iff.1 x.property
  rw [Finset.coe_image, mem_standardSimplex_iff] at hτ
  refine ⟨fun h ↦ ⟨_, h, mem_standardSimplex_iff.2 ⟨hτ.1, hτ.2.1, subset_rfl⟩⟩, ?_⟩
  rintro ⟨σ, hσ, h⟩
  exact L.isRelLowerSet_faces.mem_of_le hσ (mem_standardSimplex_iff.1 h).2.2
    ((⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces.prop_of_mem hx)

/-- The set of points of `L` determines `L`, and is monotone in it. -/
@[simp]
theorem facePoints_subset_facePoints_iff : facePoints L ⊆ facePoints L' ↔ L ≤ L' := by
  refine ⟨fun h σ hσ ↦ ?_, fun h x hx ↦ h hx⟩
  -- the barycenter of `σ` is supported on `σ`
  obtain ⟨x, hx⟩ := exists_support_eq (K := (⊤ : AbstractSimplicialComplex ι)) (σ := σ)
    (L.isRelLowerSet_faces.prop_of_mem hσ)
  have hxL : x ∈ facePoints L := mem_facePoints.2 (hx.symm ▸ hσ)
  exact hx ▸ mem_facePoints.1 (h hxL)

theorem facePoints_mono : Monotone (facePoints (ι := ι)) :=
  fun _ _ ↦ facePoints_subset_facePoints_iff.2

@[simp]
theorem facePoints_bot : facePoints (⊥ : PreAbstractSimplicialComplex ι) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ hx

theorem isClosed_facePoints (L : PreAbstractSimplicialComplex ι) : IsClosed (facePoints L) :=
  isClosed_setOf_support_mem L

/-- The realization of a complex `K` on `ι` is homeomorphic to the set of points of `K` in the
realization of the full simplex, with the same barycentric coordinates. -/
def realizationHomeomorphFacePoints [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    Realization K ≃ₜ facePoints K.toPreAbstractSimplicialComplex :=
  K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph (Function.Embedding.refl ι)
    (by rw [Function.Embedding.coe_refl]; exact PreAbstractSimplicialComplex.map_id) rfl
    (PreAbstractSimplicialComplex.le_top _)

@[simp]
theorem realizationHomeomorphFacePoints_val [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (x : Realization K) : (realizationHomeomorphFacePoints K x).val.val = x.val := by
  rw [realizationHomeomorphFacePoints]
  exact (PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val ..).trans
    Finsupp.mapDomain_id

end FacePoints

variable (R : Type) [Ring R] {ι : Type}

/-! ### Monotone families of complexes -/

section Family

variable {L L' : ℝ → PreAbstractSimplicialComplex ι}

/-- The persistent homology of a monotone family `L` of precomplexes on `ι`: the module
`t ↦ H_p(facePoints (L t); R)` of the realizations of the `L t` inside the realization of the full
simplex, with the maps induced by the inclusions. -/
def complexFiltrationModule (L : ℝ → PreAbstractSimplicialComplex ι) (hL : Monotone L) (p : ℕ) :
    PersistenceModule R :=
  setFiltrationModule R (fun t ↦ facePoints (L t)) (facePoints_mono.comp hL) p

theorem complexFiltrationModule_def (hL : Monotone L) (p : ℕ) :
    complexFiltrationModule R L hL p =
      setFiltrationModule R (fun t ↦ facePoints (L t)) (facePoints_mono.comp hL) p :=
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

/-- If `L s ≤ L' s'` and `L' t' ≤ L t` with `s' ≤ t'`, the rank of the structure map of the module
of `L` from `s` to `t` is at most that of the module of `L'` from `s'` to `t'`. -/
theorem rankInv_complexFiltrationModule_le (hL : Monotone L) (hL' : Monotone L') {s s' t t' : ℝ}
    (hs : L s ≤ L' s') (hst : s' ≤ t') (ht : L' t' ≤ L t) (p : ℕ) :
    rankInv (complexFiltrationModule R L hL p) s t ≤
      rankInv (complexFiltrationModule R L' hL' p) s' t' :=
  rankInv_setFiltrationModule_le R _ _ (facePoints_mono hs) hst (facePoints_mono ht) p

end Family

/-! ### Sublevel complexes of a monotone function on the faces -/

section Sublevel

/-- A function on the faces of `K` is monotone if its value on a face is at most its value on every
coface in `K` (Dey–Wang, Def 3.1, p. 64, simplex-wise monotone functions). -/
def IsMonotoneOn {ι : Type*} (K : PreAbstractSimplicialComplex ι) (f : Finset ι → ℝ) : Prop :=
  ∀ σ ∈ K, ∀ τ : Finset ι, τ.Nonempty → τ ⊆ σ → f τ ≤ f σ

theorem isMonotoneOn_iff {ι : Type*} {K : PreAbstractSimplicialComplex ι} {f : Finset ι → ℝ} :
    IsMonotoneOn K f ↔ ∀ σ ∈ K, ∀ τ : Finset ι, τ.Nonempty → τ ⊆ σ → f τ ≤ f σ :=
  Iff.rfl

/-- The sublevel complex `{σ ∈ K | f σ ≤ t}` of a monotone function `f` on the faces of `K`. -/
def sublevelComplex {ι : Type*} (K : PreAbstractSimplicialComplex ι) (f : Finset ι → ℝ)
    (hf : IsMonotoneOn K f) (t : ℝ) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ f σ ≤ t}
  isRelLowerSet_faces := fun σ hσ ↦
    ⟨K.isRelLowerSet_faces.prop_of_mem hσ.1, fun τ hτσ hτ ↦
      ⟨K.isRelLowerSet_faces.mem_of_le hσ.1 hτσ hτ, (hf σ hσ.1 τ hτ hτσ).trans hσ.2⟩⟩

@[simp]
theorem mem_sublevelComplex {ι : Type*} {K : PreAbstractSimplicialComplex ι} {f : Finset ι → ℝ}
    {hf : IsMonotoneOn K f} {t : ℝ} {σ : Finset ι} :
    σ ∈ sublevelComplex K f hf t ↔ σ ∈ K ∧ f σ ≤ t :=
  Iff.rfl

theorem sublevelComplex_mono {ι : Type*} {K : PreAbstractSimplicialComplex ι} {f : Finset ι → ℝ}
    (hf : IsMonotoneOn K f) : Monotone (sublevelComplex K f hf) :=
  fun _ _ h _ hσ ↦ ⟨hσ.1, hσ.2.trans h⟩

/-- If `|f σ - g σ| ≤ δ` on the faces of `K`, the sublevel complex of `f` at `t` is contained in
that of `g` at `t + δ`. -/
theorem sublevelComplex_le_add {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {f g : Finset ι → ℝ} (hf : IsMonotoneOn K f) (hg : IsMonotoneOn K g) {δ : ℝ}
    (h : ∀ σ ∈ K, |f σ - g σ| ≤ δ) (t : ℝ) :
    sublevelComplex K f hf t ≤ sublevelComplex K g hg (t + δ) := fun σ ⟨hσ, ht⟩ ↦
  ⟨hσ, by linarith [(abs_le.1 (h σ hσ)).1]⟩

/-- The persistent homology of the sublevel complexes of a monotone function `f` on the faces of
`K` (Dey–Wang, Def 3.3, p. 67). -/
def simplicialModule (K : PreAbstractSimplicialComplex ι) (f : Finset ι → ℝ)
    (hf : IsMonotoneOn K f) (p : ℕ) : PersistenceModule R :=
  complexFiltrationModule R (sublevelComplex K f hf) (sublevelComplex_mono hf) p

variable {K : PreAbstractSimplicialComplex ι} {f g : Finset ι → ℝ}

theorem simplicialModule_def (hf : IsMonotoneOn K f) (p : ℕ) :
    simplicialModule R K f hf p =
      complexFiltrationModule R (sublevelComplex K f hf) (sublevelComplex_mono hf) p :=
  (rfl)

/-- Below the values of `f` on the faces of `K` the sublevel complex has no faces, and the
homology vanishes. -/
theorem isZero_simplicialModule_obj (hf : IsMonotoneOn K f) (p : ℕ) {t : ℝ}
    (ht : ∀ σ ∈ K, t < f σ) : IsZero ((simplicialModule R K f hf p).obj t) :=
  isZero_complexFiltrationModule_obj R _ p <|
    eq_bot_iff.2 fun σ hσ ↦ ((ht σ hσ.1).not_ge hσ.2).elim

/-- **Stability of simplicial filtrations.** Monotone functions that differ by at most `δ` on every
face of `K` have `δ`-interleaved modules in every degree. -/
theorem isInterleaved_simplicialModule (hf : IsMonotoneOn K f) (hg : IsMonotoneOn K g) {δ : ℝ≥0}
    (h : ∀ σ ∈ K, |f σ - g σ| ≤ δ) (p : ℕ) :
    IsInterleaved (simplicialModule R K f hf p) (simplicialModule R K g hg p) δ :=
  isInterleaved_complexFiltrationModule R _ _ (sublevelComplex_le_add hf hg h)
    (sublevelComplex_le_add hg hf fun σ hσ ↦ (abs_sub_comm _ _).trans_le (h σ hσ)) p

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

/-- **Stability of the Rips module.** Moving every point by at most `δ` changes the Rips module by a
`δ`-interleaving. -/
theorem isInterleaved_ripsModule {x y : ι → E} {δ : ℝ≥0} (h : ∀ i, dist (x i) (y i) ≤ δ) (p : ℕ) :
    IsInterleaved (ripsModule R x p) (ripsModule R y p) δ :=
  isInterleaved_complexFiltrationModule R _ _ (ripsComplex_le_ripsComplex_add h)
    (ripsComplex_le_ripsComplex_add fun i ↦ (dist_comm _ _).trans_le (h i)) p

/-- **Stability of the Čech module.** Moving every point by at most `δ` changes the Čech module by a
`δ`-interleaving. -/
theorem isInterleaved_cechModule {x y : ι → E} {δ : ℝ≥0} (h : ∀ i, dist (x i) (y i) ≤ δ) (p : ℕ) :
    IsInterleaved (cechModule R x p) (cechModule R y p) δ :=
  isInterleaved_complexFiltrationModule R _ _ (cechComplex_le_cechComplex_add h)
    (cechComplex_le_cechComplex_add fun i ↦ (dist_comm _ _).trans_le (h i)) p

/-- On the scale `t ↦ 2 ^ t` the Rips and Čech modules of a family of points in a pseudometric space
are `1`-interleaved, by the inclusions `Čech(r) ⊆ Rips(r) ⊆ Čech(2 r)`. -/
theorem isInterleaved_ripsComplex_cechComplex_two_rpow (x : ι → E) (p : ℕ) :
    IsInterleaved
      (complexFiltrationModule R (fun t : ℝ ↦ ripsComplex x ((2 : ℝ) ^ t))
        ((ripsComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p)
      (complexFiltrationModule R (fun t : ℝ ↦ cechComplex x ((2 : ℝ) ^ t))
        ((cechComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p) 1 := by
  refine isInterleaved_complexFiltrationModule R _ _ (fun t ↦ ?_) (fun t ↦ ?_) p
  · rw [NNReal.coe_one, Real.rpow_add_one two_ne_zero, mul_comm]
    exact (cechComplex_le_ripsComplex_le x _).2
  · exact (cechComplex_le_ripsComplex_le x _).1.trans
      (ripsComplex_mono x (Real.rpow_le_rpow_of_exponent_le one_le_two (by simp)))

/-- In a real inner product space the Rips and Čech modules are `1/2`-interleaved on the scale
`t ↦ 2 ^ t`, by the inclusion `Rips(r) ⊆ Čech(√2 r)`. -/
theorem isInterleaved_ripsComplex_cechComplex_two_rpow_of_innerProductSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) (p : ℕ) :
    IsInterleaved
      (complexFiltrationModule R (fun t : ℝ ↦ ripsComplex x ((2 : ℝ) ^ t))
        ((ripsComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p)
      (complexFiltrationModule R (fun t : ℝ ↦ cechComplex x ((2 : ℝ) ^ t))
        ((cechComplex_mono x).comp (Real.monotone_rpow_of_base_ge_one one_le_two)) p) (1 / 2) := by
  refine isInterleaved_complexFiltrationModule R _ _ (fun t ↦ ?_) (fun t ↦ ?_) p
  · have h : (2 : ℝ) ^ (t + ((1 / 2 : ℝ≥0) : ℝ)) = √2 * 2 ^ t := by
      rw [Real.rpow_add two_pos, Real.sqrt_eq_rpow, mul_comm]
      norm_num
    rw [h]
    exact ripsComplex_le_cechComplex_sqrt_two x _
  · exact (cechComplex_le_ripsComplex_le x _).1.trans
      (ripsComplex_mono x (Real.rpow_le_rpow_of_exponent_le one_le_two (by simp)))

/-- A class of the Rips module that persists from `r` to `t ≥ 2 r` is seen by the Čech module from
`2 r` to `t`: the rank invariants satisfy `rank Rips (r, t) ≤ rank Čech (2 r, t)`. -/
theorem rankInv_ripsModule_le_rankInv_cechModule (x : ι → E) (p : ℕ) {r t : ℝ} (h : 2 * r ≤ t) :
    rankInv (ripsModule R x p) r t ≤ rankInv (cechModule R x p) (2 * r) t :=
  rankInv_complexFiltrationModule_le R _ _ (cechComplex_le_ripsComplex_le x r).2 h
    (cechComplex_le_ripsComplex_le x t).1 p

/-- A class of the Čech module that persists from `r` to `2 t`, where `r ≤ t`, is seen by the Rips
module from `r` to `t`: the rank invariants satisfy `rank Čech (r, 2 t) ≤ rank Rips (r, t)`. -/
theorem rankInv_cechModule_le_rankInv_ripsModule (x : ι → E) (p : ℕ) {r t : ℝ} (h : r ≤ t) :
    rankInv (cechModule R x p) r (2 * t) ≤ rankInv (ripsModule R x p) r t :=
  rankInv_complexFiltrationModule_le R _ _ (cechComplex_le_ripsComplex_le x r).1 h
    (cechComplex_le_ripsComplex_le x t).2 p

end RipsCech

end TauCeti
