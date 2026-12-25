/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Degree
public import TauCeti.Order.HarderNarasimhan.Shift
import TauCeti.Order.Monotone.Basic

/-!
# Shifted Harder–Narasimhan filtrations of vector bundles on curves

Let `X` be a proper normal integral curve over a field `k`, `E` a vector bundle of rank `n ≥ 1` on
`X`, and `T = (T₀ ≥ ⋯ ≥ T_{n-1})` a tuple in an ordered field, for instance the real numbers. It is
given as a sequence `T : ℕ → 𝕜` that is antitone on the first `n` indices; the other terms play no
role. A subquotient `F` occupying the ranks `a + 1, …, b` of a filtration of `E` has the shifted
slope

`deg F / (b - a) - (T_a + ⋯ + T_{b-1}) / (b - a)`,

which uses the consecutive block of `T` at these ranks. The bundle `E` is *`T`-semistable* if no
nonzero saturated subbundle, with the initial block of `T`, has larger shifted slope than `E`.

The **`T`-Harder–Narasimhan filtration** is the unique filtration `0 = E₀ ⊂ E₁ ⊂ ⋯ ⊂ E_s = E` by
saturated subbundles whose successive quotients are semistable for their consecutive blocks of `T`
and have strictly decreasing shifted slopes (`existsUnique_isShiftedHNFiltration`). It is trivial
exactly when `E` is `T`-semistable, and for constant `T` it is the ordinary Harder–Narasimhan
filtration. For other `T` it can differ from the ordinary one: `𝒪(1) ⊕ 𝒪(-1)` on the projective line
is not semistable, but it is `(1, -1)`-semistable.

A saturated subbundle is recorded by its generic fiber, a subspace of the generic fiber of `E`; see
`TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic`. The degree is supermodular on the lattice
of these subspaces (`FiniteLocallyFreeSheaf.degree_saturatedSubbundle_add_le`). The theorem then
follows from the lattice-theoretic
Harder–Narasimhan theorem for the shifted degree `deg E_A - (T₀ + ⋯ + T_{rank A - 1})`, once
semistability of an interval `[A, B]` is identified with semistability of the vector bundle
`E_B / E_A` (`semistable_shift_rankDegree_iff`).

A curve over `k` is Noetherian (`Scheme.IsCurveOver.isNoetherian`). The field `k` cannot be
recovered from `X`, so this is not found by instance search, and the statements below, which mention
saturated subbundles, take `[IsLocallyNoetherian X]` as an argument.

## Main declarations

* `FiniteLocallyFreeSheaf.shiftedSlope`: the slope of a vector bundle shifted by a sequence.
* `FiniteLocallyFreeSheaf.IsShiftedSemistable`: semistability for the shifted slope, invariant under
  isomorphisms (`FiniteLocallyFreeSheaf.isShiftedSemistable_congr`) and constant shifts
  (`FiniteLocallyFreeSheaf.isShiftedSemistable_const_iff`).
* `FiniteLocallyFreeSheaf.IsShiftedHNFiltration`: the shifted Harder–Narasimhan filtrations.
* `FiniteLocallyFreeSheaf.existsUnique_isShiftedHNFiltration`: existence and uniqueness.
* `FiniteLocallyFreeSheaf.shiftedHNFiltration`: the canonical filtration.
* `FiniteLocallyFreeSheaf.length_shiftedHNFiltration_eq_one_iff`: it is trivial exactly for
  semistable bundles.
* `FiniteLocallyFreeSheaf.isShiftedHNFiltration_const_iff`: constant shifts give the ordinary
  filtration.

## References

* P.-H. Chaudouard, *Sur le comptage des fibrés de Hitchin*, Astérisque 369 (2015), 223–284,
  §4.1, Théorème 4.1.2.
* H. Yu, *Comptage des systèmes locaux ℓ-adiques sur une courbe*, arXiv:1807.04659, §3.3.2.
* G. Harder and M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. 212 (1975), 215–248.
-/

public section

open CategoryTheory Finset Module
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {𝕜 : Type*} [Field 𝕜]

section ShiftedSlope

/-! ### Shifted slopes -/

variable [IrreducibleSpace X]

/-- The shifted slope `(deg E - (T₀ + ⋯ + T_{r-1})) / r` of a vector bundle `E` of rank `r`, for a
sequence `T`. It is `0` when `r = 0`. -/
def shiftedSlope (T : ℕ → 𝕜) (E : FiniteLocallyFreeSheaf X) : 𝕜 :=
  (degree k E - ∑ i ∈ range (E.rank (genericPoint X)), T i) / E.rank (genericPoint X)

/-- The defining formula of the shifted slope. -/
theorem shiftedSlope_def (T : ℕ → 𝕜) (E : FiniteLocallyFreeSheaf X) : shiftedSlope k T E =
    (degree k E - ∑ i ∈ range (E.rank (genericPoint X)), T i) / E.rank (genericPoint X) :=
  (rfl)

/-- Without a shift, the shifted slope is the slope `deg E / rank E`. -/
@[simp]
theorem shiftedSlope_zero (E : FiniteLocallyFreeSheaf X) :
    shiftedSlope k (0 : ℕ → 𝕜) E = degree k E / E.rank (genericPoint X) := by
  simp [shiftedSlope_def]

/-- Shifting by a constant `c` lowers the slope of a nonzero vector bundle by `c`. -/
theorem shiftedSlope_const [CharZero 𝕜] (c : 𝕜) {E : FiniteLocallyFreeSheaf X}
    (hE : E.rank (genericPoint X) ≠ 0) :
    shiftedSlope k (fun _ ↦ c) E = degree k E / E.rank (genericPoint X) - c := by
  rw [shiftedSlope_def, sum_const, card_range, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hE)]

/-- Isomorphic vector bundles have the same shifted slope. -/
theorem shiftedSlope_congr {E F : FiniteLocallyFreeSheaf X} (T : ℕ → 𝕜) (e : E.obj ≅ F.obj) :
    shiftedSlope k T E = shiftedSlope k T F := by
  rw [shiftedSlope_def, shiftedSlope_def, degree_congr k e, rank_eq_of_iso e]

/-- The shifted slope of `E` depends only on the first `rank E` terms of the sequence. -/
theorem shiftedSlope_congr_left {T T' : ℕ → 𝕜} {E : FiniteLocallyFreeSheaf X}
    (h : ∀ i < E.rank (genericPoint X), T i = T' i) : shiftedSlope k T E = shiftedSlope k T' E := by
  rw [shiftedSlope_def, shiftedSlope_def, sum_congr rfl fun i hi ↦ h i (mem_range.mp hi)]

end ShiftedSlope

variable [X.IsCurveOver k] [IsLocallyNoetherian X] [IsNormalScheme X]
  {E : FiniteLocallyFreeSheaf X} {A B : Submodule X.functionField ((genericFiber X).obj E).obj}
variable [LinearOrder 𝕜]

/-! ### Shifted semistability -/

/-- A vector bundle `E` of rank `n` on a normal curve is **`T`-semistable** if every nonzero
saturated subbundle `F`, of rank `r`, satisfies
`deg F / r - (T₀ + ⋯ + T_{r-1}) / r ≤ deg E / n - (T₀ + ⋯ + T_{n-1}) / n`. -/
def IsShiftedSemistable (T : ℕ → 𝕜) (E : FiniteLocallyFreeSheaf X) : Prop :=
  ∀ W : Submodule X.functionField ((genericFiber X).obj E).obj, W ≠ ⊥ →
    shiftedSlope k T (E.saturatedSubbundle W
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le) ≤ shiftedSlope k T E

/-- `T`-semistability compares the shifted slope of `E` with those of its nonzero saturated
subbundles. -/
theorem isShiftedSemistable_iff {T : ℕ → 𝕜} {E : FiniteLocallyFreeSheaf X}
    (hX : topologicalKrullDim X ≤ 1) : IsShiftedSemistable k T E ↔
      ∀ W : Submodule X.functionField ((genericFiber X).obj E).obj, W ≠ ⊥ →
        shiftedSlope k T (E.saturatedSubbundle W hX) ≤ shiftedSlope k T E :=
  Iff.rfl

/-- Shifted semistability of `E` depends only on the first `rank E` terms of the sequence. -/
theorem isShiftedSemistable_congr_left {E : FiniteLocallyFreeSheaf X} {T T' : ℕ → 𝕜}
    (h : ∀ i < E.rank (genericPoint X), T i = T' i) :
    IsShiftedSemistable k T E ↔ IsShiftedSemistable k T' E := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  rw [isShiftedSemistable_iff k hX, isShiftedSemistable_iff k hX, shiftedSlope_congr_left k h]
  refine forall₂_congr fun W _ ↦ ?_
  rw [shiftedSlope_congr_left k (T := T) (T' := T') fun i hi ↦ h i (hi.trans_le ?_)]
  rw [rank_saturatedSubbundle, ← finrank_genericFiber]
  exact Submodule.finrank_le W

/-- Isomorphic vector bundles are `T`-semistable for the same sequences `T`. -/
theorem isShiftedSemistable_congr {E F : FiniteLocallyFreeSheaf X} (T : ℕ → 𝕜)
    (e : E.obj ≅ F.obj) : IsShiftedSemistable k T E ↔ IsShiftedSemistable k T F := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  suffices key : ∀ {E F : FiniteLocallyFreeSheaf X}, (E.obj ≅ F.obj) →
      IsShiftedSemistable k T E → IsShiftedSemistable k T F from ⟨key e, key e.symm⟩
  intro E F e hE
  rw [isShiftedSemistable_iff k hX] at hE ⊢
  intro V hV
  let f : E ⟶ F := ObjectProperty.homMk e.hom
  have : IsIso f.hom := by
    rw [ObjectProperty.homMk_hom]
    infer_instance
  -- The subspace `V` is the image of a subspace `W` of the generic fiber of `E`.
  obtain ⟨W, rfl⟩ := Submodule.map_surjective_of_surjective (genericFiber_map_surjective f) V
  have : Mono (E.saturatedSubbundleι W hX ≫ f).hom := by
    rw [ObjectProperty.FullSubcategory.comp_hom]
    infer_instance
  rw [← shiftedSlope_congr k T (isoSaturatedSubbundle hX _
    (affineRange_saturatedSubbundleι_comp W hX f)), ← shiftedSlope_congr k T e]
  exact hE W fun hW ↦ hV (by rw [hW, Submodule.map_bot])

variable [IsStrictOrderedRing 𝕜]

/-- **Constant shifts do not change semistability**: for a constant sequence `T`-semistability is
semistability for the slope `deg / rank`, that is for the shift `0`. -/
@[simp]
theorem isShiftedSemistable_const_iff {c : 𝕜} {E : FiniteLocallyFreeSheaf X} :
    IsShiftedSemistable k (fun _ ↦ c) E ↔ IsShiftedSemistable k (0 : ℕ → 𝕜) E := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  rw [isShiftedSemistable_iff k hX, isShiftedSemistable_iff k hX]
  refine forall₂_congr fun W hW ↦ ?_
  have hW' : finrank X.functionField W ≠ 0 := Submodule.finrank_eq_zero.not.mpr hW
  have hE : E.rank (genericPoint X) ≠ 0 := by
    rw [← finrank_genericFiber]
    exact ((Nat.pos_of_ne_zero hW').trans_le (Submodule.finrank_le W)).ne'
  rw [shiftedSlope_const k c hE, shiftedSlope_const k c (by rwa [rank_saturatedSubbundle]),
    shiftedSlope_zero, shiftedSlope_zero, sub_le_sub_iff_right]

/-- The shifted slope of an interval `A ≤ B` of saturated subbundles is the shifted slope of the
subquotient `E_B / E_A` for the consecutive block of `T` starting at the rank of `E_A`. -/
theorem slope_shift_rankDegree {T : ℕ → 𝕜} (hT : Antitone T) (hX : topologicalKrullDim X ≤ 1)
    (h : A ≤ B) : ((E.rankDegree k 𝕜).shift T hT).slope A B =
      shiftedSlope k (fun j ↦ T (finrank X.functionField A + j)) (E.subquotient hX A B) := by
  have hr : finrank X.functionField A ≤ finrank X.functionField B := Submodule.finrank_mono h
  simp only [RankDegree.slope_shift h, RankDegree.slope_def, shiftedSlope_def,
    rank_subquotient _ _ h, degree_subquotient _ _ _ h, degree_rankDegree, rank_rankDegree,
    sum_Ico_eq_sum_range]
  push_cast [hr]
  ring

/-! ### Semistable subquotients -/

/-- **Semistable steps are semistable subquotients.** For `A ≤ B`, the interval `[A, B]` is
semistable for the degree shifted by `T` exactly when the subquotient `E_B / E_A` is semistable for
the consecutive block of `T` starting at the rank of `E_A`. -/
theorem semistable_shift_rankDegree_iff {T : ℕ → 𝕜} (hT : Antitone T)
    (hX : topologicalKrullDim X ≤ 1) (h : A ≤ B) :
    ((E.rankDegree k 𝕜).shift T hT).Semistable A B ↔
      IsShiftedSemistable k (fun j ↦ T (finrank X.functionField A + j)) (E.subquotient hX A B) := by
  rw [isShiftedSemistable_iff k hX, RankDegree.semistable_iff]
  -- A subspace `W` of the generic fiber of the subquotient corresponds to `C ∈ [A, B]`.
  have key (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
      shiftedSlope k (fun j ↦ T (finrank X.functionField A + j))
          ((E.subquotient hX A B).saturatedSubbundle W hX) =
        ((E.rankDegree k 𝕜).shift T hT).slope A (E.subquotientComap hX W) := by
    rw [slope_shift_rankDegree k hT hX (E.le_subquotientComap hX h W)]
    exact (shiftedSlope_congr k _ (E.subquotientSaturatedIso hX W)).symm
  have hlt (W : Submodule X.functionField ((genericFiber X).obj (E.subquotient hX A B)).obj) :
      A < E.subquotientComap hX W ↔ W ≠ ⊥ := by
    have hdim := E.finrank_subquotientComap hX h W
    rw [← Submodule.one_le_finrank_iff]
    refine ⟨fun hA ↦ ?_, fun hW ↦ (E.le_subquotientComap hX h W).lt_of_ne fun hA ↦ ?_⟩
    · have := Submodule.finrank_lt_finrank_of_lt hA
      omega
    · rw [← hA] at hdim
      omega
  rw [← slope_shift_rankDegree k hT hX h]
  refine ⟨fun hs W hW ↦ ?_, fun hs C hAC hCB ↦ ?_⟩
  · rw [key]
    exact hs _ ((hlt W).mpr hW) (E.subquotientComap_le hX W)
  · obtain ⟨W, rfl⟩ := E.exists_subquotientComap_eq hX h hAC.le hCB
    rw [← key]
    exact hs W ((hlt W).mp hAC)

/-- The bundle `E` is `T`-semistable exactly when the interval from the zero subbundle to `E` is
semistable for the shifted degree. -/
theorem semistable_shift_rankDegree_bot_top_iff {T : ℕ → 𝕜} (hT : Antitone T) :
    ((E.rankDegree k 𝕜).shift T hT).Semistable ⊥ ⊤ ↔ IsShiftedSemistable k T E := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  have key (W : Submodule X.functionField ((genericFiber X).obj E).obj) :
      ((E.rankDegree k 𝕜).shift T hT).slope ⊥ W = shiftedSlope k T (E.saturatedSubbundle W hX) := by
    simp [RankDegree.slope_def, shiftedSlope_def]
  have htop : ((E.rankDegree k 𝕜).shift T hT).slope ⊥ ⊤ = shiftedSlope k T E := by
    rw [key, shiftedSlope_def, shiftedSlope_def, degree_saturatedSubbundle_top,
      rank_saturatedSubbundle, finrank_top, finrank_genericFiber]
  simp only [RankDegree.semistable_iff, isShiftedSemistable_iff k hX, htop, le_top,
    forall_const, bot_lt_iff_ne_bot]
  simp only [key]

/-! ### The shifted Harder–Narasimhan filtration -/

/-- A **`T`-Harder–Narasimhan filtration** of a vector bundle `E` on a normal curve: a filtration
`0 = E₀ ⊂ E₁ ⊂ ⋯ ⊂ E_s = E` by saturated subbundles, of ranks `r_i`, recorded by their generic
fibers, such that every quotient `E_{i+1} / E_i` is semistable for the consecutive block
`(T_{r_i}, …, T_{r_{i+1} - 1})` of `T`, and the shifted slopes of the quotients for these blocks
strictly decrease. -/
structure IsShiftedHNFiltration (T : ℕ → 𝕜) (E : FiniteLocallyFreeSheaf X)
    (p : LTSeries (Submodule X.functionField ((genericFiber X).obj E).obj)) : Prop where
  /-- The filtration starts at zero. -/
  head_eq_bot : p.head = ⊥
  /-- The filtration ends at `E`. -/
  last_eq_top : p.last = ⊤
  /-- The successive quotients are semistable for the consecutive blocks of `T`. -/
  isShiftedSemistable (i : Fin p.length) :
    IsShiftedSemistable k (fun j ↦ T (finrank X.functionField (p i.castSucc) + j))
      (E.subquotient (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le (p i.castSucc) (p i.succ))
  /-- The shifted slopes of the successive quotients strictly decrease. -/
  strictAnti_shiftedSlope : StrictAnti fun i : Fin p.length ↦
    shiftedSlope k (fun j ↦ T (finrank X.functionField (p i.castSucc) + j))
      (E.subquotient (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le (p i.castSucc) (p i.succ))

variable {p : LTSeries (Submodule X.functionField ((genericFiber X).obj E).obj)}

/-- For an antitone sequence `T`, the `T`-Harder–Narasimhan filtrations of `E` are the
Harder–Narasimhan series from `⊥` to `⊤` of the degree shifted by `T`. -/
theorem isShiftedHNFiltration_iff_isHNSeries {T : ℕ → 𝕜} (hT : Antitone T) :
    IsShiftedHNFiltration k T E p ↔
      p.head = ⊥ ∧ p.last = ⊤ ∧ ((E.rankDegree k 𝕜).shift T hT).IsHNSeries p := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  refine ⟨fun h ↦ ⟨h.head_eq_bot, h.last_eq_top, ⟨fun i ↦ ?_, ?_⟩⟩,
    fun ⟨h₀, h₁, h⟩ ↦ ⟨h₀, h₁, fun i ↦ ?_, ?_⟩⟩
  · exact (semistable_shift_rankDegree_iff k hT hX (p.strictMono i.castSucc_lt_succ).le).mpr
      (h.isShiftedSemistable i)
  · simpa only [slope_shift_rankDegree k hT hX (p.strictMono (Fin.castSucc_lt_succ)).le] using
      h.strictAnti_shiftedSlope
  · exact (semistable_shift_rankDegree_iff k hT hX (p.strictMono i.castSucc_lt_succ).le).mp
      (h.semistable i)
  · simpa only [slope_shift_rankDegree k hT hX (p.strictMono (Fin.castSucc_lt_succ)).le] using
      h.strictAnti_slope

omit [IsStrictOrderedRing 𝕜] in
/-- The `T`-Harder–Narasimhan filtrations of `E` depend only on the first `rank E` terms of `T`. -/
theorem isShiftedHNFiltration_congr_left {T T' : ℕ → 𝕜}
    (h : ∀ i < E.rank (genericPoint X), T i = T' i) :
    IsShiftedHNFiltration k T E p ↔ IsShiftedHNFiltration k T' E p := by
  have hX := (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := X) k).le
  -- The blocks of the two sequences used on each step agree.
  have hstep (i : Fin p.length) (j : ℕ) (hj : j < (E.subquotient hX
      (p i.castSucc) (p i.succ)).rank (genericPoint X)) :
      T (finrank X.functionField (p i.castSucc) + j) =
        T' (finrank X.functionField (p i.castSucc) + j) := by
    have hle := Submodule.finrank_le (p i.succ)
    rw [finrank_genericFiber] at hle
    rw [rank_subquotient _ _ (p.strictMono i.castSucc_lt_succ).le] at hj
    exact h _ (by omega)
  have hslope := funext fun i ↦ shiftedSlope_congr_left k (hstep i)
  constructor <;> rintro ⟨h₀, h₁, h₂, h₃⟩
  · exact ⟨h₀, h₁, fun i ↦ (isShiftedSemistable_congr_left k (hstep i)).mp (h₂ i), hslope ▸ h₃⟩
  · exact ⟨h₀, h₁, fun i ↦ (isShiftedSemistable_congr_left k (hstep i)).mpr (h₂ i), hslope ▸ h₃⟩

/-- **Existence and uniqueness of the shifted Harder–Narasimhan filtration** (Chaudouard, Théorème
4.1.2). Let `E` be a vector bundle of rank `n` on a proper normal integral curve over `k`, and let
`T₀ ≥ ⋯ ≥ T_{n-1}`. Then `E` has a unique filtration by saturated subbundles whose successive
quotients are semistable for the consecutive blocks of `T`, with strictly decreasing shifted
slopes. -/
theorem existsUnique_isShiftedHNFiltration {T : ℕ → 𝕜}
    (hT : AntitoneOn T (Set.Iio (E.rank (genericPoint X)))) :
    ∃! p, IsShiftedHNFiltration k T E p := by
  obtain ⟨T', hT', h⟩ := hT.exists_antitone_eqOn_Iio
  simp only [isShiftedHNFiltration_congr_left k fun _ hi ↦ h hi,
    isShiftedHNFiltration_iff_isHNSeries k hT']
  exact ((E.rankDegree k 𝕜).shift T' hT').existsUnique_isHNSeries bot_le

/-- The `T`-Harder–Narasimhan filtration of a vector bundle `E` of rank `n` on a normal curve, for
`T₀ ≥ ⋯ ≥ T_{n-1}`. -/
def shiftedHNFiltration (E : FiniteLocallyFreeSheaf X) {T : ℕ → 𝕜}
    (hT : AntitoneOn T (Set.Iio (E.rank (genericPoint X)))) :
    LTSeries (Submodule X.functionField ((genericFiber X).obj E).obj) :=
  (existsUnique_isShiftedHNFiltration k hT).choose

/-- The canonical filtration is a `T`-Harder–Narasimhan filtration. -/
theorem isShiftedHNFiltration_shiftedHNFiltration {T : ℕ → 𝕜}
    (hT : AntitoneOn T (Set.Iio (E.rank (genericPoint X)))) :
    IsShiftedHNFiltration k T E (shiftedHNFiltration k E hT) :=
  (existsUnique_isShiftedHNFiltration k hT).choose_spec.1

/-- Every `T`-Harder–Narasimhan filtration of `E` is the canonical one. -/
theorem IsShiftedHNFiltration.eq_shiftedHNFiltration {T : ℕ → 𝕜}
    (hp : IsShiftedHNFiltration k T E p) (hT : AntitoneOn T (Set.Iio (E.rank (genericPoint X)))) :
    p = shiftedHNFiltration k E hT :=
  (existsUnique_isShiftedHNFiltration k hT).choose_spec.2 p hp

/-- **The shifted filtration is trivial exactly for semistable bundles**: for `E` nonzero, its
`T`-Harder–Narasimhan filtration is `0 ⊂ E` if and only if `E` is `T`-semistable. -/
theorem length_shiftedHNFiltration_eq_one_iff {T : ℕ → 𝕜}
    (hT : AntitoneOn T (Set.Iio (E.rank (genericPoint X)))) (hE : E.rank (genericPoint X) ≠ 0) :
    (shiftedHNFiltration k E hT).length = 1 ↔ IsShiftedSemistable k T E := by
  obtain ⟨T', hT', h⟩ := hT.exists_antitone_eqOn_Iio
  obtain ⟨h₀, h₁, hp⟩ := (isShiftedHNFiltration_iff_isHNSeries k hT').mp
    ((isShiftedHNFiltration_congr_left k fun _ hi ↦ h hi).mp
      (isShiftedHNFiltration_shiftedHNFiltration k hT))
  have : Nontrivial ((genericFiber X).obj E).obj :=
    Module.nontrivial_of_finrank_pos (R := X.functionField)
      (by rw [finrank_genericFiber]; exact Nat.pos_of_ne_zero hE)
  rw [isShiftedSemistable_congr_left k fun _ hi ↦ h hi,
    ← semistable_shift_rankDegree_bot_top_iff k hT', ← h₀, ← h₁]
  exact hp.length_eq_one_iff (by rw [h₀, h₁]; exact bot_lt_top)

/-- **Constant shifts give the ordinary Harder–Narasimhan filtration**: for a constant sequence the
shifted filtrations are those for the slope `deg / rank`, that is for the shift `0`. -/
@[simp]
theorem isShiftedHNFiltration_const_iff {c : 𝕜} :
    IsShiftedHNFiltration k (fun _ ↦ c) E p ↔ IsShiftedHNFiltration k (0 : ℕ → 𝕜) E p := by
  rw [isShiftedHNFiltration_iff_isHNSeries k antitone_const,
    isShiftedHNFiltration_iff_isHNSeries k (T := (0 : ℕ → 𝕜)) (antitone_const (c := (0 : 𝕜))),
    RankDegree.isHNSeries_shift_const_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (RankDegree.isHNSeries_shift_const_iff (c := (0 : 𝕜))).symm

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
