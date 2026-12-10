/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Word
public import TauCeti.Geometry.ScatteringDiagram.Path.Realization

/-!
# Crossing words of sampled polygonal paths

Sampling an admissible polygonal path at allowed points and retaining its dyadic
breakpoints leaves its crossing word unchanged. This relates the edges along the
boundary of a polygonal filling to the original boundary paths.

Adapted from `Mei/Geometry/Convex/PolyhedralComplex/Sampling.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original authors: Codex and Claude.
-/

public section

open TauCeti (FinitePolyhedralComplex WallComplement AdmissiblePLPath)

open Set
open scoped unitInterval

namespace Quiver.Hom

/-- The continuous realization of a single-edge path waits for the first half
of the parameter interval and then runs along the edge at double speed. -/
theorem toContinuousPath_toPath_apply {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : ι → Set V} {x y : WallComplement W} (e : x ⟶ y) (s : I) :
    e.toPath.toContinuousPath s = AffineMap.lineMap x.val y.val (max 0 (2 * (s : ℝ) - 1)) := by
  rcases le_total (s : ℝ) (1 / 2) with hs | hs
  · rw [Quiver.Hom.toPath, Quiver.Path.toContinuousPath_cons_apply_of_le _ _ hs]
    simp [max_eq_left (by linarith : 2 * (s : ℝ) - 1 ≤ 0)]
  · rw [Quiver.Hom.toPath, Quiver.Path.toContinuousPath_cons_apply_of_ge _ _ hs,
      max_eq_right (by linarith : 0 ≤ 2 * (s : ℝ) - 1)]

end Quiver.Hom

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  (C : FinitePolyhedralComplex h) (ν : C.walls → V →ₗ[ℝ] ℝ)

/-- The word of an admissible affine segment equals the reverse ordered product of
its sampled subsegment words. Repeated parameters and stationary segments are allowed. -/
theorem segmentCrossingWord_eq_prod_sampling {n : ℕ}
    {x y : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (v : Fin (n + 1) → WallComplement (fun P : C.walls => (P : Set V)))
    (t : Fin (n + 1) → I) (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1)
    (hmono : Monotone t)
    (hv : ∀ j, (v j).val = AffineMap.lineMap x.val y.val (t j : ℝ))
    (edge : ∀ a : Fin n, v a.castSucc ⟶ v a.succ) :
    C.segmentCrossingWord ν e =
      (List.ofFn (fun a : Fin n => C.segmentCrossingWord ν (edge a))).reverse.prod := by
  have hx : v 0 = x := by ext; simpa [ht0] using hv 0
  have hy : v (Fin.last n) = y := by ext; simpa [ht1] using hv (Fin.last n)
  subst x
  subst y
  -- Use `WallComplement.AdmissibleSegment.subsegment` to form prefixes, then
  -- telescope their words using `segmentCrossingWord_subdivide`, including its endpoint cases.
  let initialSeg (j : Fin (n + 1)) : v 0 ⟶ v j :=
    ⟨e.down.subsegment ⟨le_rfl, zero_le_one⟩ (t j).property
      (AffineMap.lineMap_apply_zero _ _).symm (hv j)⟩
  have hstep (a : Fin n) : C.segmentCrossingWord ν (initialSeg a.succ) =
      C.segmentCrossingWord ν (edge a) * C.segmentCrossingWord ν (initialSeg a.castSucc) := by
    have hle : (t a.castSucc : ℝ) ≤ t a.succ := hmono a.castSucc_le_succ
    -- Rescale the prefix interval; a zero-length interval uses parameter zero.
    by_cases hz : (t a.succ : ℝ) = 0
    · have hz' : (t a.castSucc : ℝ) = 0 := le_antisymm (hle.trans_eq hz) (t _).property.1
      apply C.segmentCrossingWord_subdivide ν (initialSeg a.succ) (initialSeg a.castSucc) (edge a)
        (t := 0) ⟨le_rfl, zero_le_one⟩
      simp only [AffineMap.lineMap_apply_zero, hv a.castSucc, hz']
    · have hpos : 0 < (t a.succ : ℝ) := lt_of_le_of_ne (t _).property.1 (Ne.symm hz)
      apply C.segmentCrossingWord_subdivide ν (initialSeg a.succ) (initialSeg a.castSucc) (edge a)
        (t := (t a.castSucc : ℝ) / t a.succ)
        ⟨div_nonneg (t _).property.1 hpos.le, (div_le_one hpos).mpr hle⟩
      rw [hv a.castSucc, hv a.succ, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ hz]
  -- Accumulate prefixes, placing each new edge on the left.
  have hprod (m : ℕ) (hm : m ≤ n) :
      (List.ofFn (fun a : Fin m =>
        C.segmentCrossingWord ν (edge ⟨a.val, lt_of_lt_of_le a.isLt hm⟩))).reverse.prod =
          C.segmentCrossingWord ν (initialSeg ⟨m, by omega⟩) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.prod_append, List.prod_singleton]
      exact (congrArg (C.segmentCrossingWord ν (edge ⟨m, by omega⟩) * ·)
        (ih (by omega))).trans (hstep ⟨m, by omega⟩).symm
  exact (hprod n le_rfl).symm

end TauCeti.FinitePolyhedralComplex
namespace Quiver.Path

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i}
  {C : TauCeti.FinitePolyhedralComplex h}

variable {x y : WallComplement (fun P : C.walls => (P : Set V))}

-- After the midpoint of a path ending in `e`, all samples lie on `e`.
private theorem segmentCrossingWord_eq_prod_range_of_toContinuousPath_cons
    (ν : C.walls → V →ₗ[ℝ] ℝ)
    (p : AdmissiblePLPath x y) {z : WallComplement (fun P : C.walls => (P : Set V))}
    (e : y ⟶ z) (j₀ m : ℕ)
    (v : ℕ → WallComplement (fun P : C.walls => (P : Set V))) (t : ℕ → I)
    (hmono : Monotone t) (hj₀ : (t j₀ : ℝ) = 1 / 2) (htn : t (j₀ + m) = 1)
    (hv : ∀ j ≤ j₀ + m, (v j).val = toContinuousPath (p.cons e) (t j))
    (w : ℕ → FreeGroup C.walls)
    (hw : ∀ a < j₀ + m, ∃ d : v a ⟶ v (a + 1), C.segmentCrossingWord ν d = w a) :
    C.segmentCrossingWord ν e = ((List.range m).map fun a => w (j₀ + a)).reverse.prod := by
  have hge (j : ℕ) (hj : j₀ ≤ j) : 1 / 2 ≤ (t j : ℝ) := hj₀ ▸ hmono hj
  let s : Fin (m + 1) → I := fun a => projIcc 0 1 zero_le_one (2 * (t (j₀ + a) : ℝ) - 1)
  have hs (a : Fin (m + 1)) : (s a : ℝ) = 2 * (t (j₀ + a) : ℝ) - 1 := by
    rw [coe_projIcc]
    have := hge (j₀ + a) (by omega)
    have := (t (j₀ + a)).property.2
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  choose edge hedge using fun a : Fin m => hw (j₀ + a) (by omega)
  rw [C.segmentCrossingWord_eq_prod_sampling ν e (fun a : Fin (m + 1) => v (j₀ + a)) s
    (Subtype.ext (by rw [hs]; simp [hj₀])) (Subtype.ext (by rw [hs]; norm_num [htn]))
    (fun a b hab => monotone_projIcc zero_le_one (by
      have h : (t (j₀ + a) : ℝ) ≤ t (j₀ + b) :=
        hmono (Nat.add_le_add_left (Fin.le_def.mp hab) j₀)
      linarith))
    (fun a => by
      rw [hv _ (by omega), toContinuousPath_cons_apply_of_ge p e (hge _ (by omega)), hs]) edge]
  have hl : (List.ofFn fun a : Fin m => w (j₀ + a.val)) =
      (List.range m).map fun a => w (j₀ + a) := by
    simpa only [List.getElem_range, List.length_range, Fin.val_cast] using
      List.ofFn_getElem_eq_map (List.range m) fun a => w (j₀ + a)
  rw [← hl, congrArg List.ofFn (funext hedge)]

/-- The sampling formula for an indexed sequence of vertices: the word of an admissible chain is
the reverse ordered product of the words `w a` of the sampled edges. -/
private theorem crossingWord_eq_prod_range_sampling (ν : C.walls → V →ₗ[ℝ] ℝ)
    (p : AdmissiblePLPath x y) (n : ℕ)
    (v : ℕ → WallComplement (fun P : C.walls => (P : Set V))) (t : ℕ → I)
    (hmono : Monotone t) (ht0 : t 0 = 0) (htn : t n = 1)
    (hbreak : ∀ k < p.length, ∃ j ≤ n, (t j : ℝ) = 1 / 2 ^ (k + 1))
    (hv : ∀ j ≤ n, (v j).val = toContinuousPath p (t j)) (w : ℕ → FreeGroup C.walls)
    (hw : ∀ a < n, ∃ e : v a ⟶ v (a + 1), C.segmentCrossingWord ν e = w a) :
    p.crossingWord ν = ((List.range n).map w).reverse.prod := by
  induction p generalizing n v t w with
  | nil =>
    -- Every sampled edge of a constant chain is stationary.
    rw [crossingWord_nil]
    refine (List.prod_eq_one (l := ((List.range n).map w).reverse) fun g hg => ?_).symm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    have ha' := List.mem_range.mp ha
    obtain ⟨e, he⟩ := hw a ha'
    rw [← he]
    have hx (j : ℕ) (hj : j ≤ n) : v j = x := by
      apply WallComplement.ext
      simpa only [toContinuousPath_nil, Path.refl_apply] using hv j hj
    suffices ∀ e : v a ⟶ v (a + 1), C.segmentCrossingWord ν e = 1 from this e
    rw [hx a ha'.le, hx (a + 1) ha']
    exact C.segmentCrossingWord_self ν
  | @cons u z p e ih =>
    -- Split the samples at the parameter `1 / 2` where the last edge begins.
    obtain ⟨j₀, hj₀n, hj₀⟩ := hbreak 0 (by simp)
    norm_num at hj₀
    have hle (j : ℕ) (hj : j ≤ j₀) : (t j : ℝ) ≤ 1 / 2 := hj₀ ▸ hmono hj
    have hge (j : ℕ) (hj : j₀ ≤ j) : 1 / 2 ≤ (t j : ℝ) := hj₀ ▸ hmono hj
    obtain ⟨m, rfl⟩ : ∃ m, n = j₀ + m := ⟨n - j₀, by omega⟩
    rw [List.range_add, List.map_append, List.reverse_append, List.prod_append,
      crossingWord_cons, List.map_map]
    congr 1
    · exact segmentCrossingWord_eq_prod_range_of_toContinuousPath_cons
        ν p e j₀ m v t hmono hj₀ htn hv w hw
    · -- The first half samples the realization of `p` at double speed.
      let s : ℕ → I := fun j => projIcc 0 1 zero_le_one (2 * (t j : ℝ))
      have hs (j : ℕ) (hj : j ≤ j₀) : s j = ⟨2 * t j, (unitInterval.mul_pos_mem_iff
          zero_lt_two).2 ⟨(t j).property.1, hle j hj⟩⟩ := by
        refine projIcc_of_mem _ ⟨?_, ?_⟩ <;> nlinarith [(t j).property.1, hle j hj]
      refine ih j₀ v s (fun a b hab => monotone_projIcc zero_le_one (by
          have : (t a : ℝ) ≤ t b := hmono hab
          linarith))
        (Subtype.ext (by simp [s, ht0])) (Subtype.ext (by simp [s, hj₀]))
        (fun k hk => ?_) (fun j hj => ?_) w (fun a ha => hw a (by omega))
      · obtain ⟨j, -, hj⟩ := hbreak (k + 1) (by rw [length_cons]; omega)
        have hsmall : (1 : ℝ) / 2 ^ (k + 1 + 1) < 1 / 2 :=
          one_div_lt_one_div_of_lt (by norm_num) (by
            simpa only [pow_one] using
              pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : 1 < k + 1 + 1))
        have hjj₀ : j ≤ j₀ := le_of_not_gt fun h => (hge j h.le).not_gt (hj ▸ hsmall)
        refine ⟨j, hjj₀, ?_⟩
        rw [hs j hjj₀]
        simp only [hj, pow_succ]
        field_simp
      · rw [hv j (by omega), toContinuousPath_cons_apply_of_le p e (hle j hj), hs j hj]

/-- **Sampling a realized admissible chain.** Sample the realization of an admissible chain
at monotone parameters from `0` to `1` passing through its dyadic breakpoints `1/2^(k+1)`,
`k < p.length`, by allowed vertices joined by admissible edges. Then its word is the reverse
ordered product of the edge words. Samples may repeat. -/
theorem crossingWord_eq_prod_ofFn_sampling (ν : C.walls → V →ₗ[ℝ] ℝ)
    (p : AdmissiblePLPath x y) {n : ℕ}
    (v : Fin (n + 1) → WallComplement (fun P : C.walls => (P : Set V))) (t : ℕ → I)
    (hmono : Monotone t) (ht0 : t 0 = 0) (htn : t n = 1)
    (hbreak : ∀ k < p.length, ∃ j ≤ n, (t j : ℝ) = 1 / 2 ^ (k + 1))
    (hv : ∀ j, (v j).val = toContinuousPath p (t j))
    (edge : ∀ a : Fin n, v a.castSucc ⟶ v a.succ) :
    p.crossingWord ν =
      (List.ofFn fun a => C.segmentCrossingWord ν (edge a)).reverse.prod := by
  classical
  -- Extend the samples and the edge words to all natural indices.
  let clamp : ℕ → Fin (n + 1) := fun j => ⟨min j n, by omega⟩
  let w : ℕ → FreeGroup C.walls := fun a =>
    if ha : a < n then C.segmentCrossingWord ν (edge ⟨a, ha⟩) else 1
  have hw (a : ℕ) (ha : a < n) :
      ∃ e : v (clamp a) ⟶ v (clamp (a + 1)), C.segmentCrossingWord ν e = w a := by
    have h₁ : clamp a = Fin.castSucc ⟨a, ha⟩ := Fin.ext (by simp [clamp]; omega)
    have h₂ : clamp (a + 1) = Fin.succ ⟨a, ha⟩ := Fin.ext (by simp [clamp]; omega)
    rw [h₁, h₂]
    exact ⟨edge ⟨a, ha⟩, by simp [w, ha]⟩
  have hsample := crossingWord_eq_prod_range_sampling ν p n (fun j => v (clamp j)) t hmono ht0
    htn hbreak (fun j hj => by rw [hv]; simp [clamp, min_eq_left hj]) w hw
  rw [hsample]
  congr 2
  have hl : (List.ofFn fun a : Fin n => w a.val) = (List.range n).map w := by
    simpa only [List.getElem_range, List.length_range, Fin.val_cast] using
      List.ofFn_getElem_eq_map (List.range n) w
  rw [← hl]
  exact congrArg List.ofFn (funext fun a => by simp [w, a.isLt])

end Quiver.Path
