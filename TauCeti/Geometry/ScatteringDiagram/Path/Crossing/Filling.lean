/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Sampling
public import TauCeti.Geometry.ScatteringDiagram.Path.Filling
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.Regular

/-!
# Local relations for crossing words of polygonal fillings

If a continuous square is covered by neighbourhoods where polygonal loop words
lie in a normal subgroup, then its boundary word lies in that subgroup. The
boundary paths are held fixed. This applies to filled triangles by collapsing
one side of the square to a vertex. In particular, local relations can be
combined without assuming the wall labels commute.

Adapted from `Filling/Local.lean`, `Filling/Homotopy.lean` and `Filling/Regular.lean` under
`Mei/Geometry/Convex/PolyhedralComplex/` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original authors: Codex and Claude.
-/

public section

open Set TauCeti.WallComplement
open scoped unitInterval

namespace TauCeti.FinitePolyhedralComplex

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
  (ν : C.walls → V →ₗ[ℝ] ℝ)

private theorem map_crossingWord_grid_boundary_eq
    (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)
    (K : Subgroup (FreeGroup C.walls)) [K.Normal] {n : ℕ}
    (v : Fin (n + 1) × Fin (n + 1) → WallComplement (fun P : C.walls => (P : Set V)))
    (e : ∀ (a : Fin n) b, v (a.castSucc, b) ⟶ v (a.succ, b))
    (g : ∀ a (b : Fin n), v (a, b.castSucc) ⟶ v (a, b.succ))
    {κ : Sort*} (U : κ → Set V)
    (hgrid : ∀ a b : Fin n, ∃ j, ∀ c : Fin 2 × Fin 2,
      (v (⟨a.val + c.1.val, by omega⟩, ⟨b.val + c.2.val, by omega⟩)).val ∈ U j)
    (hlocal : ∀ j (y : WallComplement (fun P : C.walls => (P : Set V)))
      (p : AdmissiblePLPath y y), (∀ w ∈ p.vertices, w.val ∈ U j) → p.crossingWord ν ∈ K) :
    QuotientGroup.mk' K
        ((List.ofFn fun b => C.segmentCrossingWord ν (g (Fin.last n) b)).reverse.prod *
          (List.ofFn fun a => C.segmentCrossingWord ν (e a 0)).reverse.prod) =
      QuotientGroup.mk' K
        ((List.ofFn fun a => C.segmentCrossingWord ν (e a (Fin.last n))).reverse.prod *
          (List.ofFn fun b => C.segmentCrossingWord ν (g 0 b)).reverse.prod) := by
  let φ := QuotientGroup.mk' K
  simp only [map_mul, map_list_prod, List.map_reverse, List.map_ofFn]
  apply List.prod_reverse_ofFn_grid_eq (fun a b => φ (C.segmentCrossingWord ν (e a b)))
    (fun a b => φ (C.segmentCrossingWord ν (g a b)))
  intro a b
  obtain ⟨j, hj⟩ := hgrid a b
  let p := ((((e a b.castSucc).toPath.cons (g a.succ b)).cons
    (Quiver.reverse (e a b.succ))).cons (Quiver.reverse (g a.castSucc b)))
  have hp := hlocal j _ p (by
    intro w hw
    simp only [p, Quiver.Path.vertices_cons, Quiver.Path.vertices_toPath,
      List.concat_eq_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (((rfl | rfl) | rfl) | rfl) | rfl
    · exact hj (0, 0)
    · exact hj (1, 0)
    · exact hj (1, 1)
    · exact hj (0, 1)
    · exact hj (0, 0))
  have hφ := (QuotientGroup.eq_one_iff _).mpr hp
  simp only [p, Quiver.Path.crossingWord_cons, Quiver.Path.crossingWord_toPath,
    C.segmentCrossingWord_reverse ν hν, ← QuotientGroup.mk'_apply, map_mul, map_inv,
    inv_mul_eq_iff_eq_mul, mul_one] at hφ
  simpa only [φ] using hφ

/-- If every point of a continuous square has a neighbourhood on which the words of
admissible polygonal loops lie in a normal subgroup `K`, then the word of the boundary
loop lies in `K`. The four sides are the given polygonal paths and are kept fixed. -/
theorem crossingWord_boundary_mem_of_cover
    (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)
    (K : Subgroup (FreeGroup C.walls)) [K.Normal]
    (x : Fin 2 × Fin 2 → WallComplement (fun P : C.walls => (P : Set V)))
    (p : ∀ b : Fin 2, AdmissiblePLPath (x (0, b)) (x (1, b)))
    (q : ∀ a : Fin 2, AdmissiblePLPath (x (a, 0)) (x (a, 1)))
    (f : C(I × I, V))
    (hp : ∀ (b : Fin 2) (s : I), f (s, if b = 0 then 0 else 1) = (p b).toContinuousPath s)
    (hq : ∀ (a : Fin 2) (s : I), f (if a = 0 then 0 else 1, s) = (q a).toContinuousPath s)
    {κ : Sort*} (U : κ → Set V) (hU : ∀ z, ∃ j, U j ∈ nhds (f z))
    (hlocal : ∀ j (y : WallComplement (fun P : C.walls => (P : Set V)))
      (r : AdmissiblePLPath y y), (∀ w ∈ r.vertices, w.val ∈ U j) → r.crossingWord ν ∈ K) :
    (((p 0).comp (q 1)).comp ((p 1).reverse.comp (q 0).reverse)).crossingWord ν ∈ K := by
  obtain ⟨n, t, -, ht0, htmono, ht1, hbreak, v, hv, -, he, hg, hgrid⟩ :=
    exists_admissible_filling_grid
      (fun P => C.isConvexPolyhedron ((mem_cellsOfCodimension.mp P.property).1))
      (fun P => (mem_cellsOfCodimension.mp P.property).2)
      x p q f hp hq U hU zero_lt_one
  let e (a : Fin n) b : v (a.castSucc, b) ⟶ v (a.succ, b) := ⟨he a b⟩
  let g a (b : Fin n) : v (a, b.castSucc) ⟶ v (a, b.succ) := ⟨hg a b⟩
  have hboundary := C.map_crossingWord_grid_boundary_eq ν hν K v e g U (fun a b => by
    obtain ⟨j, -, hj⟩ := hgrid a b
    exact ⟨j, fun c => hj (subset_convexHull ℝ _ (mem_range_self c))⟩) hlocal
  have hrow0 := (p 0).crossingWord_eq_prod_reverse_ofFn_of_sampling ν (fun c => v (c, 0)) t
    htmono ht0 ht1 (fun k hk => hbreak 0 k (.inl hk)) (fun c => by
      rw [hv _ (Or.inr (Or.inr (Or.inl rfl))), Fin.val_zero, ht0]
      simpa using hp 0 (t c)) (fun a => e a 0)
  have hrow1 := (p 1).crossingWord_eq_prod_reverse_ofFn_of_sampling ν (fun c => v (c, Fin.last n)) t
    htmono ht0 ht1 (fun k hk => hbreak 1 k (.inl hk)) (fun c => by
      rw [hv _ (Or.inr (Or.inr (Or.inr rfl))), Fin.val_last, ht1]
      simpa using hp 1 (t c)) (fun a => e a (Fin.last n))
  have hcol0 := (q 0).crossingWord_eq_prod_reverse_ofFn_of_sampling ν (fun c => v (0, c)) t
    htmono ht0 ht1 (fun k hk => hbreak 0 k (.inr hk)) (fun c => by
      rw [hv _ (Or.inl rfl), Fin.val_zero, ht0]
      simpa using hq 0 (t c)) (g 0)
  have hcol1 := (q 1).crossingWord_eq_prod_reverse_ofFn_of_sampling ν (fun c => v (Fin.last n, c)) t
    htmono ht0 ht1 (fun k hk => hbreak 1 k (.inr hk)) (fun c => by
      rw [hv _ (Or.inr (Or.inl rfl)), Fin.val_last, ht1]
      simpa using hq 1 (t c)) (g (Fin.last n))
  rw [← hrow0, ← hrow1, ← hcol0, ← hcol1] at hboundary
  apply (QuotientGroup.eq_one_iff _).mp
  simp only [← QuotientGroup.mk'_apply, Quiver.Path.crossingWord_comp,
    Quiver.Path.crossingWord_reverse _ ν hν, ← mul_inv_rev, map_mul, map_inv, hboundary,
    inv_mul_cancel]

/-- The boundary word of an admissible triangle lies in a normal subgroup whenever
each point of its filled triangle has a neighbourhood where all polygonal loop words
lie in that subgroup. Degenerate triangles are allowed. -/
theorem crossingWord_triangle_mem_of_cover
    (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)
    (K : Subgroup (FreeGroup C.walls)) [K.Normal]
    {x y z : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x)
    {κ : Sort*} (U : κ → Set V)
    (hU : ∀ u ∈ convexHull ℝ {x.val, y.val, z.val}, ∃ j, U j ∈ nhds u)
    (hlocal : ∀ j (a : WallComplement (fun P : C.walls => (P : Set V)))
      (p : AdmissiblePLPath a a), (∀ w ∈ p.vertices, w.val ∈ U j) → p.crossingWord ν ∈ K) :
    ((e.toPath.cons f).cons r).crossingWord ν ∈ K := by
  let τ (s : I) := max 0 (2 * (s : ℝ) - 1)
  have hτ0 : τ 0 = 0 := by norm_num [τ]
  have hτ1 : τ 1 = 1 := by norm_num [τ]
  have hτ (s : I) : τ s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [s.property.2])⟩
  have hedge {a b : WallComplement (fun P : C.walls => (P : Set V))}
      (d : a ⟶ b) (s : I) :
      d.toPath.toContinuousPath s = AffineMap.lineMap a.val b.val (τ s) :=
    Quiver.Hom.toContinuousPath_toPath_apply d s
  -- Collapse the left side to the first vertex. The ramps realize the single-edge paths.
  let X (s : Fin 2 × Fin 2) := if s.1 = 0 then x else if s.2 = 0 then y else z
  let p : (b : Fin 2) → AdmissiblePLPath (X (0, b)) (X (1, b)) :=
    Fin.cases e.toPath (Fin.cases (Quiver.reverse r).toPath (fun j => j.elim0))
  let q : (a : Fin 2) → AdmissiblePLPath (X (a, 0)) (X (a, 1)) :=
    Fin.cases .nil (Fin.cases f.toPath (fun j => j.elim0))
  have hp0 : p 0 = e.toPath := rfl
  have hp1 : p 1 = (Quiver.reverse r).toPath := rfl
  have hq0 : q 0 = .nil := rfl
  have hq1 : q 1 = f.toPath := rfl
  let F : C(I × I, V) := ⟨fun s => AffineMap.lineMap
    (AffineMap.lineMap x.val y.val (τ s.1)) (AffineMap.lineMap x.val z.val (τ s.1)) (τ s.2),
    by simp only [τ, AffineMap.lineMap_apply_module']; fun_prop⟩
  have hp (b : Fin 2) (s : I) :
      F (s, if b = 0 then 0 else 1) = (p b).toContinuousPath s := by
    fin_cases b
    · simp [hp0, X, F, hτ0, hedge]
    · simp [hp1, X, F, hτ1, hedge]
  have hq (a : Fin 2) (s : I) :
      F (if a = 0 then 0 else 1, s) = (q a).toContinuousPath s := by
    fin_cases a
    · simp [hq0, X, F, hτ0]
    · simp [hq1, X, F, hτ1, hedge]
  have hF (s) : ∃ j, U j ∈ nhds (F s) := by
    apply hU
    have hc := convex_convexHull ℝ ({x.val, y.val, z.val} : Set V)
    exact hc.lineMap_mem
      (hc.lineMap_mem (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (hτ _))
      (hc.lineMap_mem (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (hτ _))
      (hτ _)
  have hb := C.crossingWord_boundary_mem_of_cover ν hν K X p q F hp hq U hF hlocal
  simpa only [hp0, hp1, hq0, hq1, Quiver.Path.crossingWord_comp,
    Quiver.Path.crossingWord_reverse _ ν hν, Quiver.Path.crossingWord_toPath,
    Quiver.Path.crossingWord_cons, Quiver.Path.crossingWord_nil,
    C.segmentCrossingWord_reverse ν hν, inv_inv, inv_one, one_mul, mul_assoc] using hb

/-- An admissible triangle filled entirely off the singular support has trivial crossing word
when each wall functional's kernel lies in the direction of its wall. -/
theorem crossingWord_triangle_eq_one_of_disjoint_singularSupport
    (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)
    {x y z : WallComplement (fun P : C.walls => (P : Set V))}
    (e : x ⟶ y) (f : y ⟶ z) (r : z ⟶ x)
    (hreg : Disjoint (convexHull ℝ {x.val, y.val, z.val})
      (singularSupport (fun P : C.walls => (P : Set V)))) :
    ((e.toPath.cons f).cons r).crossingWord ν = 1 := by
  choose ρ hρ hlocal using fun q : convexHull ℝ {x.val, y.val, z.val} =>
    C.exists_ball_crossingWord_loop_eq_one ν hν (hreg.notMem_of_mem_left q.property)
  exact Subgroup.mem_bot.mp (C.crossingWord_triangle_mem_of_cover ν hν ⊥ e f r
    (fun q => Metric.ball q.val (ρ q))
    (fun q hq => ⟨⟨q, hq⟩, Metric.ball_mem_nhds _ (hρ ⟨q, hq⟩)⟩)
    (fun q _ p hp => Subgroup.mem_bot.mpr (hlocal q p hp)))

end TauCeti.FinitePolyhedralComplex

namespace Quiver.Path

open TauCeti (AdmissiblePLPath FinitePolyhedralComplex WallComplement)

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : TauCeti.Toric.IsIntegralLattice i} {C : FinitePolyhedralComplex h}
  {x y : WallComplement (fun P : C.walls => (P : Set V))}

/-- If a homotopy relative to the endpoints is covered by neighbourhoods on which
the words of polygonal loops lie in a normal subgroup, then the words of the two
paths agree modulo that subgroup. -/
theorem inv_crossingWord_mul_crossingWord_mem_of_homotopy (p q : AdmissiblePLPath x y)
    (ν : C.walls → V →ₗ[ℝ] ℝ)
    (hν : ∀ P, (ν P).ker ≤ (affineSpan ℝ (P : Set V)).direction)
    (K : Subgroup (FreeGroup C.walls)) [K.Normal]
    (F : p.toContinuousPath.Homotopy q.toContinuousPath)
    {κ : Sort*} (U : κ → Set V) (hU : ∀ z, ∃ j, U j ∈ nhds (F z))
    (hlocal : ∀ j (a : WallComplement (fun P : C.walls => (P : Set V)))
      (r : AdmissiblePLPath a a), (∀ w ∈ r.vertices, w.val ∈ U j) → r.crossingWord ν ∈ K) :
    (p.crossingWord ν)⁻¹ * q.crossingWord ν ∈ K := by
  let X (s : Fin 2 × Fin 2) := if s.2 = 0 then x else y
  let row (b : Fin 2) : AdmissiblePLPath (X (0, b)) (X (1, b)) := .nil
  let col (a : Fin 2) : AdmissiblePLPath (X (a, 0)) (X (a, 1)) :=
    Fin.cases p (Fin.cases q (fun j => j.elim0)) a
  have hc0 : col 0 = p := rfl
  have hc1 : col 1 = q := rfl
  have hb := C.crossingWord_boundary_mem_of_cover ν hν K X row col F.toContinuousMap
    (by intro b s; fin_cases b <;> simp [X, row])
    (by intro a s; fin_cases a <;> simp [hc0, hc1]) U hU hlocal
  simpa only [row, hc0, hc1, crossingWord_comp, crossingWord_reverse _ ν hν,
    crossingWord_nil, inv_one, mul_one, one_mul] using hb

end Quiver.Path
