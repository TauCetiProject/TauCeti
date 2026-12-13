/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Graph
import TauCeti.Geometry.ScatteringDiagram.Path.Realization
import TauCeti.Topology.ContinuousMap.Subdivision

/-!
# Admissible square fillings with fixed boundary

Subdivide a continuous square and perturb its interior mesh vertices to obtain admissible
horizontal and vertical edges. Its boundary vertices stay on the original parameterized
sides. Prescribed breakpoints are retained, and forbidden parameters, such as wall crossing
times, are avoided. Each original patch and the convex hull of its new corners lie in a
common cover member. This enables local relations for wall crossings to be assembled along
a homotopy.

Adapted from `Mei/Geometry/Convex/Polyhedron/Filling.lean` and
`Mei/Geometry/Convex/PolyhedralComplex/Filling/Local.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
-/

public section

open Set
open scoped Topology unitInterval

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V}

/-- A vertex of the boundary of the `n` by `n` grid is on one of its four sides. -/
private def IsGridBoundary {n : ℕ} (p : Fin (n + 1) × Fin (n + 1)) : Prop :=
  p.1 = 0 ∨ p.1 = Fin.last n ∨ p.2 = 0 ∨ p.2 = Fin.last n

/-- After fixing the boundary of a mesh, all other vertices can be perturbed to make
every horizontal and vertical edge admissible. -/
private theorem exists_admissible_grid_placement [Countable ι]
    (hpoly : ∀ j, IsConvexPolyhedron (W j))
    (hdim : ∀ j, Module.finrank ℝ (affineSpan ℝ (W j)).direction + 1 = Module.finrank ℝ V)
    {n : ℕ} (z : Fin (n + 1) × Fin (n + 1) → V)
    (hfixed : ∀ p, IsGridBoundary p → ∀ j, z p ∉ W j)
    (hrow : ∀ (a : Fin n) (b : Fin (n + 1)) (h : b = 0 ∨ b = Fin.last n),
      AdmissibleSegment ⟨z (a.castSucc, b), hfixed _ (Or.inr (Or.inr h))⟩
        ⟨z (a.succ, b), hfixed _ (Or.inr (Or.inr h))⟩)
    (hcol : ∀ (a : Fin (n + 1)) (b : Fin n) (h : a = 0 ∨ a = Fin.last n),
      AdmissibleSegment ⟨z (a, b.castSucc), hfixed _ (h.imp_right Or.inl)⟩
        ⟨z (a, b.succ), hfixed _ (h.imp_right Or.inl)⟩)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin (n + 1) × Fin (n + 1) → WallComplement W,
      (∀ p, IsGridBoundary p → (v p).val = z p) ∧
      (∀ p, dist (v p).val (z p) < ε) ∧
      (∀ (a : Fin n) b, AdmissibleSegment (v (a.castSucc, b)) (v (a.succ, b))) ∧
      (∀ a (b : Fin n), AdmissibleSegment (v (a, b.castSucc)) (v (a, b.succ))) := by
  classical
  let free := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => ¬IsGridBoundary p
  have hfree (p) : p ∉ free ↔ IsGridBoundary p := by simp [free]
  let fixed (p : {p // p ∉ free}) : WallComplement W :=
    ⟨z p.val, hfixed p.val ((hfree p.val).mp p.property)⟩
  let edge (p q : Fin (n + 1) × Fin (n + 1)) : Prop :=
    (∃ (a : Fin n) (b : Fin (n + 1)), p = (a.castSucc, b) ∧ q = (a.succ, b)) ∨
    (∃ (a : Fin (n + 1)) (b : Fin n), p = (a, b.castSucc) ∧ q = (a, b.succ))
  have hside (a : Fin n) (b : Fin (n + 1))
      (h₁ : a.castSucc = 0 ∨ a.castSucc = Fin.last n ∨ b = 0 ∨ b = Fin.last n)
      (h₂ : a.succ = 0 ∨ a.succ = Fin.last n ∨ b = 0 ∨ b = Fin.last n) :
      b = 0 ∨ b = Fin.last n := by
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at h₁ h₂ ⊢
    omega
  have hedge : ∀ p q, edge p.val q.val → AdmissibleSegment (fixed p) (fixed q) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ (⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩)
    · exact hrow a b (hside a b ((hfree _).mp hp) ((hfree _).mp hq))
    · have hp' := (hfree _).mp hp
      have hq' := (hfree _).mp hq
      simp only [IsGridBoundary] at hp' hq'
      exact hcol a b (hside b a (by tauto) (by tauto))
  obtain ⟨v, hv, hvball, hvedge⟩ :=
    exists_admissible_graph_placement hpoly hdim edge free (fun _ _ => Set.to_countable _)
      fixed hedge (fun p => Metric.ball (z p) ε) (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.nonempty_ball.mpr hε)
  have hvfix (p) (hp : IsGridBoundary p) : (v p).val = z p :=
    congrArg WallComplement.val (hv p ((hfree p).mpr hp))
  refine ⟨v, hvfix, fun p => ?_, fun a b => hvedge _ _ (Or.inl ⟨a, b, rfl, rfl⟩),
    fun a b => hvedge _ _ (Or.inr ⟨a, b, rfl, rfl⟩)⟩
  by_cases hp : p ∈ free
  · exact Metric.mem_ball.mp (hvball p hp)
  · simpa only [hvfix p ((hfree p).mp hp), dist_self] using hε

/-- Subdivide a continuous square under a cover by neighbourhoods of its image points.
On all four sides, times outside the countable set `S` must give allowed vertices.
Two such times must give an admissible segment whenever no element of the finite set `T`
lies strictly between them.

The mesh retains every time in `T` and avoids `S`. Boundary vertices stay fixed.
Each interior vertex can be perturbed by less than any positive tolerance, with all grid
edges admissible. The image of each original patch and the convex hull of its perturbed
corners lie in the same cover member. -/
theorem exists_admissible_filling_grid_of_sides [Countable ι] {κ : Sort*}
    (hpoly : ∀ j, IsConvexPolyhedron (W j))
    (hdim : ∀ j, Module.finrank ℝ (affineSpan ℝ (W j)).direction + 1 = Module.finrank ℝ V)
    (f : C(I × I, V))
    (S : Set ℝ) (hS : S.Countable) (h0 : 0 ∉ S) (h1 : 1 ∉ S)
    (hallowed : ∀ s r : I, (r = 0 ∨ r = 1) → (s : ℝ) ∉ S → ∀ j,
      f (s, r) ∉ W j ∧ f (r, s) ∉ W j)
    (T : Finset I) (hT : ∀ τ ∈ T, (τ : ℝ) ∉ S)
    (hside : ∀ (s₁ s₂ r : I) (hr : r = 0 ∨ r = 1), s₁ ≤ s₂ →
      ∀ (h₁ : (s₁ : ℝ) ∉ S) (h₂ : (s₂ : ℝ) ∉ S), (∀ τ ∈ T, τ ≤ s₁ ∨ s₂ ≤ τ) →
      AdmissibleSegment ⟨f (s₁, r), fun j => (hallowed s₁ r hr h₁ j).1⟩
        ⟨f (s₂, r), fun j => (hallowed s₂ r hr h₂ j).1⟩ ∧
      AdmissibleSegment ⟨f (r, s₁), fun j => (hallowed s₁ r hr h₁ j).2⟩
        ⟨f (r, s₂), fun j => (hallowed s₂ r hr h₂ j).2⟩)
    (U : κ → Set V) (hU : ∀ x, ∃ j, U j ∈ 𝓝 (f x)) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (t : ℕ → I), 0 < n ∧ t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧
      (∀ a, (t a : ℝ) ∉ S) ∧ (∀ τ ∈ T, ∃ a ≤ n, t a = τ) ∧
      ∃ v : Fin (n + 1) × Fin (n + 1) → WallComplement W,
        (∀ p, p.1 = 0 ∨ p.1 = Fin.last n ∨ p.2 = 0 ∨ p.2 = Fin.last n →
          (v p).val = f (t p.1, t p.2)) ∧
        (∀ p, dist (v p).val (f (t p.1, t p.2)) < η) ∧
        (∀ (a : Fin n) b, AdmissibleSegment (v (a.castSucc, b)) (v (a.succ, b))) ∧
        (∀ a (b : Fin n), AdmissibleSegment (v (a, b.castSucc)) (v (a, b.succ))) ∧
        ∀ a b : Fin n, ∃ j,
          MapsTo f (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (U j) ∧
          convexHull ℝ (range fun c : Fin 2 × Fin 2 =>
            (v (⟨a.val + c.1.val, by omega⟩, ⟨b.val + c.2.val, by omega⟩)).val) ⊆ U j := by
  obtain ⟨n, t, hn, ht0, hmono, ht1, havoid, hbreak, ε, hε, hgrid⟩ :=
    f.exists_grid_subdivision_ball U hU S hS h0 h1 T hT
  let z (p : Fin (n + 1) × Fin (n + 1)) := f (t p.1, t p.2)
  have hend (a : Fin (n + 1)) (ha : a = 0 ∨ a = Fin.last n) : t a = 0 ∨ t a = 1 := by
    rcases ha with rfl | rfl
    · exact Or.inl (by simpa only [Fin.val_zero] using ht0)
    · exact Or.inr (by simpa only [Fin.val_last] using ht1)
  have hfixed (p) (hp : IsGridBoundary p) (j : ι) : z p ∉ W j := by
    rcases or_assoc.mpr hp with hp | hp
    · exact (hallowed _ _ (hend _ hp) (havoid _) j).2
    · exact (hallowed _ _ (hend _ hp) (havoid _) j).1
  have hsep (a : ℕ) : ∀ τ ∈ T, τ ≤ t a ∨ t (a + 1) ≤ τ := by
    intro τ hτ
    obtain ⟨c, -, rfl⟩ := hbreak τ hτ
    exact (le_or_gt c a).imp (fun h => hmono h) (fun h => hmono h)
  obtain ⟨v, hvfix, hvnear, hrow, hcol⟩ := exists_admissible_grid_placement hpoly hdim z hfixed
    (fun a b hb => by
      simpa only [z, Fin.val_castSucc, Fin.val_succ] using
        (hside _ _ _ (hend b hb) (hmono (Nat.le_succ (a : ℕ)))
          (havoid a) (havoid (a + 1)) (hsep a)).1)
    (fun a b ha => by
      simpa only [z, Fin.val_castSucc, Fin.val_succ] using
        (hside _ _ _ (hend a ha) (hmono (Nat.le_succ (b : ℕ)))
          (havoid b) (havoid (b + 1)) (hsep b)).2) (lt_min hε hη)
  refine ⟨n, t, hn, ht0, hmono, ht1, havoid, hbreak, v, hvfix,
    fun p => (hvnear p).trans_le (min_le_right _ _), hrow, hcol, fun a b => ?_⟩
  obtain ⟨x, j, hx, hj⟩ := hgrid a b
  refine ⟨j, hx.mono_right ((Metric.ball_subset_ball (by linarith)).trans hj), ?_⟩
  apply (convexHull_min ?_ (convex_ball x (2 * ε))).trans hj
  rintro _ ⟨c, rfl⟩
  let p : Fin (n + 1) × Fin (n + 1) :=
    (⟨a.val + c.1.val, by omega⟩, ⟨b.val + c.2.val, by omega⟩)
  have hcorner (k : ℕ) (l : Fin 2) : t (k + l.val) ∈ Icc (t k) (t (k + 1)) :=
    ⟨hmono (by omega), hmono (by omega)⟩
  have hp : dist (z p) x < ε := Metric.mem_ball.mp (hx ⟨hcorner a c.1, hcorner b c.2⟩)
  exact Metric.mem_ball.mpr ((dist_triangle (v p).val (z p) x).trans_lt
    (by linarith [(hvnear p).trans_le (min_le_left _ _)]))

/-- For a countable family of polygonal sides, choose common forbidden times and prescribed
times. All dyadic breakpoints up to a given depth are safe to prescribe on every side. -/
private theorem exists_boundary_sampling_sets [Countable ι] {A : Type*} [Countable A]
    {x y : A → WallComplement W} (p : ∀ a, AdmissiblePLPath (x a) (y a)) (L : ℕ) :
    ∃ (S : Set ℝ) (T : Finset I), S.Countable ∧ 0 ∉ S ∧ 1 ∉ S ∧
      (∀ τ ∈ T, (τ : ℝ) ∉ S) ∧ (∀ k < L, ∃ τ ∈ T, (τ : ℝ) = 1 / 2 ^ (k + 1)) ∧
      ∀ a (s : I), (s : ℝ) ∉ S → ∀ i, (p a).toContinuousPath s ∉ W i := by
  classical
  let S : Set ℝ := ⋃ a, {s | ∃ hs : s ∈ Icc (0 : ℝ) 1, ∃ i,
    (p a).toContinuousPath ⟨s, hs⟩ ∈ W i}
  let τ (k : ℕ) : I := ⟨1 / 2 ^ (k + 1), by positivity,
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩
  let T := (Finset.range L).image τ
  refine ⟨S, T, countable_iUnion (fun a => (p a).countable_setOf_toContinuousPath_mem),
    ?_, ?_, ?_, fun k hk => ⟨τ k, Finset.mem_image_of_mem τ (Finset.mem_range.mpr hk), rfl⟩,
    fun a s hs i hi => hs (mem_iUnion.mpr ⟨a, s.property, i, hi⟩)⟩
  · intro h
    obtain ⟨a, hs, i, hi⟩ := mem_iUnion.mp h
    rw [Set.Icc.mk_zero, Path.source] at hi
    exact (x a).notMem i hi
  · intro h
    obtain ⟨a, hs, i, hi⟩ := mem_iUnion.mp h
    rw [Set.Icc.mk_one, Path.target] at hi
    exact (y a).notMem i hi
  · intro s hs h
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨a, _, i, hi⟩ := mem_iUnion.mp h
    exact (p a).toContinuousPath_notMem_of_eq_half_pow k rfl i hi

/-- Fill four admissible polygonal sides by a grid of admissible edges subordinate to a cover.
The boundary samples follow the continuous realizations of the sides, retaining each of their
dyadic breakpoints. The original square and its boundary may be nonembedded or degenerate. -/
theorem exists_admissible_filling_grid [Countable ι] {κ : Sort*}
    (hpoly : ∀ j, IsConvexPolyhedron (W j))
    (hdim : ∀ j, Module.finrank ℝ (affineSpan ℝ (W j)).direction + 1 = Module.finrank ℝ V)
    (x : Fin 2 × Fin 2 → WallComplement W)
    (p : ∀ b : Fin 2, AdmissiblePLPath (x (0, b)) (x (1, b)))
    (q : ∀ a : Fin 2, AdmissiblePLPath (x (a, 0)) (x (a, 1)))
    (f : C(I × I, V))
    (hp : ∀ (b : Fin 2) (s : I), f (s, if b = 0 then 0 else 1) = (p b).toContinuousPath s)
    (hq : ∀ (a : Fin 2) (s : I), f (if a = 0 then 0 else 1, s) = (q a).toContinuousPath s)
    (U : κ → Set V) (hU : ∀ z, ∃ j, U j ∈ 𝓝 (f z)) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (t : ℕ → I), 0 < n ∧ t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧
      (∀ c k, k < (p c).length ∨ k < (q c).length →
        ∃ a ≤ n, (t a : ℝ) = 1 / 2 ^ (k + 1)) ∧
      ∃ v : Fin (n + 1) × Fin (n + 1) → WallComplement W,
        (∀ w, w.1 = 0 ∨ w.1 = Fin.last n ∨ w.2 = 0 ∨ w.2 = Fin.last n →
          (v w).val = f (t w.1, t w.2)) ∧
        (∀ w, dist (v w).val (f (t w.1, t w.2)) < η) ∧
        (∀ (a : Fin n) b, AdmissibleSegment (v (a.castSucc, b)) (v (a.succ, b))) ∧
        (∀ a (b : Fin n), AdmissibleSegment (v (a, b.castSucc)) (v (a, b.succ))) ∧
        ∀ a b : Fin n, ∃ j,
          MapsTo f (Icc (t a) (t (a + 1)) ×ˢ Icc (t b) (t (b + 1))) (U j) ∧
          convexHull ℝ (range fun c : Fin 2 × Fin 2 =>
            (v (⟨a.val + c.1.val, by omega⟩, ⟨b.val + c.2.val, by omega⟩)).val) ⊆ U j := by
  let L := max (max (p 0).length (p 1).length) (max (q 0).length (q 1).length)
  have hpL (c : Fin 2) : (p c).length ≤ L := by fin_cases c <;> dsimp [L] <;> omega
  have hqL (c : Fin 2) : (q c).length ≤ L := by fin_cases c <;> dsimp [L] <;> omega
  let sides : ∀ c : Fin 2 ⊕ Fin 2, AdmissiblePLPath
      (c.elim (fun b => x (0, b)) (fun a => x (a, 0)))
      (c.elim (fun b => x (1, b)) (fun a => x (a, 1))) := Sum.rec p q
  obtain ⟨S, T, hS, h0, h1, hT, hbreak, hsafe⟩ := exists_boundary_sampling_sets sides L
  have hrow (r : I) (hr : r = 0 ∨ r = 1) : ∃ c : Fin 2,
      ∀ s : I, f (s, r) = (p c).toContinuousPath s := by
    rcases hr with rfl | rfl
    · exact ⟨0, fun s => by simpa using hp 0 s⟩
    · exact ⟨1, fun s => by simpa using hp 1 s⟩
  have hcol (r : I) (hr : r = 0 ∨ r = 1) : ∃ c : Fin 2,
      ∀ s : I, f (r, s) = (q c).toContinuousPath s := by
    rcases hr with rfl | rfl
    · exact ⟨0, fun s => by simpa using hq 0 s⟩
    · exact ⟨1, fun s => by simpa using hq 1 s⟩
  have hallowed (s r : I) (hr : r = 0 ∨ r = 1) (hs : (s : ℝ) ∉ S) (i : ι) :
      f (s, r) ∉ W i ∧ f (r, s) ∉ W i := by
    obtain ⟨c, hc⟩ := hrow r hr
    obtain ⟨d, hd⟩ := hcol r hr
    rw [hc, hd]
    exact ⟨hsafe (.inl c) s hs i, hsafe (.inr d) s hs i⟩
  have hsample (s t : I) (r : I) (hr : r = 0 ∨ r = 1) (hst : s ≤ t)
      (hs : (s : ℝ) ∉ S) (ht : (t : ℝ) ∉ S) (hsep : ∀ τ ∈ T, τ ≤ s ∨ t ≤ τ) :
      AdmissibleSegment ⟨f (s, r), fun i => (hallowed s r hr hs i).1⟩
        ⟨f (t, r), fun i => (hallowed t r hr ht i).1⟩ ∧
      AdmissibleSegment ⟨f (r, s), fun i => (hallowed s r hr hs i).2⟩
        ⟨f (r, t), fun i => (hallowed t r hr ht i).2⟩ := by
    obtain ⟨c, hc⟩ := hrow r hr
    obtain ⟨d, hd⟩ := hcol r hr
    have hsplit (k : ℕ) (hk : k < L) :
        1 / 2 ^ (k + 1) ≤ (s : ℝ) ∨ (t : ℝ) ≤ 1 / 2 ^ (k + 1) := by
      obtain ⟨τ, hτ, he⟩ := hbreak k hk
      rw [← he]
      exact hsep τ hτ
    have hreg (a : Fin 2 × Fin 2) :=
      notMem_singularSupport_of_forall_notMem (fun i => (hpoly i).isClosed) (x a).notMem
    exact ⟨(p c).admissibleSegment_of_toContinuousPath (hreg (0, c)) hst
        (fun k hk => hsplit k (hk.trans_le (hpL c))) (hc s) (hc t),
      (q d).admissibleSegment_of_toContinuousPath (hreg (d, 0)) hst
        (fun k hk => hsplit k (hk.trans_le (hqL d))) (hd s) (hd t)⟩
  obtain ⟨n, t, hn, ht0, hmono, ht1, -, htT, rest⟩ :=
    exists_admissible_filling_grid_of_sides hpoly hdim f S hS h0 h1 hallowed T hT hsample U hU hη
  refine ⟨n, t, hn, ht0, hmono, ht1, fun c k hk => ?_, rest⟩
  obtain ⟨τ, hτ, he⟩ := hbreak k
    (hk.elim (fun hk => hk.trans_le (hpL c)) (fun hk => hk.trans_le (hqL c)))
  obtain ⟨a, ha, hea⟩ := htT τ hτ
  exact ⟨a, ha, by rw [hea, he]⟩

end TauCeti.WallComplement
