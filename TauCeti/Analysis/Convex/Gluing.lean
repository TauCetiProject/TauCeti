/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Properties of open sets that glue across convex overlaps

Let `L` be a property of subsets of a finite-dimensional real normed space `X`, inherited by
subsets, which holds on a neighbourhood of each point of a nonempty compact convex set `K`. Suppose
that `L` glues across convex overlaps: whenever it holds on two convex open sets `U` and `V`, it
holds on a neighbourhood of `A ∪ B` for all closed `A ⊆ U` and `B ⊆ V`. Then `L` holds on a
neighbourhood of `K` (`IsCompact.exists_isOpen_superset_of_convex_glue`).

The typical `L` asks for a local object over the set, such as an isomorphism of two spaces fibred
over `X` defined over it, which is unique up to automorphisms classified on convex sets. Two such
objects over convex sets then differ over their convex overlap by an automorphism of the
classified kind, which can be cut off to correct one of them, whereas over a nonconvex overlap the
comparison can carry an obstruction. The theorem is the gluing step of Delzant's classification of
symplectic toric manifolds, where `X` is the dual of the Lie algebra of the torus and `K` is the
moment polytope.

The proof sweeps `K` one coordinate at a time. In linear coordinates `x₁, …, xₙ` on `X`, by
downward induction on `m` every point `c` has an `r > 0` such that `L` holds near the part of `K`
in the slab `|xᵢ - cᵢ| ≤ r` for `i < m`; for `m = n` this slab is a small cube. To pass from `m + 1`
to `m`, cover the compact range of `x_m` on `K` by finitely many intervals over which the slabs of
`m + 1` coordinates are known, and add these pieces one after another in increasing order of
`x_m`. The part `{x_m ≤ s}` already treated and the next piece `{s ≤ x_m ≤ s + δ}` are compact
convex sets, so they have convex neighbourhoods inside the sets where `L` holds, across which
`L` glues. For `m = 0` the slab is all of `X`.

## Main results

* `IsCompact.exists_isOpen_superset_of_convex_glue`: a property of open sets that holds locally,
  passes to subsets and glues across convex overlaps holds on a neighbourhood of every nonempty
  compact convex set.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
-/

public section

open Set Metric Module

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {n : ℕ}

/-- The slab `|xᵢ - cᵢ| ≤ r` for the coordinates `i < m` read through `e`. -/
private def slab (e : X ≃L[ℝ] (Fin n → ℝ)) (m : ℕ) (c : X) (r : ℝ) : Set X :=
  {x | ∀ i : Fin n, (i : ℕ) < m → e x i ∈ Icc (e c i - r) (e c i + r)}

private theorem isClosed_slab (e : X ≃L[ℝ] (Fin n → ℝ)) (m : ℕ) (c : X) (r : ℝ) :
    IsClosed (slab e m c r) := by
  simp only [slab, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_Icc.preimage ((continuous_apply i).comp e.continuous)

private theorem convex_slab (e : X ≃L[ℝ] (Fin n → ℝ)) (m : ℕ) (c : X) (r : ℝ) :
    Convex ℝ (slab e m c r) := by
  simp only [slab, ofPred_forall]
  exact convex_iInter fun i ↦ convex_iInter fun _ ↦
    (convex_Icc _ _).is_linear_preimage ((LinearMap.proj i).comp e.toLinearMap).isLinear

variable {K : Set X} {L : Set X → Prop}

/-- The base of the sweep: a small cube around any point. -/
private theorem exists_slab_self (hK : IsCompact K) (hL : L ∅)
    (hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ L U) (e : X ≃L[ℝ] (Fin n → ℝ)) (c : X) :
    ∃ r > 0, ∃ O, IsOpen O ∧ slab e n c r ∩ K ⊆ O ∧ L O := by
  -- An open `W ∋ c` over whose trace on `K` the property holds.
  obtain ⟨W, hW, hcW, O, hO, hWO, hLO⟩ :
      ∃ W, IsOpen W ∧ c ∈ W ∧ ∃ O, IsOpen O ∧ W ∩ K ⊆ O ∧ L O := by
    by_cases hc : c ∈ K
    · obtain ⟨U, hU, hcU, hLU⟩ := hloc c hc
      exact ⟨U, hU, hcU, U, hU, inter_subset_left, hLU⟩
    · exact ⟨Kᶜ, hK.isClosed.isOpen_compl, hc, ∅, isOpen_empty, by simp, hL⟩
  -- A small cube around `c` lies in `W`.
  obtain ⟨ε, hε, hεW⟩ :=
    Metric.isOpen_iff.1 (hW.preimage e.symm.continuous) (e c) (by simpa using hcW)
  refine ⟨ε / 2, half_pos hε, O, hO, fun x hx ↦ hWO ⟨?_, hx.2⟩, hLO⟩
  have hx' : e x ∈ ball (e c) ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    have hi := hx.1 i i.isLt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hi.1, hi.2]
  simpa using hεW hx'

/-- The sweep along a continuous linear functional `f`: if `L` holds near every nonempty piece
`{s ≤ f ≤ s + δ}` of a compact convex set `C`, it holds near `C`. -/
private theorem exists_isOpen_superset_of_sweep {C : Set X} (hC : IsCompact C)
    (hCc : Convex ℝ C) (hL : L ∅) (hmono : ∀ ⦃U V⦄, V ⊆ U → L U → L V)
    (hglue : ∀ ⦃U V⦄, IsOpen U → IsOpen V → Convex ℝ U → Convex ℝ V → L U → L V →
      ∀ ⦃A B⦄, IsClosed A → IsClosed B → A ⊆ U → B ⊆ V → ∃ O, IsOpen O ∧ A ∪ B ⊆ O ∧ L O)
    (f : X →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpiece : ∀ s, (C ∩ ({x | s ≤ f x} ∩ {x | f x ≤ s + δ})).Nonempty →
      ∃ O, IsOpen O ∧ C ∩ ({x | s ≤ f x} ∩ {x | f x ≤ s + δ}) ⊆ O ∧ L O) :
    ∃ O, IsOpen O ∧ C ⊆ O ∧ L O := by
  have hF : IsCompact (f '' C) := hC.image f.continuous
  obtain ⟨a, ha⟩ := hF.bddBelow
  obtain ⟨b, hb⟩ := hF.bddAbove
  -- Sweep in steps of `δ` from below the range of `f` on `C`.
  have hsweep (k : ℕ) : ∃ O, IsOpen O ∧ C ∩ {x | f x ≤ a - 1 + k * δ} ⊆ O ∧ L O := by
    induction k with
    | zero =>
      refine ⟨∅, isOpen_empty, fun x hx ↦ ?_, hL⟩
      have hax := ha (mem_image_of_mem f hx.1)
      have hxa : f x ≤ a - 1 + ((0 : ℕ) : ℝ) * δ := hx.2
      rw [Nat.cast_zero, zero_mul, add_zero] at hxa
      linarith
    | succ k ih =>
      obtain ⟨O, hO, hAO, hLO⟩ := ih
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      generalize a - 1 + k * δ = s at hAO ⊢
      -- The part treated so far, and the next piece.
      set A := C ∩ {x | f x ≤ s}
      set B := C ∩ ({x | s ≤ f x} ∩ {x | f x ≤ s + δ})
      have hsub : C ∩ {x | f x ≤ s + δ} ⊆ A ∪ B := fun x hx ↦ by
        rcases le_or_gt (f x) s with h | h
        exacts [.inl ⟨hx.1, h⟩, .inr ⟨hx.1, h.le, hx.2⟩]
      rcases B.eq_empty_or_nonempty with hBe | hBn
      · exact ⟨O, hO, fun x hx ↦ hAO (by simpa [hBe] using hsub hx), hLO⟩
      obtain ⟨O', hO', hBO, hLO'⟩ := hpiece s hBn
      have hAc : IsCompact A := hC.inter_right (isClosed_le f.continuous continuous_const)
      have hBc : IsCompact B := hC.inter_right
        ((isClosed_le continuous_const f.continuous).inter
          (isClosed_le f.continuous continuous_const))
      have hAcv : Convex ℝ A := hCc.inter (convex_halfSpace_le f.toLinearMap.isLinear s)
      have hBcv : Convex ℝ B := hCc.inter ((convex_halfSpace_ge f.toLinearMap.isLinear s).inter
        (convex_halfSpace_le f.toLinearMap.isLinear _))
      -- Glue across convex neighbourhoods of the two compact convex pieces.
      obtain ⟨εA, hεA, hAO'⟩ := hAc.exists_thickening_subset_open hO hAO
      obtain ⟨εB, hεB, hBO'⟩ := hBc.exists_thickening_subset_open hO' hBO
      obtain ⟨O'', hO'', hABO'', hLO''⟩ := hglue isOpen_thickening isOpen_thickening
        (hAcv.thickening εA) (hBcv.thickening εB) (hmono hAO' hLO) (hmono hBO' hLO')
        hAc.isClosed hBc.isClosed (self_subset_thickening hεA A) (self_subset_thickening hεB B)
      exact ⟨O'', hO'', hsub.trans hABO'', hLO''⟩
  -- After finitely many steps the sweep has passed the range of `f` on `C`.
  obtain ⟨k, hk⟩ := exists_nat_gt ((b - a + 1) / δ)
  obtain ⟨O, hO, hKO, hLO⟩ := hsweep k
  refine ⟨O, hO, fun x hx ↦ hKO ⟨hx, ?_⟩, hLO⟩
  have hbx := hb (mem_image_of_mem f hx)
  have hax := ha (mem_image_of_mem f hx)
  rw [div_lt_iff₀ hδ] at hk
  simp only [mem_ofPred_eq]
  linarith

/-- The inductive step of the sweep: slabs of `m + 1` coordinates give slabs of `m`
coordinates. -/
private theorem exists_slab_of_succ (hK : IsCompact K) (hKc : Convex ℝ K) (hL : L ∅)
    (hmono : ∀ ⦃U V⦄, V ⊆ U → L U → L V)
    (hglue : ∀ ⦃U V⦄, IsOpen U → IsOpen V → Convex ℝ U → Convex ℝ V → L U → L V →
      ∀ ⦃A B⦄, IsClosed A → IsClosed B → A ⊆ U → B ⊆ V → ∃ O, IsOpen O ∧ A ∪ B ⊆ O ∧ L O)
    (e : X ≃L[ℝ] (Fin n → ℝ)) {m : ℕ} (hm : m < n)
    (hP : ∀ c, ∃ r > 0, ∃ O, IsOpen O ∧ slab e (m + 1) c r ∩ K ⊆ O ∧ L O) (c : X) :
    ∃ r > 0, ∃ O, IsOpen O ∧ slab e m c r ∩ K ⊆ O ∧ L O := by
  set j : Fin n := ⟨m, hm⟩
  set f : X →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  -- The point `c' t` agrees with `c` except for its coordinate `j`, which is `t`.
  set c' : ℝ → X := fun t ↦ e.symm (Function.update (e c) j t)
  have hc' (t : ℝ) (i : Fin n) : e (c' t) i = Function.update (e c) j t i := by simp [c']
  choose r' hr' O' hO' hKO' hLO' using fun t ↦ hP (c' t)
  -- Finitely many intervals `(t - r' t, t + r' t)` cover the compact range of `f` on `K`, and
  -- intervals of length `δ` meeting this range lie in one of them.
  have hF : IsCompact (f '' K) := hK.image f.continuous
  obtain ⟨T, hT⟩ := hF.elim_finite_subcover (fun t ↦ Ioo (t - r' t) (t + r' t))
    (fun _ ↦ isOpen_Ioo) fun y _ ↦ mem_iUnion.2 ⟨y, by simp [hr' y]⟩
  obtain ⟨r, hr, hrT⟩ : ∃ r > 0, ∀ t ∈ T, r ≤ r' t := by
    rcases T.eq_empty_or_nonempty with hTe | hTn
    · exact ⟨1, one_pos, by simp [hTe]⟩
    · obtain ⟨t₀, -, ht₀⟩ := T.exists_min_image r' hTn
      exact ⟨r' t₀, hr' t₀, ht₀⟩
  obtain ⟨δ, hδ, hδT⟩ := lebesgue_number_lemma_of_metric hF
    (c := fun t : T ↦ Ioo ((t : ℝ) - r' t) (t + r' t)) (fun _ ↦ isOpen_Ioo) fun y hy ↦ by
      obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hT hy)
      exact mem_iUnion.2 ⟨⟨t, ht⟩, hyt⟩
  -- Sweep the slab of `m` coordinates along `f`, by pieces in slabs of `m + 1` coordinates.
  refine ⟨r, hr, exists_isOpen_superset_of_sweep (hK.inter_left (isClosed_slab e m c r))
    ((convex_slab e m c r).inter hKc) hL hmono hglue f (half_pos hδ) fun s ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨⟨t, ht⟩, hyt⟩ := hδT (f y) (mem_image_of_mem f hy.1.2)
  refine ⟨O' t, hO' t, fun x hx ↦ hKO' t ⟨fun i hi ↦ ?_, hx.1.2⟩, hLO' t⟩
  rw [hc']
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [Function.update_of_ne (fun h ↦ by simp [h, j] at hi)]
    have hxi := hx.1.1 i hi
    have hrt := hrT t ht
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  · obtain rfl : i = j := Fin.ext hi
    rw [Function.update_self]
    have hxy : f x ∈ ball (f y) δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      obtain ⟨hx₁, hx₂⟩ : s ≤ f x ∧ f x ≤ s + δ / 2 := hx.2
      obtain ⟨hy₁, hy₂⟩ : s ≤ f y ∧ f y ≤ s + δ / 2 := hy.2
      constructor <;> linarith
    exact Ioo_subset_Icc_self (hyt hxy)

/-- **Gluing across convex overlaps.** Let `L` be a property of subsets of a finite-dimensional
real normed space `X`, inherited by subsets, which holds on a neighbourhood of each point of a
nonempty compact convex set `K`. Suppose that whenever `L` holds on two convex open sets `U` and
`V`, it holds on a neighbourhood of `A ∪ B` for all closed `A ⊆ U` and `B ⊆ V`. Then `L` holds on
a neighbourhood of `K`. -/
theorem IsCompact.exists_isOpen_superset_of_convex_glue [FiniteDimensional ℝ X] (hK : IsCompact K)
    (hKc : Convex ℝ K) (hK₀ : K.Nonempty) (hmono : ∀ ⦃U V⦄, V ⊆ U → L U → L V)
    (hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ L U)
    (hglue : ∀ ⦃U V⦄, IsOpen U → IsOpen V → Convex ℝ U → Convex ℝ V → L U → L V →
      ∀ ⦃A B⦄, IsClosed A → IsClosed B → A ⊆ U → B ⊆ V → ∃ O, IsOpen O ∧ A ∪ B ⊆ O ∧ L O) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ L O := by
  have hL : L ∅ := by
    obtain ⟨x, hx⟩ := hK₀
    obtain ⟨U, -, -, hU⟩ := hloc x hx
    exact hmono (empty_subset U) hU
  let e : X ≃L[ℝ] (Fin (finrank ℝ X) → ℝ) := (Module.finBasis ℝ X).equivFunL
  -- By downward induction, slabs of `m` coordinates around every point.
  have hP (m : ℕ) (hm : m ≤ finrank ℝ X) (c : X) :
      ∃ r > 0, ∃ O, IsOpen O ∧ slab e m c r ∩ K ⊆ O ∧ L O :=
    Nat.decreasingInduction
      (motive := fun m _ ↦ ∀ c, ∃ r > 0, ∃ O, IsOpen O ∧ slab e m c r ∩ K ⊆ O ∧ L O)
      (fun _ hm ih ↦ exists_slab_of_succ hK hKc hL hmono hglue e hm ih)
      (exists_slab_self hK hL hloc e) hm c
  -- The slab of no coordinates is everything.
  obtain ⟨r, -, O, hO, hKO, hLO⟩ := hP 0 (Nat.zero_le _) 0
  exact ⟨O, hO, fun x hx ↦ hKO ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hx⟩, hLO⟩
