/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.Dynamics.LocalProduct
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Dynamics.PseudoOrbit
import TauCeti.Topology.Homeomorph.Semiconj

/-!
# Shadowing and closing for homeomorphisms with hyperbolic local product structure

An `α`-*pseudo-orbit* of a map `f` is a sequence `x` with `dist (f (x n)) (x (n + 1)) < α` for
every `n`: each step follows `f` up to an error `α`. A point `y` `β`-*shadows* it when
`dist (f^[n] y) (x n) ≤ β` for every `n`. This file proves that a uniformly continuous
homeomorphism `f` with hyperbolic local product structure (Bowen's axioms (A2) and (A3),
`Homeomorph.HasHyperbolicLocalProductStructure`) has the shadowing property for finite
pseudo-orbits: for every `β > 0` there is `α > 0` such that every finite `α`-pseudo-orbit is
`β`-shadowed by a true orbit, where `α` does not depend on the length. An infinite pseudo-orbit need
not be shadowed: for `f x = 2 x` on `(0, ∞)` a constant sequence `c` has error `c`, however
small `c` is, but every true orbit is unbounded. On a compact space bi-infinite pseudo-orbits are
shadowed as well, and on a compact metric space the shadowing point is unique at scales up to half
an expansivity constant. Applied to periodic pseudo-orbits, this gives the closing lemma: an orbit
that nearly returns to its starting point is followed by a periodic orbit.

Shadowing and closing are the tools from which density of periodic points, spectral
decomposition and specification are derived for such homeomorphisms.

The proof of shadowing glues the pseudo-orbit at the times `0, N, 2N, …` with the local product
structure: the point `y j` is taken in `W^s_δ(x (j N)) ∩ W^u_δ(f^N (y (j - 1)))`. The forward
contraction (A3) along local stable sets keeps `f^N (y (j - 1))` close enough to `x (j N)` for
this intersection to be nonempty, and the backward contraction along local unstable sets makes
the distances between consecutive pulled back points `f^(-j N) (y j)` bounded by a geometric
sequence. The last of these points shadows a finite pseudo-orbit. On a compact space, a limit of
points shadowing longer and longer finite parts shadows a bi-infinite pseudo-orbit.

## Main results

* `Homeomorph.HasHyperbolicLocalProductStructure.exists_forall_dist_iterate_le`: shadowing of
  finite pseudo-orbits, for a homeomorphism that is uniformly continuous.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_forall_dist_zpow_le`: shadowing of
  bi-infinite pseudo-orbits on a compact space.
* `Homeomorph.HasHyperbolicLocalProductStructure.existsUnique_forall_dist_zpow_le`: on a compact
  metric space, at scales up to half an expansivity constant the shadowing point of a bi-infinite
  pseudo-orbit is unique.
* `Homeomorph.HasHyperbolicLocalProductStructure.exists_isPeriodicPt_forall_dist_iterate_le`:
  the closing lemma, on a compact metric space.
* `exists_isPeriodicPt_forall_dist_iterate_le_of_apply_eq`, in the namespace
  `Homeomorph.HasHyperbolicLocalProductStructure`: on a compact metric space, a pseudo-orbit that
  returns to its starting point is shadowed by a periodic orbit.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397: the axioms (A2) and (A3), the closing property 2.5 and the gluing of orbit
  segments by brackets in the proof of 2.10.
* R. Bowen, *Equilibrium states and the ergodic theory of Anosov diffeomorphisms*, Lecture Notes
  in Mathematics 470, Springer (1975), Chapter 3: the shadowing lemma.
* A. Katok and B. Hasselblatt, *Introduction to the modern theory of dynamical systems*,
  Cambridge University Press (1995), Section 18.1.
-/

public section

open Function Set Filter
open scoped Topology

namespace Homeomorph.HasHyperbolicLocalProductStructure

open TauCeti

variable {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}

/-- The chain of brackets along a pseudo-orbit `x`, glued at the times `0, N, 2N, …`: if (A3)
brings `δ`-close points of a local stable set `e / 2`-close after `N` steps and `f^[N] (x (j N))`
is `e / 2`-close to `x ((j + 1) N)`, then there are points `y j ∈ W^s_δ(x (j N))`, starting at
`x 0`, with `y (j + 1) ∈ W^u_δ(f^[N] (y j))`. -/
private theorem exists_bracket_chain {δ δs e c ρ : ℝ} {N : ℕ} (hδ : 0 ≤ δ) (hδs : δ ≤ δs)
    (hc : 0 ≤ c) (hρ : 0 ≤ ρ)
    (hprod : ∀ ⦃a b : X⦄, dist a b < e →
      (localStableSet f a δ ∩ f.localUnstableSet b δ).Nonempty)
    (hs : ∀ ⦃a b : X⦄, b ∈ localStableSet f a δs →
      ∀ n : ℕ, dist (f^[n] a) (f^[n] b) ≤ c * ρ ^ n * dist a b)
    (hN : c * ρ ^ N * δ < e / 2) (x : ℕ → X)
    (hx : ∀ j, dist (f^[N] (x (j * N))) (x ((j + 1) * N)) < e / 2) :
    ∃ y : ℕ → X, y 0 = x 0 ∧ (∀ j, y j ∈ localStableSet f (x (j * N)) δ) ∧
      ∀ j, y (j + 1) ∈ f.localUnstableSet (f^[N] (y j)) δ := by
  -- a choice of a point of `W^s_δ(a) ∩ W^u_δ(b)` for all `e`-close `a` and `b`
  have hbr (a b : X) : ∃ w, dist a b < e → w ∈ localStableSet f a δ ∩ f.localUnstableSet b δ :=
    if h : dist a b < e then (hprod h).imp fun _ hw _ ↦ hw else ⟨a, fun h' ↦ (h h').elim⟩
  choose br hbr using hbr
  obtain ⟨y, hy0, hysucc⟩ : ∃ y : ℕ → X,
      y 0 = x 0 ∧ ∀ j, y (j + 1) = br (x ((j + 1) * N)) (f^[N] (y j)) :=
    ⟨fun j ↦ Nat.rec (x 0) (fun j yj ↦ br (x ((j + 1) * N)) (f^[N] yj)) j, rfl, fun _ ↦ rfl⟩
  -- if `y j` lies in `W^s_δ(x (j N))`, then `f^[N] (y j)` is `e`-close to `x ((j + 1) N)`
  have hclose (j : ℕ) (hj : y j ∈ localStableSet f (x (j * N)) δ) :
      dist (x ((j + 1) * N)) (f^[N] (y j)) < e := by
    have h₂ : dist (f^[N] (x (j * N))) (f^[N] (y j)) < e / 2 :=
      calc dist (f^[N] (x (j * N))) (f^[N] (y j))
          ≤ c * ρ ^ N * dist (x (j * N)) (y j) := hs (localStableSet_mono hδs hj) N
        _ ≤ c * ρ ^ N * δ := by gcongr; exact dist_le_of_mem_localStableSet hj
        _ < e / 2 := hN
    calc dist (x ((j + 1) * N)) (f^[N] (y j))
        ≤ dist (f^[N] (x (j * N))) (x ((j + 1) * N)) + dist (f^[N] (x (j * N))) (f^[N] (y j)) :=
          dist_triangle_left _ _ _
      _ < e / 2 + e / 2 := add_lt_add (hx j) h₂
      _ = e := add_halves e
  have hys (j : ℕ) : y j ∈ localStableSet f (x (j * N)) δ := by
    induction j with
    | zero => rw [hy0, zero_mul]; exact mem_localStableSet_self hδ
    | succ j ih => rw [hysucc]; exact (hbr _ _ (hclose j ih)).1
  refine ⟨y, hy0, hys, fun j ↦ ?_⟩
  rw [hysucc]
  exact (hbr _ _ (hclose j (hys j))).2

/-- One step of the geometric series in the shadowing estimate: pulled back to a time
`t < (k + 1) N`, the consecutive points `y (k + i)` and `y (k + i + 1)` of a chain of brackets
are `c δ ρ ^ i`-close, by the backward contraction (A3) along local unstable sets. -/
private theorem dist_zpow_bracket_chain_le {δ δs c ρ : ℝ} {N : ℕ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hc : 0 ≤ c) (hδs : δ ≤ δs)
    (hun : ∀ ⦃a b : X⦄, b ∈ f.localUnstableSet a δs →
      ∀ n : ℕ, dist (f.symm^[n] a) (f.symm^[n] b) ≤ c * ρ ^ n * dist a b)
    {y : ℕ → X} (hyu : ∀ j, y (j + 1) ∈ f.localUnstableSet (f^[N] (y j)) δ)
    {k t : ℕ} (ht : t < (k + 1) * N) (i : ℕ) :
    dist ((f ^ ((t : ℤ) - (((k + i) * N : ℕ) : ℤ))) (y (k + i)))
      ((f ^ ((t : ℤ) - (((k + (i + 1)) * N : ℕ) : ℤ))) (y (k + (i + 1)))) ≤ c * δ * ρ ^ i := by
  obtain ⟨m, hm⟩ : ∃ m, (k + i + 1) * N = t + m := Nat.exists_eq_add_of_le (by nlinarith)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ht
  have him : i ≤ m := by nlinarith [Nat.le_mul_of_pos_right i hN]
  have he₁ : (t : ℤ) - (((k + i) * N : ℕ) : ℤ) = -(m : ℤ) + (N : ℤ) := by
    push_cast at hm ⊢
    linarith
  have he₂ : (t : ℤ) - (((k + (i + 1)) * N : ℕ) : ℤ) = -(m : ℤ) := by
    push_cast at hm ⊢
    linarith
  rw [he₁, he₂, ← zpow_iterate_apply, coe_zpow_neg_natCast, ← add_assoc]
  calc dist (f.symm^[m] (f^[N] (y (k + i)))) (f.symm^[m] (y (k + i + 1)))
      ≤ c * ρ ^ m * dist (f^[N] (y (k + i))) (y (k + i + 1)) :=
        hun (localUnstableSet_mono hδs (hyu (k + i))) m
    _ ≤ c * ρ ^ i * δ := by
        gcongr c * ?_ * ?_
        · exact pow_le_pow_of_le_one hρ₀ hρ₁.le him
        · exact dist_le_of_mem_localUnstableSet (hyu (k + i))
    _ = c * δ * ρ ^ i := by ring

/-- The shadowing estimate for a chain of brackets `y` along a pseudo-orbit `x` glued at the times
`0, N, 2N, …`: the point `y K` pulled back to time zero follows `x` up to time `K N`, within the
sum of a geometric series, the radius `δ` of the local stable sets, and the drift `γ` of the
pseudo-orbit over fewer than `N` steps. -/
private theorem dist_iterate_zpow_bracket_chain_le {δ δs c ρ γ : ℝ} {N : ℕ} (hN : 0 < N)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hc : 0 ≤ c) (hδs : δ ≤ δs)
    (hun : ∀ ⦃a b : X⦄, b ∈ f.localUnstableSet a δs →
      ∀ n : ℕ, dist (f.symm^[n] a) (f.symm^[n] b) ≤ c * ρ ^ n * dist a b)
    {x y : ℕ → X} (hd : ∀ m, ∀ r < N, dist (f^[r] (x m)) (x (m + r)) ≤ γ)
    (hys : ∀ j, y j ∈ localStableSet f (x (j * N)) δ)
    (hyu : ∀ j, y (j + 1) ∈ f.localUnstableSet (f^[N] (y j)) δ) {K t : ℕ} (ht : t ≤ K * N) :
    dist (f^[t] ((f ^ (-((K * N : ℕ) : ℤ))) (y K))) (x t) ≤ c * δ / (1 - ρ) + (δ + γ) := by
  -- write `t = k N + r` with `r < N`, so that `k ≤ K`
  obtain ⟨k, r, hrN, rfl⟩ : ∃ k r, r < N ∧ t = k * N + r :=
    ⟨t / N, t % N, Nat.mod_lt t hN, by rw [mul_comm]; exact (Nat.div_add_mod t N).symm⟩
  have hkK : k ≤ K := by
    by_contra! h
    nlinarith
  have hδ : 0 ≤ δ := dist_nonneg.trans (dist_le_of_mem_localStableSet (hys 0))
  -- the points `y (k + i)` pulled back to time `t`
  set g : ℕ → X := fun i ↦ (f ^ (((k * N + r : ℕ) : ℤ) - (((k + i) * N : ℕ) : ℤ))) (y (k + i))
  have hgK : g (K - k) = f^[k * N + r] ((f ^ (-((K * N : ℕ) : ℤ))) (y K)) := by
    simp only [g]
    rw [Nat.add_sub_cancel' hkK, iterate_zpow_apply, sub_eq_add_neg]
  have hg0 : g 0 = f^[r] (y k) := by
    have he : ((k * N + r : ℕ) : ℤ) - (((k + 0) * N : ℕ) : ℤ) = (r : ℤ) := by
      push_cast
      ring
    simp only [g]
    rw [he, zpow_natCast, coe_pow, add_zero]
  have hsum : dist (g 0) (g (K - k)) ≤ c * δ / (1 - ρ) :=
    calc dist (g 0) (g (K - k)) ≤ ∑ i ∈ Finset.Ico 0 (K - k), dist (g i) (g (i + 1)) :=
          dist_le_Ico_sum_dist g (Nat.zero_le _)
      _ ≤ ∑ i ∈ Finset.Ico 0 (K - k), c * δ * ρ ^ i := Finset.sum_le_sum fun i _ ↦
          dist_zpow_bracket_chain_le hρ₀ hρ₁ hc hδs hun hyu (by nlinarith) i
      _ = c * δ * ∑ i ∈ Finset.Ico 0 (K - k), ρ ^ i := (Finset.mul_sum _ _ _).symm
      _ ≤ c * δ * (ρ ^ 0 / (1 - ρ)) := by
          exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hρ₀ hρ₁) (mul_nonneg hc hδ)
      _ = c * δ / (1 - ρ) := by rw [pow_zero]; ring
  have hfirst : dist (g 0) (x (k * N + r)) ≤ δ + γ := by
    rw [hg0]
    calc dist (f^[r] (y k)) (x (k * N + r))
        ≤ dist (f^[r] (x (k * N))) (f^[r] (y k)) + dist (f^[r] (x (k * N))) (x (k * N + r)) :=
          dist_triangle_left _ _ _
      _ ≤ δ + γ := add_le_add (mem_localStableSet_iff.1 (hys k) r) (hd (k * N) r hrN)
  rw [← hgK]
  calc dist (g (K - k)) (x (k * N + r))
      ≤ dist (g 0) (g (K - k)) + dist (g 0) (x (k * N + r)) := dist_triangle_left _ _ _
    _ ≤ c * δ / (1 - ρ) + (δ + γ) := add_le_add hsum hfirst

/-- Shadowing of pseudo-orbits defined at all times, by points shadowing them up to an arbitrary
finite time. -/
private theorem exists_forall_dist_iterate_le_of_forall
    (hf : f.HasHyperbolicLocalProductStructure) (hu : UniformContinuous f) {β : ℝ} (hβ : 0 < β) :
    ∃ α > 0, ∀ x : ℕ → X, (∀ n, dist (f (x n)) (x (n + 1)) < α) →
      ∀ K, ∃ y, ∀ t ≤ K, dist (f^[t] y) (x t) ≤ β := by
  obtain ⟨δs, hδs, ρ, ⟨hρ₀, hρ₁⟩, c, hc, hs, hun⟩ := hf.contraction
  have hc₀ : 0 < c := by linarith
  have hρ' : 0 < 1 - ρ := by linarith
  -- the radius `δ` of the brackets, chosen so that the accumulated error is at most `β / 2`
  set C : ℝ := 1 + c / (1 - ρ) with hC
  have hC₀ : 0 < C := add_pos_of_pos_of_nonneg one_pos (div_nonneg hc₀.le hρ'.le)
  set δ : ℝ := min δs (β / (2 * C))
  have hδ : 0 < δ := lt_min hδs (by positivity)
  have hCδ : C * δ ≤ β / 2 := by
    calc C * δ ≤ C * (β / (2 * C)) := by gcongr; exact min_le_right _ _
      _ = β / 2 := by field_simp
  obtain ⟨e, he, hprod⟩ := hf.inter_nonempty δ hδ
  -- the gluing period `N`, long enough for (A3) to bring `δ`-close points `e / 2`-close
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < e / 2 / (c * δ) by positivity) hρ₁
  have hN : c * ρ ^ (N₀ + 1) * δ < e / 2 := by
    calc c * ρ ^ (N₀ + 1) * δ ≤ c * ρ ^ N₀ * δ := by
          gcongr c * ?_ * δ
          exact pow_le_pow_of_le_one hρ₀.le hρ₁.le (Nat.le_succ N₀)
      _ < c * (e / 2 / (c * δ)) * δ := by gcongr
      _ = e / 2 := by field_simp
  obtain ⟨α, hα, hdrift⟩ := hu.exists_pos_forall_dist_iterate_lt (N₀ + 1)
    (lt_min (half_pos he) (half_pos hβ))
  refine ⟨α, hα, fun x hx K ↦ ?_⟩
  have hd := hdrift x hx
  obtain ⟨y, -, hys, hyu⟩ := exists_bracket_chain hδ.le (min_le_left _ _) hc₀.le hρ₀.le hprod hs
    hN x fun j ↦ by
      simpa only [add_one_mul] using (hd (j * (N₀ + 1)) (N₀ + 1) le_rfl).trans_le (min_le_left _ _)
  refine ⟨(f ^ (-((K * (N₀ + 1) : ℕ) : ℤ))) (y K), fun t ht ↦ ?_⟩
  calc _ ≤ c * δ / (1 - ρ) + (δ + β / 2) :=
        dist_iterate_zpow_bracket_chain_le (Nat.succ_pos N₀) hρ₀.le hρ₁ hc₀.le (min_le_left _ _)
          hun (fun m r hr ↦ ((hd m r hr.le).trans_le (min_le_right _ _)).le) hys hyu
          (ht.trans (Nat.le_mul_of_pos_right K (Nat.succ_pos N₀)))
    _ = C * δ + β / 2 := by rw [hC]; ring
    _ ≤ β := by linarith

/-- **Shadowing lemma** for finite pseudo-orbits: for a uniformly continuous homeomorphism `f` with
hyperbolic local product structure and every `β > 0` there is `α > 0` such that every finite
`α`-pseudo-orbit `x 0, …, x m` of `f` is `β`-shadowed by the orbit of some point `y`. -/
theorem exists_forall_dist_iterate_le (hf : f.HasHyperbolicLocalProductStructure)
    (hu : UniformContinuous f) {β : ℝ} (hβ : 0 < β) :
    ∃ α > 0, ∀ (x : ℕ → X) (m : ℕ), (∀ n < m, dist (f (x n)) (x (n + 1)) < α) →
      ∃ y, ∀ n ≤ m, dist (f^[n] y) (x n) ≤ β := by
  obtain ⟨α, hα, h⟩ := exists_forall_dist_iterate_le_of_forall hf hu hβ
  refine ⟨α, hα, fun x m hx ↦ ?_⟩
  -- continue the pseudo-orbit after time `m` by the orbit of `x m`
  obtain ⟨x', hx'le, hx'ge⟩ : ∃ x' : ℕ → X,
      (∀ n ≤ m, x' n = x n) ∧ ∀ n, m ≤ n → x' n = f^[n - m] (x m) :=
    ⟨fun n ↦ if n ≤ m then x n else f^[n - m] (x m), fun n hn ↦ by simp [hn], fun n hn ↦ by
      rcases hn.eq_or_lt with rfl | hn
      · simp
      · simp [Nat.not_le.2 hn]⟩
  have hx' (n : ℕ) : dist (f (x' n)) (x' (n + 1)) < α := by
    rcases lt_or_ge n m with hn | hn
    · rw [hx'le n hn.le, hx'le (n + 1) hn]
      exact hx n hn
    · rw [hx'ge n hn, hx'ge (n + 1) (by omega), Nat.sub_add_comm hn, iterate_succ_apply',
        dist_self]
      exact hα
  obtain ⟨y, hy⟩ := h x' hx' m
  exact ⟨y, fun n hn ↦ by rw [← hx'le n hn]; exact hy n hn⟩

/-- **Shadowing lemma** for bi-infinite pseudo-orbits: for a homeomorphism `f` of a compact space
with hyperbolic local product structure and every `β > 0` there is `α > 0` such that every
`α`-pseudo-orbit `x : ℤ → X` of `f` is `β`-shadowed by the orbit of some point `y`. -/
theorem exists_forall_dist_zpow_le [CompactSpace X] (hf : f.HasHyperbolicLocalProductStructure)
    {β : ℝ} (hβ : 0 < β) :
    ∃ α > 0, ∀ x : ℤ → X, (∀ n, dist (f (x n)) (x (n + 1)) < α) →
      ∃ y, ∀ n : ℤ, dist ((f ^ n) y) (x n) ≤ β := by
  obtain ⟨α, hα, h⟩ :=
    hf.exists_forall_dist_iterate_le (CompactSpace.uniformContinuous_of_continuous f.continuous) hβ
  refine ⟨α, hα, fun x hx ↦ ?_⟩
  -- for each `j`, a point `z j` shadowing the pseudo-orbit at the times `-j, …, j`
  have hz (j : ℕ) : ∃ z, ∀ n : ℤ, -(j : ℤ) ≤ n → n ≤ j → dist ((f ^ n) z) (x n) ≤ β := by
    obtain ⟨y, hy⟩ := h (fun l ↦ x (l - j)) (2 * j) fun l _ ↦ by
      simpa only [Nat.cast_succ, sub_add_eq_add_sub] using hx (l - j)
    refine ⟨f^[j] y, fun n hn₁ hn₂ ↦ ?_⟩
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = n + j := ⟨(n + j).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hfl : (f ^ n) (f^[j] y) = f^[l] y := by
      rw [zpow_iterate_apply, ← hl, zpow_natCast, coe_pow]
    have := hy l (by omega)
    rw [hl, add_sub_cancel_right] at this
    rwa [hfl]
  choose z hz using hz
  obtain ⟨w, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq z
  refine ⟨w, fun n ↦ ?_⟩
  have hclosed : IsClosed {v : X | dist ((f ^ n) v) (x n) ≤ β} :=
    isClosed_le ((f ^ n).continuous.dist continuous_const) continuous_const
  refine hclosed.mem_of_tendsto hlim (eventually_atTop.2 ⟨n.natAbs, fun j hj ↦ ?_⟩)
  have hφj : j ≤ φ j := hφ.id_le j
  exact hz (φ j) n (by omega) (by omega)

end Homeomorph.HasHyperbolicLocalProductStructure

namespace Homeomorph.HasHyperbolicLocalProductStructure

open TauCeti

variable {X : Type*} [MetricSpace X] {f : X ≃ₜ X}

/-- **Shadowing lemma** with uniqueness: for a homeomorphism `f` of a compact metric space with
hyperbolic local product structure, expansive with constant `δ`, and every `β > 0` with
`2 β ≤ δ`, some `α > 0` makes every bi-infinite `α`-pseudo-orbit of `f` `β`-shadowed by exactly
one orbit. By `Homeomorph.isExpansive_toEquiv_of_contraction`, `δ` can be the scale `δ*` of the
contraction axiom (A3). -/
theorem existsUnique_forall_dist_zpow_le [CompactSpace X]
    (hf : f.HasHyperbolicLocalProductStructure) {δ β : ℝ} (hexp : IsExpansive f.toEquiv δ)
    (hβ : 0 < β) (h2β : 2 * β ≤ δ) :
    ∃ α > 0, ∀ x : ℤ → X, (∀ n, dist (f (x n)) (x (n + 1)) < α) →
      ∃! y, ∀ n : ℤ, dist ((f ^ n) y) (x n) ≤ β := by
  obtain ⟨α, hα, h⟩ := hf.exists_forall_dist_zpow_le hβ
  refine ⟨α, hα, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := h x hx
  refine ⟨y, hy, fun y' hy' ↦ hexp.subsingleton_setOf_forall_dist_le h2β x ?_ ?_⟩
  · intro n
    rw [← coe_zpow]
    exact hy' n
  · intro n
    rw [← coe_zpow]
    exact hy n

/-- **Closing lemma**: for a homeomorphism `f` of a compact metric space with hyperbolic local
product structure and every `ε > 0` there is `η > 0` such that every point `y` with
`dist (f^[m] y) y < η` has a point `z` with `f^[m] z = z` whose orbit `ε`-shadows that of `y` at
the times `0, …, m`. -/
theorem exists_isPeriodicPt_forall_dist_iterate_le [CompactSpace X]
    (hf : f.HasHyperbolicLocalProductStructure) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ (y : X) (m : ℕ), dist (f^[m] y) y < η →
      ∃ z, IsPeriodicPt f m z ∧ ∀ k ≤ m, dist (f^[k] z) (f^[k] y) ≤ ε := by
  obtain ⟨δ, hδ, hexp⟩ := hf.exists_isExpansive
  set β := min (δ / 2) (ε / 2)
  obtain ⟨α, hα, hshadow⟩ := hf.existsUnique_forall_dist_zpow_le hexp
    (lt_min (half_pos hδ) (half_pos hε)) (by linarith [min_le_left (δ / 2) (ε / 2)])
  refine ⟨min α (ε / 2), lt_min hα (half_pos hε), fun y m hy ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨y, isPeriodicPt_zero f y, fun k hk ↦ by simp [Nat.le_zero.1 hk, hε.le]⟩
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  -- the periodic pseudo-orbit `y, f y, …, f^[m - 1] y, y, …`
  obtain ⟨x, hx⟩ : ∃ x : ℤ → X, ∀ n, x n = (f ^ (n % (m : ℤ))) y := ⟨_, fun _ ↦ rfl⟩
  have hxk (k : ℕ) (hk : k < m) : x k = f^[k] y := by
    rw [hx, Int.emod_eq_of_lt (by omega) (by omega), zpow_natCast, coe_pow]
  have hxper (n : ℤ) : x (n + m) = x n := by rw [hx, hx, Int.add_emod_right]
  have hpseudo (n : ℤ) : dist (f (x n)) (x (n + 1)) < α := by
    have h₀ := Int.emod_nonneg n hm'.ne'
    have h₁ := Int.emod_lt_of_pos n hm'
    have hfx : f (x n) = (f ^ (n % (m : ℤ) + 1)) y := by
      rw [hx, add_comm, zpow_add_apply, zpow_one]
    have hsucc : (n + 1) % (m : ℤ) = (n % (m : ℤ) + 1) % m := by
      simp [Int.add_emod]
    rw [hfx, hx, hsucc]
    rcases (show n % (m : ℤ) + 1 < m ∨ n % (m : ℤ) + 1 = m by omega) with hlt | heq
    · simpa [Int.emod_eq_of_lt (by omega) hlt] using hα
    · simpa [heq, coe_pow] using hy.trans_le (min_le_left _ _)
  obtain ⟨z, hz, huniq⟩ := hshadow x hpseudo
  -- `f^[m] z` shadows the same periodic pseudo-orbit, so it is `z`
  have hper : f^[m] z = z := by
    refine huniq _ fun n ↦ ?_
    rw [zpow_iterate_apply, ← hxper]
    exact hz (n + m)
  refine ⟨z, hper, fun k hk ↦ ?_⟩
  rcases hk.lt_or_eq with hk | rfl
  · rw [← hxk k hk]
    simpa only [zpow_natCast, coe_pow] using (hz k).trans (min_le_right _ _) |>.trans
      (half_le_self hε.le)
  · rw [hper]
    have hz0 : dist z y ≤ ε / 2 := by
      simpa [hx] using (hz 0).trans (min_le_right _ _)
    calc dist z (f^[k] y) ≤ dist z y + dist (f^[k] y) y := dist_triangle_right _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hz0 (hy.le.trans (min_le_right _ _))
      _ = ε := add_halves ε

/-- **Shadowing lemma** for periodic pseudo-orbits: for a homeomorphism `f` of a compact metric
space with hyperbolic local product structure and every `ε > 0` there is `α > 0` such that every
`α`-pseudo-orbit `x 0, …, x m` of `f` with `x m = x 0` is `ε`-shadowed by a point `y` with
`f^[m] y = y`. -/
theorem exists_isPeriodicPt_forall_dist_iterate_le_of_apply_eq [CompactSpace X]
    (hf : f.HasHyperbolicLocalProductStructure) {ε : ℝ} (hε : 0 < ε) :
    ∃ α > 0, ∀ (x : ℕ → X) (m : ℕ), (∀ n < m, dist (f (x n)) (x (n + 1)) < α) → x m = x 0 →
      ∃ y, IsPeriodicPt f m y ∧ ∀ n ≤ m, dist (f^[n] y) (x n) ≤ ε := by
  obtain ⟨η, hη, hclose⟩ := hf.exists_isPeriodicPt_forall_dist_iterate_le (half_pos hε)
  obtain ⟨α, hα, hshadow⟩ := hf.exists_forall_dist_iterate_le
    (CompactSpace.uniformContinuous_of_continuous f.continuous)
    (β := min (η / 3) (ε / 2)) (by positivity)
  refine ⟨α, hα, fun x m hx hm ↦ ?_⟩
  -- the orbit of a shadowing point `z` nearly returns, so a periodic orbit follows it
  obtain ⟨z, hz⟩ := hshadow x m hx
  have h₀ : dist z (x 0) ≤ η / 3 := (hz 0 m.zero_le).trans (min_le_left _ _)
  have h₁ : dist (f^[m] z) (x 0) ≤ η / 3 := hm ▸ (hz m le_rfl).trans (min_le_left _ _)
  obtain ⟨y, hy, hyz⟩ := hclose z m (by linarith [dist_triangle_right (f^[m] z) z (x 0)])
  exact ⟨y, hy, fun n hn ↦ by
    linarith [dist_triangle (f^[n] y) (f^[n] z) (x n), hyz n hn,
      (hz n hn).trans (min_le_right _ _)]⟩

end Homeomorph.HasHyperbolicLocalProductStructure
