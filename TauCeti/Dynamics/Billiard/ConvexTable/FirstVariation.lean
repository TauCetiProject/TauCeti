/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedChord
public import TauCeti.Dynamics.Billiard.ConvexTable.Perimeter
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.Algebra.BigOperators.Module

/-!
# The first variation of the perimeter on possibly degenerate configurations

Let `γ` be a convex table of perimeter `ℓ` and let `W(s) = L(s₀, s₁) + ⋯ + L(s_{q-1}, s_q)` be the
perimeter of a configuration of type `(p, q)`
(`TauCeti.ConvexTable.configurationPerimeter`). On the space `cl D_{p,q}`
(`TauCeti.closedBirkhoffConfigurations`), where sides may collapse to points, `W` is still
continuously differentiable in the one-sided sense. Its *first variation* at `s` in the direction
`u : ℤ → ℝ` is

  `∑_{j < q} (⟨τ(s_{j+1}), D_j⟩ u_{j+1} - ⟨τ(s_j), D_j⟩ u_j)`

(`TauCeti.ConvexTable.perimeterVariation`), where `D_j` is the direction of the `j`-th side,
extended to collapsed sides (`TauCeti.ConvexTable.closedChordDir`). It is the derivative of `W`
within `cl D_{p,q}` along every differentiable family of configurations
(`TauCeti.ConvexTable.hasFDerivWithinAt_configurationPerimeter_comp`,
`TauCeti.ConvexTable.hasDerivWithinAt_configurationPerimeter_comp`), and it is invariant under
shifts of the index and translations by multiples of `ℓ`
(`TauCeti.ConvexTable.perimeterVariation_configurationShift`).

**The stationary points of `W` on the convex set `cl D_{p,q}` are the periodic configurations**
(`TauCeti.ConvexTable.isPeriodicConfiguration_iff_forall_perimeterVariation_nonpos`): for
`0 < p < q`, a point `s` of `cl D_{p,q}` is a periodic configuration exactly when the first
variation at `s` is nonpositive towards every other point of `cl D_{p,q}`. In particular no
degenerate configuration is stationary:

* where a collapsed side is followed by a nondegenerate one, moving their common vertex off the
  collapsed position, as far as the next vertex allows, increases `W` to first order;
* where all sides are collapsed, moving towards the configuration with equal gaps does.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {p q : ℕ} {s u : ℤ → ℝ}

/-! ### The first variation -/

/-- The **first variation of the perimeter** at the configuration `s` in the direction `u`, with
the directions of collapsed sides taken as limits of those of nearby sides. -/
def perimeterVariation (q : ℕ) (s u : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range q,
    (⟪deriv T (s (j + 1)), T.closedChordDir (s j) (s (j + 1))⟫ * u (j + 1) -
      ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫ * u j)

theorem perimeterVariation_def (q : ℕ) (s u : ℤ → ℝ) :
    T.perimeterVariation q s u = ∑ j ∈ Finset.range q,
      (⟪deriv T (s (j + 1)), T.closedChordDir (s j) (s (j + 1))⟫ * u (j + 1) -
        ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫ * u j) :=
  (rfl)

/-- The first variation is additive in the direction. -/
theorem perimeterVariation_add (q : ℕ) (s u v : ℤ → ℝ) :
    T.perimeterVariation q s (u + v) = T.perimeterVariation q s u + T.perimeterVariation q s v := by
  simp only [perimeterVariation_def, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The first variation is homogeneous in the direction. -/
theorem perimeterVariation_smul (q : ℕ) (s : ℤ → ℝ) (c : ℝ) (u : ℤ → ℝ) :
    T.perimeterVariation q s (c • u) = c * T.perimeterVariation q s u := by
  simp only [perimeterVariation_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The first variation in the direction of a difference. -/
theorem perimeterVariation_sub (q : ℕ) (s u v : ℤ → ℝ) :
    T.perimeterVariation q s (u - v) = T.perimeterVariation q s u - T.perimeterVariation q s v := by
  simp only [perimeterVariation_def, ← Finset.sum_sub_distrib, Pi.sub_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The derivative of the perimeter along a differentiable family of configurations, as in
`TauCeti.ConvexTable.hasFDerivWithinAt_configurationPerimeter_comp`, takes a vector `v` to the
**first variation in the direction in which `v` moves the vertices**. -/
theorem sum_smul_sub_smul_apply_eq_perimeterVariation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q : ℕ) (s : ℤ → ℝ) (S' : ℤ → StrongDual ℝ E) (v : E) :
    (∑ j ∈ Finset.range q,
      (⟪deriv T (s (j + 1)), T.closedChordDir (s j) (s (j + 1))⟫ • S' (j + 1) -
        ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫ • S' j)) v =
      T.perimeterVariation q s fun j => S' j v := by
  simp [perimeterVariation_def]

/-- **The derivative of the perimeter within `cl D_{p,q}`** along a family of configurations
differentiable within a set `A`, whose sides may be collapsed. Its values are first variations, by
`TauCeti.ConvexTable.sum_smul_sub_smul_apply_eq_perimeterVariation`. -/
theorem hasFDerivWithinAt_configurationPerimeter_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → ℤ → ℝ} {S' : ℤ → StrongDual ℝ E} {A : Set E} {x : E}
    (hS : ∀ j, HasFDerivWithinAt (fun y => S y j) (S' j) A x)
    (hA : MapsTo S A (closedBirkhoffConfigurations ℓ p q))
    (hx : S x ∈ closedBirkhoffConfigurations ℓ p q) :
    HasFDerivWithinAt (fun y => T.configurationPerimeter q (S y))
      (∑ j ∈ Finset.range q,
        (⟪deriv T (S x (j + 1)), T.closedChordDir (S x j) (S x (j + 1))⟫ • S' (j + 1) -
          ⟪deriv T (S x j), T.closedChordDir (S x j) (S x (j + 1))⟫ • S' j)) A x := by
  simp only [configurationPerimeter_def]
  refine HasFDerivWithinAt.fun_sum fun j _ => ?_
  have h := T.hasFDerivWithinAt_chordLength ((mem_closedBirkhoffConfigurations.1 hx).2 j)
  have hj : HasFDerivWithinAt (fun y => (S y j, S y (j + 1))) ((S' j).prod (S' (j + 1)))
      A x := (hS j).prodMk (hS (j + 1))
  have hc := HasFDerivWithinAt.comp (g := fun p : ℝ × ℝ => T.chordLength p.1 p.2) x h hj
    fun y hy => (mem_closedBirkhoffConfigurations.1 (hA hy)).2 j
  refine hc.congr_fderiv ?_
  ext v
  simp

/-- **The first variation is the derivative of the perimeter** along a curve of configurations
in `cl D_{p,q}` whose vertices move with the velocities `u j`. -/
theorem hasDerivWithinAt_configurationPerimeter_comp {S : ℝ → ℤ → ℝ} {A : Set ℝ} {t : ℝ}
    (hS : ∀ j, HasDerivWithinAt (fun r => S r j) (u j) A t)
    (hA : MapsTo S A (closedBirkhoffConfigurations ℓ p q))
    (ht : S t ∈ closedBirkhoffConfigurations ℓ p q) :
    HasDerivWithinAt (fun r => T.configurationPerimeter q (S r)) (T.perimeterVariation q (S t) u)
      A t := by
  refine (T.hasFDerivWithinAt_configurationPerimeter_comp
    (fun j => (hS j).hasFDerivWithinAt) hA ht).hasDerivWithinAt.congr_deriv ?_
  refine (T.sum_smul_sub_smul_apply_eq_perimeterVariation q (S t)
    (fun j => ContinuousLinearMap.toSpanSingleton ℝ (u j)) 1).trans ?_
  simp

/-- The coefficient of `u_j` in the first variation of the perimeter at `s`: the difference of the
tangential components at `γ(s_j)` of the directions of the two sides meeting there. -/
private def vertexDefect (s : ℤ → ℝ) (j : ℤ) : ℝ :=
  ⟪deriv T (s j), T.closedChordDir (s (j - 1)) (s j)⟫ -
    ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫

/-- The direction of the side from `γ(s_i)` to `γ(s_j)`, extended to collapsed sides, does not
change when both indices increase by `q`. -/
theorem closedChordDir_add_natCast_of_mem_quasiPeriodicSequences
    (hs : s ∈ quasiPeriodicSequences ℓ p q) (i j : ℤ) :
    T.closedChordDir (s (i + q)) (s (j + q)) = T.closedChordDir (s i) (s j) := by
  rw [mem_quasiPeriodicSequences.1 hs, mem_quasiPeriodicSequences.1 hs]
  exact_mod_cast T.closedChordDir_add_int_mul (s i) (s j) p

private theorem periodic_vertexDefect (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    Periodic (T.vertexDefect s) (q : ℤ) := fun j => by
  simp only [vertexDefect, add_sub_right_comm j (q : ℤ) 1, add_right_comm j (q : ℤ) 1,
    T.closedChordDir_add_natCast_of_mem_quasiPeriodicSequences hs,
    T.deriv_add_natCast_of_mem_quasiPeriodicSequences hs]

/-- Summation by parts: the first variation as a sum over the vertices. -/
private theorem perimeterVariation_eq_sum_vertexDefect (hs : s ∈ quasiPeriodicSequences ℓ p q)
    (hu : Periodic u (q : ℤ)) :
    T.perimeterVariation q s u = ∑ j ∈ Finset.range q, T.vertexDefect s j * u j := by
  have hw : ⟪deriv T (s q), T.closedChordDir (s (q - 1)) (s q)⟫ * u q =
      ⟪deriv T (s 0), T.closedChordDir (s (0 - 1)) (s 0)⟫ * u 0 := by
    have hd := T.closedChordDir_add_natCast_of_mem_quasiPeriodicSequences hs (0 - 1) 0
    have hτ := T.deriv_add_natCast_of_mem_quasiPeriodicSequences hs 0
    have hu₀ := hu 0
    rw [zero_add, sub_add_eq_add_sub, zero_add] at hd
    rw [zero_add] at hτ hu₀
    rw [hd, hτ, hu₀]
  simpa [perimeterVariation_def, vertexDefect] using Finset.sum_range_smul_add_one_sub_smul
    (fun j : ℕ => ⟪deriv T (s j), T.closedChordDir (s (j - 1)) (s j)⟫)
    (fun j : ℕ => ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫)
    (fun j : ℕ => u j) (by simpa using hw)

/-- **The first variation is invariant** under shifts of the index, applied to the configuration
and to the direction, and translations of the configuration by multiples of `ℓ`. -/
theorem perimeterVariation_configurationShift (hs : s ∈ quasiPeriodicSequences ℓ p q)
    (hu : Periodic u (q : ℤ)) (m n : ℤ) :
    T.perimeterVariation q (configurationShift ℓ m n s) (fun j => u (j + m)) =
      T.perimeterVariation q s u := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp [perimeterVariation_def]
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  -- The contribution `f j` of the side from `s_j` to `s_{j+1}` is periodic in `j`.
  let f : ℤ → ℝ := fun j =>
    ⟪deriv T (s (j + 1)), T.closedChordDir (s j) (s (j + 1))⟫ * u (j + 1) -
      ⟪deriv T (s j), T.closedChordDir (s j) (s (j + 1))⟫ * u j
  have hf : Periodic f (q : ℤ) := fun j => by
    simp only [f, add_right_comm j (q : ℤ) 1, hu j, hu (j + 1),
      T.closedChordDir_add_natCast_of_mem_quasiPeriodicSequences hs,
      T.deriv_add_natCast_of_mem_quasiPeriodicSequences hs]
  have hm (j : ℕ) : f (j + m) = f ((j + (m % q).toNat : ℕ) : ℤ) := by
    have h := hf.int_mul (m / q) (j + m % q)
    rw [Int.cast_id, add_assoc, mul_comm, Int.emod_add_mul_ediv] at h
    rw [h, Nat.cast_add, Int.toNat_of_nonneg (Int.emod_nonneg m hq')]
  calc T.perimeterVariation q (configurationShift ℓ m n s) (fun j => u (j + m))
      = ∑ j ∈ Finset.range q, f (j + m) := by
        rw [perimeterVariation_def]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [f, configurationShift_apply, closedChordDir_add_int_mul,
          T.periodic_deriv.int_mul n _, add_right_comm (j : ℤ) 1 m]
    _ = ∑ j ∈ Finset.range q, f ((j + (m % q).toNat : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun j _ => hm j
    _ = ∑ j ∈ Finset.range q, f j :=
        Finset.sum_range_add_of_periodic (f := fun j : ℕ => f j)
          (fun j => by simpa using hf j) _
    _ = T.perimeterVariation q s u := (T.perimeterVariation_def q s u).symm

/-! ### Moving one vertex -/

private theorem perimeterVariation_smul_vertexIndicator (hq : 0 < q)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) (i : ℤ) (t : ℝ) :
    T.perimeterVariation q s (t • vertexIndicator q i) = T.vertexDefect s i * t := by
  have hu : Periodic (t • vertexIndicator q i) (q : ℤ) := fun j => by
    simp only [Pi.smul_apply, periodic_vertexIndicator q i j]
  rw [T.perimeterVariation_eq_sum_vertexDefect hs hu]
  obtain ⟨r, hr, hri⟩ := Int.existsUnique_equiv_nat i (by exact_mod_cast hq : (0 : ℤ) < q)
  obtain ⟨a, rfl⟩ := Int.modEq_iff_add_fac.1 hri
  have hrq : r < q := by exact_mod_cast hr
  have hdef : T.vertexDefect s (r + q * a) = T.vertexDefect s r := by
    rw [mul_comm]
    exact (T.periodic_vertexDefect hs).int_mul a r
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.2 hrq) fun j hj hjr => ?_, hdef]
  · simp [vertexIndicator_apply]
  · have hnd : ¬(q : ℤ) ∣ j - (r + q * a) := fun h => by
      rw [← sub_sub, dvd_sub_left (dvd_mul_right _ _)] at h
      have h' := Int.modEq_iff_dvd.2 h
      exact hjr (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 h')
        hrq (Finset.mem_range.1 hj)).symm
    simp [vertexIndicator_apply, hnd]

/-! ### Stationary configurations -/

private theorem inner_deriv_self (r : ℝ) : ⟪deriv T r, deriv T r⟫ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, T.norm_deriv, one_pow]

/-- The first variation of the perimeter at a periodic configuration vanishes. -/
theorem IsPeriodicConfiguration.perimeterVariation_eq_zero {T : ConvexTable k ℓ}
    (h : T.IsPeriodicConfiguration p q s) (hu : Periodic u (q : ℤ)) :
    T.perimeterVariation q s u = 0 := by
  rw [T.perimeterVariation_eq_sum_vertexDefect h.mem_quasiPeriodicSequences hu]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h₁ := h.apply_add_one_mem_Ioo (j - 1)
  rw [sub_add_cancel] at h₁
  rw [vertexDefect, T.closedChordDir_of_mem_Ioo h₁,
    T.closedChordDir_of_mem_Ioo (h.apply_add_one_mem_Ioo j), h.inner_deriv_chordDir_eq, sub_self,
    zero_mul]

section Stationary

variable (hpq : p < q) (hs : s ∈ closedBirkhoffConfigurations ℓ p q)
  (hst : ∀ s' ∈ closedBirkhoffConfigurations ℓ p q, T.perimeterVariation q s (s' - s) ≤ 0)
include hs hst

/-- At a stationary configuration, the vertex `s_i` cannot be moved in the direction in which the
perimeter increases. -/
private theorem vertexDefect_mul_nonpos (hq : 0 < q) {i : ℤ} {t : ℝ}
    (h₁ : s i + t ∈ Icc (s (i - 1)) (s (i - 1) + ℓ))
    (h₂ : s (i + 1) ∈ Icc (s i + t) (s i + t + ℓ)) : T.vertexDefect s i * t ≤ 0 := by
  have h := hst _ (add_smul_vertexIndicator_mem_closedBirkhoffConfigurations hs h₁ h₂)
  rwa [add_sub_cancel_left, T.perimeterVariation_smul_vertexIndicator hq
    (mem_closedBirkhoffConfigurations.1 hs).1] at h

/-- At a stationary configuration, a collapsed side is followed by a collapsed side. -/
private theorem notMem_Ioo_of_stationary (hq : 0 < q) {i : ℤ}
    (h₁ : s i ∉ Ioo (s (i - 1)) (s (i - 1) + ℓ)) : s (i + 1) ∉ Ioo (s i) (s i + ℓ) := by
  intro h₂
  have hℓ : 0 < ℓ := Fact.out
  have hgap := (mem_closedBirkhoffConfigurations.1 hs).2 (i - 1)
  rw [sub_add_cancel] at hgap
  have hu := T.inner_deriv_chordDir_left_mem_Ioo (s i) (s (i + 1))
  have hle := fun t => T.vertexDefect_mul_nonpos hs hst hq (i := i) (t := t)
  rw [vertexDefect, T.closedChordDir_of_mem_Ioo h₂] at hle
  rcases hgap.1.eq_or_lt with h | h
  · rw [← h, closedChordDir_self, T.inner_deriv_self] at hle
    rw [h] at hle
    have := hle (s (i + 1) - s i) ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
      ⟨by linarith, by linarith⟩
    nlinarith [h₂.1, hu.2]
  · have h' : s i = s (i - 1) + ℓ :=
      hgap.2.eq_or_lt.resolve_right fun h' => h₁ ⟨h, h'⟩
    have hτ : ⟪deriv T (s i), T.closedChordDir (s (i - 1)) (s i)⟫ = (-1 : ℝ) := by
      rw [h', closedChordDir_self_add_period, T.periodic_deriv, inner_neg_right, T.inner_deriv_self]
    rw [hτ] at hle
    have := hle (s (i + 1) - s i - ℓ) ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
      ⟨by linarith, by linarith⟩
    nlinarith [h₂.2, hu.1]

include hpq in
/-- A stationary configuration is nondegenerate. -/
private theorem mem_birkhoffConfigurations_of_stationary (hp : 0 < p) :
    s ∈ birkhoffConfigurations ℓ p q := by
  have hℓ : 0 < ℓ := Fact.out
  have hq₀ : 0 < q := hp.trans hpq
  obtain ⟨hper, hgap⟩ := mem_closedBirkhoffConfigurations.1 hs
  refine mem_birkhoffConfigurations.2 ⟨hper, fun i => ?_⟩
  by_contra hi
  -- Every side after the collapsed one is collapsed, hence every side is, by periodicity.
  have hall (j : ℤ) (hij : i ≤ j) : s (j + 1) ∉ Ioo (s j) (s j + ℓ) := by
    refine Int.leInduction (motive := fun j _ => s (j + 1) ∉ Ioo (s j) (s j + ℓ)) hi
      (fun j _ ih => T.notMem_Ioo_of_stationary hs hst (by omega) ?_) j hij
    rwa [add_sub_cancel_right]
  have hcol (j : ℤ) : s (j + 1) = s j ∨ s (j + 1) = s j + ℓ := by
    have h := hall (j + |i - j| * q) (by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq₀
      nlinarith [le_abs_self (i - j), abs_nonneg (i - j)])
    rw [add_right_comm, apply_add_mul_of_mem_quasiPeriodicSequences hper,
      apply_add_mul_of_mem_quasiPeriodicSequences hper] at h
    by_contra! hne
    exact h ⟨by linarith [lt_of_le_of_ne (hgap j).1 hne.1.symm],
      by linarith [lt_of_le_of_ne (hgap j).2 hne.2]⟩
  -- So moving towards equal gaps increases the length of every side.
  have heq := equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq 0
  refine (hst _ (birkhoffConfigurations_subset_closedBirkhoffConfigurations heq)).not_gt ?_
  rw [perimeterVariation_def]
  refine Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.2 hq₀⟩
  have h := (mem_birkhoffConfigurations.1 heq).2 j
  simp only [Pi.sub_apply]
  rcases hcol j with hj | hj
  · rw [hj, closedChordDir_self, T.inner_deriv_self]
    linarith [h.1]
  · rw [hj, closedChordDir_self_add_period, T.periodic_deriv, inner_neg_right, T.inner_deriv_self]
    linarith [h.2]

end Stationary

/-- **The stationary points of the perimeter on `cl D_{p,q}` are the periodic configurations.** For
`0 < p < q`, a possibly degenerate configuration `s` of type `(p, q)` is a periodic configuration
exactly when the first variation of the perimeter at `s` is nonpositive in the direction of every
point of the convex set `cl D_{p,q}`. -/
theorem isPeriodicConfiguration_iff_forall_perimeterVariation_nonpos (hp : 0 < p) (hpq : p < q)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q) :
    T.IsPeriodicConfiguration p q s ↔
      ∀ s' ∈ closedBirkhoffConfigurations ℓ p q, T.perimeterVariation q s (s' - s) ≤ 0 := by
  constructor
  · intro h s' hs'
    refine (h.perimeterVariation_eq_zero fun j => ?_).le
    simp only [Pi.sub_apply, mem_quasiPeriodicSequences.1 h.mem_quasiPeriodicSequences j,
      mem_quasiPeriodicSequences.1 (mem_closedBirkhoffConfigurations.1 hs').1 j]
    ring
  · intro hst
    have hs' := T.mem_birkhoffConfigurations_of_stationary hpq hs hst hp
    refine isPeriodicConfiguration_iff.2 ⟨hp.trans hpq, hs', fun i => ?_⟩
    have h₁ := (mem_birkhoffConfigurations.1 hs').2 (i - 1)
    have h₂ := (mem_birkhoffConfigurations.1 hs').2 i
    rw [sub_add_cancel] at h₁
    have hle := fun t => T.vertexDefect_mul_nonpos hs hst (by omega) (i := i) (t := t)
    rw [vertexDefect, T.closedChordDir_of_mem_Ioo h₁, T.closedChordDir_of_mem_Ioo h₂] at hle
    -- The vertex `s_i` can be moved a little in both directions.
    obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ε ≤ s i - s (i - 1) ∧ ε ≤ s (i - 1) + ℓ - s i ∧
        ε ≤ s (i + 1) - s i ∧ ε ≤ s i + ℓ - s (i + 1) :=
      ⟨min (min (s i - s (i - 1)) (s (i - 1) + ℓ - s i))
        (min (s (i + 1) - s i) (s i + ℓ - s (i + 1))), by
          simp only [gt_iff_lt, lt_min_iff]
          exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, by linarith [h₂.1], by linarith [h₂.2]⟩,
        by simp, by simp, by simp, by simp⟩
    have hpos := hle ε ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hneg := hle (-ε) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    nlinarith

end ConvexTable

end TauCeti
