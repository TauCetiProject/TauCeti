/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
public import TauCeti.Dynamics.Billiard.ConvexTable.Configuration
public import TauCeti.Dynamics.Billiard.GeneratingFunction

/-!
# The perimeter of a configuration and its critical points

Let `γ` be a convex table of perimeter `ℓ` with unit tangent `τ` and chord length `L`
(`TauCeti.ConvexTable.chordLength`). A configuration `s ∈ D_{p,q}`
(`TauCeti.birkhoffConfigurations`) is the lift of an inscribed closed `q`-gon of winding number `p`,
with perimeter `W(s) = L(s₀, s₁) + ⋯ + L(s_{q-1}, s_q)`
(`TauCeti.ConvexTable.configurationPerimeter`). This file proves:

* `W` is invariant under shifts of the index and translations by multiples of `ℓ`
  (`TauCeti.ConvexTable.configurationPerimeter_configurationShift`), continuous
  (`TauCeti.ConvexTable.continuous_configurationPerimeter`), and of class `C^k` on `D_{p,q}` in the
  coordinates `s₀, …, s_{q-1}`
  (`TauCeti.ConvexTable.contDiffOn_configurationPerimeter_quasiPeriodicExtend`);
* its partial derivatives on `D_{p,q}` are
  `∂W/∂s_j = ⟨u_{j-1}, τ(s_j)⟩ - ⟨u_j, τ(s_j)⟩`, where `u_j` is the unit vector along the chord from
  `γ(s_j)` to `γ(s_{j+1})`
  (`TauCeti.ConvexTable.hasFDerivAt_configurationPerimeter_quasiPeriodicExtend`).

A *periodic configuration* of type `(p, q)` (`TauCeti.ConvexTable.IsPeriodicConfiguration`) is one
satisfying the reflection law `⟨u_{j-1}, τ(s_j)⟩ = ⟨u_j, τ(s_j)⟩` at every vertex. **The periodic
configurations are the critical points of `W` on `D_{p,q}`**
(`TauCeti.ConvexTable.isPeriodicConfiguration_iff_fderiv_eq_zero`). Only one derivative of `γ` is
used.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {p q : ℕ} {s : ℤ → ℝ}

/-! ### The derivative of the chord length -/

/-- The unit vector along the chord from `γ(s)` to `γ(t)`; it is `0` when the two points
coincide. -/
def chordDir (s t : ℝ) : ℂ := T.toStrictConvexBilliardTable.chordDir s t

theorem chordDir_eq_inv_norm_smul (s t : ℝ) : T.chordDir s t = ‖T t - T s‖⁻¹ • (T t - T s) :=
  T.toStrictConvexBilliardTable.chordDir_eq_inv_norm_smul s t

theorem chordDir_toStrictConvexBilliardTable (s t : ℝ) :
    T.toStrictConvexBilliardTable.chordDir s t = T.chordDir s t :=
  (rfl)

/-- The chord direction is invariant under translating both parameters by multiples of `ℓ`. -/
theorem chordDir_add_int_mul (s t : ℝ) (m n : ℤ) :
    T.chordDir (s + m * ℓ) (t + n * ℓ) = T.chordDir s t := by
  rw [chordDir_eq_inv_norm_smul, chordDir_eq_inv_norm_smul, T.periodic.int_mul m s,
    T.periodic.int_mul n t]

/-- The component of the chord direction along the tangent at its start is less than `1` in absolute
value: no chord is tangent to the table. -/
theorem inner_deriv_chordDir_left_mem_Ioo (s t : ℝ) :
    ⟪deriv T s, T.chordDir s t⟫ ∈ Ioo (-1) 1 :=
  T.toStrictConvexBilliardTable.inner_deriv_chordDir_mem_Ioo s t

theorem hasDerivAt_chordLength_fst {s t : ℝ} (h : t ∈ Ioo s (s + ℓ)) :
    HasDerivAt (fun s' => T.chordLength s' t) (-⟪deriv T s, T.chordDir s t⟫) s := by
  rw [← T.toStrictConvexBilliardTable_period] at h
  exact (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_left
    (T.toStrictConvexBilliardTable.apply_ne_of_mem_Ioo h)).neg.congr_of_eventuallyEq
      (.of_forall fun s' => T.chordLength_eq_neg_generatingFunction _ _)

theorem hasDerivAt_chordLength_snd {s t : ℝ} (h : t ∈ Ioo s (s + ℓ)) :
    HasDerivAt (T.chordLength s) ⟪deriv T t, T.chordDir s t⟫ t := by
  rw [← T.toStrictConvexBilliardTable_period] at h
  have h' := (T.toStrictConvexBilliardTable.hasDerivAt_generatingFunction_right
    (T.toStrictConvexBilliardTable.apply_ne_of_mem_Ioo h)).neg
  rw [neg_neg] at h'
  exact h'.congr_of_eventuallyEq (.of_forall fun s' => T.chordLength_eq_neg_generatingFunction _ _)

/-- The derivative of the length `L(a(x), b(x))` of a moving nondegenerate chord. -/
theorem hasFDerivAt_chordLength_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {a' b' : StrongDual ℝ E} {x : E} (ha : HasFDerivAt a a' x)
    (hb : HasFDerivAt b b' x) (h : b x ∈ Ioo (a x) (a x + ℓ)) :
    HasFDerivAt (fun y => T.chordLength (a y) (b y))
      (⟪deriv T (b x), T.chordDir (a x) (b x)⟫ • b' -
        ⟪deriv T (a x), T.chordDir (a x) (b x)⟫ • a') x := by
  have hL := (T.differentiableAt_chordLength (p := (a x, b x)) h).hasFDerivAt
  have h₁' : HasDerivAt (fun r : ℝ => (r, b x)) (1, 0) (a x) :=
    (hasDerivAt_id (a x)).prodMk (hasDerivAt_const (a x) (b x))
  have h₂' : HasDerivAt (fun r : ℝ => (a x, r)) (0, 1) (b x) :=
    (hasDerivAt_const (b x) (a x)).prodMk (hasDerivAt_id (b x))
  have h₁ := (hL.comp_hasDerivAt (f := fun r => (r, b x)) (a x) h₁').unique
    (T.hasDerivAt_chordLength_fst h)
  have h₂ := (hL.comp_hasDerivAt (f := fun r => (a x, r)) (b x) h₂').unique
    (T.hasDerivAt_chordLength_snd h)
  refine (hL.comp x (ha.prodMk hb)).congr_fderiv ?_
  ext v
  have hv : ((a' v, b' v) : ℝ × ℝ) = a' v • (1, 0) + b' v • (0, 1) := by simp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv, map_add, map_smul,
    map_smul, h₁, h₂]
  simp
  ring

/-! ### The perimeter -/

/-- The **perimeter** `W(s) = L(s₀, s₁) + ⋯ + L(s_{q-1}, s_q)` of a configuration with `q`
sides. -/
def configurationPerimeter (q : ℕ) (s : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range q, T.chordLength (s j) (s (j + 1))

theorem configurationPerimeter_def (q : ℕ) (s : ℤ → ℝ) :
    T.configurationPerimeter q s = ∑ j ∈ Finset.range q, T.chordLength (s j) (s (j + 1)) :=
  (rfl)

theorem configurationPerimeter_nonneg (q : ℕ) (s : ℤ → ℝ) : 0 ≤ T.configurationPerimeter q s :=
  Finset.sum_nonneg fun _ _ => T.chordLength_nonneg _ _

/-- The perimeter is continuous, on degenerate configurations too. -/
theorem continuous_configurationPerimeter : Continuous (T.configurationPerimeter q) :=
  continuous_finsetSum _ fun j _ => T.continuous_chordLength.comp
    (f := fun s : ℤ → ℝ => (s j, s (j + 1))) (by fun_prop)

theorem configurationPerimeter_pos (hq : 0 < q) (hs : s ∈ birkhoffConfigurations ℓ p q) :
    0 < T.configurationPerimeter q s :=
  Finset.sum_pos (fun j _ => T.chordLength_pos (hs.2 j)) ⟨0, Finset.mem_range.2 hq⟩

theorem chordLength_add_int_mul (s t : ℝ) (m n : ℤ) :
    T.chordLength (s + m * ℓ) (t + n * ℓ) = T.chordLength s t := by
  rw [chordLength_def, chordLength_def, T.periodic.int_mul m s, T.periodic.int_mul n t]

/-- **The perimeter is invariant** under shifts of the index and translations by multiples of
`ℓ`. -/
theorem configurationPerimeter_configurationShift (hs : s ∈ quasiPeriodicSequences ℓ p q)
    (m n : ℤ) :
    T.configurationPerimeter q (configurationShift ℓ m n s) = T.configurationPerimeter q s := by
  have htrans (s : ℤ → ℝ) : T.configurationPerimeter q (configurationShift ℓ 0 n s) =
      T.configurationPerimeter q s :=
    Finset.sum_congr rfl fun j _ => by
      simp only [configurationShift_apply, add_zero, chordLength_add_int_mul]
  have hstep {s : ℤ → ℝ} (hs : s ∈ quasiPeriodicSequences ℓ p q) :
      T.configurationPerimeter q (configurationShift ℓ 1 0 s) = T.configurationPerimeter q s := by
    have h₁ := Finset.sum_range_succ (fun j : ℕ => T.chordLength (s j) (s (j + 1))) q
    have h₂ := Finset.sum_range_succ' (fun j : ℕ => T.chordLength (s j) (s (j + 1))) q
    have h₃ : T.chordLength (s q) (s (q + 1)) = T.chordLength (s 0) (s 1) := by
      have h := T.chordLength_add_int_mul (s 0) (s 1) p p
      rwa [Int.cast_natCast, ← hs 0, ← hs 1, zero_add, add_comm (1 : ℤ)] at h
    simp only [configurationPerimeter_def, configurationShift_apply, Int.cast_zero, zero_mul,
      add_zero]
    push_cast at h₂
    linarith
  have hshift : T.configurationPerimeter q (configurationShift ℓ m 0 s) =
      T.configurationPerimeter q s := by
    induction m using Int.induction_on with
    | zero => rw [configurationShift_zero_zero]
    | succ m ih =>
      rw [← ih, ← hstep (configurationShift_mem_quasiPeriodicSequences m 0 hs),
        configurationShift_configurationShift, add_comm (1 : ℤ), add_zero]
    | pred m ih =>
      rw [← ih, ← hstep (configurationShift_mem_quasiPeriodicSequences (-m - 1) 0 hs),
        configurationShift_configurationShift, add_zero]
      congr 2
      ring
  rw [← hshift, ← htrans (configurationShift ℓ m 0 s), configurationShift_configurationShift,
    zero_add, add_zero]

/-- The derivative of the perimeter along a differentiable family of configurations: the
coefficient of the derivative of the `j`-th vertex is `⟨τ(s_j), u_{j-1}⟩ - ⟨τ(s_j), u_j⟩`. -/
theorem hasFDerivAt_configurationPerimeter_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → ℤ → ℝ} {S' : ℤ → StrongDual ℝ E} {x : E}
    (hS : ∀ j, HasFDerivAt (fun y => S y j) (S' j) x) (hS' : S' q = S' 0)
    (hx : S x ∈ birkhoffConfigurations ℓ p q) :
    HasFDerivAt (fun y => T.configurationPerimeter q (S y))
      (∑ j ∈ Finset.range q, (⟪deriv T (S x j), T.chordDir (S x (j - 1)) (S x j)⟫ -
        ⟪deriv T (S x j), T.chordDir (S x j) (S x (j + 1))⟫) • S' j) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.range q) fun j _ =>
    T.hasFDerivAt_chordLength_comp (hS j) (hS (j + 1)) (hx.2 j)
  refine h.congr_fderiv ?_
  let g : ℕ → StrongDual ℝ E := fun j =>
    ⟪deriv T (S x j), T.chordDir (S x (j - 1)) (S x j)⟫ • S' j
  have h₁ := Finset.sum_range_succ g q
  have h₂ := Finset.sum_range_succ' g q
  have h₃ : g q = g 0 := by
    have hd := T.chordDir_add_int_mul (S x (0 - 1)) (S x 0) p p
    have hτ := (T.periodic_deriv.int_mul p (S x 0))
    rw [Int.cast_natCast, ← hx.1 0, ← hx.1 (0 - 1), zero_add,
      show (0 - 1 + q : ℤ) = q - 1 by ring] at hd
    rw [Int.cast_natCast, ← hx.1 0, zero_add] at hτ
    simp only [g, Nat.cast_zero]
    rw [hd, hτ, hS']
  have h₄ : ∑ j ∈ Finset.range q, g (j + 1) = ∑ j ∈ Finset.range q, g j := by
    rw [h₁, h₃] at h₂
    exact (add_right_cancel h₂).symm
  have h₅ (j : ℕ) : g (j + 1) =
      ⟪deriv T (S x (j + 1)), T.chordDir (S x j) (S x (j + 1))⟫ • S' (j + 1) := by
    simp only [g]
    push_cast
    rw [add_sub_cancel_right]
  rw [Finset.sum_sub_distrib, ← Finset.sum_congr rfl fun j _ => h₅ j, h₄,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm

section Coordinates

variable [NeZero q]

/-- **The partial derivatives of the perimeter** in the coordinates `s₀, …, s_{q-1}` of `D_{p,q}`:
`∂W/∂s_j = ⟨τ(s_j), u_{j-1}⟩ - ⟨τ(s_j), u_j⟩`. -/
theorem hasFDerivAt_configurationPerimeter_quasiPeriodicExtend {x : Fin q → ℝ}
    (hx : quasiPeriodicExtend ℓ p x ∈ birkhoffConfigurations ℓ p q) :
    let s := quasiPeriodicExtend ℓ p x
    HasFDerivAt (fun y => T.configurationPerimeter q (quasiPeriodicExtend ℓ p y))
      (∑ i : Fin q, (⟪deriv T (s (i : ℕ)), T.chordDir (s ((i : ℕ) - 1)) (s (i : ℕ))⟫ -
        ⟪deriv T (s (i : ℕ)), T.chordDir (s (i : ℕ)) (s ((i : ℕ) + 1))⟫) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) i) x := by
  have hS (j : ℤ) : HasFDerivAt (fun y : Fin q → ℝ => quasiPeriodicExtend ℓ p y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ)
        (Fin.ofNat q (j % q).toNat)) x := by
    simp only [quasiPeriodicExtend_apply]
    exact (hasFDerivAt_apply _ x).add_const _
  have h := T.hasFDerivAt_configurationPerimeter_comp hS (by simp) hx
  refine h.congr_fderiv ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext
  have : ((i : ℕ) : ℤ) % q = (i : ℕ) := by exact_mod_cast Nat.mod_eq_of_lt i.isLt
  simp [this]

/-- **The perimeter is of class `C^k`** on `D_{p,q}`, in the coordinates `s₀, …, s_{q-1}`. -/
theorem contDiffOn_configurationPerimeter_quasiPeriodicExtend :
    ContDiffOn ℝ k (fun x : Fin q → ℝ => T.configurationPerimeter q (quasiPeriodicExtend ℓ p x))
      {x | quasiPeriodicExtend ℓ p x ∈ birkhoffConfigurations ℓ p q} := by
  have hS (j : ℤ) : ContDiff ℝ k fun x : Fin q → ℝ => quasiPeriodicExtend ℓ p x j := by
    simp only [quasiPeriodicExtend_apply]
    fun_prop
  exact ContDiffOn.sum fun j _ => T.contDiffOn_chordLength.comp
    ((hS j).prodMk (hS (j + 1))).contDiffOn fun x hx => hx.2 j

end Coordinates

/-! ### Periodic configurations -/

/-- A **periodic configuration** of type `(p, q)` of a convex table: for `q ≥ 1`, a sequence of
parameters `s : ℤ → ℝ` with `s (j + q) = s j + p ℓ` and `s j < s (j + 1) < s j + ℓ` (which force
`0 < p < q`), satisfying the reflection law at every vertex: the unit chords `u (j - 1)` and `u j`,
where `u j` points from `γ (s j)` to `γ (s (j + 1))`, have equal components along the tangent
`γ' (s j)`. -/
def IsPeriodicConfiguration (p q : ℕ) (s : ℤ → ℝ) : Prop :=
  let u : ℤ → ℂ := fun j => ‖T (s (j + 1)) - T (s j)‖⁻¹ • (T (s (j + 1)) - T (s j))
  0 < q ∧ (∀ j : ℤ, s (j + q) = s j + p * ℓ) ∧
    (∀ j : ℤ, s j < s (j + 1) ∧ s (j + 1) < s j + ℓ) ∧
    ∀ j : ℤ, ⟪u (j - 1), deriv T (s j)⟫ = ⟪u j, deriv T (s j)⟫

variable {T}

/-- A periodic configuration of type `(p, q)` is a point of `D_{p,q}` at which the reflection law
holds at every vertex. -/
theorem isPeriodicConfiguration_iff :
    T.IsPeriodicConfiguration p q s ↔ 0 < q ∧ s ∈ birkhoffConfigurations ℓ p q ∧
      ∀ j : ℤ, ⟪deriv T (s j), T.chordDir (s (j - 1)) (s j)⟫ =
        ⟪deriv T (s j), T.chordDir (s j) (s (j + 1))⟫ := by
  simp only [IsPeriodicConfiguration, mem_birkhoffConfigurations, mem_quasiPeriodicSequences,
    chordDir_eq_inv_norm_smul, sub_add_cancel, real_inner_comm (deriv T _), mem_Ioo, and_assoc]

namespace IsPeriodicConfiguration

variable (h : T.IsPeriodicConfiguration p q s)
include h

theorem pos : 0 < q := h.1

theorem mem_birkhoffConfigurations : s ∈ birkhoffConfigurations ℓ p q :=
  (isPeriodicConfiguration_iff.1 h).2.1

theorem inner_deriv_chordDir_eq (j : ℤ) : ⟪deriv T (s j), T.chordDir (s (j - 1)) (s j)⟫ =
    ⟪deriv T (s j), T.chordDir (s j) (s (j + 1))⟫ :=
  (isPeriodicConfiguration_iff.1 h).2.2 j

/-- The type of a periodic configuration satisfies `0 < p < q`. -/
theorem pos_and_lt : 0 < p ∧ p < q :=
  pos_and_lt_of_mem_birkhoffConfigurations h.pos h.mem_birkhoffConfigurations

/-- **Shifts and translations of a periodic configuration** are periodic configurations of the same
type. -/
theorem configurationShift (m n : ℤ) :
    T.IsPeriodicConfiguration p q (configurationShift ℓ m n s) := by
  refine isPeriodicConfiguration_iff.2 ⟨h.pos,
    configurationShift_mem_birkhoffConfigurations m n h.mem_birkhoffConfigurations, fun j => ?_⟩
  have := h.inner_deriv_chordDir_eq (j + m)
  simp only [configurationShift_apply, chordDir_add_int_mul, T.periodic_deriv.int_mul n _]
  rwa [sub_add_eq_add_sub, add_right_comm j 1 m]

/-- A periodic configuration of type `(p, q)` traversed `d` times is one of type `(d p, d q)`. -/
theorem mul {d : ℕ} (hd : 0 < d) : T.IsPeriodicConfiguration (d * p) (d * q) s := by
  refine isPeriodicConfiguration_iff.2 ⟨Nat.mul_pos hd h.pos,
    ⟨fun j => ?_, h.mem_birkhoffConfigurations.2⟩, h.inner_deriv_chordDir_eq⟩
  have := apply_add_mul_of_mem_quasiPeriodicSequences h.mem_birkhoffConfigurations.1 j d
  push_cast at this ⊢
  rw [this]
  ring

end IsPeriodicConfiguration

variable (T)

/-- **The variational characterisation of periodic configurations.** A point of `D_{p,q}` is a
critical point of the perimeter, in the coordinates `s₀, …, s_{q-1}`, exactly when it is a periodic
configuration. -/
theorem isPeriodicConfiguration_iff_fderiv_eq_zero [NeZero q] {x : Fin q → ℝ}
    (hx : quasiPeriodicExtend ℓ p x ∈ birkhoffConfigurations ℓ p q) :
    T.IsPeriodicConfiguration p q (quasiPeriodicExtend ℓ p x) ↔
      fderiv ℝ (fun y => T.configurationPerimeter q (quasiPeriodicExtend ℓ p y)) x = 0 := by
  rw [(T.hasFDerivAt_configurationPerimeter_quasiPeriodicExtend hx).fderiv]
  set s := quasiPeriodicExtend ℓ p x
  constructor
  · intro h
    exact Finset.sum_eq_zero fun i _ => by rw [h.inner_deriv_chordDir_eq, sub_self, zero_smul]
  · intro h
    refine isPeriodicConfiguration_iff.2 ⟨NeZero.pos q, hx, fun j => ?_⟩
    have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg j hq.ne')
    have hiq : i < q := by exact_mod_cast hi ▸ Int.emod_lt_of_pos j hq
    have hj : j = i + j / q * q := by rw [← hi, Int.emod_add_ediv_mul]
    have hi₀ : ⟪deriv T (s i), T.chordDir (s (i - 1)) (s i)⟫ -
        ⟪deriv T (s i), T.chordDir (s i) (s (i + 1))⟫ = 0 := by
      simpa [Pi.single_apply] using DFunLike.congr_fun h (Pi.single ⟨i, hiq⟩ 1)
    have hp (r : ℤ) : s (r + j / q * q) = s r + ((j / q * p : ℤ) : ℝ) * ℓ := by
      rw [apply_add_mul_of_mem_quasiPeriodicSequences hx.1]
      push_cast
      ring
    rw [hj, add_sub_right_comm, add_right_comm, hp, hp, hp, chordDir_add_int_mul,
      chordDir_add_int_mul, T.periodic_deriv.int_mul]
    exact sub_eq_zero.1 hi₀

end ConvexTable

end TauCeti
