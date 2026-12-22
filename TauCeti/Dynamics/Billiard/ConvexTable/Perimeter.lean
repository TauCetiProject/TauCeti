/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
public import TauCeti.Dynamics.Billiard.ConvexTable.Configuration.Basic
public import TauCeti.Dynamics.Billiard.PeriodicPolygon

/-!
# The perimeter of a configuration and its critical points

Let `γ` be a convex table of perimeter `ℓ` with unit tangent `τ` and chord length `L`
(`TauCeti.ConvexTable.chordLength`). A configuration `s ∈ D_{p,q}`
(`TauCeti.birkhoffConfigurations`) is the lift of an inscribed closed `q`-gon of winding number `p`,
with perimeter `W(s) = L(s₀, s₁) + ⋯ + L(s_{q-1}, s_q)`
(`TauCeti.ConvexTable.configurationPerimeter`), the perimeter of the inscribed polygon with
vertices `γ(s₀), …, γ(s_{q-1})`
(`TauCeti.ConvexTable.configurationPerimeter_eq_inscribedPerimeter`). This file proves:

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
  Finset.sum_pos (fun j _ => T.chordLength_pos ((mem_birkhoffConfigurations.1 hs).2 j))
    ⟨0, Finset.mem_range.2 hq⟩

/-- On sequences with `s (j + q) = s j + p ℓ`, the point `γ(s_n)` depends only on `n` modulo
`q`. -/
theorem apply_val_natCast_of_mem_quasiPeriodicSequences (hs : s ∈ quasiPeriodicSequences ℓ p q)
    (n : ℕ) : T (s ((n : ZMod q).val)) = T (s n) := by
  have h := apply_add_mul_of_mem_quasiPeriodicSequences hs (n % q : ℕ) (n / q : ℕ)
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div'] at h
  have h' : (((n / q : ℕ) : ℤ) : ℝ) * (p * ℓ) = ((n / q * p : ℕ) : ℝ) * ℓ := by
    rw [Int.cast_natCast, Nat.cast_mul, mul_assoc]
  rw [ZMod.val_natCast, h, h', T.periodic.nat_mul]

/-- The perimeter of a sequence with `s (j + q) = s j + p ℓ` is the perimeter of the closed polygon
inscribed in the table with vertices `γ(s₀), …, γ(s_{q-1})`. -/
theorem configurationPerimeter_eq_inscribedPerimeter [NeZero q]
    (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    T.configurationPerimeter q s = inscribedPerimeter T (fun k : ZMod q => s k.val) := by
  rw [configurationPerimeter_def, inscribedPerimeter_def]
  refine Finset.sum_nbij' (fun j => (j : ZMod q)) (fun k => k.val) (by simp)
    (fun k _ => Finset.mem_range.2 (ZMod.val_lt k))
    (fun j hj => ZMod.val_cast_of_lt (Finset.mem_range.1 hj)) (fun k _ => ZMod.natCast_zmod_val k)
    fun j _ => ?_
  simp only [chordLength_def, ← Nat.cast_add_one,
    T.apply_val_natCast_of_mem_quasiPeriodicSequences hs]

/-- **The perimeter is invariant** under shifts of the index and translations by multiples of
`ℓ`. -/
theorem configurationPerimeter_configurationShift (hs : s ∈ quasiPeriodicSequences ℓ p q)
    (m n : ℤ) :
    T.configurationPerimeter q (configurationShift ℓ m n s) = T.configurationPerimeter q s := by
  have htrans (s : ℤ → ℝ) : T.configurationPerimeter q (configurationShift ℓ 0 n s) =
      T.configurationPerimeter q s :=
    Finset.sum_congr rfl fun j _ => by
      simp only [configurationShift_apply, add_zero, chordLength_add_int_mul]
  have hstep (s : ℤ → ℝ) (hs : s ∈ quasiPeriodicSequences ℓ p q) :
      T.configurationPerimeter q (configurationShift ℓ 1 0 s) =
        T.configurationPerimeter q s + 0 := by
    -- The sum telescopes, and its last term `L(s_q, s_{q+1})` equals its first `L(s_0, s_1)`.
    have h := Finset.sum_range_sub (fun j : ℕ => T.chordLength (s j) (s (j + 1))) q
    have h₀ : T.chordLength (s q) (s (q + 1)) = T.chordLength (s 0) (s 1) := by
      have h := T.chordLength_add_int_mul (s 0) (s 1) p p
      rw [mem_quasiPeriodicSequences] at hs
      rwa [Int.cast_natCast, ← hs 0, ← hs 1, zero_add, add_comm (1 : ℤ)] at h
    rw [Finset.sum_sub_distrib] at h
    push_cast at h
    simp only [configurationPerimeter_def, configurationShift_apply, Int.cast_zero, zero_mul,
      add_zero]
    linarith
  have h := htrans (configurationShift ℓ m 0 s)
  rwa [configurationShift_configurationShift, zero_add, add_zero,
    apply_configurationShift_eq_add_zsmul (f := T.configurationPerimeter q) hstep hs, smul_zero,
    add_zero] at h

/-- The derivative of the perimeter along a differentiable family of configurations: the
coefficient of the derivative of the `j`-th vertex is `⟨τ(s_j), u_{j-1}⟩ - ⟨τ(s_j), u_j⟩`. -/
theorem hasFDerivAt_configurationPerimeter_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : E → ℤ → ℝ} {S' : ℤ → StrongDual ℝ E} {x : E}
    (hS : ∀ j, HasFDerivAt (fun y => S y j) (S' j) x) (hS' : S' q = S' 0)
    (hx : S x ∈ birkhoffConfigurations ℓ p q) :
    HasFDerivAt (fun y => T.configurationPerimeter q (S y))
      (∑ j ∈ Finset.range q, (⟪deriv T (S x j), T.chordDir (S x (j - 1)) (S x j)⟫ -
        ⟪deriv T (S x j), T.chordDir (S x j) (S x (j + 1))⟫) • S' j) x := by
  obtain ⟨hper, hgap⟩ := mem_birkhoffConfigurations.1 hx
  rw [mem_quasiPeriodicSequences] at hper
  have h := HasFDerivAt.fun_sum (u := Finset.range q) fun j _ =>
    T.hasFDerivAt_chordLength_comp (hS j) (hS (j + 1)) (hgap j)
  refine h.congr_fderiv ?_
  let g : ℕ → StrongDual ℝ E := fun j =>
    ⟪deriv T (S x j), T.chordDir (S x (j - 1)) (S x j)⟫ • S' j
  have h₃ : g q = g 0 := by
    have hd := T.chordDir_add_int_mul (S x (0 - 1)) (S x 0) p p
    have hτ := (T.periodic_deriv.int_mul p (S x 0))
    rw [Int.cast_natCast, ← hper 0, ← hper (0 - 1), zero_add,
      show (0 - 1 + q : ℤ) = q - 1 by ring] at hd
    rw [Int.cast_natCast, ← hper 0, zero_add] at hτ
    simp only [g, Nat.cast_zero]
    rw [hd, hτ, hS']
  have h₄ : ∑ j ∈ Finset.range q, g (j + 1) = ∑ j ∈ Finset.range q, g j := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_range_sub, h₃, sub_self]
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
    ((hS j).prodMk (hS (j + 1))).contDiffOn fun x hx =>
      (mem_birkhoffConfigurations.1 hx).2 j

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

/-- A periodic configuration satisfies `s (j + q) = s j + p ℓ`. -/
theorem mem_quasiPeriodicSequences : s ∈ quasiPeriodicSequences ℓ p q :=
  (TauCeti.mem_birkhoffConfigurations.1 h.mem_birkhoffConfigurations).1

/-- The vertices of a periodic configuration advance by `p ℓ` after `q` steps. -/
theorem apply_add_natCast (j : ℤ) : s (j + q) = s j + p * ℓ :=
  TauCeti.mem_quasiPeriodicSequences.1 h.mem_quasiPeriodicSequences j

/-- Consecutive vertices of a periodic configuration are the ends of a nondegenerate chord. -/
theorem apply_add_one_mem_Ioo (j : ℤ) : s (j + 1) ∈ Ioo (s j) (s j + ℓ) :=
  (TauCeti.mem_birkhoffConfigurations.1 h.mem_birkhoffConfigurations).2 j

/-- The reflection law of a periodic configuration at its `j`-th vertex. -/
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
    TauCeti.mem_birkhoffConfigurations.2 ⟨TauCeti.mem_quasiPeriodicSequences.2 fun j => ?_,
      h.apply_add_one_mem_Ioo⟩, h.inner_deriv_chordDir_eq⟩
  have := apply_add_mul_of_mem_quasiPeriodicSequences h.mem_quasiPeriodicSequences j d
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
    obtain ⟨i, hiq, hij⟩ := Int.existsUnique_equiv_nat j
      (by exact_mod_cast NeZero.pos q : (0 : ℤ) < q)
    obtain ⟨a, rfl⟩ := Int.modEq_iff_add_fac.1 hij
    have hi₀ : ⟪deriv T (s i), T.chordDir (s (i - 1)) (s i)⟫ -
        ⟪deriv T (s i), T.chordDir (s i) (s (i + 1))⟫ = 0 := by
      simpa [Pi.single_apply] using
        DFunLike.congr_fun h (Pi.single ⟨i, by exact_mod_cast hiq⟩ 1)
    have hp (r : ℤ) : s (r + q * a) = s r + ((a * p : ℤ) : ℝ) * ℓ := by
      rw [mul_comm, apply_add_mul_of_mem_quasiPeriodicSequences (mem_birkhoffConfigurations.1 hx).1]
      push_cast
      ring
    rw [add_sub_right_comm, add_right_comm, hp, hp, hp, chordDir_add_int_mul,
      chordDir_add_int_mul, T.periodic_deriv.int_mul]
    exact sub_eq_zero.1 hi₀

end ConvexTable

end TauCeti
