/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.AddConstMap

/-!
# Configurations of type `(p, q)`

Let `ℓ > 0` be a period and let `p`, `q` be natural numbers. The vertices of a closed polygon
inscribed in a closed curve of length `ℓ`, with `q` sides and winding number `p`, lift to a sequence
of parameters `s : ℤ → ℝ` with `s (j + q) = s j + p ℓ`. This file sets up the spaces of such
sequences on which Birkhoff's construction of periodic billiard orbits takes place:

* `TauCeti.quasiPeriodicSequences ℓ p q`: the sequences with `s (j + q) = s j + p ℓ`;
* `TauCeti.birkhoffConfigurations ℓ p q`: the space `D_{p,q}` of those with all gaps
  `s (j + 1) - s j` in `(0, ℓ)`;
* `TauCeti.closedBirkhoffConfigurations ℓ p q`: the space `cl D_{p,q}` of those with all gaps in
  `[0, ℓ]`.

For `q ≥ 1`, a nonempty `D_{p,q}` forces `0 < p < q`
(`TauCeti.pos_and_lt_of_mem_birkhoffConfigurations`), and then `cl D_{p,q}` is its closure
(`TauCeti.closure_birkhoffConfigurations`). For `q ≥ 1` the values `s 0, …, s (q - 1)` are
coordinates on the quasi-periodic sequences
(`TauCeti.quasiPeriodicHomeomorph`), and in these coordinates `D_{p,q}` is an open subset of `ℝ^q`
(`TauCeti.isOpen_setOf_quasiPeriodicExtend_mem_birkhoffConfigurations`).

The shift of the index by `m` and the translation by `n ℓ` combine into
`TauCeti.configurationShift ℓ m n s = fun j ↦ s (j + m) + n ℓ`. These maps form an action of
`ℤ × ℤ` preserving the three spaces, in which `σ^q = d^p`
(`TauCeti.configurationShift_natCast_zero_eq_configurationShift_zero_natCast`). For coprime `p` and
`q` an element `(m, n)` fixes a sequence only if it is a multiple of `(q, -p)`
(`TauCeti.configurationShift_eq_self_iff`), so the quotient of `ℤ × ℤ` by these multiples acts
freely. The possibly degenerate configurations, the points of `cl D_{p,q}`, form a convex set
(`TauCeti.convex_closedBirkhoffConfigurations`), and a vertex can be moved between its neighbours
without leaving it (`TauCeti.add_smul_vertexIndicator_mem_closedBirkhoffConfigurations`). Those
whose first vertex lies in `[0, ℓ]` form a compact set
(`TauCeti.isCompact_closedBirkhoffConfigurations_inter`), and every sequence has a translate with
first vertex there (`TauCeti.exists_configurationShift_zero_mem_Icc`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {ℓ : ℝ} {p q : ℕ} {s : ℤ → ℝ}

/-! ### The spaces of configurations -/

/-- The sequences `s : ℤ → ℝ` with `s (j + q) = s j + p ℓ`: the lifts of closed `q`-gons of winding
number `p` on a circle of length `ℓ`. -/
def quasiPeriodicSequences (ℓ : ℝ) (p q : ℕ) : Set (ℤ → ℝ) :=
  {s | ∀ j : ℤ, s (j + q) = s j + p * ℓ}

theorem mem_quasiPeriodicSequences :
    s ∈ quasiPeriodicSequences ℓ p q ↔ ∀ j : ℤ, s (j + q) = s j + p * ℓ :=
  Iff.rfl

/-- The space `D_{p,q}` of **configurations of type `(p, q)`**: the sequences with
`s (j + q) = s j + p ℓ` and `s j < s (j + 1) < s j + ℓ` for every `j`. -/
def birkhoffConfigurations (ℓ : ℝ) (p q : ℕ) : Set (ℤ → ℝ) :=
  {s | s ∈ quasiPeriodicSequences ℓ p q ∧ ∀ j : ℤ, s (j + 1) ∈ Ioo (s j) (s j + ℓ)}

theorem mem_birkhoffConfigurations :
    s ∈ birkhoffConfigurations ℓ p q ↔
      s ∈ quasiPeriodicSequences ℓ p q ∧ ∀ j : ℤ, s (j + 1) ∈ Ioo (s j) (s j + ℓ) :=
  Iff.rfl

/-- The space `cl D_{p,q}` of possibly degenerate configurations of type `(p, q)`: the sequences
with `s (j + q) = s j + p ℓ` and `s j ≤ s (j + 1) ≤ s j + ℓ` for every `j`. -/
def closedBirkhoffConfigurations (ℓ : ℝ) (p q : ℕ) : Set (ℤ → ℝ) :=
  {s | s ∈ quasiPeriodicSequences ℓ p q ∧ ∀ j : ℤ, s (j + 1) ∈ Icc (s j) (s j + ℓ)}

theorem mem_closedBirkhoffConfigurations :
    s ∈ closedBirkhoffConfigurations ℓ p q ↔
      s ∈ quasiPeriodicSequences ℓ p q ∧ ∀ j : ℤ, s (j + 1) ∈ Icc (s j) (s j + ℓ) :=
  Iff.rfl

theorem birkhoffConfigurations_subset_closedBirkhoffConfigurations :
    birkhoffConfigurations ℓ p q ⊆ closedBirkhoffConfigurations ℓ p q :=
  fun _ hs => ⟨hs.1, fun j => Ioo_subset_Icc_self (hs.2 j)⟩

/-- A sequence with `s (j + q) = s j + p ℓ` satisfies `s (j + a q) = s j + a p ℓ` for every integer
`a`. -/
theorem apply_add_mul_of_mem_quasiPeriodicSequences (hs : s ∈ quasiPeriodicSequences ℓ p q)
    (j a : ℤ) : s (j + a * q) = s j + a * (p * ℓ) := by
  simpa using AddConstMapClass.map_add_zsmul
    (⟨s, mem_quasiPeriodicSequences.1 hs⟩ : AddConstMap ℤ ℝ (q : ℤ) (p * ℓ)) j a

/-- The `q` gaps of a sequence with `s (j + q) = s j + p ℓ` over a full period add up to `p ℓ`. -/
theorem sum_range_sub_of_mem_quasiPeriodicSequences (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    ∑ j ∈ Finset.range q, (s (j + 1) - s j) = p * ℓ := by
  have h := Finset.sum_range_sub (fun j : ℕ => s j) q
  have h₀ := mem_quasiPeriodicSequences.1 hs 0
  rw [zero_add] at h₀
  push_cast at h
  rw [h, h₀, add_sub_cancel_left]

/-- Over a full period, the gap conditions need only be checked at `0, …, q - 1`. -/
theorem forall_iff_forall_lt_of_mem_quasiPeriodicSequences (hq : 0 < q)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) {P : ℝ → Prop} :
    (∀ j : ℤ, P (s (j + 1) - s j)) ↔ ∀ j : ℕ, j < q → P (s (j + 1) - s j) := by
  refine ⟨fun h j _ => h j, fun h j => ?_⟩
  obtain ⟨i, hiq, hij⟩ := Int.existsUnique_equiv_nat j (by exact_mod_cast hq : (0 : ℤ) < q)
  obtain ⟨a, rfl⟩ := Int.modEq_iff_add_fac.1 hij
  rw [add_right_comm, mul_comm, apply_add_mul_of_mem_quasiPeriodicSequences hs,
    apply_add_mul_of_mem_quasiPeriodicSequences hs, add_sub_add_right_eq_sub]
  exact h i (by exact_mod_cast hiq)

/-- The gap from the `i`-th to the `j`-th term of a configuration in `cl D_{p,q}`, `i ≤ j`, lies in
`[0, (j - i) ℓ]`. -/
theorem apply_mem_Icc_of_mem_closedBirkhoffConfigurations
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q) {i j : ℤ} (hij : i ≤ j) :
    s j ∈ Icc (s i) (s i + (j - i) * ℓ) := by
  refine ⟨monotone_int_of_le_succ (fun n => (hs.2 n).1) hij, ?_⟩
  have h := antitone_int_of_succ_le (f := fun n : ℤ => s n - n * ℓ)
    (fun n => by push_cast; linarith [(hs.2 n).2]) hij
  linarith

/-- The gap from the `i`-th to the `j`-th term of a configuration in `D_{p,q}`, `i < j`, lies in
`(0, (j - i) ℓ)`. -/
theorem apply_mem_Ioo_of_mem_birkhoffConfigurations
    (hs : s ∈ birkhoffConfigurations ℓ p q) {i j : ℤ} (hij : i < j) :
    s j ∈ Ioo (s i) (s i + (j - i) * ℓ) := by
  refine ⟨strictMono_int_of_lt_succ (fun n => (hs.2 n).1) hij, ?_⟩
  have h := strictAnti_int_of_succ_lt (f := fun n : ℤ => s n - n * ℓ)
    (fun n => by push_cast; linarith [(hs.2 n).2]) hij
  linarith

/-- If there is a configuration of type `(p, q)` and `q ≥ 1`, then `0 < p < q`: the number `p ℓ` is
a sum of `q` gaps in `(0, ℓ)`. In particular `p = q` is excluded. -/
theorem pos_and_lt_of_mem_birkhoffConfigurations (hq : 0 < q)
    (hs : s ∈ birkhoffConfigurations ℓ p q) : 0 < p ∧ p < q := by
  have hℓ : 0 < ℓ := by linarith [(hs.2 0).1, (hs.2 0).2]
  have h := apply_mem_Ioo_of_mem_birkhoffConfigurations hs (by exact_mod_cast hq : (0 : ℤ) < q)
  have h₀ := hs.1 0
  rw [zero_add] at h₀
  rw [h₀, Int.cast_zero, sub_zero, Int.cast_natCast] at h
  constructor
  · have : 0 < (p : ℝ) := pos_of_mul_pos_left (by linarith [h.1]) hℓ.le
    exact_mod_cast this
  · have : (p : ℝ) < q := lt_of_mul_lt_mul_right (by linarith [h.2]) hℓ.le
    exact_mod_cast this

/-- The configuration of type `(p, q)` starting at `c` with all gaps equal to `p ℓ / q`. -/
noncomputable def equalGapConfiguration (ℓ : ℝ) (p q : ℕ) (c : ℝ) : ℤ → ℝ :=
  fun j => c + j * (p * ℓ / q)

/-- The configuration with equal gaps evaluated at the index `j`. -/
@[simp]
theorem equalGapConfiguration_apply (c : ℝ) (j : ℤ) :
    equalGapConfiguration ℓ p q c j = c + j * (p * ℓ / q) :=
  (rfl)

/-- For `0 < p < q` the configuration with equal gaps lies in `D_{p,q}`. -/
theorem equalGapConfiguration_mem_birkhoffConfigurations (hℓ : 0 < ℓ) (hp : 0 < p)
    (hpq : p < q) (c : ℝ) :
    equalGapConfiguration ℓ p q c ∈ birkhoffConfigurations ℓ p q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hp.trans hpq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hg : p * ℓ / q ∈ Ioo 0 ℓ := by
    refine ⟨div_pos (mul_pos hp' hℓ) hq, ?_⟩
    rw [div_lt_iff₀ hq]
    nlinarith
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [equalGapConfiguration_apply]
    push_cast
    field_simp
    ring
  · simp only [equalGapConfiguration_apply]
    push_cast
    constructor <;> nlinarith [hg.1, hg.2]

/-- `cl D_{p,q}` is closed in the product topology. -/
theorem isClosed_closedBirkhoffConfigurations :
    IsClosed (closedBirkhoffConfigurations ℓ p q) := by
  have h₁ : IsClosed (quasiPeriodicSequences ℓ p q) := by
    simp only [quasiPeriodicSequences, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  have h₂ : IsClosed {s : ℤ → ℝ | ∀ j : ℤ, s (j + 1) ∈ Icc (s j) (s j + ℓ)} := by
    simp only [mem_Icc, ofPred_forall, ofPred_and]
    exact isClosed_iInter fun j =>
      (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  exact h₁.inter h₂

/-- `cl D_{p,q}` is convex. -/
theorem convex_closedBirkhoffConfigurations :
    Convex ℝ (closedBirkhoffConfigurations ℓ p q) := by
  intro s hs s' hs' a b ha hb hab
  refine ⟨fun j => ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs.1 j, hs'.1 j]
    linear_combination (p * ℓ) * hab
  · have h₁ := hs.2 j
    have h₂ := hs'.2 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain rfl : b = 1 - a := by linarith
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Moving a point of `cl D_{p,q}` towards a point of `D_{p,q}` enters `D_{p,q}` at once. -/
theorem lineMap_mem_birkhoffConfigurations {s' : ℤ → ℝ}
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q) (hs' : s' ∈ birkhoffConfigurations ℓ p q)
    {t : ℝ} (ht : t ∈ Ioc 0 1) : AffineMap.lineMap s s' t ∈ birkhoffConfigurations ℓ p q := by
  have h (j : ℤ) : (AffineMap.lineMap s s' t : ℤ → ℝ) j = (1 - t) * s j + t * s' j := by
    simp [AffineMap.lineMap_apply]
    ring
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [h, h, hs.1, hs'.1]
    ring
  · have h₁ := hs.2 j
    have h₂ := hs'.2 j
    rw [h, h]
    constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, ht.1, ht.2]

/-- The direction in the space of sequences which moves the vertices `s j` with `j ≡ i` modulo `q`
at unit speed and fixes all others. -/
def vertexIndicator (q : ℕ) (i : ℤ) : ℤ → ℝ := fun j => if (q : ℤ) ∣ j - i then 1 else 0

theorem vertexIndicator_apply (q : ℕ) (i j : ℤ) :
    vertexIndicator q i j = if (q : ℤ) ∣ j - i then 1 else 0 :=
  (rfl)

theorem periodic_vertexIndicator (q : ℕ) (i : ℤ) :
    Function.Periodic (vertexIndicator q i) (q : ℤ) :=
  fun j => by simp [vertexIndicator_apply, add_sub_right_comm j (q : ℤ) i]

/-- Moving the `i`-th vertex, and with it the vertices `s j` with `j ≡ i` modulo `q`, between its
neighbours keeps a configuration in `cl D_{p,q}`. -/
theorem add_smul_vertexIndicator_mem_closedBirkhoffConfigurations
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q) {i : ℤ} {t : ℝ}
    (h₁ : s i + t ∈ Icc (s (i - 1)) (s (i - 1) + ℓ))
    (h₂ : s (i + 1) ∈ Icc (s i + t) (s i + t + ℓ)) :
    s + t • vertexIndicator q i ∈ closedBirkhoffConfigurations ℓ p q := by
  obtain ⟨hper, hgap⟩ := mem_closedBirkhoffConfigurations.1 hs
  have hmul (j a : ℤ) : s (j + q * a) = s j + a * (p * ℓ) := by
    rw [mul_comm, apply_add_mul_of_mem_quasiPeriodicSequences hper]
  refine mem_closedBirkhoffConfigurations.2
    ⟨mem_quasiPeriodicSequences.2 fun j => ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, periodic_vertexIndicator q i j,
      mem_quasiPeriodicSequences.1 hper j]
    ring
  have hj₀ := hgap j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vertexIndicator_apply]
  by_cases hj : (q : ℤ) ∣ j - i <;> by_cases hj₁ : (q : ℤ) ∣ j + 1 - i
  · -- Both vertices move, so the gap does not change.
    simp only [ite_eq_left hj, ite_eq_left hj₁, mul_one]
    constructor <;> linarith [hj₀.1, hj₀.2]
  · -- The vertex `j` moves and the next one does not.
    obtain ⟨a, ha⟩ := hj
    obtain rfl : j = i + q * a := by linarith
    have h := hmul (i + 1) a
    rw [add_right_comm] at h
    simp only [add_sub_cancel_left, dvd_mul_right, ite_true, ite_eq_right hj₁, h, hmul i a, mul_one,
      mul_zero, add_zero]
    constructor <;> linarith [h₂.1, h₂.2]
  · -- The vertex `j + 1` moves and the previous one does not.
    have hj' := hj₁
    obtain ⟨a, ha⟩ := hj₁
    obtain rfl : j = i - 1 + q * a := by linarith
    have h := hmul i a
    rw [show i + q * a = i - 1 + q * a + 1 by ring] at h
    simp only [ite_eq_right hj, ite_eq_left hj', h, hmul (i - 1) a, mul_one, mul_zero, add_zero]
    constructor <;> linarith [h₁.1, h₁.2]
  · simpa only [ite_eq_right hj, ite_eq_right hj₁, mul_zero, add_zero] using hj₀

/-- **`cl D_{p,q}` is the closure of `D_{p,q}`**, for `0 < p < q`. -/
theorem closure_birkhoffConfigurations (hℓ : 0 < ℓ) (hp : 0 < p) (hpq : p < q) :
    closure (birkhoffConfigurations ℓ p q) = closedBirkhoffConfigurations ℓ p q := by
  refine (closure_minimal birkhoffConfigurations_subset_closedBirkhoffConfigurations
    isClosed_closedBirkhoffConfigurations).antisymm fun s hs => ?_
  have hc : Tendsto (fun t : ℝ => (AffineMap.lineMap s (equalGapConfiguration ℓ p q 0) t : ℤ → ℝ))
      (𝓝[>] 0) (𝓝 s) := by
    have h : Continuous fun t : ℝ =>
        (AffineMap.lineMap s (equalGapConfiguration ℓ p q 0) t : ℤ → ℝ) :=
      AffineMap.lineMap_continuous
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact lineMap_mem_birkhoffConfigurations hs
    (equalGapConfiguration_mem_birkhoffConfigurations hℓ hp hpq 0) ht

/-! ### Coordinates -/

/-- The sequence with `s (j + q) = s j + p ℓ` and prescribed values `x` at `0, …, q - 1`. -/
noncomputable def quasiPeriodicExtend (ℓ : ℝ) (p : ℕ) {q : ℕ} [NeZero q] (x : Fin q → ℝ) :
    ℤ → ℝ :=
  AddConstMap.extendFin (p * ℓ) x

section Coordinates

variable [NeZero q]

theorem quasiPeriodicExtend_apply (x : Fin q → ℝ) (j : ℤ) :
    quasiPeriodicExtend ℓ p x j =
      x (Fin.ofNat q (j % q).toNat) + (j / q : ℤ) * (p * ℓ) := by
  rw [quasiPeriodicExtend, AddConstMap.extendFin_apply, zsmul_eq_mul]

@[simp]
theorem quasiPeriodicExtend_coe (x : Fin q → ℝ) (i : Fin q) :
    quasiPeriodicExtend ℓ p x (i : ℕ) = x i :=
  AddConstMap.extendFin_natCast _ x i

theorem quasiPeriodicExtend_mem_quasiPeriodicSequences (x : Fin q → ℝ) :
    quasiPeriodicExtend ℓ p x ∈ quasiPeriodicSequences ℓ p q :=
  mem_quasiPeriodicSequences.2 (AddConstMapClass.map_add_const (AddConstMap.extendFin (p * ℓ) x))

/-- A quasi-periodic sequence is determined by its values at `0, …, q - 1`. -/
theorem quasiPeriodicExtend_restrict (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    quasiPeriodicExtend ℓ p (fun i : Fin q => s (i : ℕ)) = s :=
  congrArg DFunLike.coe (AddConstMap.extendFin_comp_natCast
    (⟨s, mem_quasiPeriodicSequences.1 hs⟩ : AddConstMap ℤ ℝ (q : ℤ) (p * ℓ)))

theorem continuous_quasiPeriodicExtend :
    Continuous (quasiPeriodicExtend ℓ p : (Fin q → ℝ) → ℤ → ℝ) := by
  refine continuous_pi fun j => ?_
  simp only [quasiPeriodicExtend_apply]
  fun_prop

/-- The values at `0, …, q - 1` identify the sequences with `s (j + q) = s j + p ℓ` with `ℝ^q`. -/
noncomputable def quasiPeriodicHomeomorph (ℓ : ℝ) (p q : ℕ) [NeZero q] :
    quasiPeriodicSequences ℓ p q ≃ₜ (Fin q → ℝ) where
  toFun s i := s.val (i : ℕ)
  invFun x := ⟨quasiPeriodicExtend ℓ p x, quasiPeriodicExtend_mem_quasiPeriodicSequences x⟩
  left_inv s := Subtype.ext (quasiPeriodicExtend_restrict s.property)
  right_inv x := funext (quasiPeriodicExtend_coe x)
  continuous_toFun := continuous_pi fun _ => (continuous_apply _).comp continuous_subtypeVal
  continuous_invFun := continuous_quasiPeriodicExtend.subtype_mk _

@[simp]
theorem quasiPeriodicHomeomorph_apply (s : quasiPeriodicSequences ℓ p q) (i : Fin q) :
    quasiPeriodicHomeomorph ℓ p q s i = (s : ℤ → ℝ) (i : ℕ) :=
  (rfl)

@[simp]
theorem coe_quasiPeriodicHomeomorph_symm_apply (x : Fin q → ℝ) :
    ((quasiPeriodicHomeomorph ℓ p q).symm x : ℤ → ℝ) = quasiPeriodicExtend ℓ p x :=
  (rfl)

/-- **`D_{p,q}` is an open subset of `ℝ^q`**, in the coordinates `s 0, …, s (q - 1)`. -/
theorem isOpen_setOf_quasiPeriodicExtend_mem_birkhoffConfigurations :
    IsOpen {x : Fin q → ℝ | quasiPeriodicExtend ℓ p x ∈ birkhoffConfigurations ℓ p q} := by
  have h : {x : Fin q → ℝ | quasiPeriodicExtend ℓ p x ∈ birkhoffConfigurations ℓ p q} =
      ⋂ i : Fin q, {x | quasiPeriodicExtend ℓ p x ((i : ℕ) + 1) -
        quasiPeriodicExtend ℓ p x (i : ℕ) ∈ Ioo 0 ℓ} := by
    ext x
    have h := forall_iff_forall_lt_of_mem_quasiPeriodicSequences (NeZero.pos q)
      (quasiPeriodicExtend_mem_quasiPeriodicSequences (ℓ := ℓ) (p := p) x) (P := (· ∈ Ioo 0 ℓ))
    simp only [mem_ofPred_eq, mem_iInter, mem_birkhoffConfigurations,
      quasiPeriodicExtend_mem_quasiPeriodicSequences,
      true_and, Fin.forall_iff]
    rw [← h]
    refine forall_congr' fun j => ?_
    simp only [mem_Ioo, sub_pos, sub_lt_iff_lt_add']
  rw [h]
  have hc (j : ℤ) : Continuous fun x : Fin q → ℝ => quasiPeriodicExtend ℓ p x j :=
    (continuous_apply j).comp continuous_quasiPeriodicExtend
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((hc _).sub (hc _))

end Coordinates

/-! ### Shifts and translations -/

/-- The shift of the index by `m` followed by the translation by `n ℓ`: the sequence
`j ↦ s (j + m) + n ℓ`. -/
def configurationShift (ℓ : ℝ) (m n : ℤ) (s : ℤ → ℝ) : ℤ → ℝ := fun j => s (j + m) + n * ℓ

@[simp]
theorem configurationShift_apply (m n : ℤ) (s : ℤ → ℝ) (j : ℤ) :
    configurationShift ℓ m n s j = s (j + m) + n * ℓ :=
  (rfl)

@[simp]
theorem configurationShift_zero_zero (s : ℤ → ℝ) : configurationShift ℓ 0 0 s = s := by
  ext j
  simp

@[simp]
theorem configurationShift_configurationShift (m n m' n' : ℤ) (s : ℤ → ℝ) :
    configurationShift ℓ m n (configurationShift ℓ m' n' s) =
      configurationShift ℓ (m + m') (n + n') s := by
  ext j
  simp only [configurationShift_apply, add_assoc]
  push_cast
  ring

theorem configurationShift_mem_quasiPeriodicSequences (m n : ℤ)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    configurationShift ℓ m n s ∈ quasiPeriodicSequences ℓ p q := fun j => by
  rw [configurationShift_apply, configurationShift_apply, add_right_comm, hs]
  ring

/-- If a quantity `f` changes by `c` when the index of a sequence with `s (j + q) = s j + p ℓ` is
shifted by `1`, then it changes by `m • c` when the index is shifted by `m`. -/
theorem apply_configurationShift_eq_add_zsmul {M : Type*} [AddCommGroup M] {f : (ℤ → ℝ) → M}
    {c : M} (hf : ∀ s ∈ quasiPeriodicSequences ℓ p q, f (configurationShift ℓ 1 0 s) = f s + c)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) (m : ℤ) :
    f (configurationShift ℓ m 0 s) = f s + m • c := by
  -- `m ↦ f (configurationShift ℓ m 0 s)` adds `c` whenever `m` increases by `1`.
  have hg (m : ℤ) : f (configurationShift ℓ (m + 1) 0 s) = f (configurationShift ℓ m 0 s) + c := by
    rw [← hf _ (configurationShift_mem_quasiPeriodicSequences m 0 hs),
      configurationShift_configurationShift, add_comm (1 : ℤ), add_zero]
  simpa using AddConstMapClass.map_add_zsmul
    (⟨fun m => f (configurationShift ℓ m 0 s), hg⟩ : AddConstMap ℤ M 1 c) 0 m

theorem configurationShift_mem_birkhoffConfigurations (m n : ℤ)
    (hs : s ∈ birkhoffConfigurations ℓ p q) :
    configurationShift ℓ m n s ∈ birkhoffConfigurations ℓ p q := by
  refine ⟨configurationShift_mem_quasiPeriodicSequences m n hs.1, fun j => ?_⟩
  have h := hs.2 (j + m)
  rw [configurationShift_apply, configurationShift_apply, add_right_comm j 1 m]
  constructor <;> linarith [h.1, h.2]

theorem configurationShift_mem_closedBirkhoffConfigurations (m n : ℤ)
    (hs : s ∈ closedBirkhoffConfigurations ℓ p q) :
    configurationShift ℓ m n s ∈ closedBirkhoffConfigurations ℓ p q := by
  refine ⟨configurationShift_mem_quasiPeriodicSequences m n hs.1, fun j => ?_⟩
  have h := hs.2 (j + m)
  rw [configurationShift_apply, configurationShift_apply, add_right_comm j 1 m]
  constructor <;> linarith [h.1, h.2]

/-- **`σ^q = d^p`**: on sequences with `s (j + q) = s j + p ℓ`, shifting the index by `q` is
translating by `p ℓ`. -/
theorem configurationShift_natCast_zero_eq_configurationShift_zero_natCast
    (hs : s ∈ quasiPeriodicSequences ℓ p q) :
    configurationShift ℓ q 0 s = configurationShift ℓ 0 p s := by
  ext j
  simp [hs j]

/-- Shifting the index by `a q` and translating by `-a p ℓ` fixes every sequence with
`s (j + q) = s j + p ℓ`. -/
theorem configurationShift_mul_neg_mul (hs : s ∈ quasiPeriodicSequences ℓ p q) (a : ℤ) :
    configurationShift ℓ (a * q) (-(a * p)) s = s := by
  ext j
  rw [configurationShift_apply, apply_add_mul_of_mem_quasiPeriodicSequences hs]
  push_cast
  ring

/-- If shifting the index by `m` and translating by `n ℓ` fixes a sequence with
`s (j + q) = s j + p ℓ`, then `m p + n q = 0`. -/
theorem mul_add_mul_eq_zero_of_configurationShift_eq_self (hℓ : ℓ ≠ 0)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) {m n : ℤ} (h : configurationShift ℓ m n s = s) :
    m * p + n * q = 0 := by
  have hm (j : ℤ) : s (j + m) = s j + -(n * ℓ) := by
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, ← configurationShift_apply, h]
  have h₁ : s (q * m) = s 0 - q * (n * ℓ) := by
    simpa [sub_eq_add_neg] using
      AddConstMapClass.map_nsmul_const (⟨s, hm⟩ : AddConstMap ℤ ℝ m (-(n * ℓ))) q
  have h₂ := apply_add_mul_of_mem_quasiPeriodicSequences hs 0 m
  rw [zero_add, mul_comm m, h₁] at h₂
  have h₃ : (m * p + n * q : ℝ) = 0 := by
    apply mul_right_cancel₀ hℓ
    linarith
  exact_mod_cast h₃

/-- For `p` and `q` coprime, the solutions of `m p + n q = 0` are the multiples of `(q, -p)`. -/
private theorem exists_eq_mul_and_eq_neg_mul (hq : 0 < q) (hpq : p.Coprime q) {m n : ℤ}
    (h : m * p + n * q = 0) : ∃ a : ℤ, m = a * q ∧ n = -(a * p) := by
  obtain ⟨a, rfl⟩ : (q : ℤ) ∣ m :=
    IsCoprime.dvd_of_dvd_mul_right (Nat.isCoprime_iff_coprime.2 hpq.symm) ⟨-n, by linarith⟩
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  exact ⟨a, mul_comm _ _, mul_right_cancel₀ hq' (by linarith)⟩

/-- For `p` and `q` coprime, shifting the index by `m` and translating by `n ℓ` fixes every sequence
with `s (j + q) = s j + p ℓ` if `m p + n q = 0`. -/
theorem configurationShift_eq_self_of_mul_add_mul_eq_zero (hq : 0 < q) (hpq : p.Coprime q)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) {m n : ℤ} (h : m * p + n * q = 0) :
    configurationShift ℓ m n s = s := by
  obtain ⟨a, rfl, rfl⟩ := exists_eq_mul_and_eq_neg_mul hq hpq h
  exact configurationShift_mul_neg_mul hs a

/-- For `p` and `q` coprime, a shift by `m` and translation by `n ℓ` fixes a sequence with
`s (j + q) = s j + p ℓ` exactly when `(m, n)` is a multiple of `(q, -p)`: the group generated by the
shift and the translation, subject to `σ^q = d^p`, acts freely. -/
theorem configurationShift_eq_self_iff (hℓ : ℓ ≠ 0) (hq : 0 < q) (hpq : p.Coprime q)
    (hs : s ∈ quasiPeriodicSequences ℓ p q) {m n : ℤ} :
    configurationShift ℓ m n s = s ↔ ∃ a : ℤ, m = a * q ∧ n = -(a * p) := by
  constructor
  · exact fun h => exists_eq_mul_and_eq_neg_mul hq hpq
      (mul_add_mul_eq_zero_of_configurationShift_eq_self hℓ hs h)
  · rintro ⟨a, rfl, rfl⟩
    exact configurationShift_mul_neg_mul hs a

/-! ### Compactness modulo translation -/

/-- Every sequence has a translate by a multiple of `ℓ` whose value at `0` lies in `[0, ℓ]`. -/
theorem exists_configurationShift_zero_mem_Icc (hℓ : 0 < ℓ) (s : ℤ → ℝ) :
    ∃ n : ℤ, configurationShift ℓ 0 n s 0 ∈ Icc 0 ℓ := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hℓ (s 0) 0
  refine ⟨n, ?_⟩
  rw [zero_add] at hn
  simpa using Ico_subset_Icc_self hn

/-- **`cl D_{p,q}` is compact modulo translation by `ℓ`**: the configurations with `s 0 ∈ [0, ℓ]`
form a compact set. -/
theorem isCompact_closedBirkhoffConfigurations_inter :
    IsCompact (closedBirkhoffConfigurations ℓ p q ∩ {s | s 0 ∈ Icc 0 ℓ}) := by
  refine (isCompact_univ_pi fun j : ℤ => isCompact_Icc (a := -(|j| * ℓ))
    (b := ℓ + |j| * ℓ)).of_isClosed_subset
    (isClosed_closedBirkhoffConfigurations.inter (isClosed_Icc.preimage (continuous_apply 0))) ?_
  rintro s ⟨hs, h₀⟩ j -
  have hℓ : 0 ≤ ℓ := h₀.1.trans h₀.2
  rw [mem_Icc]
  rcases le_total 0 j with hj | hj
  · have h := apply_mem_Icc_of_mem_closedBirkhoffConfigurations hs hj
    have hn : 0 ≤ (j : ℝ) * ℓ := mul_nonneg (by exact_mod_cast hj) hℓ
    rw [Int.cast_zero, sub_zero] at h
    rw [abs_of_nonneg hj]
    constructor <;> linarith [h.1, h.2, h₀.1, h₀.2]
  · have h := apply_mem_Icc_of_mem_closedBirkhoffConfigurations hs hj
    have hn : (j : ℝ) * ℓ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hj) hℓ
    rw [Int.cast_zero, zero_sub] at h
    rw [abs_of_nonpos hj, Int.cast_neg]
    constructor <;> linarith [h.1, h.2, h₀.1, h₀.2]

end TauCeti
