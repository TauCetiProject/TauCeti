/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import TauCeti.Topology.ContinuousOn.Image2

/-!
# Natural interval extensions of real expressions

An `IntervalExpr` records arithmetic operations and unary functions with their domains.
Its `enclosure` evaluates each occurrence of a variable independently over an input interval.
This contains the actual range, is monotone under restriction of the input box, and is exactly
the range when no variable occurs twice. Admissibility rules out zero denominators and
ensures continuity of unary functions; under this condition the enclosure is a nonempty
compact interval.

These are the set-valued fundamental properties of interval arithmetic, as in S. M. Rump,
*Verification methods: rigorous results using floating-point arithmetic*, Acta Numerica 19
(2010), (5.16)–(5.17), p. 314, and Theorem 8.1, p. 321. The set-valued formulation separates
these properties from the endpoint formulas for individual operations.

The expression definitions and inclusion property also follow J.-M. Muller et al.,
*Handbook of Floating-Point Arithmetic*, 2nd ed. (2018), Chapter 12, Definitions 12.2–12.3
and Theorem 12.1, pp. 454–455. Inclusion isotonicity is described in M. T. Nakao,
M. Plum and Y. Watanabe, *Numerical Verification Methods and Computer-Assisted Proofs for
Partial Differential Equations* (2019), §12.3.3, p. 431.
-/

public section

noncomputable section

namespace TauCeti

/-- The Cartesian product of a family of nonempty real intervals. -/
def box {ι : Type*} (X : ι → NonemptyInterval ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun i ↦ (X i : Set ℝ)

/-- A box is the product of its component intervals. -/
theorem box_def {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    box X = Set.univ.pi fun i ↦ (X i : Set ℝ) := by
  rw [box]

@[simp]
theorem mem_box {ι : Type*} {X : ι → NonemptyInterval ℝ} {x : ι → ℝ} :
    x ∈ box X ↔ ∀ i, x i ∈ X i := by
  simp [box]

/-- The lower endpoints form a point of the box. -/
theorem fst_mem_box {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    (fun i ↦ (X i).fst) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr ⟨le_rfl, (X i).fst_le_snd⟩

/-- The midpoint of a box lies in the box. -/
theorem mid_mem_box {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    (fun i ↦ ((X i).fst + (X i).snd) / 2) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr
    ⟨by linarith [(X i).fst_le_snd], by linarith [(X i).fst_le_snd]⟩

/-- Containment of the component intervals gives containment of the boxes. -/
theorem box_mono {ι : Type*} {X Y : ι → NonemptyInterval ℝ}
    (hXY : ∀ i, X i ≤ Y i) : box X ⊆ box Y :=
  fun _ hx ↦ mem_box.mpr fun i ↦ NonemptyInterval.coe_subset_coe.mpr (hXY i) (mem_box.mp hx i)

/-- Real arithmetic expressions, with a specified domain for each unary function. -/
inductive IntervalExpr (ι : Type*)
  | var (i : ι)
  | const (c : ℝ)
  | add (a b : IntervalExpr ι)
  | sub (a b : IntervalExpr ι)
  | mul (a b : IntervalExpr ι)
  | div (a b : IntervalExpr ι)
  | unary (f : ℝ → ℝ) (dom : Set ℝ) (a : IntervalExpr ι)

namespace IntervalExpr

variable {ι : Type*}

/-- Total real evaluation. The predicate `DefinedAt` records domain restrictions. -/
@[simp]
def eval (x : ι → ℝ) : IntervalExpr ι → ℝ
  | .var i => x i
  | .const c => c
  | .add a b => a.eval x + b.eval x
  | .sub a b => a.eval x - b.eval x
  | .mul a b => a.eval x * b.eval x
  | .div a b => a.eval x / b.eval x
  | .unary f _ a => f (a.eval x)

/-- No denominator vanishes, and every unary function is applied inside its domain. -/
@[simp]
def DefinedAt (x : ι → ℝ) : IntervalExpr ι → Prop
  | .var _ | .const _ => True
  | .add a b | .sub a b | .mul a b => a.DefinedAt x ∧ b.DefinedAt x
  | .div a b => a.DefinedAt x ∧ b.DefinedAt x ∧ b.eval x ≠ 0
  | .unary _ dom a => a.DefinedAt x ∧ a.eval x ∈ dom

/-- The natural interval extension, using exact set images at each operation.
Different occurrences of a variable range independently over its interval. -/
@[simp]
def enclosure (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Set ℝ
  | .var i => X i
  | .const c => {c}
  | .add a b => Set.image2 (· + ·) (a.enclosure X) (b.enclosure X)
  | .sub a b => Set.image2 (· - ·) (a.enclosure X) (b.enclosure X)
  | .mul a b => Set.image2 (· * ·) (a.enclosure X) (b.enclosure X)
  | .div a b => Set.image2 (· / ·) (a.enclosure X) (b.enclosure X)
  | .unary f _ a => f '' a.enclosure X

/-- All denominator enclosures avoid zero, and every unary function is continuous on its
specified domain, which contains its argument enclosure. -/
@[simp]
def Admissible (X : ι → NonemptyInterval ℝ) : IntervalExpr ι → Prop
  | .var _ | .const _ => True
  | .add a b | .sub a b | .mul a b => a.Admissible X ∧ b.Admissible X
  | .div a b => a.Admissible X ∧ b.Admissible X ∧ (0 : ℝ) ∉ b.enclosure X
  | .unary f dom a => a.Admissible X ∧ a.enclosure X ⊆ dom ∧ ContinuousOn f dom

/-- The variables occurring in an expression, retaining repetitions. -/
@[simp]
def occurrences : IntervalExpr ι → List ι
  | .var i => [i]
  | .const _ => []
  | .add a b | .sub a b | .mul a b | .div a b => a.occurrences ++ b.occurrences
  | .unary _ _ a => a.occurrences

section Unfold

/-! The bodies of `enclosure` and `Admissible` are not exposed, so importing modules unfold them
through the following lemmas. -/

variable (X : ι → NonemptyInterval ℝ)

/-- The natural extension of a variable is its input interval. -/
@[simp] theorem enclosure_var (i : ι) : (var i).enclosure X = (X i : Set ℝ) := (rfl)

/-- The natural extension of a constant is a singleton. -/
@[simp] theorem enclosure_const (c : ℝ) : (const c : IntervalExpr ι).enclosure X = {c} := (rfl)

/-- The natural extension of a sum is the set of sums of the extensions of the summands. -/
@[simp] theorem enclosure_add (a b : IntervalExpr ι) :
    (add a b).enclosure X = Set.image2 (· + ·) (a.enclosure X) (b.enclosure X) := (rfl)

/-- The natural extension of a difference is the set of differences of the extensions. -/
@[simp] theorem enclosure_sub (a b : IntervalExpr ι) :
    (sub a b).enclosure X = Set.image2 (· - ·) (a.enclosure X) (b.enclosure X) := (rfl)

/-- The natural extension of a product is the set of products of the extensions. -/
@[simp] theorem enclosure_mul (a b : IntervalExpr ι) :
    (mul a b).enclosure X = Set.image2 (· * ·) (a.enclosure X) (b.enclosure X) := (rfl)

/-- The natural extension of a quotient is the set of quotients of the extensions. -/
@[simp] theorem enclosure_div (a b : IntervalExpr ι) :
    (div a b).enclosure X = Set.image2 (· / ·) (a.enclosure X) (b.enclosure X) := (rfl)

/-- The natural extension of `f a` is the image under `f` of the extension of `a`. -/
@[simp] theorem enclosure_unary (f : ℝ → ℝ) (dom : Set ℝ) (a : IntervalExpr ι) :
    (unary f dom a).enclosure X = f '' a.enclosure X := (rfl)

/-- A variable is admissible on every box. -/
@[simp] theorem admissible_var (i : ι) : (var i).Admissible X := trivial

/-- A constant is admissible on every box. -/
@[simp] theorem admissible_const (c : ℝ) : (const c : IntervalExpr ι).Admissible X := trivial

/-- A sum is admissible exactly when both summands are. -/
@[simp] theorem admissible_add_iff (a b : IntervalExpr ι) :
    (add a b).Admissible X ↔ a.Admissible X ∧ b.Admissible X := Iff.rfl

/-- A difference is admissible exactly when both operands are. -/
@[simp] theorem admissible_sub_iff (a b : IntervalExpr ι) :
    (sub a b).Admissible X ↔ a.Admissible X ∧ b.Admissible X := Iff.rfl

/-- A product is admissible exactly when both factors are. -/
@[simp] theorem admissible_mul_iff (a b : IntervalExpr ι) :
    (mul a b).Admissible X ↔ a.Admissible X ∧ b.Admissible X := Iff.rfl

/-- A quotient is admissible exactly when both operands are and the extension of the
denominator avoids `0`. -/
@[simp] theorem admissible_div_iff (a b : IntervalExpr ι) :
    (div a b).Admissible X ↔ a.Admissible X ∧ b.Admissible X ∧ (0 : ℝ) ∉ b.enclosure X :=
  Iff.rfl

/-- `f a` is admissible exactly when `a` is, the extension of `a` lies in the domain of `f`,
and `f` is continuous on its domain. -/
@[simp] theorem admissible_unary_iff (f : ℝ → ℝ) (dom : Set ℝ) (a : IntervalExpr ι) :
    (unary f dom a).Admissible X ↔
      a.Admissible X ∧ a.enclosure X ⊆ dom ∧ ContinuousOn f dom := Iff.rfl

end Unfold

/-- Every evaluation in the box belongs to the natural extension, even without admissibility. -/
theorem eval_mem_enclosure (e : IntervalExpr ι) {X : ι → NonemptyInterval ℝ}
    {x : ι → ℝ} (hx : x ∈ box X) : e.eval x ∈ e.enclosure X := by
  induction e with
  | var i => exact mem_box.mp hx i
  | const c => exact Set.mem_singleton c
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    exact Set.mem_image2_of_mem ha hb
  | unary f _ a ha => exact Set.mem_image_of_mem f ha

/-- An admissible extension ensures that every evaluation in the box is defined. -/
theorem definedAt_of_admissible (e : IntervalExpr ι) {X : ι → NonemptyInterval ℝ}
    (h : e.Admissible X) {x : ι → ℝ} (hx : x ∈ box X) : e.DefinedAt x := by
  induction e with
  | var i => trivial
  | const c => trivial
  | add a b ha hb | sub a b ha hb | mul a b ha hb =>
    exact ⟨ha h.1, hb h.2⟩
  | div a b ha hb =>
    exact ⟨ha h.1, hb h.2.1, fun hz ↦ h.2.2 (hz ▸ b.eval_mem_enclosure hx)⟩
  | unary f dom a ha => exact ⟨ha h.1, h.2.1 (a.eval_mem_enclosure hx)⟩

/-- Natural interval extension preserves containment of the input intervals. -/
theorem enclosure_mono (e : IntervalExpr ι) {X Y : ι → NonemptyInterval ℝ}
    (hXY : ∀ i, X i ≤ Y i) : e.enclosure X ⊆ e.enclosure Y := by
  induction e with
  | var i => exact NonemptyInterval.coe_subset_coe.mpr (hXY i)
  | const c => exact Set.Subset.rfl
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    exact Set.image2_subset ha hb
  | unary f _ a ha => exact Set.image_mono ha

/-- Admissibility passes to smaller boxes. -/
theorem Admissible.mono {e : IntervalExpr ι} {X Y : ι → NonemptyInterval ℝ}
    (h : e.Admissible Y) (hXY : ∀ i, X i ≤ Y i) : e.Admissible X := by
  induction e with
  | var i => trivial
  | const c => trivial
  | add a b ha hb | sub a b ha hb | mul a b ha hb => exact ⟨ha h.1, hb h.2⟩
  | div a b ha hb =>
    exact ⟨ha h.1, hb h.2.1, fun hz ↦ h.2.2 (b.enclosure_mono hXY hz)⟩
  | unary f dom a ha => exact ⟨ha h.1, (a.enclosure_mono hXY).trans h.2.1, h.2.2⟩

/-- Evaluation depends only on the variables occurring in the expression. -/
theorem eval_congr (e : IntervalExpr ι) {x y : ι → ℝ}
    (h : ∀ i ∈ e.occurrences, x i = y i) : e.eval x = e.eval y := by
  induction e with
  | var i => exact h i (by simp)
  | const c => rfl
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    have ha' := ha fun i hi ↦ h i (by simp [hi])
    have hb' := hb fun i hi ↦ h i (by simp [hi])
    simp only [eval, ha', hb']
  | unary f dom a ha => exact congrArg f (ha h)

private theorem image2_enclosure_subset_image_eval {a b : IntervalExpr ι}
    (op : ℝ → ℝ → ℝ) (X : ι → NonemptyInterval ℝ)
    (hd : List.Disjoint a.occurrences b.occurrences)
    (ha : a.enclosure X ⊆ a.eval '' box X) (hb : b.enclosure X ⊆ b.eval '' box X) :
    Set.image2 op (a.enclosure X) (b.enclosure X) ⊆
      (fun x ↦ op (a.eval x) (b.eval x)) '' box X := by
  classical
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨x, hx, rfl⟩ := ha hu
  obtain ⟨y, hy, rfl⟩ := hb hv
  let z := {i | i ∈ a.occurrences}.piecewise x y
  have hz : z ∈ box X := Set.piecewise_mem_pi _ hx hy
  have hza : a.eval z = a.eval x :=
    a.eval_congr fun i hi ↦ Set.piecewise_eq_of_mem _ _ _ hi
  have hzb : b.eval z = b.eval y := by
    apply b.eval_congr
    intro i hi
    have hia : i ∉ a.occurrences := fun hia ↦ List.disjoint_left.mp hd hia hi
    exact Set.piecewise_eq_of_notMem _ _ _ hia
  exact ⟨z, hz, congrArg₂ op hza hzb⟩

/-- If each variable occurs at most once, independent evaluation of occurrences adds no
values: the natural extension equals the range on the box. No admissibility is required. -/
theorem enclosure_eq_image_of_nodup (e : IntervalExpr ι) (X : ι → NonemptyInterval ℝ)
    (h : e.occurrences.Nodup) : e.enclosure X = e.eval '' box X := by
  classical
  apply Set.Subset.antisymm _ (Set.image_subset_iff.mpr fun _ hx ↦ e.eval_mem_enclosure hx)
  induction e with
  | var i => exact Set.subset_eval_image_pi ⟨_, fst_mem_box X⟩ i
  | const c =>
    rintro z (rfl : z = c)
    exact ⟨fun i ↦ (X i).fst, fst_mem_box X, rfl⟩
  | add a b ha hb | sub a b ha hb | mul a b ha hb | div a b ha hb =>
    exact image2_enclosure_subset_image_eval _ X h.disjoint
      (ha h.of_append_left) (hb h.of_append_right)
  | unary f dom a ha =>
    simpa only [enclosure, eval, Set.image_image] using Set.image_mono (f := f) (ha h)

/-- An admissible natural extension is compact. -/
theorem Admissible.isCompact_enclosure {e : IntervalExpr ι} {X : ι → NonemptyInterval ℝ}
    (h : e.Admissible X) : IsCompact (e.enclosure X) := by
  induction e with
  | var i => simpa only [enclosure, NonemptyInterval.coe_def] using
      (isCompact_Icc : IsCompact (Set.Icc (X i).fst (X i).snd))
  | const c => exact isCompact_singleton
  | add a b ha hb => exact (ha h.1).add (hb h.2)
  | sub a b ha hb =>
    exact (ha h.1).image2_of_continuousOn (hb h.2)
      (continuous_fst.sub continuous_snd).continuousOn
  | mul a b ha hb => exact (ha h.1).mul (hb h.2)
  | div a b ha hb =>
    exact (ha h.1).image2_of_continuousOn (hb h.2.1)
      (continuousOn_div.mono fun p hp hz ↦ h.2.2 (hz ▸ hp.2))
  | unary f dom a ha =>
    exact (ha h.1).image_of_continuousOn (h.2.2.mono h.2.1)

/-- An admissible natural extension is nonempty and connected. -/
theorem Admissible.isConnected_enclosure {e : IntervalExpr ι} {X : ι → NonemptyInterval ℝ}
    (h : e.Admissible X) : IsConnected (e.enclosure X) := by
  induction e with
  | var i => simpa only [enclosure, NonemptyInterval.coe_def] using
      isConnected_Icc (X i).fst_le_snd
  | const c => exact isConnected_singleton
  | add a b ha hb =>
    exact (ha h.1).image2_of_continuousOn (hb h.2)
      (continuous_fst.add continuous_snd).continuousOn
  | sub a b ha hb =>
    exact (ha h.1).image2_of_continuousOn (hb h.2)
      (continuous_fst.sub continuous_snd).continuousOn
  | mul a b ha hb =>
    exact (ha h.1).image2_of_continuousOn (hb h.2)
      (continuous_fst.mul continuous_snd).continuousOn
  | div a b ha hb =>
    exact (ha h.1).image2_of_continuousOn (hb h.2.1)
      (continuousOn_div.mono fun p hp hz ↦ h.2.2 (hz ▸ hp.2))
  | unary f dom a ha => exact (ha h.1).image f (h.2.2.mono h.2.1)

/-- Under admissibility, the natural extension is a nonempty compact real interval. -/
theorem exists_coe_eq_enclosure (e : IntervalExpr ι) {X : ι → NonemptyInterval ℝ}
    (h : e.Admissible X) : ∃ I : NonemptyInterval ℝ, (I : Set ℝ) = e.enclosure X := by
  have hc := h.isCompact_enclosure
  have hn := h.isConnected_enclosure
  refine ⟨⟨(sInf (e.enclosure X), sSup (e.enclosure X)), ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := hn.nonempty
    exact (csInf_le hc.bddBelow hz).trans (le_csSup hc.bddAbove hz)
  · rw [NonemptyInterval.coe_def]
    exact (eq_Icc_of_connected_compact hn hc).symm

end IntervalExpr
end TauCeti
