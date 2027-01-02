/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.DenselyOrdered
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Gamma-product kernels of Fox `H`- and Meijer `G`-functions

A Mellin–Barnes integral is a contour integral of a ratio of products of Gamma functions against
a power `z^{-s}`. The Fox `H`-function is the general such integral. Its parameters are four lists
of pairs `(value, weight)` with positive real weights:

* `aTop`, the pairs `(a_j, α_j)`, `j ≤ n`, giving numerator factors `Γ(1 - a_j - α_j s)`;
* `aBot`, the pairs `(a_j, α_j)`, `j > n`, giving denominator factors `Γ(a_j + α_j s)`;
* `bTop`, the pairs `(b_j, β_j)`, `j ≤ m`, giving numerator factors `Γ(b_j + β_j s)`;
* `bBot`, the pairs `(b_j, β_j)`, `j > m`, giving denominator factors `Γ(1 - b_j - β_j s)`.

The kernel is `K(s) = N(s) / D(s)`, with the denominator written through the reciprocal Gamma
function, which is entire; the Mellin–Barnes integrand is `K(s) e^{-s w}`, written in the
logarithmic variable `w`, with `z = e^w`. This is the convention of Prudnikov–Brychkov–Marichev and
Yakubovich–Luchko; the Meijer `G`-function is the case of unit weights.

This file sets up the parameters, the kernel and its integrand, the constants `Δ`, `κ` and `ρ`
that govern the growth of the kernel on vertical lines and along horizontal rays, and the two
families of poles: the *left* poles `-(b_j + k)/β_j` of the factors `Γ(b_j + β_j s)` and the
*right* poles `(1 - a_j + k)/α_j` of the factors `Γ(1 - a_j - α_j s)`. These are the inputs of the
separating-contour integral defining the Fox `H`-function.

## Main declarations

* `TauCeti.FoxHParams`: the parameters of a Fox `H`-function.
* `TauCeti.FoxHParams.foxHKernel`, `TauCeti.FoxHParams.foxHIntegrand`: the kernel `K(s)` and the
  integrand `K(s) e^{-s w}`.
* `TauCeti.FoxHParams.delta`, `TauCeti.FoxHParams.kappa`, `TauCeti.FoxHParams.radius`: the
  constants `Δ`, `κ` and `ρ`.
* `TauCeti.FoxHParams.leftPoles`, `TauCeti.FoxHParams.rightPoles`: the two families of poles, with
  `TauCeti.FoxHParams.Separated` (they are disjoint) and `TauCeti.FoxHParams.LineAvoidsPoles`
  (a vertical line meets neither).
* `TauCeti.FoxHParams.append`: the concatenation of two sets of parameters, group by group.
* `TauCeti.FoxHParams.shift`: the weighted parameter shift giving the kernel `K(s + σ)`.
* `TauCeti.FoxHParams.inv`: reflection of the parameters with weights unchanged.

## Main results

* `TauCeti.FoxHParams.log_radius`: `log ρ = ∑ β_j log β_j - ∑ α_j log α_j`.
* `TauCeti.FoxHParams.foxHKernel_inv`, `TauCeti.FoxHParams.foxHIntegrand_inv`: reflection
  exchanges the pole families. The reflected integrand at `(w, s)` equals the original
  integrand at `(-w, -s)`, negating both the logarithmic argument and the integration variable.

* `TauCeti.FoxHParams.analyticOnNhd_foxHKernel`, `TauCeti.FoxHParams.analyticOnNhd_foxHIntegrand`:
  the kernel and the integrand are holomorphic off `leftPoles ∪ rightPoles`.
* `TauCeti.FoxHParams.finite_leftPoles_inter_le_re`,
  `TauCeti.FoxHParams.finite_rightPoles_inter_re_le`: only finitely many left poles lie to the
  right of a vertical line, and only finitely many right poles to its left.
* `TauCeti.FoxHParams.isClosed_poles`: the set of all poles is closed.
* `TauCeti.FoxHParams.dense_setOf_lineAvoidsPoles`: the lines meeting no pole are dense.
* `TauCeti.FoxHParams.separated_iff`: separation in terms of the parameters.
* `TauCeti.FoxHParams.separated_of_forall_re_lt`: a vertical line between the two families
  separates them.
* `TauCeti.FoxHParams.exists_lt_forall_leftPoles_re_lt`,
  `TauCeti.FoxHParams.exists_gt_forall_rightPoles_lt_re`: such a line can be moved slightly to
  either side.
* `TauCeti.FoxHParams.foxHKernel_append`, `TauCeti.FoxHParams.delta_append`,
  `TauCeti.FoxHParams.leftPoles_append`, `TauCeti.FoxHParams.rightPoles_append`: concatenation
  multiplies the kernels, adds the constants `Δ` and unites the families of poles.

## References

* R. B. Paris, D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University Press,
  2001, §2.4, (2.4.1)–(2.4.3), p. 63.
* A. P. Prudnikov, Yu. A. Brychkov, O. I. Marichev, *Integrals and Series*, vol. 3, Gordon and
  Breach, 1990, 8.3.1.1, pp. 626–627.
* S. B. Yakubovich, Yu. F. Luchko, *The Hypergeometric Approach to Integral Transforms and
  Convolutions*, Kluwer, 1994, (1.50)–(1.53), p. 7.
-/

public section

noncomputable section

open Complex Set

namespace TauCeti

/-- The parameters of a Fox `H`-function: four lists of pairs `(value, weight)` with positive real
weights. The groups `aTop` and `bTop` give the numerator factors `Γ(1 - a - α s)` and
`Γ(b + β s)` of the kernel, the groups `aBot` and `bBot` its denominator factors `Γ(a + α s)` and
`Γ(1 - b - β s)`. -/
@[ext]
structure FoxHParams where
  /-- The pairs `(a_j, α_j)`, `j ≤ n`: numerator factors `Γ(1 - a_j - α_j s)`. -/
  aTop : List (ℂ × ℝ)
  /-- The pairs `(a_j, α_j)`, `j > n`: denominator factors `Γ(a_j + α_j s)`. -/
  aBot : List (ℂ × ℝ)
  /-- The pairs `(b_j, β_j)`, `j ≤ m`: numerator factors `Γ(b_j + β_j s)`. -/
  bTop : List (ℂ × ℝ)
  /-- The pairs `(b_j, β_j)`, `j > m`: denominator factors `Γ(1 - b_j - β_j s)`. -/
  bBot : List (ℂ × ℝ)
  /-- All weights are positive. -/
  pos : ∀ x ∈ aTop ++ aBot ++ bTop ++ bBot, 0 < x.2

namespace FoxHParams

variable (P : FoxHParams)

/-! ### Weights -/

/-- The weights of the group `aTop` are positive. -/
theorem aTop_pos {x : ℂ × ℝ} (hx : x ∈ P.aTop) : 0 < x.2 :=
  P.pos x (by simp [hx])

/-- The weights of the group `aBot` are positive. -/
theorem aBot_pos {x : ℂ × ℝ} (hx : x ∈ P.aBot) : 0 < x.2 :=
  P.pos x (by simp [hx])

/-- The weights of the group `bTop` are positive. -/
theorem bTop_pos {x : ℂ × ℝ} (hx : x ∈ P.bTop) : 0 < x.2 :=
  P.pos x (by simp [hx])

/-- The weights of the group `bBot` are positive. -/
theorem bBot_pos {x : ℂ × ℝ} (hx : x ∈ P.bBot) : 0 < x.2 :=
  P.pos x (by simp [hx])

/-! ### The kernel and the constants -/

/-- The Mellin–Barnes kernel
`K(s) = ∏_{j≤m} Γ(b_j + β_j s) ∏_{j≤n} Γ(1 - a_j - α_j s) / (∏_{j>m} Γ(1 - b_j - β_j s)
∏_{j>n} Γ(a_j + α_j s))`, with the denominator written through the reciprocal Gamma function. -/
def foxHKernel (s : ℂ) : ℂ :=
  (P.bTop.map fun x => Gamma (x.1 + x.2 * s)).prod *
    (P.aTop.map fun x => Gamma (1 - x.1 - x.2 * s)).prod *
    (P.bBot.map fun x => (Gamma (1 - x.1 - x.2 * s))⁻¹).prod *
    (P.aBot.map fun x => (Gamma (x.1 + x.2 * s))⁻¹).prod

theorem foxHKernel_def (s : ℂ) :
    P.foxHKernel s =
      (P.bTop.map fun x => Gamma (x.1 + x.2 * s)).prod *
        (P.aTop.map fun x => Gamma (1 - x.1 - x.2 * s)).prod *
        (P.bBot.map fun x => (Gamma (1 - x.1 - x.2 * s))⁻¹).prod *
        (P.aBot.map fun x => (Gamma (x.1 + x.2 * s))⁻¹).prod := (rfl)

/-- The Mellin–Barnes integrand `K(s) e^{-s w}` in the logarithmic variable `w`, `z = e^w`. -/
def foxHIntegrand (w s : ℂ) : ℂ := P.foxHKernel s * cexp (-(s * w))

theorem foxHIntegrand_def (w s : ℂ) :
    P.foxHIntegrand w s = P.foxHKernel s * cexp (-(s * w)) := (rfl)

/-- The constant `Δ = Σ_{j≤n} α_j - Σ_{j>n} α_j + Σ_{j≤m} β_j - Σ_{j>m} β_j`, the weights of the
numerator factors minus those of the denominator factors. On a vertical line `Re s = c`, as
`|Im s| → ∞`, the kernel has size `|Im s|^{γ(c)} e^{-πΔ|Im s|/2}` for an exponent `γ(c)`
depending on `c`, so it decays exponentially when `Δ > 0`. -/
def delta : ℝ :=
  (P.aTop.map Prod.snd).sum - (P.aBot.map Prod.snd).sum + (P.bTop.map Prod.snd).sum -
    (P.bBot.map Prod.snd).sum

theorem delta_def :
    P.delta = (P.aTop.map Prod.snd).sum - (P.aBot.map Prod.snd).sum +
      (P.bTop.map Prod.snd).sum - (P.bBot.map Prod.snd).sum := (rfl)

/-- The constant `κ = Σ β_j - Σ α_j`, which governs the growth of the kernel along horizontal
rays. -/
def kappa : ℝ := ((P.bTop ++ P.bBot).map Prod.snd).sum - ((P.aTop ++ P.aBot).map Prod.snd).sum

theorem kappa_def :
    P.kappa = ((P.bTop ++ P.bBot).map Prod.snd).sum - ((P.aTop ++ P.aBot).map Prod.snd).sum :=
  (rfl)

/-- The constant `ρ = ∏ β_j^{β_j} / ∏ α_j^{α_j}`, the radius of convergence of the loop integrals
when `κ = 0` (the reciprocal of Paris–Kaminski's `h`). -/
def radius : ℝ :=
  ((P.bTop ++ P.bBot).map fun x => x.2 ^ x.2).prod /
    ((P.aTop ++ P.aBot).map fun x => x.2 ^ x.2).prod

theorem radius_def :
    P.radius = ((P.bTop ++ P.bBot).map fun x => x.2 ^ x.2).prod /
      ((P.aTop ++ P.aBot).map fun x => x.2 ^ x.2).prod := (rfl)

/-- The radius `ρ` is positive, so that `log ρ` is meaningful. -/
theorem radius_pos : 0 < P.radius := by
  rw [radius_def]
  refine div_pos (List.prod_pos fun r hr => ?_) (List.prod_pos fun r hr => ?_) <;>
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
      refine Real.rpow_pos_of_pos (P.pos x ?_) _
      simp only [List.mem_append] at hx ⊢
      tauto

/-- The logarithm of the radius `ρ = ∏ β_j^{β_j} / ∏ α_j^{α_j}`. -/
theorem log_radius :
    Real.log P.radius = ((P.bTop ++ P.bBot).map fun x => x.2 * Real.log x.2).sum -
      ((P.aTop ++ P.aBot).map fun x => x.2 * Real.log x.2).sum := by
  have h (l : List (ℂ × ℝ)) (hl : ∀ x ∈ l, 0 < x.2) :
      (l.map fun x => x.2 ^ x.2).prod ≠ 0 ∧
        Real.log (l.map fun x => x.2 ^ x.2).prod = (l.map fun x => x.2 * Real.log x.2).sum := by
    have h0 : ∀ r ∈ l.map fun x => x.2 ^ x.2, r ≠ 0 := by
      simpa using fun a b hx => (Real.rpow_pos_of_pos (hl (a, b) hx) b).ne'
    refine ⟨List.prod_ne_zero fun h => h0 0 h rfl, ?_⟩
    rw [Real.log_list_prod h0, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x hx => Real.log_rpow (hl x hx) _)
  have hb := h (P.bTop ++ P.bBot) fun x hx =>
    P.pos x (by simp only [List.mem_append] at hx ⊢; tauto)
  have ha := h (P.aTop ++ P.aBot) fun x hx =>
    P.pos x (by simp only [List.mem_append] at hx ⊢; tauto)
  rw [radius_def, Real.log_div hb.1 ha.1, hb.2, ha.2]

/-! ### Poles -/

/-- The left poles `-(b_j + k)/β_j`, `j ≤ m`, `k ∈ ℕ`: the poles of the numerator factors
`Γ(b_j + β_j s)`. -/
def leftPoles : Set ℂ := {s | ∃ x ∈ P.bTop, ∃ k : ℕ, s = -(x.1 + k) / x.2}

/-- The right poles `(1 - a_j + k)/α_j`, `j ≤ n`, `k ∈ ℕ`: the poles of the numerator factors
`Γ(1 - a_j - α_j s)`. -/
def rightPoles : Set ℂ := {s | ∃ x ∈ P.aTop, ∃ k : ℕ, s = (1 - x.1 + k) / x.2}

/-- The two families of poles are disjoint, so that a contour can separate them. -/
def Separated : Prop := Disjoint P.leftPoles P.rightPoles

/-- The vertical line `Re s = c` meets no point of `leftPoles ∪ rightPoles`, the poles of the
numerator Gamma factors. -/
def LineAvoidsPoles (c : ℝ) : Prop := ∀ s ∈ P.leftPoles ∪ P.rightPoles, s.re ≠ c

variable {P}

@[simp]
theorem mem_leftPoles_iff {s : ℂ} :
    s ∈ P.leftPoles ↔ ∃ x ∈ P.bTop, ∃ k : ℕ, s = -(x.1 + k) / x.2 := Iff.rfl

@[simp]
theorem mem_rightPoles_iff {s : ℂ} :
    s ∈ P.rightPoles ↔ ∃ x ∈ P.aTop, ∃ k : ℕ, s = (1 - x.1 + k) / x.2 := Iff.rfl

theorem separated_iff_disjoint : P.Separated ↔ Disjoint P.leftPoles P.rightPoles := Iff.rfl

theorem lineAvoidsPoles_iff {c : ℝ} :
    P.LineAvoidsPoles c ↔ ∀ s ∈ P.leftPoles ∪ P.rightPoles, s.re ≠ c := Iff.rfl

/-- `s` is a left pole exactly when the argument `b_j + β_j s` of some numerator factor
`Γ(b_j + β_j s)`, `j ≤ m`, is a non-positive integer. -/
theorem mem_leftPoles_iff_exists_eq_neg_natCast {s : ℂ} :
    s ∈ P.leftPoles ↔ ∃ x ∈ P.bTop, ∃ k : ℕ, x.1 + x.2 * s = -k := by
  rw [mem_leftPoles_iff]
  refine exists_congr fun x => and_congr_right fun hx => exists_congr fun k => ?_
  have hβ : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.bTop_pos hx).ne'
  rw [eq_div_iff hβ]
  constructor <;> intro h <;> linear_combination h

/-- `s` is a right pole exactly when the argument `1 - a_j - α_j s` of some numerator factor
`Γ(1 - a_j - α_j s)`, `j ≤ n`, is a non-positive integer. -/
theorem mem_rightPoles_iff_exists_eq_neg_natCast {s : ℂ} :
    s ∈ P.rightPoles ↔ ∃ x ∈ P.aTop, ∃ k : ℕ, 1 - x.1 - x.2 * s = -k := by
  rw [mem_rightPoles_iff]
  refine exists_congr fun x => and_congr_right fun hx => exists_congr fun k => ?_
  have hα : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.aTop_pos hx).ne'
  rw [eq_div_iff hα]
  constructor <;> intro h <;> linear_combination -h

/-- The real part of the left pole `-(b + k)/β`. -/
private theorem re_neg_add_div (b : ℂ) (β : ℝ) (k : ℕ) :
    (-(b + k) / β).re = -(b.re + k) / β := by
  rw [div_ofReal_re]
  simp

/-- The real part of the right pole `(1 - a + k)/α`. -/
private theorem re_one_sub_add_div (a : ℂ) (α : ℝ) (k : ℕ) :
    ((1 - a + k) / α).re = (1 - a.re + k) / α := by
  rw [div_ofReal_re]
  simp

variable (P)

/-- Only finitely many left poles lie on or to the right of the line `Re s = c`. -/
theorem finite_leftPoles_inter_le_re (c : ℝ) : (P.leftPoles ∩ {s | c ≤ s.re}).Finite := by
  refine (P.bTop.finite_toSet.biUnion fun x _ =>
    ((finite_Iic ⌊-(c * x.2) - x.1.re⌋₊).image fun k : ℕ => -(x.1 + k) / x.2)).subset ?_
  rintro s ⟨⟨x, hx, k, rfl⟩, hs⟩
  refine mem_biUnion hx ⟨k, ?_, rfl⟩
  have hβ := P.bTop_pos hx
  rw [mem_ofPred_eq, re_neg_add_div, le_div_iff₀ hβ] at hs
  exact mem_Iic.2 (Nat.le_floor (by linarith))

/-- Only finitely many right poles lie on or to the left of the line `Re s = c`. -/
theorem finite_rightPoles_inter_re_le (c : ℝ) : (P.rightPoles ∩ {s | s.re ≤ c}).Finite := by
  refine (P.aTop.finite_toSet.biUnion fun x _ =>
    ((finite_Iic ⌊c * x.2 - 1 + x.1.re⌋₊).image fun k : ℕ => (1 - x.1 + k) / x.2)).subset ?_
  rintro s ⟨⟨x, hx, k, rfl⟩, hs⟩
  refine mem_biUnion hx ⟨k, ?_, rfl⟩
  have hα := P.aTop_pos hx
  rw [mem_ofPred_eq, re_one_sub_add_div, div_le_iff₀ hα] at hs
  exact mem_Iic.2 (Nat.le_floor (by linarith))

/-- Only finitely many poles lie in a closed vertical strip. -/
theorem finite_poles_inter_re_mem_Icc (u v : ℝ) :
    ((P.leftPoles ∪ P.rightPoles) ∩ {s | s.re ∈ Icc u v}).Finite := by
  rw [union_inter_distrib_right]
  exact ((P.finite_leftPoles_inter_le_re u).subset
      (inter_subset_inter_right _ fun s (hs : s ∈ {z : ℂ | z.re ∈ Icc u v}) => hs.1)).union
    ((P.finite_rightPoles_inter_re_le v).subset
      (inter_subset_inter_right _ fun s (hs : s ∈ {z : ℂ | z.re ∈ Icc u v}) => hs.2))

/-- The set of all poles is closed: it meets every closed vertical strip in a finite set. -/
theorem isClosed_poles : IsClosed (P.leftPoles ∪ P.rightPoles) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_)
  set F := (P.leftPoles ∪ P.rightPoles) ∩ {z | z.re ∈ Icc (s.re - 1) (s.re + 1)}
  have hU : IsOpen ({z : ℂ | z.re ∈ Ioo (s.re - 1) (s.re + 1)} ∩ Fᶜ) :=
    (isOpen_Ioo.preimage continuous_re).inter
      (P.finite_poles_inter_re_mem_Icc _ _).isClosed.isOpen_compl
  refine Filter.mem_of_superset (hU.mem_nhds ⟨by simp, fun h => hs h.1⟩) ?_
  rintro z ⟨hz, hzF⟩ hzP
  exact hzF ⟨hzP, Ioo_subset_Icc_self hz⟩

/-- The left poles form a countable set. -/
theorem countable_leftPoles : P.leftPoles.Countable := by
  refine (P.bTop.finite_toSet.countable.biUnion fun x _ =>
    countable_range fun k : ℕ => -(x.1 + k) / x.2).mono ?_
  rintro s ⟨x, hx, k, rfl⟩
  exact mem_biUnion hx ⟨k, rfl⟩

/-- The right poles form a countable set. -/
theorem countable_rightPoles : P.rightPoles.Countable := by
  refine (P.aTop.finite_toSet.countable.biUnion fun x _ =>
    countable_range fun k : ℕ => (1 - x.1 + k) / x.2).mono ?_
  rintro s ⟨x, hx, k, rfl⟩
  exact mem_biUnion hx ⟨k, rfl⟩

/-- The vertical lines meeting no pole are dense: the real parts of the poles form a countable
set. -/
theorem dense_setOf_lineAvoidsPoles : Dense {c : ℝ | P.LineAvoidsPoles c} := by
  have h : {c : ℝ | P.LineAvoidsPoles c} = (re '' (P.leftPoles ∪ P.rightPoles))ᶜ := by
    ext c
    simp only [mem_ofPred_eq, lineAvoidsPoles_iff, mem_compl_iff, mem_image, not_exists, not_and]
  rw [h]
  exact ((P.countable_leftPoles.union P.countable_rightPoles).image re).dense_compl ℝ

/-- Between any two abscissae there is a vertical line meeting no pole. -/
theorem exists_lineAvoidsPoles_mem_Ioo {u v : ℝ} (huv : u < v) :
    ∃ c ∈ Ioo u v, P.LineAvoidsPoles c :=
  let ⟨c, hc, huc, hcv⟩ := P.dense_setOf_lineAvoidsPoles.exists_between huv
  ⟨c, ⟨huc, hcv⟩, hc⟩

/-- Some vertical line meets no pole. -/
theorem exists_lineAvoidsPoles : ∃ c : ℝ, P.LineAvoidsPoles c :=
  let ⟨c, _, hc⟩ := P.exists_lineAvoidsPoles_mem_Ioo zero_lt_one
  ⟨c, hc⟩

variable {P}

/-! ### Separation -/

/-- The parameters are separated exactly when no left pole `-(b + k)/β` equals a right pole
`(1 - a + j)/α`, that is when `α (b + k) + β (1 - a + j)` never vanishes. For unit weights this is
the classical condition `a_i - b_j ∉ {1, 2, 3, …}`. -/
theorem separated_iff :
    P.Separated ↔ ∀ x ∈ P.aTop, ∀ y ∈ P.bTop, ∀ j k : ℕ,
      x.2 * (y.1 + k) + y.2 * (1 - x.1 + j) ≠ 0 := by
  rw [separated_iff_disjoint, disjoint_left]
  constructor
  · intro h x hx y hy j k hzero
    have hα : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.aTop_pos hx).ne'
    have hβ : (y.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.bTop_pos hy).ne'
    refine h ⟨y, hy, k, rfl⟩ ⟨x, hx, j, ?_⟩
    rw [div_eq_div_iff hβ hα]
    linear_combination -hzero
  · rintro h s ⟨y, hy, k, rfl⟩ ⟨x, hx, j, hs⟩
    have hα : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.aTop_pos hx).ne'
    have hβ : (y.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (P.bTop_pos hy).ne'
    rw [div_eq_div_iff hβ hα] at hs
    exact h x hx y hy j k (by linear_combination -hs)

/-- Every left pole lies strictly to the left of `Re s = c` exactly when `-Re b_j / β_j < c` for
every `j ≤ m`: the rightmost pole of `Γ(b_j + β_j s)` is `-b_j / β_j`. -/
theorem forall_leftPoles_re_lt_iff {c : ℝ} :
    (∀ p ∈ P.leftPoles, p.re < c) ↔ ∀ x ∈ P.bTop, -x.1.re / x.2 < c := by
  constructor
  · intro h x hx
    simpa [re_neg_add_div] using h _ ⟨x, hx, 0, rfl⟩
  · rintro h _ ⟨x, hx, k, rfl⟩
    have hβ := P.bTop_pos hx
    rw [re_neg_add_div]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith [k.cast_nonneg (α := ℝ)])
      hβ.le) (h x hx)

/-- Every right pole lies strictly to the right of `Re s = c` exactly when
`c < (1 - Re a_j) / α_j` for every `j ≤ n`: the leftmost pole of `Γ(1 - a_j - α_j s)` is
`(1 - a_j) / α_j`. -/
theorem forall_rightPoles_lt_re_iff {c : ℝ} :
    (∀ p ∈ P.rightPoles, c < p.re) ↔ ∀ x ∈ P.aTop, c < (1 - x.1.re) / x.2 := by
  constructor
  · intro h x hx
    simpa [re_one_sub_add_div] using h _ ⟨x, hx, 0, rfl⟩
  · rintro h _ ⟨x, hx, k, rfl⟩
    have hα := P.aTop_pos hx
    rw [re_one_sub_add_div]
    exact lt_of_lt_of_le (h x hx) (div_le_div_of_nonneg_right
      (by linarith [k.cast_nonneg (α := ℝ)]) hα.le)

/-- If every left pole lies strictly to the left of `Re s = c`, then so it does for a line
`Re s = a` with `a < c`: the real parts of the left poles do not accumulate at `c`. -/
theorem exists_lt_forall_leftPoles_re_lt {c : ℝ} (h : ∀ p ∈ P.leftPoles, p.re < c) :
    ∃ a < c, ∀ p ∈ P.leftPoles, p.re < a := by
  simp only [forall_leftPoles_re_lt_iff] at h ⊢
  obtain ⟨a, ha, hac⟩ := (P.bTop.finite_toSet.image fun x : ℂ × ℝ => -x.1.re / x.2).exists_between'
    (finite_singleton c) (by simpa using h)
  exact ⟨a, hac c rfl, fun x hx => ha _ (mem_image_of_mem _ hx)⟩

/-- If every right pole lies strictly to the right of `Re s = c`, then so it does for a line
`Re s = b` with `c < b`: the real parts of the right poles do not accumulate at `c`. -/
theorem exists_gt_forall_rightPoles_lt_re {c : ℝ} (h : ∀ p ∈ P.rightPoles, c < p.re) :
    ∃ b > c, ∀ p ∈ P.rightPoles, b < p.re := by
  simp only [forall_rightPoles_lt_re_iff] at h ⊢
  obtain ⟨b, hcb, hb⟩ := (finite_singleton c).exists_between'
    (P.aTop.finite_toSet.image fun x : ℂ × ℝ => (1 - x.1.re) / x.2) (by simpa using h)
  exact ⟨b, hcb c rfl, fun x hx => hb _ (mem_image_of_mem _ hx)⟩

/-- A vertical line with every left pole strictly to its left and every right pole strictly to
its right separates the two families. -/
theorem separated_of_forall_re_lt {c : ℝ} (hl : ∀ p ∈ P.leftPoles, p.re < c)
    (hr : ∀ p ∈ P.rightPoles, c < p.re) : P.Separated :=
  disjoint_left.2 fun s hsl hsr => (hl s hsl).not_gt (hr s hsr)

/-- A vertical line with every left pole strictly to its left and every right pole strictly to
its right meets no pole. -/
theorem lineAvoidsPoles_of_forall_re_lt {c : ℝ} (hl : ∀ p ∈ P.leftPoles, p.re < c)
    (hr : ∀ p ∈ P.rightPoles, c < p.re) : P.LineAvoidsPoles c := by
  rintro s (hs | hs)
  · exact (hl s hs).ne
  · exact (hr s hs).ne'

/-! ### Holomorphy of the kernel -/

/-- The kernel is complex differentiable at every point off `leftPoles ∪ rightPoles`. -/
theorem differentiableAt_foxHKernel {s : ℂ} (hs : s ∉ P.leftPoles ∪ P.rightPoles) :
    DifferentiableAt ℂ P.foxHKernel s := by
  have hl : s ∉ P.leftPoles := fun h => hs (Or.inl h)
  have hr : s ∉ P.rightPoles := fun h => hs (Or.inr h)
  rw [mem_leftPoles_iff_exists_eq_neg_natCast] at hl
  rw [mem_rightPoles_iff_exists_eq_neg_natCast] at hr
  have hlin (a b : ℂ) : Differentiable ℂ fun z : ℂ => a + b * z := by fun_prop
  have hlin' (a b : ℂ) : Differentiable ℂ fun z : ℂ => 1 - a - b * z := by fun_prop
  have hprod {l : List (ℂ × ℝ)} {g : ℂ × ℝ → ℂ → ℂ}
      (h : ∀ x ∈ l, DifferentiableAt ℂ (g x) s) :
      DifferentiableAt ℂ (fun z => (l.map (g · z)).prod) s :=
    (HasFDerivAt.list_prod' fun x hx => (h x hx).hasFDerivAt).differentiableAt
  rw [show P.foxHKernel = _ from funext P.foxHKernel_def]
  refine (((hprod fun x hx => ?_).mul
      (hprod fun x hx => ?_)).mul (hprod fun x _ => ?_)).mul (hprod fun x _ => ?_)
  · exact (differentiableAt_Gamma _ fun k hk => hl ⟨x, hx, k, hk⟩).comp s (hlin _ _ s)
  · exact (differentiableAt_Gamma _ fun k hk => hr ⟨x, hx, k, hk⟩).comp s (hlin' _ _ s)
  · exact (differentiable_one_div_Gamma.comp (hlin' _ _)) s
  · exact (differentiable_one_div_Gamma.comp (hlin _ _)) s

variable (P) in
/-- The kernel is holomorphic off `leftPoles ∪ rightPoles`, on the complement of a closed set. -/
theorem analyticOnNhd_foxHKernel :
    AnalyticOnNhd ℂ P.foxHKernel (P.leftPoles ∪ P.rightPoles)ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_foxHKernel hs).differentiableWithinAt)
    P.isClosed_poles.isOpen_compl

/-- The integrand `K(s) e^{-s w}` is complex differentiable in `s` off
`leftPoles ∪ rightPoles`. -/
theorem differentiableAt_foxHIntegrand (w : ℂ) {s : ℂ} (hs : s ∉ P.leftPoles ∪ P.rightPoles) :
    DifferentiableAt ℂ (P.foxHIntegrand w) s := by
  rw [show P.foxHIntegrand w = _ from funext (P.foxHIntegrand_def w)]
  exact (differentiableAt_foxHKernel hs).mul (by fun_prop)

variable (P) in
/-- The integrand `K(s) e^{-s w}` is holomorphic in `s` off `leftPoles ∪ rightPoles`. -/
theorem analyticOnNhd_foxHIntegrand (w : ℂ) :
    AnalyticOnNhd ℂ (P.foxHIntegrand w) (P.leftPoles ∪ P.rightPoles)ᶜ :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_foxHIntegrand w hs).differentiableWithinAt)
    P.isClosed_poles.isOpen_compl

/-- On a vertical line meeting no pole, the kernel is continuous in the height `τ`. -/
theorem continuous_foxHKernel_line {c : ℝ} (hc : P.LineAvoidsPoles c) :
    Continuous fun τ : ℝ => P.foxHKernel (c + τ * I) := by
  refine continuous_iff_continuousAt.2 fun τ => ?_
  have hs : (c + τ * I : ℂ) ∉ P.leftPoles ∪ P.rightPoles := fun h => hc _ h (by simp)
  exact (differentiableAt_foxHKernel hs).continuousAt.comp (f := fun τ : ℝ => (c : ℂ) + τ * I)
    (by fun_prop)

/-- On a vertical line meeting no pole, the integrand `K(s) e^{-s w}` is continuous in the
height `τ`. -/
theorem continuous_foxHIntegrand_line (w : ℂ) {c : ℝ} (hc : P.LineAvoidsPoles c) :
    Continuous fun τ : ℝ => P.foxHIntegrand w (c + τ * I) := by
  simp only [foxHIntegrand_def]
  exact (continuous_foxHKernel_line hc).mul (by fun_prop)

/-! ### Reflection of parameters -/

variable (P)

/-- Exchange the two parameter families and complement each value, preserving its weight. -/
def inv : FoxHParams where
  aTop := P.bTop.map fun x => (1 - x.1, x.2)
  aBot := P.bBot.map fun x => (1 - x.1, x.2)
  bTop := P.aTop.map fun x => (1 - x.1, x.2)
  bBot := P.aBot.map fun x => (1 - x.1, x.2)
  pos x hx := by
    simp only [List.mem_append, List.mem_map] at hx
    have h := P.pos
    simp only [List.mem_append] at h
    grind

@[simp] theorem inv_aTop : P.inv.aTop = P.bTop.map fun x => (1 - x.1, x.2) := (rfl)

@[simp] theorem inv_aBot : P.inv.aBot = P.bBot.map fun x => (1 - x.1, x.2) := (rfl)

@[simp] theorem inv_bTop : P.inv.bTop = P.aTop.map fun x => (1 - x.1, x.2) := (rfl)

@[simp] theorem inv_bBot : P.inv.bBot = P.aBot.map fun x => (1 - x.1, x.2) := (rfl)

@[simp] theorem inv_inv : P.inv.inv = P := by
  ext <;> simp [Function.comp_def]

@[simp] theorem delta_inv : P.inv.delta = P.delta := by
  simp only [delta_def, inv_aTop, inv_aBot, inv_bTop, inv_bBot, List.map_map,
    Function.comp_def]
  ring

@[simp] theorem kappa_inv : P.inv.kappa = -P.kappa := by
  simp [kappa_def, List.map_map, Function.comp_def]

@[simp] theorem radius_inv : P.inv.radius = P.radius⁻¹ := by
  simp [radius_def, List.map_map, Function.comp_def, inv_div]

/-- Reflection sends left poles to right poles, including coincidences. -/
@[simp high] theorem mem_leftPoles_inv_iff {s : ℂ} :
    s ∈ P.inv.leftPoles ↔ -s ∈ P.rightPoles := by
  rw [mem_leftPoles_iff, mem_rightPoles_iff]
  simp only [inv_bTop, List.mem_map, exists_exists_and_eq_and, neg_eq_iff_eq_neg, neg_div]

@[simp high] theorem mem_rightPoles_inv_iff {s : ℂ} :
    s ∈ P.inv.rightPoles ↔ -s ∈ P.leftPoles := by
  simpa only [inv_inv, neg_neg] using (P.inv.mem_leftPoles_inv_iff (s := -s)).symm

@[simp] theorem separated_inv_iff : P.inv.Separated ↔ P.Separated := by
  simp only [separated_iff_disjoint, disjoint_left, mem_leftPoles_inv_iff,
    mem_rightPoles_inv_iff]
  exact ⟨fun h s hl hr => h (by simpa using hr : -(-s) ∈ P.rightPoles)
    (by simpa using hl), fun h _ hr hl => h hl hr⟩

@[simp] theorem lineAvoidsPoles_inv_iff {c : ℝ} :
    P.inv.LineAvoidsPoles c ↔ P.LineAvoidsPoles (-c) := by
  simp only [lineAvoidsPoles_iff, mem_union, mem_leftPoles_inv_iff, mem_rightPoles_inv_iff]
  constructor
  · intro h s hs he
    exact h (-s) (by simpa only [neg_neg] using hs.symm) (by simp [he])
  · intro h s hs he
    exact h (-s) hs.symm (by simp [he])

/-- The reflected Gamma product evaluates the original kernel at the opposite point. -/
@[simp] theorem foxHKernel_inv (s : ℂ) :
    P.inv.foxHKernel s = P.foxHKernel (-s) := by
  simp [foxHKernel_def, Function.comp_def, sub_eq_add_neg]
  ring

/-- Reflection negates both the logarithmic argument `w` and the integration variable `s`. -/
@[simp] theorem foxHIntegrand_inv (w s : ℂ) :
    P.inv.foxHIntegrand w s = P.foxHIntegrand (-w) (-s) := by
  simp [foxHIntegrand_def]

/-! ### Concatenation of parameters -/

variable (Q : FoxHParams)

/-- The concatenation of two sets of parameters, group by group. Its kernel is the product of the
two kernels (`TauCeti.FoxHParams.foxHKernel_append`). -/
def append : FoxHParams where
  aTop := P.aTop ++ Q.aTop
  aBot := P.aBot ++ Q.aBot
  bTop := P.bTop ++ Q.bTop
  bBot := P.bBot ++ Q.bBot
  pos x hx := by
    have hP := P.pos x
    have hQ := Q.pos x
    simp only [List.mem_append] at hx hP hQ
    tauto

@[simp]
theorem aTop_append : (P.append Q).aTop = P.aTop ++ Q.aTop := (rfl)

@[simp]
theorem aBot_append : (P.append Q).aBot = P.aBot ++ Q.aBot := (rfl)

@[simp]
theorem bTop_append : (P.append Q).bTop = P.bTop ++ Q.bTop := (rfl)

@[simp]
theorem bBot_append : (P.append Q).bBot = P.bBot ++ Q.bBot := (rfl)

/-- The kernel of the concatenated parameters is the product of the kernels. -/
@[simp]
theorem foxHKernel_append (s : ℂ) :
    (P.append Q).foxHKernel s = P.foxHKernel s * Q.foxHKernel s := by
  simp only [foxHKernel_def, aTop_append, aBot_append, bTop_append, bBot_append, List.map_append,
    List.prod_append]
  ring

/-- The integrand of the concatenated parameters at `w₁ + w₂` is the product of the integrands at
`w₁` and `w₂`. -/
theorem foxHIntegrand_append (w₁ w₂ s : ℂ) :
    (P.append Q).foxHIntegrand (w₁ + w₂) s = P.foxHIntegrand w₁ s * Q.foxHIntegrand w₂ s := by
  simp only [foxHIntegrand_def, foxHKernel_append, mul_add, neg_add, Complex.exp_add]
  ring

/-- The constant `Δ` is additive under concatenation. -/
@[simp]
theorem delta_append : (P.append Q).delta = P.delta + Q.delta := by
  simp only [delta_def, aTop_append, aBot_append, bTop_append, bBot_append, List.map_append,
    List.sum_append]
  ring

/-- The constant `κ` is additive under concatenation. -/
@[simp]
theorem kappa_append : (P.append Q).kappa = P.kappa + Q.kappa := by
  simp only [kappa_def, aTop_append, aBot_append, bTop_append, bBot_append, List.map_append,
    List.sum_append]
  ring

/-- The constant `ρ` is multiplicative under concatenation. -/
@[simp]
theorem radius_append : (P.append Q).radius = P.radius * Q.radius := by
  simp only [radius_def, aTop_append, aBot_append, bTop_append, bBot_append, List.map_append,
    List.prod_append, div_mul_div_comm]
  congr 1 <;> ring

/-- The left poles of the concatenated parameters are those of either set, as a set of points:
orders of coinciding poles are not recorded. -/
@[simp]
theorem leftPoles_append : (P.append Q).leftPoles = P.leftPoles ∪ Q.leftPoles := by
  ext s
  simp only [mem_leftPoles_iff, bTop_append, List.mem_append, or_and_right, exists_or, mem_union]

/-- The right poles of the concatenated parameters are those of either set, as a set of points:
orders of coinciding poles are not recorded. -/
@[simp]
theorem rightPoles_append : (P.append Q).rightPoles = P.rightPoles ∪ Q.rightPoles := by
  ext s
  simp only [mem_rightPoles_iff, aTop_append, List.mem_append, or_and_right, exists_or, mem_union]

/-- A vertical line meets no pole of the concatenated parameters exactly when it meets no pole of
either set. -/
@[simp]
theorem lineAvoidsPoles_append {c : ℝ} :
    (P.append Q).LineAvoidsPoles c ↔ P.LineAvoidsPoles c ∧ Q.LineAvoidsPoles c := by
  simp only [lineAvoidsPoles_iff, leftPoles_append, rightPoles_append, mem_union]
  grind

/-- The concatenated parameters are separated exactly when each set is separated and no left pole
of one is a right pole of the other. -/
@[simp]
theorem separated_append :
    (P.append Q).Separated ↔ (P.Separated ∧ Q.Separated) ∧
      Disjoint P.leftPoles Q.rightPoles ∧ Disjoint Q.leftPoles P.rightPoles := by
  simp only [separated_iff_disjoint, leftPoles_append, rightPoles_append, disjoint_union_left,
    disjoint_union_right]
  tauto

/-! ### Shift of the parameters -/

variable (σ : ℂ)

/-- The argument of a Gamma factor `Γ(a + α s)` after the shift. -/
private theorem add_mul_shift (x : ℂ × ℝ) (s : ℂ) :
    x.1 + x.2 * σ + x.2 * s = x.1 + x.2 * (s + σ) := by ring

/-- The argument of a Gamma factor `Γ(1 - a - α s)` after the shift. -/
private theorem one_sub_sub_mul_shift (x : ℂ × ℝ) (s : ℂ) :
    1 - (x.1 + x.2 * σ) - x.2 * s = 1 - x.1 - x.2 * (s + σ) := by ring

/-- The shifted parameters: every pair `(a, α)` is replaced by `(a + α σ, α)`. The kernel of
`P.shift σ` is `s ↦ K(s + σ)` (`TauCeti.FoxHParams.foxHKernel_shift`). For unit weights all
parameters are increased by `σ`. -/
def shift : FoxHParams where
  aTop := P.aTop.map fun x => (x.1 + x.2 * σ, x.2)
  aBot := P.aBot.map fun x => (x.1 + x.2 * σ, x.2)
  bTop := P.bTop.map fun x => (x.1 + x.2 * σ, x.2)
  bBot := P.bBot.map fun x => (x.1 + x.2 * σ, x.2)
  pos x hx := by
    simp only [List.mem_append, List.mem_map] at hx
    obtain ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩ := hx
    exacts [P.aTop_pos (x := y) hy, P.aBot_pos (x := y) hy, P.bTop_pos (x := y) hy,
      P.bBot_pos (x := y) hy]

@[simp]
theorem aTop_shift : (P.shift σ).aTop = P.aTop.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

@[simp]
theorem aBot_shift : (P.shift σ).aBot = P.aBot.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

@[simp]
theorem bTop_shift : (P.shift σ).bTop = P.bTop.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

@[simp]
theorem bBot_shift : (P.shift σ).bBot = P.bBot.map fun x => (x.1 + x.2 * σ, x.2) := (rfl)

/-- The shift by `0` changes nothing. -/
@[simp]
theorem shift_zero : P.shift 0 = P := by
  ext1 <;> simp

/-- Shifts compose additively. -/
@[simp]
theorem shift_shift (τ : ℂ) : (P.shift σ).shift τ = P.shift (σ + τ) := by
  ext1 <;> simp [Function.comp_def, mul_add, add_assoc]

/-- The shift commutes with concatenation of parameters. -/
@[simp]
theorem shift_append (Q : FoxHParams) :
    (P.append Q).shift σ = (P.shift σ).append (Q.shift σ) := by
  ext1 <;> simp

/-- The kernel of the shifted parameters is `s ↦ K(s + σ)`. -/
@[simp]
theorem foxHKernel_shift (s : ℂ) : (P.shift σ).foxHKernel s = P.foxHKernel (s + σ) := by
  simp only [foxHKernel_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_map,
    Function.comp_def, add_mul_shift, one_sub_sub_mul_shift]

/-- The integrand of the shifted parameters at `s` is `e^{σ w}` times that of `P` at `s + σ`. -/
theorem foxHIntegrand_shift (w s : ℂ) :
    (P.shift σ).foxHIntegrand w s = cexp (σ * w) * P.foxHIntegrand w (s + σ) := by
  rw [foxHIntegrand_def, foxHIntegrand_def, foxHKernel_shift, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The shift does not change the constant `Δ`. -/
@[simp]
theorem delta_shift : (P.shift σ).delta = P.delta := by
  simp only [delta_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_map,
    Function.comp_def]

/-- The shift does not change the constant `κ`. -/
@[simp]
theorem kappa_shift : (P.shift σ).kappa = P.kappa := by
  simp only [kappa_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_append,
    List.map_map, Function.comp_def]

/-- The shift does not change the constant `ρ`. -/
@[simp]
theorem radius_shift : (P.shift σ).radius = P.radius := by
  simp only [radius_def, aTop_shift, aBot_shift, bTop_shift, bBot_shift, List.map_append,
    List.map_map, Function.comp_def]

/-- The left poles of the shifted parameters are the left poles translated by `-σ`. -/
@[simp]
theorem leftPoles_shift : (P.shift σ).leftPoles = (· + σ) ⁻¹' P.leftPoles := by
  ext s
  simp only [mem_preimage, mem_leftPoles_iff_exists_eq_neg_natCast, bTop_shift, List.mem_map,
    exists_exists_and_eq_and, add_mul_shift]

/-- The right poles of the shifted parameters are the right poles translated by `-σ`. -/
@[simp]
theorem rightPoles_shift : (P.shift σ).rightPoles = (· + σ) ⁻¹' P.rightPoles := by
  ext s
  simp only [mem_preimage, mem_rightPoles_iff_exists_eq_neg_natCast, aTop_shift, List.mem_map,
    exists_exists_and_eq_and, one_sub_sub_mul_shift]

/-- The line `Re s = c` meets no pole of the shifted parameters exactly when the line
`Re s = c + Re σ` meets no pole of the original ones. -/
@[simp]
theorem lineAvoidsPoles_shift {c : ℝ} :
    (P.shift σ).LineAvoidsPoles c ↔ P.LineAvoidsPoles (c + σ.re) := by
  rw [lineAvoidsPoles_iff, lineAvoidsPoles_iff, leftPoles_shift, rightPoles_shift,
    ← preimage_union]
  refine (Equiv.addRight σ).forall_congr fun s => ?_
  simp only [mem_preimage, Equiv.coe_addRight, add_re, ne_eq, add_left_inj]

/-- The shift preserves separation of the two families of poles. -/
@[simp]
theorem separated_shift : (P.shift σ).Separated ↔ P.Separated := by
  rw [separated_iff_disjoint, separated_iff_disjoint, leftPoles_shift, rightPoles_shift,
    disjoint_preimage_iff (add_right_surjective σ)]

end FoxHParams

end TauCeti
