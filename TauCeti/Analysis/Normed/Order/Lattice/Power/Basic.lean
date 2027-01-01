/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.Module.Lattice
import TauCeti.Basic.Real.ConjExponents
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Analysis.Normed.Order.Lattice.Supremum
import TauCeti.Topology.Order.OrderClosed

/-!
# Lattice `ℓᵖ` sums of finitely many vectors

For `1 ≤ p < ∞`, the expression `(∑ i, |xᵢ| ^ p) ^ (1 / p)` of finitely many vectors of a vector
lattice has no pointwise meaning. It is defined instead through the duality between `ℓᵖ` and
`ℓ^q` for the conjugate exponent `q = p.conjExponent`: `TauCeti.LatticePower p x y` says that `y`
is the least upper bound of the combinations `∑ i, b i • x i` over real coefficients `b` in the
unit ball of `ℓ^q`. In `ℝ`, or pointwise in a space of functions, this least upper bound is the
`ℓᵖ` norm `‖(xᵢ)ᵢ‖ₚ` of the family `x` itself, by Hölder's inequality and its norming form.

## Main results

* `TauCeti.existsUnique_latticePower`: in a real Banach lattice every finite family has a unique
  lattice `ℓᵖ` sum, for every exponent `p`. Finite nets in the compact coefficient ball give finite
  suprema that differ by at most the mesh times `∑ i, |xᵢ|`, and these converge.
* `TauCeti.LatticePower.le_add`: Minkowski's inequality in the order of the lattice.
* `TauCeti.latticePower_abs_iff`: the lattice `ℓᵖ` sum depends only on the absolute values `|xᵢ|`,
  and it is monotone in them (`TauCeti.LatticePower.le_of_forall_abs_le`).
* `TauCeti.latticePower_comp_equiv_iff`: relabelling the index type does not change the lattice `ℓᵖ`
  sum, and `TauCeti.latticePower_of_subsingleton`: the sum of a single vector is its absolute value.
* `TauCeti.continuousMap_latticePower`: for `1 ≤ p`, a linear lattice homomorphism `J` from
  `C(S, ℝ)` sends the pointwise `ℓᵖ` norm `t ↦ ‖(fᵢ t)ᵢ‖ₚ` to the lattice `ℓᵖ` sum of the images
  `J fᵢ`.
* `TauCeti.latticePower_norm_toLp`: for `1 ≤ p` the lattice `ℓᵖ` sum of real numbers is their
  `ℓᵖ` norm.

The exponent enters only through the coefficient ball, so the predicate is defined for every `p`
but is the power expression above only for `1 ≤ p < ∞`. For `p ≤ 1` the conjugate exponent is `∞`,
so `LatticePower p` agrees with `LatticePower 1`: below one we use the `ℓ¹` sum `∑ i, |xᵢ|` as a
convention, not the quasi-norm expression. At `p = ∞` the coefficient ball is the `ℓ¹` ball, and
the lattice `ℓ^∞` sum is the finite supremum `⨆ i, |xᵢ|`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume II,
  Appendix F.1.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Section 1.d.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

variable {ι E : Type*} [Fintype ι]

section Defs

variable [AddCommMonoid E] [Module ℝ E] [PartialOrder E]

/-- `LatticePower p x y` says that `y` is the lattice `ℓᵖ` sum of the finite family `x`: the least
upper bound of the combinations `∑ i, b i • x i` over real coefficients `b` in the closed unit ball
of `ℓ^q`, for the conjugate exponent `q = p.conjExponent`. For `1 ≤ p < ∞` this is the lattice
expression `(∑ i, |xᵢ| ^ p) ^ (1 / p)`; at `p = ∞` it is `⨆ i, |xᵢ|`, and for `p < 1` it is, by
convention, the `ℓ¹` sum `∑ i, |xᵢ|`. -/
def LatticePower (p : ℝ≥0∞) (x : ι → E) (y : E) : Prop :=
  IsLUB ((fun b : ι → ℝ ↦ ∑ i, b i • x i) '' {b | ‖WithLp.toLp p.conjExponent b‖ ≤ 1}) y

variable {p : ℝ≥0∞} {x : ι → E} {y : E}

/-- The lattice `ℓᵖ` sum dominates every combination with coefficients in the unit ball of `ℓ^q`,
and is below every vector that does. -/
theorem latticePower_iff : LatticePower p x y ↔
    (∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • x i ≤ y) ∧
      ∀ u, (∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • x i ≤ u) → y ≤ u := by
  simp only [LatticePower, IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Set.forall_mem_image,
    Set.mem_ofPred_eq]

/-- A lattice `ℓᵖ` sum dominates every combination with coefficients in the unit ball of `ℓ^q`. -/
theorem LatticePower.sum_smul_le (h : LatticePower p x y) {b : ι → ℝ}
    (hb : ‖WithLp.toLp p.conjExponent b‖ ≤ 1) : ∑ i, b i • x i ≤ y :=
  (latticePower_iff.1 h).1 b hb

/-- A lattice `ℓᵖ` sum is below every common upper bound of the combinations with coefficients in
the unit ball of `ℓ^q`. -/
theorem LatticePower.le_of_forall_sum_smul_le (h : LatticePower p x y) {u : E}
    (hu : ∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • x i ≤ u) : y ≤ u :=
  (latticePower_iff.1 h).2 u hu

/-- A lattice `ℓᵖ` sum is nonnegative. -/
theorem LatticePower.nonneg (h : LatticePower p x y) : 0 ≤ y := by
  simpa using h.sum_smul_le (b := 0) (by simp)

/-- A finite family has at most one lattice `ℓᵖ` sum. -/
theorem LatticePower.unique {y' : E} (h : LatticePower p x y) (h' : LatticePower p x y') :
    y = y' :=
  IsLUB.unique h h'

/-- **Minkowski's inequality for lattice `ℓᵖ` sums.** The lattice `ℓᵖ` sum of a sum of two finite
families is at most the sum of their lattice `ℓᵖ` sums, for every exponent `p`. -/
theorem LatticePower.le_add [IsOrderedAddMonoid E] {x' : ι → E} {y' s : E}
    (hs : LatticePower p (x + x') s) (hx : LatticePower p x y) (hx' : LatticePower p x' y') :
    s ≤ y + y' :=
  hs.le_of_forall_sum_smul_le fun b hb ↦ by
    simpa only [Pi.add_apply, smul_add, Finset.sum_add_distrib] using
      add_le_add (hx.sum_smul_le hb) (hx'.sum_smul_le hb)

/-- Relabelling a finite family does not change its lattice `ℓᵖ` sum. -/
@[simp]
theorem latticePower_comp_equiv_iff {κ : Type*} [Fintype κ] (e : κ ≃ ι) :
    LatticePower p (x ∘ e) y ↔ LatticePower p x y := by
  have h (u : E) :
      (∀ b : κ → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • (x ∘ e) i ≤ u) ↔
        ∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • x i ≤ u := by
    rw [(e.injective.surjective_comp_right (γ := ℝ)).forall]
    refine forall_congr' fun b ↦ ?_
    rw [PiLp.norm_toLp_comp_equiv, ← e.sum_comp fun i ↦ b i • x i]
    rfl
  simp only [latticePower_iff, h]

end Defs

/-- Negating a finite family does not change its lattice `ℓᵖ` sum. -/
@[simp]
theorem latticePower_neg_iff [AddCommGroup E] [Module ℝ E] [PartialOrder E] {p : ℝ≥0∞}
    {x : ι → E} {y : E} : LatticePower p (-x) y ↔ LatticePower p x y := by
  have h (u : E) : (∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • (-x) i ≤ u) ↔
      ∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • x i ≤ u :=
    (Equiv.neg _).forall_congr fun {b} ↦ by simp
  simp only [latticePower_iff, h]

/-- Scaling a finite family by a real number scales its lattice `ℓᵖ` sum by the absolute value. The
order need not be a lattice order. -/
theorem LatticePower.const_smul [AddCommGroup E] [Module ℝ E] [PartialOrder E] [PosSMulMono ℝ E]
    {p : ℝ≥0∞} {x : ι → E} {y : E} (h : LatticePower p x y) (c : ℝ) :
    LatticePower p (c • x) (|c| • y) := by
  have hpos {a : ℝ} (ha : 0 < a) : LatticePower p (a • x) (a • y) := by
    have hsum (b : ι → ℝ) : a • ∑ i, b i • x i = ∑ i, b i • (a • x) i := by
      simp only [Pi.smul_apply, smul_comm _ a, Finset.smul_sum]
    rw [LatticePower] at h ⊢
    simpa only [Set.image_image, OrderIso.smulRight_apply, hsum] using
      (OrderIso.smulRight (β := E) ha).isLUB_image'.2 h
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [abs_of_neg hc, ← latticePower_neg_iff, ← neg_smul]
    exact hpos (neg_pos.2 hc)
  · exact latticePower_iff.2 ⟨fun b _ ↦ by simp, fun u hu ↦ by simpa using hu 0 (by simp)⟩
  · rw [abs_of_pos hc]
    exact hpos hc

section Abs

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
  {p : ℝ≥0∞} {x x' : ι → E} {y y' : E}

/-- Taking absolute values does not change the lattice `ℓᵖ` sum of a finite family. -/
@[simp]
theorem latticePower_abs_iff : LatticePower p (fun i ↦ |x i|) y ↔ LatticePower p x y := by
  have h (u : E) : (∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • |x i| ≤ u) ↔
      ∀ b : ι → ℝ, ‖WithLp.toLp p.conjExponent b‖ ≤ 1 → ∑ i, b i • x i ≤ u := by
    refine ⟨fun hu b hb ↦ (Finset.sum_smul_le_sum_abs_smul_abs _ b x).trans (hu _ ?_),
      fun hu b hb ↦ ?_⟩
    · rwa [PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp p.conjExponent b) fun i ↦ by simp]
    · -- The sum of the `|b i • x i|` is a supremum of combinations with changed signs.
      refine (Finset.sum_smul_le_sum_abs_smul_abs _ b _).trans ?_
      simp only [abs_abs, ← TauCeti.abs_smul]
      refine Finset.sum_abs_le_iff_forall_sum_units_smul_le.2 fun ε ↦ ?_
      have hε : ‖WithLp.toLp p.conjExponent fun i ↦ ε i • b i‖ ≤ 1 := by
        rwa [PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp p.conjExponent b) fun i ↦ by
          rcases Int.units_eq_one_or (ε i) with hi | hi <;> simp [hi]]
      simpa only [smul_assoc] using hu _ hε
  simp only [latticePower_iff, h]

/-- The lattice `ℓᵖ` sum is monotone in the absolute values of the vectors. -/
theorem LatticePower.le_of_forall_abs_le (h : LatticePower p x y) (h' : LatticePower p x' y')
    (hx : ∀ i, |x i| ≤ |x' i|) : y ≤ y' :=
  h.le_of_forall_sum_smul_le fun b hb ↦ by
    calc ∑ i, b i • x i ≤ ∑ i, |b i| • |x i| :=
        Finset.sum_smul_le_sum_abs_smul_abs _ b x
      _ ≤ ∑ i, |b i| • |x' i| :=
        Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_left (hx i) (abs_nonneg _)
      _ ≤ y' := (latticePower_abs_iff.2 h').sum_smul_le <| by
        rwa [PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp p.conjExponent b) fun i ↦ by simp]

/-- The lattice `ℓᵖ` sum of a family with one member is the absolute value of this member. -/
theorem latticePower_of_subsingleton [Subsingleton ι] (i : ι) (x : ι → E) :
    LatticePower p x |x i| := by
  have : Fact (1 ≤ p.conjExponent) := ⟨le_self_add⟩
  refine latticePower_abs_iff.1 (latticePower_iff.2 ⟨fun b hb ↦ ?_, fun u hu ↦ ?_⟩)
  · rw [Fintype.sum_subsingleton _ i]
    exact smul_le_of_le_one_left (abs_nonneg _)
      ((le_abs_self _).trans ((PiLp.norm_apply_le (WithLp.toLp p.conjExponent b) i).trans hb))
  · classical
    simpa [Fintype.sum_subsingleton _ i] using hu (Pi.single i 1) (by simp [PiLp.toLp_single])

end Abs

/-- The absolute value of each coordinate is at most the lattice `ℓᵖ` sum. In particular, the
coordinates belong to its principal order ideal. -/
theorem LatticePower.abs_le [AddCommGroup E] [Lattice E] [Module ℝ E] {p : ℝ≥0∞} {x : ι → E}
    {y : E} (h : LatticePower p x y) (i : ι) : |x i| ≤ y := by
  classical
  have hpos := h.sum_smul_le (b := Pi.single i 1) (by simp [PiLp.toLp_single])
  have hneg := h.sum_smul_le (b := Pi.single i (-1)) (by simp [PiLp.toLp_single])
  simp only [Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, one_smul, neg_smul] at hpos hneg
  exact sup_le hpos (by simpa using hneg)

/-- **Existence of lattice `ℓᵖ` sums.** In a real Banach lattice every finite family `x` has a
unique lattice `ℓᵖ` sum, for every exponent `p`; for `1 ≤ p < ∞` this is the lattice expression
`(∑ i, |xᵢ| ^ p) ^ (1 / p)`. -/
theorem existsUnique_latticePower [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) (x : ι → E) : ∃! y, LatticePower p x y := by
  obtain ⟨y, hy⟩ := exists_isLUB_of_forall_exists_finset_le_add_smul
      (S := (fun b : ι → ℝ ↦ ∑ i, b i • x i) '' {b | ‖WithLp.toLp p.conjExponent b‖ ≤ 1})
      (∑ i, |x i|) fun δ hδ ↦ by
    classical
    obtain ⟨T, hTne, hTB, hT⟩ := PiLp.exists_finset_forall_abs_sub_le (ι := ι) p.conjExponent hδ
    refine ⟨T.image fun c ↦ ∑ i, c i • x i, hTne.image _, ?_, ?_⟩
    · intro v hv
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨c, hTB c hc, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hbc⟩ := hT b hb
      exact ⟨_, Finset.mem_image_of_mem _ hc,
        Finset.sum_smul_le_sum_smul_add_smul_sum_abs _ (fun i _ ↦ hbc i) x⟩
  exact ⟨y, hy, fun y' hy' ↦ hy'.unique hy⟩

section ContinuousMap

variable {S : Type*} [TopologicalSpace S] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E]

variable [TopologicalSpace E] [SeparatelyContinuousAdd E] [ContinuousSMul ℝ E]
  [ClosedIciTopology E]

/-- **Lattice `ℓᵖ` sums under lattice homomorphisms from `C(S, ℝ)`.** For `1 ≤ p`, a linear map
`J` from `C(S, ℝ)` that commutes with absolute values sends the pointwise `ℓᵖ` norm
`g t = ‖(fᵢ t)ᵢ‖ₚ` of finitely many continuous functions to the lattice `ℓᵖ` sum of the `J fᵢ`. -/
theorem continuousMap_latticePower {p : ℝ≥0∞} (hp : 1 ≤ p) (J : C(S, ℝ) →ₗ[ℝ] E)
    (hJ : ∀ f, J |f| = |J f|) (f : ι → C(S, ℝ)) (g : C(S, ℝ))
    (hg : ∀ t, g t = ‖WithLp.toLp p fun i ↦ f i t‖) :
    LatticePower p (fun i ↦ J (f i)) (J g) := by
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hsup := J.map_sup_of_map_abs hJ
  have hmono : Monotone J := fun a b hab ↦ by
    rw [← sup_eq_right.2 hab, hsup]
    exact le_sup_left
  have hsum (b : ι → ℝ) : ∑ i, b i • J (f i) = J (∑ i, b i • f i) := by simp
  refine latticePower_iff.2 ⟨fun b hb ↦ ?_, fun u hu ↦ ?_⟩
  · -- Hölder's inequality bounds each combination pointwise by `g`.
    rw [hsum]
    refine hmono (ContinuousMap.le_def.2 fun t ↦ ?_)
    have h := PiLp.norm_sum_mul_le (WithLp.toLp p fun i ↦ f i t) (WithLp.toLp p.conjExponent b)
    simp only [Real.norm_eq_abs] at h
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hg t]
    calc ∑ i, b i * f i t ≤ |∑ i, f i t * b i| := by
          simp_rw [mul_comm (b _)]
          exact le_abs_self _
      _ ≤ _ := h.trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  · /- For a finite net `T` of the coefficient ball, the pointwise norming coefficients show
    `g ≤ s + δ • Z` for the finite supremum `s` of the combinations indexed by `T` and
    `Z = ∑ i, |f i|`. Apply `J` and let `δ` tend to zero. -/
    refine le_of_forall_pos_le_add_smul (𝕜 := ℝ) (z := J (∑ i, |f i|)) fun δ hδ ↦ ?_
    obtain ⟨T, hTne, hTB, hT⟩ := PiLp.exists_finset_forall_abs_sub_le (ι := ι) p.conjExponent hδ
    let s : C(S, ℝ) := T.sup' hTne fun c ↦ ∑ i, c i • f i
    have hJs : J s ≤ u := by
      rw [Finset.apply_sup'_eq_sup'_comp hTne J hsup]
      exact Finset.sup'_le _ _ fun c hc ↦ (hsum c).symm.trans_le (hu c (hTB c hc))
    have hgs : g ≤ s + δ • ∑ i, |f i| := ContinuousMap.le_def.2 fun t ↦ by
      obtain ⟨y, hy, hyt⟩ := PiLp.exists_sum_mul_eq_norm (q := p.conjExponent)
        (WithLp.toLp p fun i ↦ f i t)
      obtain ⟨c, hc, hbc⟩ := hT (WithLp.ofLp y) (by simpa using hy)
      have hst : ∑ i, c i * f i t ≤ s t :=
        calc ∑ i, c i * f i t = (∑ i, c i • f i) t := by simp
          _ ≤ s t := ContinuousMap.le_def.1 (Finset.le_sup' (fun c ↦ ∑ i, c i • f i) hc) t
      simp only [RCLike.ofReal_real_eq_id, id] at hyt
      calc g t = ∑ i, y i * f i t := by rw [hg t, ← hyt]; simp_rw [mul_comm (f _ t)]
        _ ≤ ∑ i, c i * f i t + δ * ∑ i, |f i t| := by
          simpa [abs_mul] using
            Finset.univ.sum_smul_le_sum_smul_add_smul_sum_abs (fun i _ ↦ hbc i) fun i ↦ f i t
        _ ≤ s t + δ * ∑ i, |f i t| := by gcongr
        _ = (s + δ • ∑ i, |f i|) t := by simp
    calc J g ≤ J (s + δ • ∑ i, |f i|) := hmono hgs
      _ = J s + δ • J (∑ i, |f i|) := by rw [map_add, map_smul]
      _ ≤ u + δ • J (∑ i, |f i|) := by gcongr

end ContinuousMap

/-- For `1 ≤ p`, the lattice `ℓᵖ` sum of finitely many real numbers is their `ℓᵖ` norm. -/
theorem latticePower_norm_toLp {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ι → ℝ) :
    LatticePower p x ‖WithLp.toLp p x‖ := by
  -- This is the case of functions on one point.
  simpa only [ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply, ContinuousMap.const_apply]
    using continuousMap_latticePower hp (ContinuousMap.evalCLM ℝ ()).toLinearMap
      (fun f ↦ by simp only [ContinuousLinearMap.coe_coe, ContinuousMap.evalCLM_apply,
        ContinuousMap.abs_apply])
      (fun i ↦ .const Unit (x i)) (.const Unit ‖WithLp.toLp p x‖)
      fun _ ↦ by simp only [ContinuousMap.const_apply]

end TauCeti
