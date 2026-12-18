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
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Algebra.Order.Module.Lattice
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Analysis.Normed.Order.Lattice.Supremum

/-!
# Lattice `ℓᵖ` sums of finitely many vectors

In a vector lattice, the expression `(∑ i, |xᵢ| ^ p) ^ (1 / p)` of finitely many vectors has no
pointwise meaning. It is defined instead through the duality between `ℓᵖ` and `ℓ^q` for the
conjugate exponent `q = p.conjExponent`: `TauCeti.LatticePower p x y` says that `y` is the least
upper bound of the combinations `∑ i, b i • x i` over real coefficients `b` in the unit ball of
`ℓ^q`. In `ℝ`, or pointwise in a space of functions, this least upper bound is the `ℓᵖ` norm of the
coefficients, by Hölder's inequality and its norming form.

## Main results

* `TauCeti.existsUnique_latticePower`: in a real Banach lattice every finite family has a unique
  lattice `ℓᵖ` sum, for every exponent `p`. Finite nets in the compact coefficient ball give finite
  suprema that differ by at most the mesh times `∑ i, |xᵢ|`, and these converge.
* `TauCeti.continuousMap_latticePower`: for `1 ≤ p`, a linear lattice homomorphism `J` from
  `C(S, ℝ)` sends the pointwise `ℓᵖ` norm `t ↦ ‖(fᵢ t)ᵢ‖ₚ` to the lattice `ℓᵖ` sum of the images
  `J fᵢ`.

The exponent enters only through the coefficient ball. For `p ≤ 1` the conjugate exponent is `∞`,
so `LatticePower p` agrees with `LatticePower 1`; at `p = ∞` the coefficient ball is the `ℓ¹`
ball.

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

/-- The conjugate exponent `1 + (p - 1)⁻¹` is at least one. -/
private theorem one_le_conjExponent (p : ℝ≥0∞) : 1 ≤ p.conjExponent := by
  rw [ENNReal.conjExponent]
  exact le_self_add

section Defs

variable [AddCommMonoid E] [Module ℝ E] [PartialOrder E]

/-- `LatticePower p x y` says that `y` is the lattice `ℓᵖ` sum `(∑ i, |xᵢ| ^ p) ^ (1 / p)` of the
finite family `x`: the least upper bound of the combinations `∑ i, b i • x i` over real coefficients
`b` in the closed unit ball of `ℓ^q`, for the conjugate exponent `q = p.conjExponent`. -/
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
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  simpa using h.sum_smul_le (b := 0) (by simp)

/-- A finite family has at most one lattice `ℓᵖ` sum. -/
theorem LatticePower.unique {y' : E} (h : LatticePower p x y) (h' : LatticePower p x y') :
    y = y' :=
  IsLUB.unique h h'

end Defs

/-- Finite nets of the unit ball of `ℓ^q` for the coordinatewise distance. -/
private theorem exists_finset_forall_abs_sub_le (q : ℝ≥0∞) [Fact (1 ≤ q)] {δ : ℝ}
    (hδ : 0 < δ) : ∃ T : Finset (ι → ℝ), T.Nonempty ∧ (∀ c ∈ T, ‖WithLp.toLp q c‖ ≤ 1) ∧
      ∀ b : ι → ℝ, ‖WithLp.toLp q b‖ ≤ 1 → ∃ c ∈ T, ∀ i, |b i - c i| ≤ δ := by
  set B : Set (ι → ℝ) := {b | ‖WithLp.toLp q b‖ ≤ 1}
  have hB : B ⊆ Metric.closedBall 0 1 := fun b hb ↦ by
    simpa [B] using (PiLp.norm_ofLp_le (WithLp.toLp q b)).trans hb
  obtain ⟨t, htB, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded
    ((isCompact_closedBall _ _).totallyBounded.subset hB) δ hδ
  have hcover' (b : ι → ℝ) (hb : b ∈ B) : ∃ c ∈ t, ∀ i, |b i - c i| ≤ δ := by
    obtain ⟨c, hc, hbc⟩ := Set.mem_iUnion₂.1 (hcover hb)
    refine ⟨c, hc, fun i ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hbc
    simpa [Real.norm_eq_abs] using ((norm_le_pi_norm (b - c) i).trans hbc.le)
  obtain ⟨c₀, hc₀, -⟩ := hcover' 0 (by simp [B])
  exact ⟨htfin.toFinset, ⟨c₀, htfin.mem_toFinset.2 hc₀⟩,
    fun c hc ↦ htB (htfin.mem_toFinset.1 hc),
    fun b hb ↦ (hcover' b hb).imp fun c hc ↦ ⟨htfin.mem_toFinset.2 hc.1, hc.2⟩⟩

/-- **Existence of lattice `ℓᵖ` sums.** In a real Banach lattice every finite family `x` has a
unique lattice `ℓᵖ` sum `(∑ i, |xᵢ| ^ p) ^ (1 / p)`. -/
theorem existsUnique_latticePower [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]
    (p : ℝ≥0∞) (x : ι → E) : ∃! y, LatticePower p x y := by
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  obtain ⟨y, hy⟩ := exists_isLUB_of_forall_exists_finset_le_add_smul
      (S := (fun b : ι → ℝ ↦ ∑ i, b i • x i) '' {b | ‖WithLp.toLp p.conjExponent b‖ ≤ 1})
      (∑ i, |x i|) fun δ hδ ↦ by
    classical
    obtain ⟨T, hTne, hTB, hT⟩ := exists_finset_forall_abs_sub_le (ι := ι) p.conjExponent hδ
    refine ⟨T.image fun c ↦ ∑ i, c i • x i, hTne.image _, ?_, ?_⟩
    · intro v hv
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨c, hTB c hc, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hbc⟩ := hT b hb
      exact ⟨_, Finset.mem_image_of_mem _ hc,
        sum_smul_le_sum_smul_add_smul_sum_abs _ (fun i _ ↦ hbc i) x⟩
  exact ⟨y, hy, fun y' hy' ↦ hy'.unique hy⟩

section ContinuousMap

variable {S : Type*} [TopologicalSpace S] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E]

/-- A linear map commuting with absolute values commutes with binary suprema. -/
private theorem map_sup_of_map_abs (J : C(S, ℝ) →ₗ[ℝ] E) (hJ : ∀ f, J |f| = |J f|)
    (f g : C(S, ℝ)) : J (f ⊔ g) = J f ⊔ J g := by
  rw [sup_eq_half_smul_add_add_abs_sub' ℝ f g, sup_eq_half_smul_add_add_abs_sub' ℝ (J f) (J g),
    map_smul, map_add, map_add, hJ, map_sub]

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [ClosedIciTopology E]

/-- **Lattice `ℓᵖ` sums under lattice homomorphisms from `C(S, ℝ)`.** For `1 ≤ p`, a linear map
`J` from `C(S, ℝ)` that commutes with absolute values sends the pointwise `ℓᵖ` norm
`g t = ‖(fᵢ t)ᵢ‖ₚ` of finitely many continuous functions to the lattice `ℓᵖ` sum of the `J fᵢ`. -/
theorem continuousMap_latticePower {p : ℝ≥0∞} (hp : 1 ≤ p) (J : C(S, ℝ) →ₗ[ℝ] E)
    (hJ : ∀ f, J |f| = |J f|) (f : ι → C(S, ℝ)) (g : C(S, ℝ))
    (hg : ∀ t, g t = ‖WithLp.toLp p fun i ↦ f i t‖) :
    LatticePower p (fun i ↦ J (f i)) (J g) := by
  classical
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ p.conjExponent) := ⟨one_le_conjExponent p⟩
  have hsup := map_sup_of_map_abs J hJ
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
    refine le_of_forall_pos_le_add_smul (z := J (∑ i, |f i|)) fun δ hδ ↦ ?_
    obtain ⟨T, hTne, hTB, hT⟩ := exists_finset_forall_abs_sub_le (ι := ι) p.conjExponent hδ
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
            sum_smul_le_sum_smul_add_smul_sum_abs Finset.univ (fun i _ ↦ hbc i) fun i ↦ f i t
        _ ≤ s t + δ * ∑ i, |f i t| := by gcongr
        _ = (s + δ • ∑ i, |f i|) t := by simp
    calc J g ≤ J (s + δ • ∑ i, |f i|) := hmono hgs
      _ = J s + δ • J (∑ i, |f i|) := by rw [map_add, map_smul]
      _ ≤ u + δ • J (∑ i, |f i|) := by gcongr

end ContinuousMap

end TauCeti
