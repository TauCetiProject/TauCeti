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
* `TauCeti.continuousMap_latticePower`: for `1 ≤ p`, a linear lattice homomorphism `J` from
  `C(S, ℝ)` sends the pointwise `ℓᵖ` norm `t ↦ ‖(fᵢ t)ᵢ‖ₚ` to the lattice `ℓᵖ` sum of the images
  `J fᵢ`.
* `TauCeti.LatticePower.le_smul_of_forall_norm_le` and
  `TauCeti.LatticePower.le_smul_of_forall_norm_le_mul_norm`: for `1 ≤ p, r`, a real matrix `A`
  with `‖A v‖ᵣ ≤ K ‖v‖ₚ`, respectively `‖v‖ₚ ≤ C ‖A v‖ᵣ`, bounds the lattice `ℓʳ` sum of the
  transformed family `k ↦ ∑ i, A k i • xᵢ` by `K` times the lattice `ℓᵖ` sum of `x`, respectively
  the lattice `ℓᵖ` sum of `x` by `C` times that of the transformed family. These transfer scalar
  inequalities such as Khintchine's to lattice `ℓᵖ` sums.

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

open scoped ENNReal NNReal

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

/-- A lattice `ℓᵖ` sum dominates every combination with coefficients in the ball of radius `C`
of `ℓ^q`, by the factor `C`. -/
theorem LatticePower.sum_smul_le_smul [PosSMulMono ℝ E] (h : LatticePower p x y) {b : ι → ℝ}
    {C : ℝ} (hb : ‖WithLp.toLp p.conjExponent b‖ ≤ C) : ∑ i, b i • x i ≤ C • y := by
  rcases ((norm_nonneg _).trans hb).eq_or_lt with rfl | hC
  · have hb0 : b = 0 := by simpa using hb
    simp [hb0]
  · have h1 := h.sum_smul_le (b := C⁻¹ • b) (by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hC.le)]
      exact inv_mul_le_one_of_le₀ hb hC.le)
    have h2 := smul_le_smul_of_nonneg_left h1 hC.le
    simpa only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
      smul_inv_smul₀ hC.ne'] using h2

end Defs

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

section Transfer

/-! ### Transfer along a real matrix

A real matrix `A : κ → ι → ℝ` transforms a family `x` into `k ↦ ∑ i, A k i • x i`. A bound for
`A` between `ℓᵖ(ι)` and `ℓʳ(κ)` compares the lattice `ℓʳ` sum of the transformed family with the
lattice `ℓᵖ` sum of `x` with the same constant, in either direction. Upper bounds for `A` pass to
its transpose by Hölder's inequality and its norming form, and lower bounds by the Hahn–Banach
theorem (`PiLp.exists_norm_le_mul_forall_sum_mul_eq`). No completeness or lattice structure is
needed, only the order of `E`. -/

variable [AddCommGroup E] [PartialOrder E] [Module ℝ E] [PosSMulMono ℝ E]
  {κ : Type*} [Fintype κ] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] {x : ι → E} {y z : E}

omit [PartialOrder E] [PosSMulMono ℝ E] [Fact (1 ≤ p)] [Fact (1 ≤ r)] in
private theorem sum_smul_sum_smul (A : κ → ι → ℝ) (β : κ → ℝ) (x : ι → E) :
    ∑ k, β k • ∑ i, A k i • x i = ∑ i, (∑ k, β k * A k i) • x i := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- **Upper transfer of lattice `ℓᵖ` sums along a matrix.** If the real matrix `A` maps `ℓᵖ(ι)`
to `ℓʳ(κ)` with norm at most `K`, then the lattice `ℓʳ` sum of the transformed family
`k ↦ ∑ i, A k i • x i` is at most `K` times the lattice `ℓᵖ` sum of `x`. -/
theorem LatticePower.le_smul_of_forall_norm_le (A : κ → ι → ℝ) (hy : LatticePower p x y)
    (hz : LatticePower r (fun k ↦ ∑ i, A k i • x i) z) {K : ℝ≥0}
    (hA : ∀ v : ι → ℝ, ‖WithLp.toLp r fun k ↦ ∑ i, A k i * v i‖ ≤ K * ‖WithLp.toLp p v‖) :
    z ≤ (K : ℝ) • y := by
  have : p.conjExponent.HolderConjugate p := (inferInstance : p.HolderConjugate _).symm
  have : r.conjExponent.HolderConjugate r := (inferInstance : r.HolderConjugate _).symm
  refine hz.le_of_forall_sum_smul_le fun β hβ ↦ ?_
  rw [sum_smul_sum_smul]
  refine hy.sum_smul_le_smul ?_
  -- Norm the transposed coefficients by a vector `v` of the unit ball of `ℓᵖ`.
  obtain ⟨v, hv, hcv⟩ := PiLp.exists_sum_mul_eq_norm (𝕜 := ℝ) (q := p)
    (WithLp.toLp p.conjExponent fun i ↦ ∑ k, β k * A k i)
  rw [RCLike.ofReal_real_eq_id, id] at hcv
  rw [← hcv]
  calc ∑ i, (WithLp.toLp p.conjExponent fun i ↦ ∑ k, β k * A k i) i * v i
      = ∑ k, (WithLp.toLp r.conjExponent β) k * (WithLp.toLp r fun k ↦ ∑ i, A k i * v i) k := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ ≤ ‖WithLp.toLp r.conjExponent β‖ * ‖WithLp.toLp r fun k ↦ ∑ i, A k i * v i‖ :=
        (le_abs_self _).trans (PiLp.norm_sum_mul_le (𝕜 := ℝ) _ _)
    _ ≤ 1 * (K * 1) := by
        gcongr
        exact (hA v).trans (by gcongr)
    _ = K := by ring

/-- **Lower transfer of lattice `ℓᵖ` sums along a matrix.** If the real matrix `A` satisfies
`‖v‖ₚ ≤ C * ‖A v‖ᵣ` for every `v`, then the lattice `ℓᵖ` sum of `x` is at most `C` times the
lattice `ℓʳ` sum of the transformed family `k ↦ ∑ i, A k i • x i`. -/
theorem LatticePower.le_smul_of_forall_norm_le_mul_norm [SMulPosMono ℝ E] (A : κ → ι → ℝ)
    (hy : LatticePower p x y) (hz : LatticePower r (fun k ↦ ∑ i, A k i • x i) z) {C : ℝ≥0}
    (hA : ∀ v : ι → ℝ, ‖WithLp.toLp p v‖ ≤ C * ‖WithLp.toLp r fun k ↦ ∑ i, A k i * v i‖) :
    y ≤ (C : ℝ) • z := by
  classical
  let T : (PiLp p fun _ : ι ↦ ℝ) →ₗ[ℝ] PiLp r fun _ : κ ↦ ℝ :=
    { toFun v := WithLp.toLp r fun k ↦ ∑ i, A k i * v i
      map_add' v w := by ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c v := by ext k; simp [Finset.mul_sum, mul_left_comm] }
  refine hy.le_of_forall_sum_smul_le fun b hb ↦ ?_
  -- The Hahn–Banach theorem writes `b` as the transpose of `A` applied to some `β`.
  obtain ⟨β, hβ, hβb⟩ := PiLp.exists_norm_le_mul_forall_sum_mul_eq (q := p.conjExponent)
    (r' := r.conjExponent) T (fun v ↦ by simpa [T] using hA (WithLp.ofLp v))
    (WithLp.toLp p.conjExponent b)
  have hcoef (i : ι) : ∑ k, β k * A k i = b i := by
    simpa [T, Pi.single_apply, mul_comm] using hβb (PiLp.single p i 1)
  calc ∑ i, b i • x i = ∑ k, β k • ∑ i, A k i • x i := by simp only [sum_smul_sum_smul, hcoef]
    _ ≤ (C * ‖WithLp.toLp p.conjExponent b‖) • z := by
        simpa using hz.sum_smul_le_smul (b := fun k ↦ β k) (by simpa using hβ)
    _ ≤ (C : ℝ) • z := smul_le_smul_of_nonneg_right
        (mul_le_of_le_one_right C.coe_nonneg hb) hz.nonneg

end Transfer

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

end TauCeti
