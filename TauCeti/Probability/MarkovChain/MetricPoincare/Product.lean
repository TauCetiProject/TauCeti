/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Probability.MarkovChain.MetricPoincare.Basic

/-!
# Metric Poincaré inequalities on products and for two-step moves

This file bounds the pairwise energy of a map into a pseudometric space when two independent states
are joined by two moves instead of one. The bounds use only the triangle inequality for the
distance, in the form `d(a, c) ^ p ≤ 2 ^ (p - 1) (d(a, b) ^ p + d(b, c) ^ p)` for `p ≥ 1`, so they
hold for every target.

* *Two-step realisations.* If `(σ, τ)` is a random pair of permutations of `V` for which `σ (τ x)`
  is uniformly distributed for every `x`, the pairwise energy is controlled by the energies of the
  random permutations `τ` and `σ`.
* *Products.* On `V₁ × V₂` with product weights one changes one coordinate at a time, so the chain
  that moves one coordinate, chosen by a fair coin, has a Poincaré constant at most `2 ^ p` times
  the larger constant of the two factors.
* *Lifting.* On `I × W`, a permutation `e` whose effect on the first coordinate satisfies a Poincaré
  inequality, mixed with moves in `W` alone which realise the uniform distribution in two steps,
  satisfies a Poincaré inequality.

The energies carry no factor `1 / 2`, and the uniform weights are the constant function
`(Fintype.card V)⁻¹`. The kernel of a random permutation, which is `σ i` with probability `w i`, is
the matrix `∑ i, w i • (σ i).permMatrix ℝ`.

## Main results

* `TauCeti.pairEnergy_prod_le`: the pairwise energy on a product, one coordinate at a time.
* `Matrix.poincareConst_kronecker_add_kronecker_le`: the Poincaré constant of a product chain.
* `TauCeti.pairEnergy_le_of_forall_sum_eq_inv_card`: two-step realisations.
* `TauCeti.pairEnergy_le_mul_kernelEnergy_one_kronecker_add_permMatrix`: lifting a Poincaré
  inequality to a product.

## References

* OpenAI, formal library accompanying the OpenAI Math Release preprints, repository `openai/math`,
  folder `lean/OAI/NumberTheory/EllipticRank`, files `SAM/Price.lean` (`variance_pair`, `gap_shift`)
  and `SAM/Hinge.lean` (`residual`, `hinge`, `mild`): the inequality on a product, the two-step
  inequality and the lifting, stated there for maps into a space of flags, up to negligible errors
  and with other constants. No code is taken from it.
-/

public section

open scoped ENNReal NNReal Kronecker

namespace TauCeti

variable {V₁ V₂ X : Type*} [Fintype V₁] [Fintype V₂] [PseudoMetricSpace X]

/-- **The pairwise energy on a product.** For probability weights on `V₁` and `V₂`, the pairwise
energy for the product weights and `d ^ p` is at most `2 ^ (p - 1)` times the sum of the mean
pairwise energies of the slices in the two directions; for `p = 2` the factor is `2`. -/
theorem pairEnergy_prod_le {π₁ : V₁ → ℝ} {π₂ : V₂ → ℝ} (h₁ : ∀ v, 0 ≤ π₁ v)
    (h₁' : ∑ v, π₁ v = 1) (h₂ : ∀ v, 0 ≤ π₂ v) (h₂' : ∑ v, π₂ v = 1) {p : ℝ} (hp : 1 ≤ p)
    (f : V₁ × V₂ → X) :
    pairEnergy (fun v => π₁ v.1 * π₂ v.2) (distPow X p) f f ≤ 2 ^ (p - 1) *
      (∑ v₂, π₂ v₂ * pairEnergy π₁ (distPow X p) (fun v₁ => f (v₁, v₂)) (fun v₁ => f (v₁, v₂)) +
        ∑ v₁, π₁ v₁ *
          pairEnergy π₂ (distPow X p) (fun v₂ => f (v₁, v₂)) (fun v₂ => f (v₁, v₂))) := by
  have hslice₁ : ∑ v₂, π₂ v₂ *
      pairEnergy π₁ (distPow X p) (fun v₁ => f (v₁, v₂)) (fun v₁ => f (v₁, v₂)) =
      ∑ a, ∑ b, ∑ a', ∑ b', π₁ a * π₂ b * (π₁ a' * π₂ b') *
        distPow X p (f (a, b)) (f (a', b)) := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, h₂', mul_one, pairEnergy_def]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => by ring
  have hslice₂ : ∑ v₁, π₁ v₁ *
      pairEnergy π₂ (distPow X p) (fun v₂ => f (v₁, v₂)) (fun v₂ => f (v₁, v₂)) =
      ∑ a, ∑ b, ∑ a', ∑ b', π₁ a * π₂ b * (π₁ a' * π₂ b') *
        distPow X p (f (a', b)) (f (a', b')) := by
    calc _ = ∑ a, π₁ a * ∑ a', ∑ b, ∑ b', π₁ a' * (π₂ b * π₂ b' *
            distPow X p (f (a', b)) (f (a', b'))) := by
          rw [← Finset.sum_mul, h₁', one_mul]
          simp only [pairEnergy_def, Finset.mul_sum]
      _ = _ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a' _ =>
            Finset.sum_congr rfl fun b' _ => by ring
  rw [hslice₁, hslice₂, pairEnergy_def]
  simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a' _ =>
    Finset.sum_le_sum fun b' _ => ?_
  exact (mul_le_mul_of_nonneg_left (distPow_le_two_rpow_mul_add hp _ (f (a', b)) _)
    (mul_nonneg (mul_nonneg (h₁ a) (h₂ b)) (mul_nonneg (h₁ a') (h₂ b')))).trans_eq (by ring)

/-- The mean energy of the slices `F (·, w)` in terms of the slices `F (i, ·)` and of the energy of
`F` along `e`, when the steps of `e` in the first coordinate satisfy a Poincaré inequality. -/
private theorem sum_mul_pairEnergy_le_mul_add {I W X : Type*} [Fintype I] [Fintype W]
    [PseudoMetricSpace X] {u v K : ℝ} (hu : 0 ≤ u)
    (hv' : ∑ _w : W, v = 1) (hK : 0 ≤ K) {e : Equiv.Perm (I × W)}
    (he : ∀ A : I → X, pairEnergy (fun _ => u) (distPow X 2) A A ≤
      K * ∑ x : I × W, u * v * distPow X 2 (A x.1) (A (e x).1)) (F : I × W → X) :
    ∑ w, v * pairEnergy (fun _ => u) (distPow X 2) (fun i => F (i, w)) (fun i => F (i, w)) ≤
      K * (6 * ∑ i, u * pairEnergy (fun _ => v) (distPow X 2) (fun w => F (i, w))
          (fun w => F (i, w)) +
        4 * ∑ x : I × W, u * v * distPow X 2 (F x) (F (e x))) := by
  have hv : 0 ≤ v := by
    by_contra! h
    linarith [Finset.sum_nonpos fun (_ : W) (_ : _ ∈ Finset.univ) => h.le]
  have htri (a b c : X) : distPow X 2 a c ≤ 2 * (distPow X 2 a b + distPow X 2 b c) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      distPow_le_two_rpow_mul_add one_le_two a b c
  -- For one `w`, replace the map `x ↦ F (x.1, w)` by `F` at both ends of the step along `e`.
  have hw (w : W) :
      pairEnergy (fun _ => u) (distPow X 2) (fun i => F (i, w)) (fun i => F (i, w)) ≤
        K * (6 * ∑ x : I × W, u * v * distPow X 2 (F (x.1, w)) (F x) +
          4 * ∑ x : I × W, u * v * distPow X 2 (F x) (F (e x))) := by
    refine (he fun i => F (i, w)).trans (mul_le_mul_of_nonneg_left ?_ hK)
    calc ∑ x : I × W, u * v * distPow X 2 (F (x.1, w)) (F ((e x).1, w))
        ≤ ∑ x : I × W, (2 * (u * v * distPow X 2 (F (x.1, w)) (F x)) +
            4 * (u * v * distPow X 2 (F x) (F (e x))) +
            4 * (u * v * distPow X 2 (F ((e x).1, w)) (F (e x)))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h := htri (F (x.1, w)) (F x) (F ((e x).1, w))
          have h' := htri (F x) (F (e x)) (F ((e x).1, w))
          rw [distPow_comm 2 (F (e x))] at h'
          linarith [mul_le_mul_of_nonneg_left
            (show distPow X 2 (F (x.1, w)) (F ((e x).1, w)) ≤ 2 * distPow X 2 (F (x.1, w)) (F x) +
              4 * distPow X 2 (F x) (F (e x)) + 4 * distPow X 2 (F ((e x).1, w)) (F (e x)) by
                linarith) (mul_nonneg hu hv)]
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Equiv.sum_comp e fun x => distPow X 2 (F (x.1, w)) (F x)]
          ring
  -- The mean over `w` of the first sum is the mean energy of the slices `F (i, ·)`.
  have hmean : ∑ w, v * ∑ x : I × W, u * v * distPow X 2 (F (x.1, w)) (F x) =
      ∑ i, u * pairEnergy (fun _ => v) (distPow X 2) (fun w => F (i, w)) (fun w => F (i, w)) := by
    simp only [pairEnergy_def, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun w' _ => by ring
  have hlin (S : W → ℝ) (D : ℝ) : ∑ w, v * (K * (6 * S w + 4 * D)) =
      K * (6 * ∑ w, v * S w + 4 * ((∑ _w : W, v) * D)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ ≤ ∑ w, v * (K * (6 * ∑ x : I × W, u * v * distPow X 2 (F (x.1, w)) (F x) +
        4 * ∑ x : I × W, u * v * distPow X 2 (F x) (F (e x)))) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w) hv
    _ = K * (6 * ∑ w, v * ∑ x : I × W, u * v * distPow X 2 (F (x.1, w)) (F x) +
        4 * ((∑ _w : W, v) * ∑ x : I × W, u * v * distPow X 2 (F x) (F (e x)))) := hlin _ _
    _ = _ := by rw [hmean, hv', one_mul]

end TauCeti

open TauCeti

namespace Matrix

section Energy

variable {V V₁ V₂ X ι : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype ι]

/-- The energy along `Q ⊗ₖ 1`, which moves the first coordinate by `Q`, is the mean over the second
coordinate of the energies of the slices. -/
theorem kernelEnergy_kronecker_one [DecidableEq V₂] (Q : Matrix V₁ V₁ ℝ) (π₁ : V₁ → ℝ)
    (π₂ : V₂ → ℝ) (K : X → X → ℝ) (f g : V₁ × V₂ → X) :
    (Q ⊗ₖ (1 : Matrix V₂ V₂ ℝ)).kernelEnergy (fun v => π₁ v.1 * π₂ v.2) K f g =
      ∑ v₂, π₂ v₂ * Q.kernelEnergy π₁ K (fun v₁ => f (v₁, v₂)) (fun v₁ => g (v₁, v₂)) := by
  simp only [kernelEnergy_def, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- The energy along `1 ⊗ₖ Q`, which moves the second coordinate by `Q`, is the mean over the first
coordinate of the energies of the slices. -/
theorem kernelEnergy_one_kronecker [DecidableEq V₁] (Q : Matrix V₂ V₂ ℝ) (π₁ : V₁ → ℝ)
    (π₂ : V₂ → ℝ) (K : X → X → ℝ) (f g : V₁ × V₂ → X) :
    ((1 : Matrix V₁ V₁ ℝ) ⊗ₖ Q).kernelEnergy (fun v => π₁ v.1 * π₂ v.2) K f g =
      ∑ v₁, π₁ v₁ * Q.kernelEnergy π₂ K (fun v₂ => f (v₁, v₂)) (fun v₂ => g (v₁, v₂)) := by
  simp only [kernelEnergy_def, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

/-- The energy along the kernel of a random permutation, which is `σ i` with probability `w i`, is
the mean of the energies `∑ x, π x * K (f x) (g (σ i x))`. -/
theorem kernelEnergy_sum_smul_permMatrix [DecidableEq V] (w : ι → ℝ) (σ : ι → Equiv.Perm V)
    (π : V → ℝ) (K : X → X → ℝ) (f g : V → X) :
    (∑ i, w i • (σ i).permMatrix ℝ).kernelEnergy π K f g =
      ∑ i, w i * ∑ x, π x * K (f x) (g (σ i x)) := by
  simp only [kernelEnergy_sum, kernelEnergy_smul]
  simp [kernelEnergy_def, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

end Energy

variable {V₁ V₂ X : Type*} [Fintype V₁] [Fintype V₂] [PseudoMetricSpace X]

/-- **The Poincaré constant of a product chain.** The chain on `V₁ × V₂` that moves one coordinate,
chosen by a fair coin, by `Q₁` or `Q₂`, has constant at most `2 ^ p` times the larger of the
constants of `Q₁` and `Q₂`, for every target; for `p = 2` the factor is `4`. -/
theorem poincareConst_kronecker_add_kronecker_le [DecidableEq V₁] [DecidableEq V₂]
    {Q₁ : Matrix V₁ V₁ ℝ} {Q₂ : Matrix V₂ V₂ ℝ} (hQ₁ : ∀ x y, 0 ≤ Q₁ x y) (hQ₂ : ∀ x y, 0 ≤ Q₂ x y)
    {π₁ : V₁ → ℝ} {π₂ : V₂ → ℝ} (h₁ : ∀ v, 0 ≤ π₁ v)
    (h₁' : ∑ v, π₁ v = 1) (h₂ : ∀ v, 0 ≤ π₂ v) (h₂' : ∑ v, π₂ v = 1) {p : ℝ} (hp : 1 ≤ p) :
    ((1 / 2 : ℝ) • (Q₁ ⊗ₖ (1 : Matrix V₂ V₂ ℝ) + (1 : Matrix V₁ V₁ ℝ) ⊗ₖ Q₂)).poincareConst
        (fun v => π₁ v.1 * π₂ v.2) X p ≤
      2 ^ p * max (Q₁.poincareConst π₁ X p) (Q₂.poincareConst π₂ X p) := by
  simp only [poincareConst_def]
  by_cases hmax : max (Q₁.poincareConstKernel π₁ (distPow X p))
      (Q₂.poincareConstKernel π₂ (distPow X p)) = ∞
  · rw [hmax, ENNReal.mul_top (by simp)]
    exact le_top
  lift max (Q₁.poincareConstKernel π₁ (distPow X p))
    (Q₂.poincareConstKernel π₂ (distPow X p)) to ℝ≥0 using hmax with γ hγ
  have hE₁ := (poincareConstKernel_le_coe_iff hQ₁ h₁ (distPow_nonneg (X := X) p)).1
    ((le_max_left _ _).trans hγ.ge)
  have hE₂ := (poincareConstKernel_le_coe_iff hQ₂ h₂ (distPow_nonneg (X := X) p)).1
    ((le_max_right _ _).trans hγ.ge)
  have h2 : (2 : ℝ≥0∞) ^ p = ((2 ^ p : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_ofNat]
  rw [h2, ← ENNReal.coe_mul]
  refine poincareConstKernel_le fun f => (pairEnergy_prod_le h₁ h₁' h₂ h₂' hp f).trans ?_
  rw [kernelEnergy_smul, kernelEnergy_add, kernelEnergy_kronecker_one, kernelEnergy_one_kronecker]
  have h2' : (2 : ℝ) ^ p = 2 ^ (p - 1) * 2 := by
    rw [← Real.rpow_add_one two_ne_zero, sub_add_cancel]
  calc _ ≤ 2 ^ (p - 1) * (∑ v₂, π₂ v₂ * (γ * Q₁.kernelEnergy π₁ (distPow X p)
          (fun v₁ => f (v₁, v₂)) (fun v₁ => f (v₁, v₂))) +
        ∑ v₁, π₁ v₁ * (γ * Q₂.kernelEnergy π₂ (distPow X p)
          (fun v₂ => f (v₁, v₂)) (fun v₂ => f (v₁, v₂)))) := by
        gcongr with v₂ _ v₁ _
        exacts [h₂ v₂, hE₁ _, h₁ v₁, hE₂ _]
    _ = _ := by
        simp only [mul_left_comm _ (γ : ℝ), ← Finset.mul_sum]
        push_cast
        rw [h2']
        ring

end Matrix

namespace TauCeti

open Matrix

variable {V X ι : Type*} [Fintype V] [Fintype ι] [PseudoMetricSpace X]

/-- **Two-step realisations.** Let `(σ i, τ i)` be a pair of permutations of `V` chosen with
probability `w i`, such that `σ i (τ i x)` is uniformly distributed for every `x`. Then the pairwise
energy of a map for the uniform weights and `d ^ p` is at most `2 ^ (p - 1)` times the sum of its
energies along the random permutations `τ` and `σ`; for `p = 2` the factor is `2`. -/
theorem pairEnergy_le_of_forall_sum_eq_inv_card [DecidableEq V] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {σ τ : ι → Equiv.Perm V}
    (h : ∀ x y, ∑ i with σ i (τ i x) = y, w i = (Fintype.card V : ℝ)⁻¹) {p : ℝ} (hp : 1 ≤ p)
    (f : V → X) :
    pairEnergy (fun _ => (Fintype.card V : ℝ)⁻¹) (distPow X p) f f ≤ 2 ^ (p - 1) *
      ((∑ i, w i • (τ i).permMatrix ℝ).kernelEnergy (fun _ => (Fintype.card V : ℝ)⁻¹)
          (distPow X p) f f +
        (∑ i, w i • (σ i).permMatrix ℝ).kernelEnergy (fun _ => (Fintype.card V : ℝ)⁻¹)
          (distPow X p) f f) := by
  set u := (Fintype.card V : ℝ)⁻¹
  have hu : 0 ≤ u := by positivity
  have hpair : pairEnergy (fun _ => u) (distPow X p) f f =
      ∑ i, w i * ∑ x, u * distPow X p (f x) (f (σ i (τ i x))) := by
    calc pairEnergy (fun _ => u) (distPow X p) f f
        = ∑ x, ∑ y, ∑ i with σ i (τ i x) = y,
            w i * (u * distPow X p (f x) (f (σ i (τ i x)))) := by
          rw [pairEnergy_def]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [mul_right_comm, mul_comm, ← h x y, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
      _ = _ := by
          simp only [Finset.sum_fiberwise, Finset.mul_sum]
          exact Finset.sum_comm
  rw [hpair, kernelEnergy_sum_smul_permMatrix, kernelEnergy_sum_smul_permMatrix,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [← Equiv.sum_comp (τ i) fun x => u * distPow X p (f x) (f (σ i x)),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (distPow_le_two_rpow_mul_add hp _ _ _) hu

/-- The arithmetic of the constant `96 * K + 16` in
`pairEnergy_le_mul_kernelEnergy_one_kronecker_add_permMatrix`. There `P` is the pairwise energy of
`F`, `S₁` and `S₂` are the mean pairwise energies of its slices `F (·, w)` and `F (i, ·)`, and `a`,
`b` and `D` are its energies along `σ`, `τ` and `e`. -/
private theorem le_mul_add_add_of_le_two_mul {K P S₁ S₂ a b D : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hD : 0 ≤ D) (hprod : P ≤ 2 * (S₁ + S₂)) (hslice : S₁ ≤ K * (6 * S₂ + 4 * D))
    (htwo : S₂ ≤ 2 * (b + a)) :
    P ≤ (96 * K + 16) * (1 / 2 * a + 1 / 4 * b + 1 / 4 * D) := by
  calc P ≤ 2 * (K * (6 * S₂ + 4 * D) + S₂) := by linarith
    _ = (12 * K + 2) * S₂ + 8 * K * D := by ring
    _ ≤ (12 * K + 2) * (2 * (b + a)) + 8 * K * D := by gcongr
    _ = (24 * K + 4) * a + (24 * K + 4) * b + 8 * K * D := by ring
    _ ≤ (48 * K + 8) * a + (24 * K + 4) * b + (24 * K + 4) * D := by
        gcongr <;> linarith
    _ = _ := by ring

/-- **Lifting a Poincaré inequality to a product.** Let `e` be a permutation of `I × W` such that
every map `A : I → X` satisfies the Poincaré inequality with constant `K` along the first
coordinate of a step of `e`. Let `(σ i, τ i)` be a pair of permutations of `W` chosen with
probability `w i`, such that `σ i (τ i x)` is uniformly distributed for every `x`. Then the random
permutation of `I × W` that is `id × σ i` with probability `1 / 2`, `id × τ i` with probability
`1 / 4` and `e` with probability `1 / 4`, satisfies the Poincaré inequality for the squared
distance with constant `96 * K + 16`.

If the first coordinate of `e` realises a kernel `P` on `I`, in the sense that the energy of every
`A : I → X` along `P` is its energy along the first coordinate of a step of `e`, the hypothesis `he`
is the Poincaré inequality for `P` with constant `K`. -/
theorem pairEnergy_le_mul_kernelEnergy_one_kronecker_add_permMatrix {I W X : Type*} [Fintype I]
    [Fintype W] [DecidableEq I] [DecidableEq W] [PseudoMetricSpace X] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {σ τ : ι → Equiv.Perm W}
    (h : ∀ x y, ∑ i with σ i (τ i x) = y, w i = (Fintype.card W : ℝ)⁻¹) {K : ℝ} (hK : 0 ≤ K)
    {e : Equiv.Perm (I × W)}
    (he : ∀ A : I → X, pairEnergy (fun _ => (Fintype.card I : ℝ)⁻¹) (distPow X 2) A A ≤
      K * (e.permMatrix ℝ).kernelEnergy (fun _ => (Fintype.card (I × W) : ℝ)⁻¹) (distPow X 2)
        (A ∘ Prod.fst) (A ∘ Prod.fst)) (F : I × W → X) :
    pairEnergy (fun _ => (Fintype.card (I × W) : ℝ)⁻¹) (distPow X 2) F F ≤
      (96 * K + 16) *
        ((1 / 2 : ℝ) • ((1 : Matrix I I ℝ) ⊗ₖ ∑ i, w i • (σ i).permMatrix ℝ) +
          (1 / 4 : ℝ) • ((1 : Matrix I I ℝ) ⊗ₖ ∑ i, w i • (τ i).permMatrix ℝ) +
          (1 / 4 : ℝ) • e.permMatrix ℝ).kernelEnergy
            (fun _ => (Fintype.card (I × W) : ℝ)⁻¹) (distPow X 2) F F := by
  rcases isEmpty_or_nonempty (I × W) with hIW | hIW
  · simp [pairEnergy_def, kernelEnergy_def]
  have : Nonempty I := hIW.map Prod.fst
  have : Nonempty W := hIW.map Prod.snd
  have hperm (f : I × W → X) : (e.permMatrix ℝ).kernelEnergy
      (fun _ => (Fintype.card I : ℝ)⁻¹ * (Fintype.card W : ℝ)⁻¹) (distPow X 2) f f =
      ∑ x : I × W, (Fintype.card I : ℝ)⁻¹ * (Fintype.card W : ℝ)⁻¹ *
        distPow X 2 (f x) (f (e x)) := by
    simpa using kernelEnergy_sum_smul_permMatrix (ι := Unit) (fun _ => 1) (fun _ => e)
      (fun _ => (Fintype.card I : ℝ)⁻¹ * (Fintype.card W : ℝ)⁻¹) (distPow X 2) f f
  simp only [Fintype.card_prod, Nat.cast_mul, mul_inv, hperm, Function.comp_apply,
    kernelEnergy_add, kernelEnergy_smul] at he ⊢
  have hI : ∑ _i : I, (Fintype.card I : ℝ)⁻¹ = 1 := by simp
  have hW : ∑ _w : W, (Fintype.card W : ℝ)⁻¹ = 1 := by simp
  have hu : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
  have hv : 0 ≤ (Fintype.card W : ℝ)⁻¹ := by positivity
  set u := (Fintype.card I : ℝ)⁻¹
  set v := (Fintype.card W : ℝ)⁻¹
  -- The mean energy of the slices `F (i, ·)` along the random permutation `ρ`.
  let E (ρ : ι → Equiv.Perm W) : ℝ := ∑ i, u * (∑ j, w j • (ρ j).permMatrix ℝ).kernelEnergy
    (fun _ => v) (distPow X 2) (fun w => F (i, w)) (fun w => F (i, w))
  have hE : 0 ≤ E σ := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg hu ?_
    rw [kernelEnergy_sum_smul_permMatrix]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) <| Finset.sum_nonneg fun x _ =>
      mul_nonneg hv (distPow_nonneg _ _ _)
  have hD : 0 ≤ ∑ x : I × W, u * v * distPow X 2 (F x) (F (e x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg hu hv) (distPow_nonneg _ _ _)
  have h2 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  have hprod := pairEnergy_prod_le (fun _ => hu) hI (fun _ => hv) hW one_le_two F
  have hslice := sum_mul_pairEnergy_le_mul_add hu hW hK he F
  have htwo : ∑ i, u * pairEnergy (fun _ => v) (distPow X 2) (fun w => F (i, w))
      (fun w => F (i, w)) ≤ 2 * (E τ + E σ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := pairEnergy_le_of_forall_sum_eq_inv_card hw h one_le_two fun w => F (i, w)
    rw [h2] at hi
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi hu
  rw [h2] at hprod
  rw [kernelEnergy_one_kronecker _ (fun _ => u) (fun _ => v),
    kernelEnergy_one_kronecker _ (fun _ => u) (fun _ => v)]
  exact le_mul_add_add_of_le_two_mul hK hE hD hprod hslice htwo

end TauCeti
