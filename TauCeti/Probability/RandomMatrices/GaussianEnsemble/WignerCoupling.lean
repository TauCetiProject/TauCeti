/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# The Gaussian ensembles as corners of one Wigner matrix

Take one array `ω : ℕ × ℕ → ℝ` of independent standard Gaussians, under the product law
`Measure.infinitePi fun _ ↦ gaussianReal 0 1`. The Gaussian ensembles built from its `n × n`
corners are the normalized corners of a single Wigner matrix
(`TauCeti.Probability.gaussianEnsemble_corner_eq_wignerMatrix`). Its upper entries are `ω (i, j)`
for `β = 1` and `(ω (i, j) + I ω (j, i)) / √2` otherwise, and its diagonal entries are `√2 ω (i, i)`
or `ω (i, i)`. Distinct entries read disjoint sets of coordinates, so they are independent
(`TauCeti.Probability.iIndepFun_gaussianWigner`). The upper entries share a centred law with second
absolute moment `1`, the diagonal entries share a law, and all moments are finite. Limit theorems
for Wigner matrices therefore apply to the Gaussian ensembles through this file.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.5.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- The above-diagonal entry of the coupled Wigner matrix, as a function of the pair
`(ω (i, j), ω (j, i))`. -/
def gaussianWignerUpperEntry (β : ℕ) (p : ℝ × ℝ) : ℂ :=
  if β = 1 then (p.1 : ℂ) else ((p.1 : ℂ) + Complex.I * p.2) / (Real.sqrt 2 : ℝ)

/-- The diagonal entry of the coupled Wigner matrix, as a function of `ω (i, i)`. -/
def gaussianWignerDiagEntry (β : ℕ) (x : ℝ) : ℝ :=
  if β = 1 then Real.sqrt 2 * x else x

/-- The upper entries of the Wigner matrix whose corners are the Gaussian ensembles of the
corners of `ω`. -/
def gaussianWignerUpper (β : ℕ) (ij : StrictUpper) (ω : ℕ × ℕ → ℝ) : ℂ :=
  gaussianWignerUpperEntry β (ω ij.val, ω (ij.val.2, ij.val.1))

/-- The diagonal entries of the Wigner matrix whose corners are the Gaussian ensembles of the
corners of `ω`. -/
def gaussianWignerDiag (β : ℕ) (i : ℕ) (ω : ℕ × ℕ → ℝ) : ℝ :=
  gaussianWignerDiagEntry β (ω (i, i))

/-- The upper entry of the coupled Wigner matrix is a measurable function of its pair of
coordinates. -/
@[fun_prop]
theorem measurable_gaussianWignerUpperEntry (β : ℕ) : Measurable (gaussianWignerUpperEntry β) := by
  unfold gaussianWignerUpperEntry
  split_ifs <;> fun_prop

/-- The diagonal entry of the coupled Wigner matrix is a measurable function of its coordinate. -/
@[fun_prop]
theorem measurable_gaussianWignerDiagEntry (β : ℕ) : Measurable (gaussianWignerDiagEntry β) := by
  unfold gaussianWignerDiagEntry
  split_ifs <;> fun_prop

/-- The Gaussian ensemble of the `n × n` corner of `ω` is the `n`th normalized corner of the
coupled Wigner matrix. -/
theorem gaussianEnsemble_corner_eq_wignerMatrix (β n : ℕ) (ω : ℕ × ℕ → ℝ) :
    gaussianEnsemble β n (fun p ↦ ω (p.1.val, p.2.val)) =
      wignerMatrix (gaussianWignerUpper β) (gaussianWignerDiag β) n ω := by
  ext i j
  rw [gaussianEnsemble_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [wignerMatrix_apply_of_lt _ _ _ h]
    by_cases hβ : β = 1 <;> simp [gaussianWignerUpper, gaussianWignerUpperEntry, h, h.ne, hβ]
  · rw [wignerMatrix_apply_self]
    by_cases hβ : β = 1 <;> simp [gaussianWignerDiag, gaussianWignerDiagEntry, hβ]
  · rw [wignerMatrix_apply_of_gt _ _ _ h]
    by_cases hβ : β = 1 <;>
      simp [gaussianWignerUpper, gaussianWignerUpperEntry, h.not_gt, h.ne', sub_eq_add_neg, hβ,
        Complex.conj_ofReal]

/-- Distinct entries on and above the diagonal of the coupled Wigner matrix read disjoint sets of
coordinates, so they are independent under the product of standard Gaussians. -/
theorem iIndepFun_gaussianWigner (β : ℕ) :
    iIndepFun (fun r : StrictUpper ⊕ ℕ ↦
      Sum.elim (gaussianWignerUpper β) (fun i ω ↦ (gaussianWignerDiag β i ω : ℂ)) r)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) := by
  let B : StrictUpper ⊕ ℕ → Set (ℕ × ℕ) :=
    Sum.elim (fun ij ↦ {ij.val, (ij.val.2, ij.val.1)}) (fun i ↦ {(i, i)})
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    rintro (⟨⟨a, b⟩, hab⟩ | a) (⟨⟨c, d⟩, hcd⟩ | c) hne <;>
      simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hne <;>
      simp only [B, Function.onFun, Sum.elim_inl, Sum.elim_inr, Set.disjoint_insert_left,
        Set.disjoint_insert_right, Set.disjoint_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, ne_eq, Prod.mk.injEq] <;>
      omega
  have hmem {r : StrictUpper ⊕ ℕ} {p : ℕ × ℕ} (hp : p ∈ B r) :
      Measurable[blockSigma (fun i (x : ℕ × ℕ → ℝ) ↦ x i) (B r)] fun x : ℕ × ℕ → ℝ ↦ x p :=
    measurable_blockSigma_of_mem (Z := fun i (x : ℕ × ℕ → ℝ) ↦ x i) hp
  rw [iIndepFun_iff_iIndep]
  refine iIndep_of_iIndep_of_le ((iIndepFun_eval_infinitePi _).iIndep_blockSigma
    (fun _ _ _ ↦ measurable_pi_apply _) hdisj) fun r ↦ ?_
  rcases r with ij | i
  · exact ((measurable_gaussianWignerUpperEntry β).comp
      ((hmem (Set.mem_insert _ _)).prodMk (hmem (Set.mem_insert_of_mem _ rfl)))).comap_le
  · exact (Complex.measurable_ofReal.comp
      ((measurable_gaussianWignerDiagEntry β).comp (hmem rfl))).comap_le

/-- Each upper entry of the coupled Wigner matrix has the law of `gaussianWignerUpperEntry β` under
a pair of independent standard Gaussians. -/
theorem identDistrib_gaussianWignerUpper (β : ℕ) (ij : StrictUpper) :
    IdentDistrib (gaussianWignerUpper β ij) (gaussianWignerUpperEntry β)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hne : ij.val ≠ (ij.val.2, ij.val.1) := fun h ↦ ij.property.ne (congrArg Prod.fst h)
  have hpair : IdentDistrib (fun ω : ℕ × ℕ → ℝ ↦ (ω ij.val, ω (ij.val.2, ij.val.1))) id
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, aemeasurable_id, by rw [Measure.infinitePi_map_eval_prod hne, Measure.map_id]⟩
  exact hpair.comp (measurable_gaussianWignerUpperEntry β)

/-- Each diagonal entry of the coupled Wigner matrix has the law of `gaussianWignerDiagEntry β`
under a standard Gaussian. -/
theorem identDistrib_gaussianWignerDiag (β : ℕ) (i : ℕ) :
    IdentDistrib (gaussianWignerDiag β i) (gaussianWignerDiagEntry β)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
  have heval : IdentDistrib (fun ω : ℕ × ℕ → ℝ ↦ ω (i, i)) id
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨(measurable_pi_apply _).aemeasurable, aemeasurable_id,
      by rw [Measure.infinitePi_map_eval, Measure.map_id]⟩
  exact heval.comp (measurable_gaussianWignerDiagEntry β)

/-- The upper entries of the coupled Wigner matrix have finite moments of every order. -/
theorem memLp_gaussianWignerUpperEntry (β : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (gaussianWignerUpperEntry β) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h₁ : MemLp (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal' p hp).comp_fst _).ofReal
  have h₂ : MemLp (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal' p hp).comp_snd _).ofReal
  unfold gaussianWignerUpperEntry
  split_ifs
  · exact h₁
  · simpa only [div_eq_mul_inv, Pi.add_apply] using (h₁.add (h₂.const_mul Complex.I)).mul_const _

/-- The upper entries of the coupled Wigner matrix are centred. -/
theorem integral_gaussianWignerUpperEntry (β : ℕ) :
    ∫ p, gaussianWignerUpperEntry β p ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
  have h₁ : ∫ p : ℝ × ℝ, (p.1 : ℂ) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_fun_fst (f := fun x : ℝ ↦ (x : ℂ)), integral_complex_ofReal,
      integral_id_gaussianReal]
    simp
  have h₂ : ∫ p : ℝ × ℝ, (p.2 : ℂ) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0 := by
    rw [integral_fun_snd (f := fun x : ℝ ↦ (x : ℂ)), integral_complex_ofReal,
      integral_id_gaussianReal]
    simp
  unfold gaussianWignerUpperEntry
  split_ifs with hβ
  · exact h₁
  · have hi : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
    have hi₁ : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi.comp_fst _).ofReal
    have hi₂ : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi.comp_snd _).ofReal
    rw [integral_div, integral_add hi₁ (hi₂.const_mul _), integral_const_mul, h₁, h₂]
    simp

/-- The upper entries of the coupled Wigner matrix have second absolute moment `1`. -/
theorem integral_norm_gaussianWignerUpperEntry_sq (β : ℕ) :
    ∫ p, ‖gaussianWignerUpperEntry β p‖ ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
  have h₁ : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    simp [integral_fun_fst (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  have h₂ : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    simp [integral_fun_snd (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  unfold gaussianWignerUpperEntry
  split_ifs with hβ
  · simpa [Complex.norm_real, sq_abs] using h₁
  · simp_rw [Complex.norm_sq_add_I_mul_div_sqrt_two]
    rw [integral_div, integral_add, h₁, h₂]
    · norm_num
    · exact ((memLp_id_gaussianReal 2).comp_fst _).integrable_sq
    · exact ((memLp_id_gaussianReal 2).comp_snd _).integrable_sq

/-- The diagonal entries of the coupled Wigner matrix have finite moments of every order. -/
theorem memLp_gaussianWignerDiagEntry (β : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (gaussianWignerDiagEntry β) p (gaussianReal 0 1) := by
  unfold gaussianWignerDiagEntry
  split_ifs
  · exact (memLp_id_gaussianReal' p hp).const_mul _
  · exact memLp_id_gaussianReal' p hp

end TauCeti.Probability
