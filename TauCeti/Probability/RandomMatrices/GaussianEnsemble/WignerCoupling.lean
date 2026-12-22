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
corners are the normalized corners of a single Wigner matrix, with the entries
`TauCeti.Probability.gaussianWignerUpper` and `TauCeti.Probability.gaussianWignerDiag`
(`TauCeti.Probability.gaussianEnsemble_corner_eq_wignerMatrix`). Its upper entries are `ω (i, j)`
for `β = 1` and `(ω (i, j) + I ω (j, i)) / √2` otherwise, and its diagonal entries are `√2 ω (i, i)`
or `ω (i, i)`.

This file records the joint law of these entries. Distinct entries read disjoint sets of
coordinates, so they are independent (`TauCeti.Probability.iIndepFun_gaussianWigner`). The upper
entries share a centred law with second absolute moment `1`, the diagonal entries share a law, and
all moments are finite. Limit theorems for Wigner matrices therefore apply to the Gaussian ensembles
through this file.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.5.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

/-- The upper entry of the coupled Wigner matrix is a measurable function of its pair of
coordinates. -/
@[fun_prop]
theorem measurable_gaussianWignerUpperEntry (β : ℕ) : Measurable (gaussianWignerUpperEntry β) := by
  rcases eq_or_ne β 1 with rfl | hβ
  · simp only [funext gaussianWignerUpperEntry_one]
    fun_prop
  · simp only [funext (gaussianWignerUpperEntry_of_ne_one hβ)]
    fun_prop

/-- The diagonal entry of the coupled Wigner matrix is a measurable function of its coordinate. -/
@[fun_prop]
theorem measurable_gaussianWignerDiagEntry (β : ℕ) : Measurable (gaussianWignerDiagEntry β) := by
  rcases eq_or_ne β 1 with rfl | hβ
  · simp only [funext gaussianWignerDiagEntry_one]
    fun_prop
  · simp only [funext (gaussianWignerDiagEntry_of_ne_one hβ)]
    fun_prop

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
  · simp only [Sum.elim_inl, funext (gaussianWignerUpper_apply β ij)]
    exact ((measurable_gaussianWignerUpperEntry β).comp
      ((hmem (Set.mem_insert _ _)).prodMk (hmem (Set.mem_insert_of_mem _ rfl)))).comap_le
  · simp only [Sum.elim_inr, gaussianWignerDiag_apply]
    exact (Complex.measurable_ofReal.comp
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
  rw [funext (gaussianWignerUpper_apply β ij)]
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
  rw [funext (gaussianWignerDiag_apply β i)]
  exact heval.comp (measurable_gaussianWignerDiagEntry β)

/-- The upper entries of the coupled Wigner matrix have finite moments of every order. -/
theorem memLp_gaussianWignerUpperEntry (β : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (gaussianWignerUpperEntry β) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h₁ : MemLp (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal' p hp).comp_fst _).ofReal
  have h₂ : MemLp (fun q : ℝ × ℝ ↦ (q.2 : ℂ)) p ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((memLp_id_gaussianReal' p hp).comp_snd _).ofReal
  rcases eq_or_ne β 1 with rfl | hβ
  · simpa only [funext gaussianWignerUpperEntry_one] using h₁
  · simpa only [funext (gaussianWignerUpperEntry_of_ne_one hβ), div_eq_mul_inv, Pi.add_apply] using
      (h₁.add (h₂.const_mul Complex.I)).mul_const _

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
  rcases eq_or_ne β 1 with rfl | hβ
  · simpa only [gaussianWignerUpperEntry_one] using h₁
  · have hi : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
    have hi₁ : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi.comp_fst _).ofReal
    have hi₂ : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := (hi.comp_snd _).ofReal
    simp only [gaussianWignerUpperEntry_of_ne_one hβ]
    rw [integral_div, integral_add hi₁ (hi₂.const_mul _), integral_const_mul, h₁, h₂]
    simp

/-- The upper entries of the coupled Wigner matrix have second absolute moment `1`. -/
theorem integral_norm_gaussianWignerUpperEntry_sq (β : ℕ) :
    ∫ p, ‖gaussianWignerUpperEntry β p‖ ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
  have h₁ : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    simp [integral_fun_fst (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  have h₂ : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
    simp [integral_fun_snd (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  rcases eq_or_ne β 1 with rfl | hβ
  · simpa [Complex.norm_real, sq_abs] using h₁
  · simp only [gaussianWignerUpperEntry_of_ne_one hβ, Complex.norm_sq_add_I_mul_div_sqrt_two]
    rw [integral_div, integral_add, h₁, h₂]
    · norm_num
    · exact ((memLp_id_gaussianReal 2).comp_fst _).integrable_sq
    · exact ((memLp_id_gaussianReal 2).comp_snd _).integrable_sq

/-- The diagonal entries of the coupled Wigner matrix have finite moments of every order. -/
theorem memLp_gaussianWignerDiagEntry (β : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (gaussianWignerDiagEntry β) p (gaussianReal 0 1) := by
  rcases eq_or_ne β 1 with rfl | hβ
  · rw [funext gaussianWignerDiagEntry_one]
    exact (memLp_id_gaussianReal' p hp).const_mul _
  · rw [funext (gaussianWignerDiagEntry_of_ne_one hβ)]
    exact memLp_id_gaussianReal' p hp

end TauCeti.Probability
