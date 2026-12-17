/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Calculus.ContDiff.Lift
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Smooth division by hyperplanes

A smooth function vanishing on a finite union of distinct linear hyperplanes is smoothly
divisible by the product of their equations. It suffices to check vanishing away from the
intersections, even if the equations are linearly dependent.

The segment integral in Hadamard's lemma gives a quotient in the completion. To work with
arbitrary normed targets we recover its values on the hyperplane by transverse differentiation.
The same argument applies to its successive derivatives after clearing powers of the equation.
-/

public section

open UniformSpace
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- A smooth function vanishing on the kernel of a real linear form is a smooth multiple
of the form. The target need not be complete. -/
theorem ContDiff.exists_contDiff_eq_smul_of_eq_zero_on_ker (hf : ContDiff ℝ ∞ f)
    {ℓ : E →L[ℝ] ℝ} (hzero : ∀ x, ℓ x = 0 → f x = 0) :
    ∃ q : E → F, ContDiff ℝ ∞ q ∧ ∀ x, f x = ℓ x • q x := by
  by_cases hℓ : ℓ = 0
  · exact ⟨0, contDiff_const, fun x ↦ by simp [hzero x (by simp [hℓ]), hℓ]⟩
  obtain ⟨v, hw⟩ := LinearMap.surjective (f := ℓ.toLinearMap)
    (fun h ↦ hℓ (ContinuousLinearMap.coe_injective h)) 1
  have hv : ℓ v = 1 := by simpa only [ContinuousLinearMap.coe_coe] using hw
  let J : F →ₗᵢ[ℝ] Completion F := Completion.toComplₗᵢ
  let f' := J ∘ f
  have hf' : ContDiff ℝ ∞ f' := J.contDiff.comp hf
  let π := fun x ↦ x - ℓ x • v
  let g := fun x ↦ hadamardFactor f' (π x) x v
  have hg : ContDiff ℝ ∞ g :=
    ((hf'.contDiff_hadamardFactor_uncurry f').comp
      (by unfold π; fun_prop : ContDiff ℝ ∞ fun x ↦ (π x, x))).clm_apply contDiff_const
  have he : J ∘ f = fun x ↦ ℓ x ^ 1 • g x := by
    funext x
    have hπ : f' (π x) = 0 := by
      simp [f', hzero _ (by simp [π, hv] : ℓ (π x) = 0)]
    have h := ContDiff.sub_eq_hadamardFactor_apply f' (hf'.of_le (by simp)) (π x) x
    rw [hπ, sub_zero, sub_sub_cancel, map_smul] at h
    rw [pow_one]
    exact h
  choose q hq using fun x ↦ J.toContinuousLinearMap.exists_lift_of_pow_smul hv x
    (contDiff_infty.mp hf _).contDiffAt (contDiff_infty.mp hg _).contDiffAt (.of_eq he)
  refine ⟨q, J.contDiff_lift_of_pow_smul hv hf hg he (funext hq), fun x ↦ ?_⟩
  apply J.injective
  have hqx : J (q x) = g x := by simpa only [LinearIsometry.coe_toContinuousLinearMap] using hq x
  simpa [hqx] using congrFun he x

/-- A smooth function vanishing on each of finitely many distinct hyperplanes, away from
the others, is smoothly divisible by the product of their defining linear forms.
The separation condition asks for a point of each kernel outside each other kernel. -/
theorem ContDiff.exists_contDiff_eq_prod_smul_of_eq_zero_on_ker (hf : ContDiff ℝ ∞ f)
    {ι : Type*} {s : Finset ι} {ℓ : ι → E →L[ℝ] ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ x, ℓ i x = 0 ∧ ℓ j x ≠ 0)
    (hzero : ∀ i ∈ s, ∀ x, ℓ i x = 0 → (∀ j ∈ s, i ≠ j → ℓ j x ≠ 0) → f x = 0) :
    ∃ q : E → F, ContDiff ℝ ∞ q ∧ ∀ x, f x = (∏ i ∈ s, ℓ i x) • q x := by
  classical
  suffices ∀ t ⊆ s, ∀ g : E → F, ContDiff ℝ ∞ g →
      (∀ i ∈ t, ∀ x, ℓ i x = 0 → (∀ j ∈ s, i ≠ j → ℓ j x ≠ 0) → g x = 0) →
      ∃ q : E → F, ContDiff ℝ ∞ q ∧ ∀ x, g x = (∏ i ∈ t, ℓ i x) • q x from
    this s Finset.Subset.rfl f hf hzero
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ g hg _ ↦ ⟨g, hg, by simp⟩
  | @insert i t hi ih =>
    intro ht g hg hz
    let K := LinearMap.ker (ℓ i).toLinearMap
    let L := fun j : ↥(s.erase i) ↦ (ℓ j).domRestrict K
    have hd : Dense {x : K | ∀ j, L j x ≠ 0} := by
      refine ContinuousLinearMap.dense_setOf_forall_apply_ne_zero (f := L) ?_
      intro j hj
      obtain ⟨x, hx, hx'⟩ := hsep i (ht (by simp)) j
        (Finset.mem_erase.mp j.property).2 (Finset.mem_erase.mp j.property).1.symm
      exact hx' (DFunLike.congr_fun hj ⟨x, hx⟩)
    have hK : g ∘ K.subtypeL = fun _ ↦ 0 :=
      Continuous.ext_on hd (hg.continuous.comp K.subtypeL.continuous) continuous_const
        fun x hx ↦ hz i (by simp) x x.property fun j hj hij ↦
          hx ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩⟩
    obtain ⟨r, hr, hgr⟩ := hg.exists_contDiff_eq_smul_of_eq_zero_on_ker (ℓ := ℓ i)
      (fun x hx ↦ congrFun hK ⟨x, hx⟩)
    obtain ⟨q, hq, hrq⟩ := ih (Finset.subset_insert _ _ |>.trans ht) r hr (by
      intro j hj x hx hx'
      have h := hz j (Finset.mem_insert_of_mem hj) x hx hx'
      rw [hgr] at h
      exact (smul_eq_zero.mp h).resolve_left
        (hx' i (ht (by simp)) (by rintro rfl; contradiction)))
    exact ⟨q, hq, fun x ↦ by rw [hgr, hrq, Finset.prod_insert hi, mul_smul]⟩
