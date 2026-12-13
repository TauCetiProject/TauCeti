/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.Hadamard.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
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

open scoped ContDiff

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Lift

variable {F G : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ℓ : E →L[ℝ] ℝ} {v : E}
  {f : E → F} {g : E → G} {m : ℕ}

-- Recover the quotient in the original target, including at points on the hyperplane.
private theorem exists_lift_of_pow_smul (J : F →L[ℝ] G) (hv : ℓ v = 1)
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (he : J ∘ f = fun x ↦ ℓ x ^ m • g x) (x : E) : ∃ y, J y = g x := by
  by_cases hx : ℓ x = 0
  · let line := fun t : ℝ ↦ x + t • v
    have hl : ContDiff ℝ m line := by unfold line; fun_prop
    have he' : J ∘ (f ∘ line) = fun t ↦ (t - 0) ^ m • (g ∘ line) t := by
      rw [← Function.comp_assoc, he]
      simp [Function.comp_def, line, hx, hv]
    have h := congrArg (fun q : ℝ → G ↦ iteratedDeriv m q 0) he'
    rw [J.iteratedDeriv_comp_left (hf.comp hl).contDiffAt le_rfl,
      TauCeti.iteratedDeriv_pow_sub_smul_self (hg.comp hl).contDiffAt] at h
    refine ⟨(m.factorial : ℝ)⁻¹ • iteratedDeriv m (f ∘ line) 0, ?_⟩
    rw [map_smul, h, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)]
    simp [line]
  · refine ⟨(ℓ x ^ m)⁻¹ • f x, ?_⟩
    rw [map_smul, ← Function.comp_apply (f := J), he]
    exact inv_smul_smul₀ (pow_ne_zero _ hx) _

-- Differentiating doubles the exponent that suffices to clear the denominator.
private theorem contDiff_lift_of_pow_smul (n : ℕ) (J : F →ₗᵢ[ℝ] G) (hv : ℓ v = 1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : J.toContinuousLinearMap ∘ f = fun x ↦ ℓ x ^ m • g x)
    {q : E → F} (hq : J.toContinuousLinearMap ∘ q = g) : ContDiff ℝ n q := by
  induction n generalizing F G m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    apply J.isometry.isEmbedding.isInducing.continuous_iff.mpr
    exact hq.symm ▸ hg.continuous
  | succ n ih =>
    let p := fun x ↦ ℓ x ^ m
    have hp : ContDiff ℝ ∞ p := ℓ.contDiff.pow m
    obtain ⟨df, hdf⟩ := contDiff_infty_iff_fderiv.mp hf
    obtain ⟨dg, hdg⟩ := contDiff_infty_iff_fderiv.mp hg
    obtain ⟨dp, hdp⟩ := contDiff_infty_iff_fderiv.mp hp
    let J' : (E →L[ℝ] F) →ₗᵢ[ℝ] (E →L[ℝ] G) := J.postcomp
    let r := fun x ↦ p x • fderiv ℝ f x - (fderiv ℝ p x).smulRight (f x)
    have hr : ContDiff ℝ ∞ r := (hp.smul hdf).sub (hdp.smulRight hf)
    have he' : J'.toContinuousLinearMap ∘ r = fun x ↦ ℓ x ^ (m + m) • fderiv ℝ g x := by
      funext x
      rw [pow_add]
      -- Clear the square of the denominator in the quotient rule.
      have h := J.toContinuousLinearMap.hasFDerivAt.comp x (df x).hasFDerivAt
      rw [he] at h
      have h' := h.unique ((dp x).hasFDerivAt.smul (dg x).hasFDerivAt)
      ext y
      have hy := DFunLike.congr_fun h' y
      simp at hy
      have hx : J (f x) = p x • g x := congrFun he x
      simp [J', r, LinearIsometry.postcomp, hy, hx, smul_add, smul_smul, mul_comm, p]
    choose D hD using exists_lift_of_pow_smul J'.toContinuousLinearMap hv
      (contDiff_infty.mp hr _) (contDiff_infty.mp hdg _) he'
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨D, ih J' hr hdg he' (funext hD), fun x ↦ ?_⟩
    apply (J.toContinuousLinearMap.hasFDerivAt_comp_left_iff_of_isEmbedding
      J.isometry.isEmbedding).mp
    have hDx : J.toContinuousLinearMap.comp (D x) = fderiv ℝ g x := hD x
    rw [hq, hDx]
    exact (dg x).hasFDerivAt

end Lift

open UniformSpace

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

/-- A smooth function vanishing on the kernel of a real linear form is a smooth multiple
of the form. The target need not be complete. -/
theorem ContDiff.exists_contDiff_eq_smul_of_eq_zero_on_ker (hf : ContDiff ℝ ∞ f)
    {ℓ : E →L[ℝ] ℝ} (hzero : ∀ x, ℓ x = 0 → f x = 0) :
    ∃ q : E → F, ContDiff ℝ ∞ q ∧ ∀ x, f x = ℓ x • q x := by
  by_cases hℓ : ℓ = 0
  · exact ⟨0, contDiff_const, fun x ↦ by simp [hzero x (by simp [hℓ]), hℓ]⟩
  obtain ⟨v, hw⟩ := LinearMap.surjective (f := ℓ.toLinearMap)
    (fun h ↦ hℓ (ContinuousLinearMap.coe_injective h)) 1
  have hv : ℓ v = 1 := hw
  -- The derivative spaces in the induction above must live in the same universe as the target.
  let e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  let r := e.symm ∘ f
  have hr : ContDiff ℝ ∞ r := e.symm.contDiff.comp hf
  let J : ULift.{u} F →ₗᵢ[ℝ] Completion (ULift.{u} F) := Completion.toComplₗᵢ
  let f' := J.toContinuousLinearMap ∘ r
  have hf' : ContDiff ℝ ∞ f' := J.toContinuousLinearMap.contDiff.comp hr
  let π := fun x ↦ x - ℓ x • v
  let g := fun x ↦ hadamardFactor f' (π x) x v
  have hg : ContDiff ℝ ∞ g :=
    ((hf'.contDiff_hadamardFactor_uncurry f').comp
      (by unfold π; fun_prop : ContDiff ℝ ∞ fun x ↦ (π x, x))).clm_apply contDiff_const
  have he : J.toContinuousLinearMap ∘ r = fun x ↦ ℓ x ^ 1 • g x := by
    funext x
    have hπ : f' (π x) = 0 := by
      simp [f', r, hzero _ (by simp [π, hv] : ℓ (π x) = 0)]
    have h := ContDiff.sub_eq_hadamardFactor_apply f' (hf'.of_le (by simp)) (π x) x
    rw [hπ, sub_zero, sub_sub_cancel, map_smul] at h
    rw [pow_one]
    exact h
  choose q hq using exists_lift_of_pow_smul J.toContinuousLinearMap hv
    (contDiff_infty.mp hr _) (contDiff_infty.mp hg _) he
  have hq' := contDiff_infty.mpr fun n ↦
    contDiff_lift_of_pow_smul n J hv hr hg he (funext hq)
  refine ⟨e ∘ q, e.contDiff.comp hq', fun x ↦ ?_⟩
  have h : r x = ℓ x • q x := by
    apply J.injective
    have hx : J (r x) = ℓ x ^ 1 • g x := congrFun he x
    have hqx : J (q x) = g x := hq x
    rw [map_smul, hx, pow_one, hqx]
  simpa [r] using congrArg e h

/-- A smooth function vanishing on each of finitely many distinct hyperplanes, away from
the others, factors smoothly through the product of their defining linear forms.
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
