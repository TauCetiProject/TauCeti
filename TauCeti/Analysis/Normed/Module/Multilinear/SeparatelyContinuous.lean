/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Separately continuous multilinear maps on Banach spaces

A multilinear map in finitely many variables from Banach spaces to a normed space is continuous as
soon as it is continuous in each variable separately
(`MultilinearMap.continuous_of_forall_continuous_update`). For bilinear maps this is a standard
consequence of the uniform boundedness principle, which
`LinearMap.continuous_uncurry_of_barrelledSpace` proves on barrelled spaces. The general case
follows by induction on the number of variables.

The inductive step has independent use. Let `X` be a Banach space and let `x ↦ f x` be a linear map
from `X` to multilinear maps, such that every `f x` is continuous and `x ↦ f x m` is continuous for
every `m`. Then `‖f x m‖ ≤ C ‖x‖ ∏ i, ‖m i‖` for a constant `C`
(`LinearMap.exists_forall_norm_apply_le_mul_prod`), so `f` is a continuous linear map from `X` to
the normed space of continuous multilinear maps (`MultilinearMap.mkContinuousLinear`). Only `X`
needs to be complete here: on the unit ball of the other variables the maps `x ↦ f x m` form a
pointwise bounded family, which is bounded by the Banach–Steinhaus theorem.

These results turn multilinear maps constructed one variable at a time, for instance with the closed
graph theorem, into bounded ones.

## Main results

* `LinearMap.exists_forall_norm_apply_le_mul_prod`: a separately continuous family of continuous
  multilinear maps depending linearly on a parameter in a Banach space is bounded.
* `MultilinearMap.continuous_of_forall_continuous_update`: a separately continuous multilinear map
  on Banach spaces is continuous.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill (1991), Theorem 2.17 (the bilinear case).
-/

public section

open Function

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Uniform boundedness for multilinear maps.** Let `f x` be a family of continuous multilinear
maps in finitely many variables, depending linearly on `x` in a Banach space, such that `x ↦ f x m`
is continuous for every `m`. Then `‖f x m‖ ≤ C ‖x‖ ∏ i, ‖m i‖` for some constant `C`. This is the
bound required by `MultilinearMap.mkContinuousLinear`. -/
theorem LinearMap.exists_forall_norm_apply_le_mul_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (f : X →ₗ[𝕜] (Π i, E i) →ₘₗ[𝕜] G) (hf : ∀ x, Continuous (f x))
    (hf' : ∀ m, Continuous fun x ↦ f x m) :
    ∃ C, 0 ≤ C ∧ ∀ x m, ‖f x m‖ ≤ C * ‖x‖ * ∏ i, ‖m i‖ := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc₀ : 0 < ‖c‖ := one_pos.trans hc
  -- The maps `x ↦ f x m`, for `m` in the unit ball, are pointwise bounded, hence bounded.
  let g (m : {m : ∀ i, E i // ∀ i, ‖m i‖ ≤ 1}) : X →L[𝕜] G :=
    { toFun x := f x m
      map_add' x y := by simp
      map_smul' a x := by simp
      cont := hf' m }
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun x ↦ by
    obtain ⟨C, hC₀, hC⟩ := (f x).exists_bound_of_continuous (hf x)
    exact ⟨C, fun m ↦ (hC m).trans (mul_le_of_le_one_right hC₀.le
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ m.property i))⟩
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, by simp⟩)
  -- On the shell `‖c‖⁻¹ ≤ ‖m i‖ < 1` the product of the norms is bounded below.
  refine ⟨C * ‖c‖ ^ Fintype.card ι, by positivity, fun x ↦
    (f x).bound_of_shell_of_continuous (hf x) (fun _ ↦ one_pos) (fun _ ↦ hc) fun m hcm hm ↦ ?_⟩
  have hprod : 1 ≤ ‖c‖ ^ Fintype.card ι * ∏ i, ‖m i‖ := by
    rw [Fintype.card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod₀ fun i _ ↦ (div_le_iff₀' hc₀).1 (hcm i)
  calc
    ‖f x m‖ ≤ C * ‖x‖ := (g ⟨m, fun i ↦ (hm i).le⟩).le_of_opNorm_le (hC _) x
    _ ≤ C * ‖x‖ * (‖c‖ ^ Fintype.card ι * ∏ i, ‖m i‖) :=
      le_mul_of_one_le_right (by positivity) hprod
    _ = C * ‖c‖ ^ Fintype.card ι * ‖x‖ * ∏ i, ‖m i‖ := by ring

namespace MultilinearMap

/-- Separately continuous multilinear maps in `n` variables are continuous: the induction on `n`. -/
private theorem continuous_of_forall_continuous_update_fin : ∀ {n : ℕ} {E : Fin n → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
    (f : (Π i, E i) →ₘₗ[𝕜] G) (_ : ∀ m i, Continuous fun x ↦ f (update m i x)), Continuous f
  | 0, _, _, _, _, f, _ => continuous_of_const fun _ _ ↦ congrArg f (Subsingleton.elim _ _)
  | n + 1, E, _, _, _, f, hf => by
    -- Separate the first variable. The remaining multilinear maps are continuous by induction.
    have h₁ (x : E 0) : Continuous (f.curryLeft x) :=
      continuous_of_forall_continuous_update_fin _ fun m i ↦ by
        simpa only [curryLeft_apply, Fin.cons_update] using hf (Fin.cons x m) i.succ
    have h₂ (m : ∀ i : Fin n, E i.succ) : Continuous fun x ↦ f.curryLeft x m := by
      simpa only [curryLeft_apply, Fin.update_cons_zero] using hf (Fin.cons 0 m) 0
    obtain ⟨C, -, hC⟩ := LinearMap.exists_forall_norm_apply_le_mul_prod f.curryLeft h₁ h₂
    refine f.continuous_of_bound C fun m ↦ ?_
    have h := hC (m 0) (Fin.tail m)
    rw [curryLeft_apply, Fin.cons_self_tail] at h
    rwa [Fin.prod_univ_succ, ← mul_assoc]

/-- **Separately continuous multilinear maps on Banach spaces are continuous.** A multilinear map
in finitely many variables from Banach spaces to a normed space is continuous if it is continuous in
each variable when the others are fixed. -/
theorem continuous_of_forall_continuous_update {ι : Type*} [Finite ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, CompleteSpace (E i)] (f : (Π i, E i) →ₘₗ[𝕜] G)
    (hf : ∀ m i, Continuous fun x ↦ f (update m i x)) : Continuous f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  -- Reindex the variables by `Fin n`.
  have h : Continuous (domDomCongrLinearEquiv' 𝕜 (.id 𝕜) E G e f) :=
    continuous_of_forall_continuous_update_fin _ fun m i ↦ by
      simpa [domDomCongrLinearEquiv', piCongrLeft'_symm_update] using
        hf ((e.piCongrLeft' E).symm m) (e.symm i)
  have hf' : ⇑f = domDomCongrLinearEquiv' 𝕜 (.id 𝕜) E G e f ∘ e.piCongrLeft' E := by
    ext m
    simp [domDomCongrLinearEquiv']
  rw [hf']
  exact h.comp (continuous_pi fun i ↦ continuous_apply (e.symm i))

end MultilinearMap
