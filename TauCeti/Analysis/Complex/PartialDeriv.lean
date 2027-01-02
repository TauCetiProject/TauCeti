/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Deriv.Comp.Basic
import TauCeti.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv

/-!
# Partial derivatives of entire functions on `ℂⁿ`

This file defines the partial derivative `∂ᵢ f (z) = Df(z) eᵢ` (`TauCeti.partialDeriv`) of a
function `f : (ι → ℂ) → E` in the direction of the `i`-th coordinate vector, and develops its
calculus on entire functions.

## Main results

* `TauCeti.partialDeriv_eq_deriv_update`, `TauCeti.hasDerivAt_comp_update`: `∂ᵢ f (z)` is the
  derivative of `f` along the line through `z` parallel to the `i`-th coordinate axis, and
  `TauCeti.iteratedDeriv_comp_update` gives the same for `∂ᵢ^m` and entire `f`, whose restrictions
  to such lines are entire (`TauCeti.differentiable_comp_update`). Freezing a variable of an
  entire function gives an entire function (`TauCeti.differentiable_comp_update_const`).
* `TauCeti.partialDeriv_comp_update_self`, `TauCeti.partialDeriv_comp_update_of_ne`: freezing the
  `i`-th variable kills `∂ᵢ` and commutes with `∂ⱼ` for `j ≠ i`.
* `TauCeti.differentiable_partialDeriv`: a partial derivative of an entire function is entire.
* `TauCeti.partialDeriv_comm`: partial derivatives of an entire function commute.
* `TauCeti.partialDeriv_add`, `TauCeti.partialDeriv_const_smul`: `∂ᵢ` is linear.
* `TauCeti.partialDeriv_prod`, `TauCeti.iterate_partialDeriv_prod`: for a separated product
  `z ↦ ∏ⱼ gⱼ(zⱼ)` of entire functions of one variable, `∂ᵢ^k` differentiates the `i`-th factor
  `k` times.
-/

public section

open Function

namespace TauCeti

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The partial derivative `∂ᵢ f (z) = Df(z) eᵢ` of a function `f : (ι → ℂ) → E` in the direction
of the `i`-th coordinate vector. -/
noncomputable def partialDeriv (i : ι) (f : (ι → ℂ) → E) : (ι → ℂ) → E :=
  fun z ↦ fderiv ℂ f z (Pi.single i 1)

theorem partialDeriv_def (i : ι) (f : (ι → ℂ) → E) :
    partialDeriv i f = fun z ↦ fderiv ℂ f z (Pi.single i 1) := (rfl)

theorem partialDeriv_apply (i : ι) (f : (ι → ℂ) → E) (z : ι → ℂ) :
    partialDeriv i f z = fderiv ℂ f z (Pi.single i 1) := (rfl)

/-- Along the line through `z` parallel to the `i`-th coordinate axis, the derivative of `f` is
the partial derivative `∂ᵢ f`. -/
theorem hasDerivAt_comp_update {f : (ι → ℂ) → E} {z : ι → ℂ} {i : ι} {s : ℂ}
    (hf : DifferentiableAt ℂ f (update z i s)) :
    HasDerivAt (fun s ↦ f (update z i s)) (partialDeriv i f (update z i s)) s := by
  rw [partialDeriv_apply]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_tvs s (hasDerivAt_update z i s)

/-- If `f` is differentiable within the line through `z` parallel to the `i`-th coordinate axis,
then its restriction to that line is entire. -/
theorem differentiable_comp_update {f : (ι → ℂ) → E} (z : ι → ℂ) (i : ι)
    (hf : DifferentiableOn ℂ f (Set.range (update z i))) :
    Differentiable ℂ fun s ↦ f (update z i s) :=
  differentiableOn_univ.1 <| hf.comp
    (fun s _ ↦ (hasDerivAt_update z i s).differentiableAt.differentiableWithinAt)
    fun s _ ↦ Set.mem_range_self s

/-- If `f` is differentiable within the hyperplane `z i = ζ`, then replacing its `i`-th variable
by `ζ` gives an entire function. -/
theorem differentiable_comp_update_const {f : (ι → ℂ) → E} (i : ι) (ζ : ℂ)
    (hf : DifferentiableOn ℂ f {w | w i = ζ}) :
    Differentiable ℂ fun z ↦ f (update z i ζ) :=
  differentiableOn_univ.1 <| hf.comp
    (fun z _ ↦ ((hasFDerivAt_const ζ z).update_self i).differentiableAt.differentiableWithinAt)
    fun z _ ↦ Set.mem_ofPred.mpr (update_self i ζ z)

/-- The partial derivative `∂ᵢ f (z)` is the derivative of `f` restricted to the line through `z`
parallel to the `i`-th coordinate axis. -/
theorem partialDeriv_eq_deriv_update {f : (ι → ℂ) → E} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (i : ι) :
    partialDeriv i f z = deriv (fun s ↦ f (update z i s)) (z i) := by
  have h := hasDerivAt_comp_update (i := i) (s := z i) (by rwa [update_eq_self])
  rw [update_eq_self] at h
  exact h.deriv.symm

/-- A partial derivative of the zero function is zero. -/
@[simp]
theorem partialDeriv_zero_fun (i : ι) : partialDeriv i (0 : (ι → ℂ) → E) = 0 := by
  ext z
  simp [partialDeriv_apply, fderiv_zero]

variable {f g : (ι → ℂ) → E}

/-- `∂ᵢ` is additive on entire functions. -/
theorem partialDeriv_add (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (i : ι) :
    partialDeriv i (f + g) = partialDeriv i f + partialDeriv i g := by
  ext z
  simp [partialDeriv_apply, fderiv_add (hf z) (hg z)]

/-- `∂ᵢ` commutes with scalar multiplication by a constant. -/
@[simp]
theorem partialDeriv_const_smul {R : Type*} [DivisionSemiring R] [Module R E]
    [SMulCommClass ℂ R E] [ContinuousConstSMul R E] (c : R) (i : ι) :
    partialDeriv i (c • f) = c • partialDeriv i f := by
  ext z
  simp [partialDeriv_apply, fderiv_const_smul_field]

/-- `∂ᵢ` commutes with multiplication by a constant. -/
@[simp]
theorem partialDeriv_const_mul {R : Type*} [NormedDivisionRing R] [NormedAlgebra ℂ R]
    {f : (ι → ℂ) → R} (c : R) (i : ι) :
    partialDeriv i (fun z ↦ c * f z) = fun z ↦ c * partialDeriv i f z := by
  simpa only [Pi.smul_def, smul_eq_mul] using partialDeriv_const_smul (f := f) c i

/-- `∂ᵢ^k` commutes with scalar multiplication by a constant. -/
@[simp]
theorem iterate_partialDeriv_const_smul {R : Type*} [DivisionSemiring R] [Module R E]
    [SMulCommClass ℂ R E] [ContinuousConstSMul R E] (c : R) (i : ι) (k : ℕ) :
    (partialDeriv i)^[k] (c • f) = c • (partialDeriv i)^[k] f := by
  have h : Function.Commute (partialDeriv i) (fun g : (ι → ℂ) → E ↦ c • g) :=
    fun _ ↦ partialDeriv_const_smul c i
  exact h.iterate_left k f

/-- `∂ᵢ^k` commutes with multiplication by a constant. -/
@[simp]
theorem iterate_partialDeriv_const_mul {R : Type*} [NormedDivisionRing R] [NormedAlgebra ℂ R]
    {f : (ι → ℂ) → R} (c : R) (i : ι) (k : ℕ) :
    (partialDeriv i)^[k] (fun z ↦ c * f z) = fun z ↦ c * (partialDeriv i)^[k] f z := by
  simpa only [Pi.smul_def, smul_eq_mul] using iterate_partialDeriv_const_smul (f := f) c i k

/-- Replacing the `i`-th variable by a constant kills the partial derivative `∂ᵢ`. This needs no
differentiability of `f`, as `∂ᵢ` vanishes by convention where a function is not differentiable. -/
@[simp]
theorem partialDeriv_comp_update_self (f : (ι → ℂ) → E) (i : ι) (ζ : ℂ) :
    partialDeriv i (fun z ↦ f (update z i ζ)) = 0 := by
  ext z
  by_cases h : DifferentiableAt ℂ (fun z ↦ f (update z i ζ)) z
  · rw [partialDeriv_eq_deriv_update h]
    simp
  · simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt h]

/-- Replacing the `i`-th variable by a constant commutes with the partial derivative `∂ⱼ` in
another variable `j ≠ i`, for `f` differentiable at every point of the hyperplane `z i = ζ`. -/
theorem partialDeriv_comp_update_of_ne {i j : ι} (hji : j ≠ i) (ζ : ℂ)
    (hf : ∀ z, DifferentiableAt ℂ f (update z i ζ)) :
    partialDeriv j (fun z ↦ f (update z i ζ)) = fun z ↦ partialDeriv j f (update z i ζ) := by
  ext z
  have hf' : DifferentiableOn ℂ f {w | w i = ζ} := fun w hw ↦ by
    have h := hf w
    rw [← Set.mem_ofPred.mp hw, update_eq_self] at h
    exact h.differentiableWithinAt
  rw [partialDeriv_eq_deriv_update (differentiable_comp_update_const i ζ hf' z),
    partialDeriv_eq_deriv_update (hf z), update_of_ne hji]
  congr 1
  ext s
  rw [update_comm hji]

/-- **Product rule** for `∂ᵢ` and a factor depending only on the `i`-th variable:
`∂ᵢ (c(zᵢ) f) = c(zᵢ) ∂ᵢ f + c'(zᵢ) f`. -/
theorem partialDeriv_fun_smul_self {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [Module R E]
    [IsBoundedSMul R E] [IsScalarTower ℂ R E] {c : ℂ → R} (hc : Differentiable ℂ c)
    (hf : Differentiable ℂ f) (i : ι) :
    partialDeriv i (fun z ↦ c (z i) • f z) =
      fun z ↦ c (z i) • partialDeriv i f z + deriv c (z i) • f z := by
  ext z
  have hci := (hc (z i)).hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℂ) i z)
  have h := (hci.smul_of_tvs (hf z).hasFDerivAt).fderiv
  simpa [Pi.smul_def', comp_def, partialDeriv_apply, fderiv_apply_one_eq_deriv] using
    congr($h (Pi.single i 1))

/-- A factor depending only on the `i`-th variable is a constant for `∂ⱼ` with `j ≠ i`:
`∂ⱼ (c(zᵢ) f) = c(zᵢ) ∂ⱼ f`, for `c` with values in a normed division algebra over `ℂ` and
differentiable wherever it is nonzero. This needs no
differentiability of `f`, as `∂ⱼ` vanishes by convention where a function is not differentiable. -/
theorem partialDeriv_fun_smul_of_ne {R : Type*} [NormedDivisionRing R] [NormedAlgebra ℂ R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower ℂ R E] {c : ℂ → R}
    (hc : ∀ s, c s ≠ 0 → DifferentiableAt ℂ c s) (f : (ι → ℂ) → E)
    {i j : ι} (hji : j ≠ i) :
    partialDeriv j (fun z ↦ c (z i) • f z) = fun z ↦ c (z i) • partialDeriv j f z := by
  ext z
  have hci (h₀ : c (z i) ≠ 0) : DifferentiableAt ℂ (fun w : ι → ℂ ↦ c (w i)) z :=
    (hc _ h₀).comp z (differentiableAt_apply i z)
  by_cases h : DifferentiableAt ℂ (fun z ↦ c (z i) • f z) z
  · rw [partialDeriv_eq_deriv_update h]
    simp only [update_of_ne hji.symm, deriv_fun_const_smul_field]
    rcases eq_or_ne (c (z i)) 0 with h₀ | h₀
    · simp [h₀]
    · rw [partialDeriv_eq_deriv_update (((hci h₀).fun_smul_iff_of_tvs h₀).1 h)]
  · rcases eq_or_ne (c (z i)) 0 with h₀ | h₀
    · simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt h, h₀]
    · have hf := ((hci h₀).fun_smul_iff_of_tvs h₀).not.1 h
      simp [partialDeriv_apply, fderiv_zero_of_not_differentiableAt h,
        fderiv_zero_of_not_differentiableAt hf]

/-- A factor depending only on the `i`-th variable commutes with the iterated partial derivatives
`∂ⱼ^m` in another variable `j ≠ i`, if it takes values in a normed division algebra over `ℂ` and is
differentiable wherever it is nonzero. -/
theorem iterate_partialDeriv_fun_smul_of_ne {R : Type*} [NormedDivisionRing R]
    [NormedAlgebra ℂ R] [Module R E] [IsBoundedSMul R E] [IsScalarTower ℂ R E] {c : ℂ → R}
    (hc : ∀ s, c s ≠ 0 → DifferentiableAt ℂ c s)
    (f : (ι → ℂ) → E) {i j : ι} (hji : j ≠ i) (m : ℕ) :
    (partialDeriv j)^[m] (fun z ↦ c (z i) • f z) =
      fun z ↦ c (z i) • (partialDeriv j)^[m] f z := by
  have h : Function.Commute (partialDeriv j) (fun (g : (ι → ℂ) → E) z ↦ c (z i) • g z) :=
    fun g ↦ partialDeriv_fun_smul_of_ne hc g hji
  exact h.iterate_left m f

/-! ### Entire functions -/

section Entire

variable [Finite ι] [CompleteSpace E]

/-- A partial derivative of an entire function is entire. -/
theorem differentiable_partialDeriv (hf : Differentiable ℂ f) (i : ι) :
    Differentiable ℂ (partialDeriv i f) := by
  have := Fintype.ofFinite ι
  exact hf.fderiv_of_finiteDimensional.clm_apply (differentiable_const _)

/-- **Partial derivatives of an entire function commute.** -/
theorem partialDeriv_comm (hf : Differentiable ℂ f) (i j : ι) :
    partialDeriv i (partialDeriv j f) = partialDeriv j (partialDeriv i f) := by
  have := Fintype.ofFinite ι
  have key (k l : ι) (z : ι → ℂ) : partialDeriv k (partialDeriv l f) z =
      fderiv ℂ (fderiv ℂ f) z (Pi.single k 1) (Pi.single l 1) := by
    rw [partialDeriv_apply, partialDeriv_def l f,
      fderiv_clm_apply (hf.fderiv_of_finiteDimensional z) (differentiableAt_const _)]
    simp
  ext z
  rw [key, key]
  exact (hf.contDiff_of_finiteDimensional (n := 2)).contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-! ### Iterated partial derivatives in one direction -/

/-- An iterated partial derivative of an entire function is entire. -/
theorem differentiable_iterate_partialDeriv (hf : Differentiable ℂ f) (i : ι) (k : ℕ) :
    Differentiable ℂ ((partialDeriv i)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iterate_succ_apply']; exact differentiable_partialDeriv ih i

/-- `∂ᵢ^k` commutes with `∂ⱼ` on entire functions. -/
theorem iterate_partialDeriv_comm (hf : Differentiable ℂ f) (i j : ι) (k : ℕ) :
    (partialDeriv i)^[k] (partialDeriv j f) = partialDeriv j ((partialDeriv i)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih,
      partialDeriv_comm (differentiable_iterate_partialDeriv hf i k)]

/-- `∂ᵢ^k` is additive on entire functions. -/
theorem iterate_partialDeriv_add (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (i : ι)
    (k : ℕ) : (partialDeriv i)^[k] (f + g) = (partialDeriv i)^[k] f + (partialDeriv i)^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', ih,
      partialDeriv_add (differentiable_iterate_partialDeriv hf i k)
        (differentiable_iterate_partialDeriv hg i k)]

/-- Replacing the `i`-th variable by a constant commutes with the iterated partial derivatives
`∂ⱼ^m` in another variable `j ≠ i` of an entire function. -/
theorem iterate_partialDeriv_comp_update_of_ne (hf : Differentiable ℂ f) {i j : ι} (hji : j ≠ i)
    (ζ : ℂ) (m : ℕ) : (partialDeriv j)^[m] (fun z ↦ f (update z i ζ)) =
      fun z ↦ (partialDeriv j)^[m] f (update z i ζ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih,
      partialDeriv_comp_update_of_ne hji ζ fun _ ↦
        differentiable_iterate_partialDeriv hf j m _]

/-- **Leibniz's rule** for `∂ᵢ^(n+1)` and the factor `zᵢ - a`:
`∂ᵢ^(n+1) ((zᵢ - a) f) = (zᵢ - a) ∂ᵢ^(n+1) f + (n + 1) ∂ᵢ^n f`. -/
theorem iterate_partialDeriv_sub_smul_self (hf : Differentiable ℂ f) (i : ι) (a : ℂ) (n : ℕ) :
    (partialDeriv i)^[n + 1] (fun z ↦ (z i - a) • f z) = fun z ↦
      (z i - a) • (partialDeriv i)^[n + 1] f z + ((n : ℂ) + 1) • (partialDeriv i)^[n] f z := by
  induction n with
  | zero =>
    rw [iterate_one, partialDeriv_fun_smul_self (c := fun s ↦ s - a) (by fun_prop) hf]
    ext z
    simp
  | succ n ih =>
    have h₁ := differentiable_iterate_partialDeriv hf i (n + 1)
    have h₂ := differentiable_iterate_partialDeriv hf i n
    have hsplit : (fun z ↦ (z i - a) • (partialDeriv i)^[n + 1] f z +
        ((n : ℂ) + 1) • (partialDeriv i)^[n] f z) =
        (fun z ↦ (z i - a) • (partialDeriv i)^[n + 1] f z) +
          ((n : ℂ) + 1) • (partialDeriv i)^[n] f := rfl
    have := Fintype.ofFinite ι
    have h₃ : Differentiable ℂ fun z ↦ (z i - a) • (partialDeriv i)^[n + 1] f z := by fun_prop
    rw [iterate_succ_apply', ih, hsplit, partialDeriv_add h₃ (h₂.const_smul _),
      partialDeriv_const_smul, partialDeriv_fun_smul_self (c := fun s ↦ s - a) (by fun_prop) h₁]
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, iterate_succ_apply', deriv_sub_const, deriv_id'',
      one_smul, Nat.cast_add, Nat.cast_one]
    module

/-- Along the line through `z` parallel to the `i`-th coordinate axis, the iterated derivatives
of an entire function are its iterated partial derivatives `∂ᵢ^m`. -/
theorem iteratedDeriv_comp_update (hf : Differentiable ℂ f) (i : ι) (z : ι → ℂ) (m : ℕ) :
    iteratedDeriv m (fun s ↦ f (update z i s)) = fun s ↦ (partialDeriv i)^[m] f (update z i s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    ext s
    rw [iteratedDeriv_succ, ih, iterate_succ_apply']
    exact (hasDerivAt_comp_update (differentiable_iterate_partialDeriv hf i m _)).deriv

end Entire

/-! ### Separated products -/

section Product

variable [Fintype ι] {g : ι → ℂ → ℂ}

/-- The partial derivative `∂ⱼ` of a separated product `z ↦ ∏ᵢ gᵢ(zᵢ)` of entire functions of one
variable replaces the factor `gⱼ` by its derivative. -/
theorem partialDeriv_prod (hg : ∀ i, Differentiable ℂ (g i)) (j : ι) :
    partialDeriv j (fun z ↦ ∏ i, g i (z i)) = fun z ↦ ∏ i, update g j (deriv (g j)) i (z i) := by
  ext z
  have hd : DifferentiableAt ℂ (fun z : ι → ℂ ↦ ∏ i, g i (z i)) z :=
    (HasFDerivAt.finsetProd fun i _ ↦
      ((hg i) (z i)).hasFDerivAt.comp z (hasFDerivAt_apply i z)).differentiableAt
  rw [partialDeriv_eq_deriv_update hd]
  have hsplit (h : ℂ → ℂ) (s : ℂ) : ∏ i, update g j h i (update z j s i) =
      h s * ∏ i ∈ Finset.univ \ {j}, g i (z i) := by
    rw [← Finset.prod_update_of_mem (Finset.mem_univ j) (fun i ↦ g i (z i)) (h s)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hfun : (fun s ↦ ∏ i, g i (update z j s i)) =
      fun s ↦ g j s * ∏ i ∈ Finset.univ \ {j}, g i (z i) :=
    funext fun s ↦ by simpa using hsplit (g j) s
  have hR := hsplit (deriv (g j)) (z j)
  rw [update_eq_self] at hR
  rw [hfun, hR, deriv_mul_const ((hg j) _)]

/-- The iterated partial derivative `∂ⱼ^k` of a separated product `z ↦ ∏ᵢ gᵢ(zᵢ)` of entire
functions of one variable replaces the factor `gⱼ` by its `k`-th derivative. -/
theorem iterate_partialDeriv_prod (hg : ∀ i, Differentiable ℂ (g i)) (j : ι) (k : ℕ) :
    (partialDeriv j)^[k] (fun z ↦ ∏ i, g i (z i)) =
      fun z ↦ ∏ i, update g j (iteratedDeriv k (g j)) i (z i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hgk : ∀ i, Differentiable ℂ (update g j (iteratedDeriv k (g j)) i) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simpa using (hg i).iteratedDeriv k
      · simpa [hij] using hg i
    rw [iterate_succ_apply', ih, partialDeriv_prod hgk, update_idem, update_self,
      iteratedDeriv_succ]

end Product

end TauCeti
