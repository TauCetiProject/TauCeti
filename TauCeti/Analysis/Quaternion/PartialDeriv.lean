/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Quaternion
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Quaternion.MulMatrix
public import TauCeti.Analysis.Quaternion.Complex.Coords
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Partial derivatives of quaternion-valued functions

Write a function `f : E → ℍ` on a real normed space as `f = K + iL + jM + kN`, with real
component functions `K = re ∘ f`, `L = imI ∘ f`, `M = imJ ∘ f` and `N = imK ∘ f`. If `f` has real
Fréchet derivative `f'` at `x`, then the derivative of each component in the direction `v` is the
corresponding coordinate of `f' v`. For `E = ℍ` and `v = 1, i, j, k`
these are the partial derivatives `∂ₜ, ∂ₓ, ∂ᵧ, ∂_z` of `K, L, M, N` in the coordinates
`q = t + i x + j y + k z`.

Combined with the component equations of `TauCeti.Algebra.Quaternion.MulMatrix`, this decides
from the sixteen partial derivatives `K_t, …, N_z` whether a real Fréchet derivative
`D : ℍ →L[ℝ] ℍ` is a left multiplication `L_a = ContinuousLinearMap.mul ℝ ℍ a`, the shape of the
derivative of a function with a right quotient derivative, or a right multiplication
`R_b = (ContinuousLinearMap.mul ℝ ℍ).flip b`, the shape of the derivative of a function with a
left quotient derivative:

```text
L_a:  K_t = L_x = M_y = N_z,  K_x = -L_t = M_z = -N_y,
      K_y = -L_z = -M_t = N_x,  K_z = L_y = -M_x = -N_t;
R_b:  K_t = L_x = M_y = N_z,  K_x = -L_t = -M_z = N_y,
      K_y = L_z = -M_t = -N_x,  K_z = -L_y = M_x = -N_t.
```

For example `q ↦ i * q` has `K = -x`, `L = t`, `M = -z`, `N = y`, satisfying the first system
and not the second (`M_z = -1` while `-K_x = 1`), and conjugation `q ↦ star q` satisfies neither,
since `K_t = 1` and `L_x = -1`.

## Main results

* `Quaternion.fderiv_re_apply`, `Quaternion.fderiv_imI_apply`, `Quaternion.fderiv_imJ_apply`,
  `Quaternion.fderiv_imK_apply`: the derivative of a component of `f` is the component of the
  derivative of `f`.
* `Quaternion.hasFDerivAt_coe_comp_iff`, `Quaternion.coe_re_of_hasFDerivAt_coe_comp`: for a
  real-valued `g`, the real derivatives of `y ↦ (g y : ℍ)` are those of `g` viewed in `ℍ`, so they
  take real values.
* `Quaternion.exists_eq_mul_iff_components`: a continuous real-linear map `ℍ →L[ℝ] ℍ` is a left
  multiplication exactly when its partials satisfy the first system above.
* `Quaternion.exists_eq_mul_flip_iff_components`: it is a right multiplication exactly when its
  partials satisfy the second system.
* `Quaternion.exists_hasFDerivAt_coeComplex_comp`: a function `g (t + i x)` with `g : ℂ → ℂ`
  complex differentiable has partials `g'`, `i * g'`, `0`, `0`.
* `TauCeti.hasFDerivAt_comp_re_imI_iff`: for any function `g` from `ℂ` to a real vector space with a
  topology, `g (t + i x)` has at `q` the real derivative `g'` composed with the projection
  `q ↦ t + i x` exactly when `g` has real derivative `g'` at `q.re + q.imI * I`.
* `HasFDerivAt.apply_j_eq_zero_of_comp_re_imI`: for any function `g` from `ℂ` to a real vector
  space with a T₁ topology in which scalar multiplication is continuous, each real derivative of
  `g (t + i x)` vanishes at `j`.
* `Complex.not_hasFDerivAt_zero_coeComplex`: the coercion `ℂ → ℍ` has real derivative `0` at no
  point.
* `IsOpen.not_exists_coeComplex_eq_const`: `t + i x` is constant on no nonempty open set.

## References

* A. Sudbery, *Quaternionic analysis*, Math. Proc. Cambridge Philos. Soc. 85 (1979), 199–225,
  for the one-sided quotient derivatives whose real derivatives are these multiplication maps.
* Igor Frenkel and Matvei Libine, *Quaternionic analysis, representation theory and physics*,
  Adv. Math. 218 (2008), arXiv:0711.2699v5, §2.1, for the multiplication rules.
-/

public section

namespace Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℍ} {f' : E →L[ℝ] ℍ}
  {x : E}

/-- The derivative of the real part of a quaternion-valued function is the real part of its
derivative. -/
theorem fderiv_re_apply (hf : HasFDerivAt f f' x) (v : E) :
    fderiv ℝ (fun y ↦ (f y).re) x v = (f' v).re := by
  have h : HasFDerivAt (fun y ↦ (f y).re)
      ((QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.comp f') x :=
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.hasFDerivAt.comp x hf
  simp [h.fderiv]

/-- The derivative of the `i`-component of a quaternion-valued function is the `i`-component of
its derivative. -/
theorem fderiv_imI_apply (hf : HasFDerivAt f f' x) (v : E) :
    fderiv ℝ (fun y ↦ (f y).imI) x v = (f' v).imI := by
  have h : HasFDerivAt (fun y ↦ (f y).imI)
      ((QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.comp f') x :=
    (QuaternionAlgebra.imIₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.hasFDerivAt.comp x hf
  simp [h.fderiv]

/-- The derivative of the `j`-component of a quaternion-valued function is the `j`-component of
its derivative. -/
theorem fderiv_imJ_apply (hf : HasFDerivAt f f' x) (v : E) :
    fderiv ℝ (fun y ↦ (f y).imJ) x v = (f' v).imJ := by
  have h : HasFDerivAt (fun y ↦ (f y).imJ)
      ((QuaternionAlgebra.imJₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.comp f') x :=
    (QuaternionAlgebra.imJₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.hasFDerivAt.comp x hf
  simp [h.fderiv]

/-- The derivative of the `k`-component of a quaternion-valued function is the `k`-component of
its derivative. -/
theorem fderiv_imK_apply (hf : HasFDerivAt f f' x) (v : E) :
    fderiv ℝ (fun y ↦ (f y).imK) x v = (f' v).imK := by
  have h : HasFDerivAt (fun y ↦ (f y).imK)
      ((QuaternionAlgebra.imKₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.comp f') x :=
    (QuaternionAlgebra.imKₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap.hasFDerivAt.comp x hf
  simp [h.fderiv]

/-- For a real-valued `g`, the function `y ↦ (g y : ℍ)` has the real derivative `g'` followed
by the coercion `ℝ → ℍ` exactly when `g` has derivative `g'`. -/
theorem hasFDerivAt_coe_comp_iff {g : E → ℝ} {g' : E →L[ℝ] ℝ} :
    HasFDerivAt (fun y ↦ (g y : ℍ)) ((algebraMapCLM ℝ ℍ).comp g') x ↔ HasFDerivAt g g' x := by
  simpa [Function.comp_def] using
    (algebraMapCLM ℝ ℍ).hasFDerivAt_comp_left_iff_of_isEmbedding
      (algebraMap_isometry ℝ ℍ).isEmbedding (k := g) (k' := g') (y := x)

/-- For a real-valued `g`, every real derivative of `y ↦ (g y : ℍ)` takes real values. -/
theorem coe_re_of_hasFDerivAt_coe_comp {g : E → ℝ} {D : E →L[ℝ] ℍ}
    (hD : HasFDerivAt (fun y ↦ (g y : ℍ)) D x) (v : E) : ((D v).re : ℍ) = D v := by
  simpa using DFunLike.congr_fun (ContinuousLinearMap.comp_comp_eq_of_hasFDerivAt_comp_left
    (algebraMapCLM ℝ ℍ) (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap
    (fun r ↦ by simp) (k := g)
    (by simpa [Function.comp_def] using hD)) v

/-- A continuous real-linear map `D : ℍ →L[ℝ] ℍ` is a left multiplication
`L_a = ContinuousLinearMap.mul ℝ ℍ a` exactly when its partials satisfy
`K_t = L_x = M_y = N_z`, `K_x = -L_t = M_z = -N_y`, `K_y = -L_z = -M_t = N_x` and
`K_z = L_y = -M_x = -N_t`, where `D q = K + iL + jM + kN` and the subscripts `t, x, y, z` denote
evaluation at `1, i, j, k`. -/
theorem exists_eq_mul_iff_components {D : ℍ →L[ℝ] ℍ} :
    (∃ a, D = ContinuousLinearMap.mul ℝ ℍ a) ↔
      ((D 1).re = (D ⟨0, 1, 0, 0⟩).imI ∧ (D ⟨0, 1, 0, 0⟩).imI = (D ⟨0, 0, 1, 0⟩).imJ ∧
        (D ⟨0, 0, 1, 0⟩).imJ = (D ⟨0, 0, 0, 1⟩).imK) ∧
      ((D ⟨0, 1, 0, 0⟩).re = -(D 1).imI ∧ -(D 1).imI = (D ⟨0, 0, 0, 1⟩).imJ ∧
        (D ⟨0, 0, 0, 1⟩).imJ = -(D ⟨0, 0, 1, 0⟩).imK) ∧
      ((D ⟨0, 0, 1, 0⟩).re = -(D ⟨0, 0, 0, 1⟩).imI ∧ -(D ⟨0, 0, 0, 1⟩).imI = -(D 1).imJ ∧
        -(D 1).imJ = (D ⟨0, 1, 0, 0⟩).imK) ∧
      ((D ⟨0, 0, 0, 1⟩).re = (D ⟨0, 0, 1, 0⟩).imI ∧
        (D ⟨0, 0, 1, 0⟩).imI = -(D ⟨0, 1, 0, 0⟩).imJ ∧
        -(D ⟨0, 1, 0, 0⟩).imJ = -(D 1).imK) := by
  have h : (∃ a, D = ContinuousLinearMap.mul ℝ ℍ a) ↔
      ∃ a, (D : ℍ →ₗ[ℝ] ℍ) = LinearMap.mulLeft ℝ a := by
    simp [ContinuousLinearMap.ext_iff, LinearMap.ext_iff]
  exact h.trans exists_eq_mulLeft_iff_components

/-- A continuous real-linear map `D : ℍ →L[ℝ] ℍ` is a right multiplication
`R_b = (ContinuousLinearMap.mul ℝ ℍ).flip b` exactly when its partials satisfy
`K_t = L_x = M_y = N_z`, `K_x = -L_t = -M_z = N_y`, `K_y = L_z = -M_t = -N_x` and
`K_z = -L_y = M_x = -N_t`, where `D q = K + iL + jM + kN` and the subscripts `t, x, y, z` denote
evaluation at `1, i, j, k`. -/
theorem exists_eq_mul_flip_iff_components {D : ℍ →L[ℝ] ℍ} :
    (∃ b, D = (ContinuousLinearMap.mul ℝ ℍ).flip b) ↔
      ((D 1).re = (D ⟨0, 1, 0, 0⟩).imI ∧ (D ⟨0, 1, 0, 0⟩).imI = (D ⟨0, 0, 1, 0⟩).imJ ∧
        (D ⟨0, 0, 1, 0⟩).imJ = (D ⟨0, 0, 0, 1⟩).imK) ∧
      ((D ⟨0, 1, 0, 0⟩).re = -(D 1).imI ∧ -(D 1).imI = -(D ⟨0, 0, 0, 1⟩).imJ ∧
        -(D ⟨0, 0, 0, 1⟩).imJ = (D ⟨0, 0, 1, 0⟩).imK) ∧
      ((D ⟨0, 0, 1, 0⟩).re = (D ⟨0, 0, 0, 1⟩).imI ∧ (D ⟨0, 0, 0, 1⟩).imI = -(D 1).imJ ∧
        -(D 1).imJ = -(D ⟨0, 1, 0, 0⟩).imK) ∧
      ((D ⟨0, 0, 0, 1⟩).re = -(D ⟨0, 0, 1, 0⟩).imI ∧
        -(D ⟨0, 0, 1, 0⟩).imI = (D ⟨0, 1, 0, 0⟩).imJ ∧
        (D ⟨0, 1, 0, 0⟩).imJ = -(D 1).imK) := by
  have h : (∃ b, D = (ContinuousLinearMap.mul ℝ ℍ).flip b) ↔
      ∃ b, (D : ℍ →ₗ[ℝ] ℍ) = LinearMap.mulRight ℝ b := by
    simp [ContinuousLinearMap.ext_iff, LinearMap.ext_iff]
  exact h.trans exists_eq_mulRight_iff_components

/-- For any function `g` from `ℂ` to a real vector space with a topology, `x ↦ g (x.re + x.imI * I)`
has at `q` the real derivative `g'` composed with the projection `x ↦ x.re + x.imI * I`, the first
of the left complex coordinates, exactly when `g` has real derivative `g'` at `q.re + q.imI * I`. -/
theorem _root_.TauCeti.hasFDerivAt_comp_re_imI_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {g : ℂ → F} {g' : ℂ →L[ℝ] F} {q : ℍ} :
    HasFDerivAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩)
        (g'.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp leftComplexCoords.toContinuousLinearMap)) q ↔
      HasFDerivAt g g' ⟨q.re, q.imI⟩ := by
  simpa [Function.comp_def, leftComplexCoords_apply] using
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      leftComplexCoords.toContinuousLinearMap).hasFDerivAt_comp_right_iff_of_rightInverse
      (leftComplexCoords.symm.toContinuousLinearMap.comp (.inl ℝ ℂ ℂ)) (fun _ ↦ by simp)
      (h := g) (h' := g') (x := q)

/-- If `g : ℂ → ℂ` has complex derivative `c` at `t + i x`, then `x ↦ g (t + i x)`, viewed in
`ℍ`, has a real derivative at `q` taking the values `c, i * c, 0, 0` on `1, i, j, k`. -/
theorem exists_hasFDerivAt_coeComplex_comp {g : ℂ → ℂ} {c : ℂ} {q : ℍ}
    (hg : HasDerivAt g c ⟨q.re, q.imI⟩) :
    ∃ D : ℍ →L[ℝ] ℍ, HasFDerivAt (fun x : ℍ ↦ (g ⟨x.re, x.imI⟩ : ℍ)) D q ∧ D 1 = c ∧
      D ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * c ∧ D ⟨0, 0, 1, 0⟩ = 0 ∧ D ⟨0, 0, 0, 1⟩ = 0 := by
  -- The coercion `ℂ → ℍ` as a real-linear map.
  let ι : ℂ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap Quaternion.ofComplex.toLinearMap
  refine ⟨_, TauCeti.hasFDerivAt_comp_re_imI_iff.mpr
    (ι.hasFDerivAt.comp _ (hg.hasFDerivAt.restrictScalars ℝ)), ?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [ι, leftComplexCoords_apply]

/-- For any function `g` from `ℂ` to a real vector space with a T₁ topology in which scalar
multiplication is continuous, every real derivative of `x ↦ g (x.re + x.imI * I)` vanishes at
`j`. -/
theorem _root_.HasFDerivAt.apply_j_eq_zero_of_comp_re_imI {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] [T1Space F] {g : ℂ → F}
    {D : ℍ →L[ℝ] F} {q : ℍ} (hD : HasFDerivAt (fun x : ℍ ↦ g ⟨x.re, x.imI⟩) D q) :
    D ⟨0, 0, 1, 0⟩ = 0 :=
  hD.apply_eq_of_add_smul (.of_forall fun s ↦ by simp)

/-- The coercion `ℂ → ℍ` has real derivative `0` at no point. -/
theorem _root_.Complex.not_hasFDerivAt_zero_coeComplex (z : ℂ) :
    ¬HasFDerivAt (fun w : ℂ ↦ (w : ℍ)) (0 : ℂ →L[ℝ] ℍ) z := fun h ↦ by
  have hι : HasFDerivAt (fun w : ℂ ↦ (w : ℍ)) ofComplex.toLinearMap.toContinuousLinearMap z := by
    simpa using ofComplex.toLinearMap.toContinuousLinearMap.hasFDerivAt (x := z)
  simpa using DFunLike.congr_fun (h.unique hι) 1

/-- The function `t + i x` is constant on no nonempty open set. -/
theorem _root_.IsOpen.not_exists_coeComplex_eq_const {s : Set ℍ} (hs : IsOpen s)
    (hne : s.Nonempty) : ¬ ∃ c : ℍ, ∀ q ∈ s, ((⟨q.re, q.imI⟩ : ℂ) : ℍ) = c := by
  rintro ⟨c, hc⟩
  obtain ⟨q, hq⟩ := hne
  have h := hasFDerivAt_zero_of_eventually_const (𝕜 := ℝ) c
    (Filter.mem_of_superset (hs.mem_nhds hq) hc)
  exact Complex.not_hasFDerivAt_zero_coeComplex _
    (TauCeti.hasFDerivAt_comp_re_imI_iff.mp (by simpa using h))

end Quaternion
