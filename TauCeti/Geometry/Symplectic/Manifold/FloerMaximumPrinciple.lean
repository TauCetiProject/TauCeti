/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.MaximumPrinciple
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Pullback

/-!
# The maximum principle for solutions of Floer equations

Let `M` be a manifold carrying a family `J_w` of almost complex structures, a one-form `α`, a
function `ρ` and a vector field `X`, with

* `dρ ∘ J_w = -α`,
* `α(X) = -ρ` and `ι_X dα = dρ`.

On the cylindrical end of a Liouville completion, `ρ` is the radial coordinate, `α` the Liouville
primitive, `J_w` an almost complex structure of contact type and `X` the Hamiltonian vector field
of `ρ` (`TauCeti.IsLiouvilleCompletion.apply_hamiltonianVectorField_liouvilleRadialCoordinate`).
The Hamiltonian vector field of `c ρ + b` is `c X`, so the Floer equation of a Hamiltonian which is
linear at infinity, with slope `c(w)` depending on the point `w = s + i t` of the domain, is

`∂ₜu = J_w(u) ∂ₛu + c(w) X(u)`

on `{ρ > R}`. For a solution, the first derivatives of `ρ ∘ u` are `∂ₜ(ρ ∘ u) = -α(∂ₛu)` and
`∂ₛ(ρ ∘ u) = α(∂ₜu) + c ρ(u)`, and the curl of the pullback of `α`
(`TauCeti.mextDeriv_apply_mfderiv_eq_fderiv_sub_fderiv`) gives

`Δ(ρ ∘ u) = dα(∂ₛu, J ∂ₛu) + ∂ₛc ρ(u)`

(`TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mfderiv_eq_add_smul`). The term `c ∂ₛ(ρ ∘ u)`
coming from the Hamiltonian cancels against `c dα(∂ₛu, X)`, so the Hamiltonian enters only through
the variation of the slope in `s`. Where `dα` tames `J` and the slope does not decrease in `s`,
`ρ ∘ u` is therefore subharmonic, and the weak maximum principle confines solutions to `{ρ ≤ R}`:
on a compact domain whose boundary is mapped into `{ρ ≤ R}`
(`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_frontier`), and on a cylinder
`ℝ × (ℝ ⧸ ℤ)` whose two ends are mapped into `{ρ ≤ R}`
(`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`).

With `c = 0` the equation is the Cauchy--Riemann equation of
`TauCeti/Geometry/Symplectic/Manifold/MaximumPrinciple.lean`. A constant slope covers Floer
cylinders of a Hamiltonian linear at infinity, and a slope nondecreasing in `s` covers the
continuation cylinders from a smaller slope to a larger one, the maps along which symplectic
homology is a direct limit. Where the slope decreases in `s`, the term `∂ₛc ρ(u)` is negative and
the identity gives no bound.

## Main results

* `TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mfderiv_eq_add_smul`:
  `Δ(ρ ∘ u) = dα(∂ₛu, J ∂ₛu) + ∂ₛc ρ(u)` for a solution of the Floer equation.
* `TauCeti.Pseudoholomorphic.laplacian_comp_nonneg_of_mfderiv_eq_add_smul`: if moreover `dα`
  tames `J`, `∂ₛc ≥ 0` and `ρ ≥ 0`, then `ρ ∘ u` is subharmonic.
* `TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_frontier`: a solution on a
  compact domain with boundary in `{ρ ≤ R}` lies in `{ρ ≤ R}`.
* `TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`: a solution
  on a cylinder whose ends lie in `{ρ ≤ R}` lies in `{ρ ≤ R}`.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (the maximum principle for Floer cylinders of Hamiltonians linear at infinity).
* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Lemma 7.2.
-/

public section

namespace TauCeti.Pseudoholomorphic

open InnerProductSpace Laplacian Filter Topology Complex Set Bundle
open scoped _root_.Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : ℂ → SmoothAlmostComplexStructure I M} {α : RoughForm I M ℝ 1}
  {ρ : M → ℝ} {u : ℂ → M} {z : ℂ} {c : ℂ → ℝ} {X : (x : M) → TangentSpace I x}

/-- The first derivatives of `ρ ∘ u` along a solution of the Floer equation: near `z`, the chain
rule holds, `∂ₜ(ρ ∘ u) = -α(∂ₛu)` and `∂ₛ(ρ ∘ u) = α(∂ₜu) + c ρ(u)`. -/
private theorem eventually_fderiv_comp_of_mfderiv_eq_add_smul
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ᶠ w in 𝓝 z, mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + c w • X (u w))
    (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ (u z))
    (hρJ : ∀ᶠ w in 𝓝 z, ∀ v, mvfderiv I ρ (u w) (J w (u w) v) = -α (u w) ![v])
    (hαX : ∀ᶠ w in 𝓝 z, α (u w) ![X (u w)] = -ρ (u w))
    (hdαX : ∀ᶠ w in 𝓝 z, ∀ v, mextDeriv α (u w) ![v, X (u w)] = -mvfderiv I ρ (u w) v) :
    (∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      fderiv ℝ (ρ ∘ u) w v = mvfderiv I ρ (u w) (mfderiv 𝓘(ℝ, ℂ) I u w v)) ∧
    ((fun w ↦ fderiv ℝ (ρ ∘ u) w Complex.I) =ᶠ[𝓝 z]
      fun w ↦ -α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)]) ∧
    ((fun w ↦ fderiv ℝ (ρ ∘ u) w 1) =ᶠ[𝓝 z]
      fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)] + c w * ρ (u w)) := by
  -- Near `z`, `u` and `ρ` are differentiable and the chain rule computes the derivatives.
  have hnear : ∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      fderiv ℝ (ρ ∘ u) w v = mvfderiv I ρ (u w) (mfderiv 𝓘(ℝ, ℂ) I u w v) := by
    filter_upwards [hu.eventually_mdifferentiableAt two_ne_zero,
      hu.continuousAt.eventually (hρ.eventually_mdifferentiableAt two_ne_zero)] with w hwu hwρ v
    rw [← mvfderiv_comp_apply w hwρ hwu v, mvfderiv_eq_fderiv]
    -- `fromTangentSpace` is the identity of the tangent space `ℂ` of the model space `ℂ`.
    rfl
  -- `dρ(X) = dα(X, X) = 0`.
  have hρX : ∀ᶠ w in 𝓝 z, mvfderiv I ρ (u w) (X (u w)) = 0 := by
    filter_upwards [hdαX] with w hw
    have h0 := (mextDeriv α (u w)).map_eq_zero_of_eq ![X (u w), X (u w)] (i := 0) (j := 1)
      rfl Fin.zero_ne_one
    rw [hw] at h0
    exact neg_eq_zero.1 h0
  refine ⟨hnear, ?_, ?_⟩
  · -- `∂ₜ(ρ ∘ u) = dρ(J ∂ₛu + c X) = -α(∂ₛu)`.
    filter_upwards [hnear, hF, hρJ, hρX] with w hw hFw hJw hXw
    rw [hw, hFw, map_add, map_smul, hJw, hXw, smul_zero, add_zero]
  · filter_upwards [hnear, hF, hρJ, hαX] with w hw hFw hJw hαw
    -- `∂ₛu = -J(∂ₜu - c X)`, by the equation and `J² = -1`.
    have h1 : mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ) =
        -J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w Complex.I - c w • X (u w)) := by
      rw [hFw, add_sub_cancel_right, SmoothAlmostComplexStructure.apply_apply, neg_neg]
    rw [hw, h1, map_neg, hJw, neg_neg, sub_eq_add_neg, ← neg_smul,
      ContinuousAlternatingMap.vecCons_add, ContinuousAlternatingMap.vecCons_smul, hαw]
    simp only [smul_eq_mul]
    ring

/-- **The Laplacian of `ρ` along a solution of a Floer equation.** Let `u : ℂ → M` be `C²` at `z`
and solve `∂ₜu = J_w(u) ∂ₛu + c(w) X(u)` near `z`, for a family of almost complex structures
`J_w`, a vector field `X` and a function `c` differentiable at `z`. Let `α` be a one-form which is
`C¹` at `u z` and `ρ` a function which is `C²` at `u z`, such that near `u z`

* `dρ ∘ J_w = -α` (the structures `J_w` are of contact type),
* `α(X) = -ρ`,
* `dα(v, X) = -dρ(v)`, that is `ι_X dα = dρ`: `X` is the Hamiltonian vector field of `ρ` for `dα`.

Then

`Δ(ρ ∘ u)(z) = dα(∂ₛu, J_z ∂ₛu) + ∂ₛc(z) ρ(u z)`.

On the cylindrical end of a Liouville completion, with `ρ` the radial coordinate and `α` the
Liouville primitive, this is the equation of Floer cylinders for Hamiltonians `c(w) ρ + b(w)`. -/
theorem laplacian_comp_eq_of_mfderiv_eq_add_smul
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ᶠ w in 𝓝 z, mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + c w • X (u w))
    (hc : DifferentiableAt ℝ c z) (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ (u z))
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (u z))
    (hρJ : ∀ᶠ w in 𝓝 z, ∀ v, mvfderiv I ρ (u w) (J w (u w) v) = -α (u w) ![v])
    (hαX : ∀ᶠ w in 𝓝 z, α (u w) ![X (u w)] = -ρ (u w))
    (hdαX : ∀ᶠ w in 𝓝 z, ∀ v, mextDeriv α (u w) ![v, X (u w)] = -mvfderiv I ρ (u w) v) :
    Δ (ρ ∘ u) z = mextDeriv α (u z)
        ![mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ), J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))] +
      fderiv ℝ c z 1 * ρ (u z) := by
  -- The first derivatives: `∂ₜ f = -α(∂ₛ u)` and `∂ₛ f = α(∂ₜ u) + c f`.
  obtain ⟨hnear₀, ht₀, hs₀⟩ :=
    eventually_fderiv_comp_of_mfderiv_eq_add_smul hu hF hρ hρJ hαX hdαX
  set D := mfderiv 𝓘(ℝ, ℂ) I u
  set f := ρ ∘ u
  set A : ℂ → ℝ := fun w ↦ α (u w) ![D w (Complex.I : ℂ)]
  set B : ℂ → ℝ := fun w ↦ α (u w) ![D w (1 : ℂ)]
  -- The same facts, restated with these abbreviations (the arguments `(1 : ℂ)` and `I` of `D w`
  -- live in the tangent space `ℂ`, which keeps `set` from folding them).
  have hnear : ∀ᶠ w in 𝓝 z, ∀ v : ℂ, fderiv ℝ f w v = mvfderiv I ρ (u w) (D w v) := hnear₀
  have ht : (fun w ↦ fderiv ℝ f w Complex.I) =ᶠ[𝓝 z] fun w ↦ -B w := ht₀
  have hs : (fun w ↦ fderiv ℝ f w 1) =ᶠ[𝓝 z] fun w ↦ A w + c w * f w := hs₀
  have hf : ContDiffAt ℝ 2 f z := contMDiffAt_iff_contDiffAt.1 (hρ.comp z hu)
  have hDf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ f z := hf.differentiableAt two_ne_zero
  have hA : DifferentiableAt ℝ A z := by
    refine ((hDf.clm_apply (differentiableAt_const 1)).sub (hc.mul hfd)).congr_of_eventuallyEq ?_
    filter_upwards [hs] with w hw
    simp only [Pi.sub_apply, Pi.mul_apply]
    linarith
  have hB : DifferentiableAt ℝ B z :=
    (hDf.clm_apply (differentiableAt_const Complex.I)).neg.congr_of_eventuallyEq
      (ht.mono fun w hw ↦ by simp only [Pi.neg_apply]; linarith)
  -- The curl of the pullback of `α` is `dα(∂ₛu, ∂ₜu) = dα(∂ₛu, J ∂ₛu) - c ∂ₛ f`.
  have hcurl : fderiv ℝ A z 1 - fderiv ℝ B z Complex.I = mextDeriv α (u z)
      ![D z (1 : ℂ), J z (u z) (D z (1 : ℂ))] - c z * fderiv ℝ f z 1 := by
    have hsplit : mextDeriv α (u z) ![D z (1 : ℂ), D z Complex.I] =
        mextDeriv α (u z) ![D z (1 : ℂ), J z (u z) (D z (1 : ℂ))] +
          c z * mextDeriv α (u z) ![D z (1 : ℂ), X (u z)] := by
      rw [hF.self_of_nhds, ContinuousAlternatingMap.apply_vecCons_add_right,
        ContinuousAlternatingMap.apply_vecCons_smul_right, smul_eq_mul]
    rw [← mextDeriv_apply_mfderiv_eq_fderiv_sub_fderiv hu hα hA hB, hsplit, hdαX.self_of_nhds,
      ← hnear.self_of_nhds]
    ring
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hsd : HasFDerivAt (fun w ↦ A w + c w * f w)
      (fderiv ℝ A z + (c z • fderiv ℝ f z + f z • fderiv ℝ c z)) z :=
    hA.hasFDerivAt.add (hc.hasFDerivAt.mul hfd.hasFDerivAt)
  rw [← fderiv_clm_apply_const_apply hDf, ← fderiv_clm_apply_const_apply hDf, hs.fderiv_eq,
    ht.fderiv_eq, fderiv_fun_neg, neg_apply, hsd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, f, Function.comp_apply] at hcurl ⊢
  linear_combination hcurl

/-- **The function `ρ` is subharmonic along a solution of a Floer equation.** Under the
hypotheses of `TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mfderiv_eq_add_smul`, if `dα` tames
`J_z` at `u z`, `∂ₛc(z) ≥ 0` and `ρ(u z) ≥ 0`, then `Δ(ρ ∘ u)(z) ≥ 0`. -/
theorem laplacian_comp_nonneg_of_mfderiv_eq_add_smul
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ᶠ w in 𝓝 z, mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + c w • X (u w))
    (hc : DifferentiableAt ℝ c z) (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ (u z))
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (u z))
    (hρJ : ∀ᶠ w in 𝓝 z, ∀ v, mvfderiv I ρ (u w) (J w (u w) v) = -α (u w) ![v])
    (hαX : ∀ᶠ w in 𝓝 z, α (u w) ![X (u w)] = -ρ (u w))
    (hdαX : ∀ᶠ w in 𝓝 z, ∀ v, mextDeriv α (u w) ![v, X (u w)] = -mvfderiv I ρ (u w) v)
    (htame : ∀ v, 0 ≤ mextDeriv α (u z) ![v, J z (u z) v]) (hcs : 0 ≤ fderiv ℝ c z 1)
    (hρ₀ : 0 ≤ ρ (u z)) : 0 ≤ Δ (ρ ∘ u) z := by
  rw [laplacian_comp_eq_of_mfderiv_eq_add_smul hu hF hc hρ hα hρJ hαX hdαX]
  exact add_nonneg (htame _) (mul_nonneg hcs hρ₀)

/-- `ρ ∘ u` is `C²` and subharmonic at a point of an open set `U` at which it exceeds `R ≥ 0`,
provided `u` is `C²` and solves the Floer equation at the points of `U` which it maps into
`{ρ > R}`, with `∂ₛc ≥ 0` there, and the hypotheses of the maximum principle hold on `{ρ > R}`. -/
private theorem contDiffAt_and_laplacian_nonneg_of_mfderiv_eq_add_smul {R : ℝ} (hR : 0 ≤ R)
    {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hu : ∀ z ∈ U, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z ∈ U, R < ρ (u z) → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + c z • X (u z))
    (hc : ∀ z ∈ U, R < ρ (u z) → DifferentiableAt ℝ c z)
    (hcs : ∀ z ∈ U, R < ρ (u z) → 0 ≤ fderiv ℝ c z 1)
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, R < ρ x → α x ![X x] = -ρ x)
    (hdαX : ∀ x, R < ρ x → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v]) (hRz : R < ρ (u z)) :
    ContDiffAt ℝ 2 (ρ ∘ u) z ∧ 0 ≤ Δ (ρ ∘ u) z := by
  have hf : ContDiffAt ℝ 2 (ρ ∘ u) z :=
    contMDiffAt_iff_contDiffAt.1 ((hρ _ hRz).comp z (hu z hz hRz))
  -- Near `z` the curve stays in `U` and in `{ρ > R}`, where it solves the equation.
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ U ∧ R < ρ (u y) :=
    Filter.Eventually.and (hU.mem_nhds hz) (hf.continuousAt.eventually (lt_mem_nhds hRz))
  exact ⟨hf, laplacian_comp_nonneg_of_mfderiv_eq_add_smul (hu z hz hRz)
    (hnear.mono fun y hy ↦ hF y hy.1 hy.2) (hc z hz hRz) (hρ _ hRz) (hα _ hRz)
    (hnear.mono fun y hy ↦ hρJ y (u y) hy.2) (hnear.mono fun y hy ↦ hαX (u y) hy.2)
    (hnear.mono fun y hy ↦ hdαX (u y) hy.2) (htame z (u z) hRz) (hcs z hz hRz)
    (hR.trans hRz.le)⟩

/-- **The maximum principle for solutions of a Floer equation.** Let `R ≥ 0`. Suppose that on the
region `{ρ > R}` the function `ρ` is `C²`, the one-form `α` is `C¹`, `α(X) = -ρ`,
`dα(v, X) = -dρ(v)`, and for every `w` the structure `J_w` satisfies `dρ ∘ J_w = -α` and is tamed
by `dα`. Let `K ⊆ ℂ` be compact, with `ρ ∘ u` continuous on `K`, and let `u` be `C²` and solve
`∂ₜu = J_w(u) ∂ₛu + c(w) X(u)` at the points `w` of the interior of `K` which it maps into
`{ρ > R}`, where `c` is differentiable with `∂ₛc ≥ 0`. If `u` maps the frontier of `K` into
`{ρ ≤ R}`, then it maps all of `K` into `{ρ ≤ R}`. -/
theorem comp_le_of_mfderiv_eq_add_smul_of_comp_le_frontier {R : ℝ} (hR : 0 ≤ R) {K : Set ℂ}
    (hK : IsCompact K) (hf : ContinuousOn (ρ ∘ u) K)
    (hu : ∀ z ∈ interior K, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z ∈ interior K, R < ρ (u z) → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + c z • X (u z))
    (hc : ∀ z ∈ interior K, R < ρ (u z) → DifferentiableAt ℝ c z)
    (hcs : ∀ z ∈ interior K, R < ρ (u z) → 0 ≤ fderiv ℝ c z 1)
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, R < ρ x → α x ![X x] = -ρ x)
    (hdαX : ∀ x, R < ρ x → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hbdry : ∀ z ∈ frontier K, ρ (u z) ≤ R) (hz : z ∈ K) : ρ (u z) ≤ R :=
  le_of_laplacian_nonneg_of_lt_le_frontier hK hf
    (fun _ hw hRw ↦ (contDiffAt_and_laplacian_nonneg_of_mfderiv_eq_add_smul hR isOpen_interior hw
      hu hF hc hcs hρ hα hρJ hαX hdαX htame hRw).1)
    (fun _ hw hRw ↦ (contDiffAt_and_laplacian_nonneg_of_mfderiv_eq_add_smul hR isOpen_interior hw
      hu hF hc hcs hρ hα hρJ hαX hdαX htame hRw).2)
    (fun w hw ↦ hbdry w hw) hz

/-- **No escape for cylinders solving a Floer equation.** Let `R ≥ 0`. Suppose that on the region
`{ρ > R}` the function `ρ` is `C²`, the one-form `α` is `C¹`, `α(X) = -ρ`, `dα(v, X) = -dρ(v)`,
and for every `w` the structure `J_w` satisfies `dρ ∘ J_w = -α` and is tamed by `dα`. Let
`u : ℂ → M` be periodic of period `I`, a map from the cylinder `ℝ × (ℝ ⧸ ℤ)`, with `ρ ∘ u`
continuous, and let `u` be `C²` and solve `∂ₜu = J_w(u) ∂ₛu + c(w) X(u)` at the points `w` which
it maps into `{ρ > R}`, where `c` is differentiable with `∂ₛc ≥ 0`. If `u` maps the two ends
`|ℜ z| ≥ T` of the cylinder into `{ρ ≤ R}`, then it maps the whole cylinder into `{ρ ≤ R}`. -/
theorem comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends {R T : ℝ} (hR : 0 ≤ R)
    (hper : Function.Periodic u Complex.I) (hf : Continuous (ρ ∘ u))
    (hu : ∀ z, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < ρ (u z) → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + c z • X (u z))
    (hc : ∀ z, R < ρ (u z) → DifferentiableAt ℝ c z)
    (hcs : ∀ z, R < ρ (u z) → 0 ≤ fderiv ℝ c z 1)
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, R < ρ x → α x ![X x] = -ρ x)
    (hdαX : ∀ x, R < ρ x → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hends : ∀ z : ℂ, T ≤ |z.re| → ρ (u z) ≤ R) (z : ℂ) : ρ (u z) ≤ R :=
  le_of_laplacian_nonneg_of_lt_le_cylinder hf (fun w ↦ by simp [hper w])
    (fun _ hRw ↦ (contDiffAt_and_laplacian_nonneg_of_mfderiv_eq_add_smul (U := univ) hR
      isOpen_univ (mem_univ _) (fun z _ ↦ hu z) (fun z _ ↦ hF z) (fun z _ ↦ hc z)
      (fun z _ ↦ hcs z) hρ hα hρJ hαX hdαX htame hRw).1)
    (fun _ hRw ↦ (contDiffAt_and_laplacian_nonneg_of_mfderiv_eq_add_smul (U := univ) hR
      isOpen_univ (mem_univ _) (fun z _ ↦ hu z) (fun z _ ↦ hF z) (fun z _ ↦ hc z)
      (fun z _ ↦ hcs z) hρ hα hρJ hαX hdαX htame hRw).2)
    hends z

end TauCeti.Pseudoholomorphic
