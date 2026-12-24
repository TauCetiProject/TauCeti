/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
public import TauCeti.Geometry.Symplectic.Manifold.MaximumPrinciple
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Complex.IntegratedMaximumPrinciple
import TauCeti.Analysis.Complex.ReProdIm
import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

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

The slope may also depend on the solution itself. The Hamiltonian vector field of `φ ∘ ρ`, for a
`C²` profile `φ`, is `φ'(ρ) X`, so a solution has the slope `c = φ' ∘ ρ ∘ u` and
`∂ₛc = φ''(ρ ∘ u) ∂ₛ(ρ ∘ u)`. More generally, if `k ∂ₛ(ρ ∘ u) ≤ ∂ₛc`, the identity gives
`Δ(ρ ∘ u) - k ρ(u) ∂ₛ(ρ ∘ u) ≥ 0`
(`TauCeti.Pseudoholomorphic.laplacian_comp_sub_mul_fderiv_nonneg_of_mfderiv_eq_add_smul`): `ρ ∘ u`
is a subsolution of the elliptic operator `Δ + b·∇` with the drift `b = -k ρ(u)` in the direction
of `s`. The weak maximum principle with a bounded drift then gives the same confinement whatever
the sign of `k`, so for every profile `φ`, convex, concave or neither (in the namespace
`TauCeti.Pseudoholomorphic`, `comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_frontier`
and `comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends`). The confinement
for a slope nondecreasing in `s` is the case `k = 0`.

**The integrated maximum principle.** The pointwise argument needs the Hamiltonian to be a
function of `ρ` on all of `{ρ > a}`. For the Viterbo transfer to a subdomain the Hamiltonian is a
function `h(ρ)` of `ρ` only on a band `{a < ρ < b}` around the boundary of the subdomain, and
arbitrary beyond it. Abouzaid and Seidel's integrated maximum principle still confines Floer
cylinders: if the structures are of contact type and the Hamiltonian is `h ∘ ρ` on the band, and
`dα` tames the structures on `{ρ > a}`, a Floer cylinder whose ends lie in `{ρ ≤ a}` lies in
`{ρ ≤ a}` (`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_of_comp_le_cylinder_ends`). Here
`ρ` need not be nonnegative. The same holds for the continuation cylinders
`∂ₜu = J_w(u) ∂ₛu + κ(w) Y(u)` between the Hamiltonians `κ K` at the two ends, provided `∂ₛκ` has
the sign of `K` on `{ρ > a}` and the sign opposite to `h(x) - x h'(x)` on the band
(`TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_band_of_comp_le_cylinder_ends`); for
`κ` nondecreasing in `s` this asks `K ≥ 0` beyond `a` and `h(x) ≤ x h'(x)` on the band. The proof
integrates the energy density against a cutoff of `ρ ∘ u`
(`TauCeti.le_of_curl_nonneg_of_le_cylinder_ends`): the one-form `θ = u^*α + κ K(u) dt` has curl
`dα(∂ₛu, J ∂ₛu) + ∂ₛκ K(u)`, and on the band
`θ = -∂ₜ(ρ ∘ u) ds + (∂ₛ(ρ ∘ u) + κ Ψ(ρ ∘ u)) dt` with `Ψ(x) = h(x) - x h'(x)`.

## Main results

* `TauCeti.mfderiv_comp_equivRealProdCLM_I_eq`: a solution `u : ℝ × ℝ → M` of the Floer equation
  `∂_s u + J (∂_t u - X) = 0` solves `∂ₜu = J ∂ₛu + X` in the complex coordinate, the form of the
  equation used here.
* `TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mfderiv_eq_add_smul`:
  `Δ(ρ ∘ u) = dα(∂ₛu, J ∂ₛu) + ∂ₛc ρ(u)` for a solution of the Floer equation.
* `TauCeti.Pseudoholomorphic.laplacian_comp_sub_mul_fderiv_nonneg_of_mfderiv_eq_add_smul`: if
  moreover `dα` tames `J`, `k ∂ₛ(ρ ∘ u) ≤ ∂ₛc` and `ρ ≥ 0`, then
  `Δ(ρ ∘ u) - k ρ(u) ∂ₛ(ρ ∘ u) ≥ 0`.
* `TauCeti.Pseudoholomorphic.laplacian_comp_nonneg_of_mfderiv_eq_add_smul`: if moreover `dα`
  tames `J`, `∂ₛc ≥ 0` and `ρ ≥ 0`, then `ρ ∘ u` is subharmonic.
* `TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_frontier`: a solution on a
  compact domain with boundary in `{ρ ≤ R}` lies in `{ρ ≤ R}`.
* `TauCeti.Pseudoholomorphic.comp_le_of_mfderiv_eq_add_smul_of_comp_le_cylinder_ends`: a solution
  on a cylinder whose ends lie in `{ρ ≤ R}` lies in `{ρ ≤ R}`.

In the namespace `TauCeti.Pseudoholomorphic`, the same confinement when only
`k ∂ₛ(ρ ∘ u) ≤ ∂ₛc`, for a bounded `k` of either sign:

* `comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_frontier`: on a compact domain;
* `comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends`: on a cylinder.

The integrated maximum principle, in the namespace `TauCeti.Pseudoholomorphic`:

* `comp_le_of_mfderiv_eq_add_smul_of_band_of_comp_le_cylinder_ends`: a continuation cylinder of
  the Hamiltonians `κ K`, with `K` a function of `ρ` on the band `{a < ρ < b}` and `∂ₛκ` of the
  right sign, with ends in `{ρ ≤ a}`, lies in `{ρ ≤ a}`.
* `comp_le_of_mfderiv_eq_add_of_comp_le_cylinder_ends`: the case `κ = 1` of Floer cylinders.

## References

* P. Seidel, *A biased view of symplectic cohomology*, Current Developments in Mathematics 2006,
  Section 3 (the maximum principle for Floer cylinders of Hamiltonians linear at infinity).
* M. Abouzaid and P. Seidel, *An open string analogue of Viterbo functoriality*, Geom. Topol.
  **14** (2010), 627--718; arXiv:0712.3177v2, Lemma 7.2.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, Chapter 3 (the weak maximum principle for operators with first-order terms).
-/

public section

namespace TauCeti

open scoped _root_.Manifold

section FloerEquation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **The Floer equation in the complex coordinate.** If `u : ℝ × ℝ → M` solves the Floer equation
`∂_s u + J (∂_t u - X) = 0` at `(ℜ w, ℑ w)`, for an almost complex structure `J` on the tangent
space there and a tangent vector `X`, then `u ∘ (ℜ, ℑ)` solves `∂_t u = J ∂_s u + X` at `w`, the
form of the Floer equation in the maximum principles below. Derivatives are those of Mathlib's
`mfderiv`, zero where `u` is not differentiable. -/
theorem mfderiv_comp_equivRealProdCLM_I_eq {u : ℝ × ℝ → M} {w : ℂ}
    {J : AlmostComplexStructure (TangentSpace I (u (Complex.equivRealProdCLM w)))}
    {X : TangentSpace I (u (Complex.equivRealProdCLM w))}
    (hfloer : mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) stdComplexLineReal +
      J (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) stdComplexLineImag - X) = 0) :
    mfderiv 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w (Complex.I : ℂ) =
      J (mfderiv 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w (1 : ℂ)) + X := by
  -- The derivative of the composite applies the derivative of `u` to the image of the vector. If
  -- `u` is not differentiable, neither is the composite, and both derivatives vanish.
  have hd (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) (Complex.equivRealProdCLM v) := by
    by_cases hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w)
    · exact congrArg (fun L ↦ L v) (hu.hasMFDerivAt.comp w
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).hasMFDerivAt).mfderiv
    · have hu' : ¬MDifferentiableAt 𝓘(ℝ, ℂ) I (u ∘ Complex.equivRealProdCLM) w := fun h ↦ by
        refine hu ?_
        rw [← Complex.equivRealProdCLM.symm_apply_apply w] at h
        simpa [Function.comp_def] using h.comp (Complex.equivRealProdCLM w)
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).mdifferentiableAt
      rw [mfderiv_zero_of_not_mdifferentiableAt hu, mfderiv_zero_of_not_mdifferentiableAt hu']
      rfl
  rw [hd, hd, equivRealProdCLM_one, equivRealProdCLM_I]
  set A := mfderiv 𝓘(ℝ, ℝ × ℝ) I u (Complex.equivRealProdCLM w) stdComplexLineReal
  -- Apply `J` to the equation and use `J² = -1`.
  have h' := congrArg J hfloer
  rw [map_add, AlmostComplexStructure.apply_apply, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h'
  exact sub_eq_iff_eq_add.1 h'.symm

end FloerEquation

end TauCeti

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

/-- **A drift inequality for `ρ` along a solution of a Floer equation.** Under the hypotheses of
`TauCeti.Pseudoholomorphic.laplacian_comp_eq_of_mfderiv_eq_add_smul`, suppose that `dα` tames `J_z`
at `u z`, that `ρ(u z) ≥ 0`, and that the variation of the slope in `s` is bounded below by a
multiple of the variation of `ρ ∘ u`, `k ∂ₛ(ρ ∘ u)(z) ≤ ∂ₛc(z)`. Then
`Δ(ρ ∘ u)(z) - k ρ(u z) ∂ₛ(ρ ∘ u)(z) ≥ 0`.

For the Hamiltonian `φ ∘ ρ` of a `C²` profile `φ`, the Floer equation has the slope
`c = φ' ∘ ρ ∘ u`, which depends on the solution, and the hypothesis holds with `k = φ''(ρ(u z))`. -/
theorem laplacian_comp_sub_mul_fderiv_nonneg_of_mfderiv_eq_add_smul
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ᶠ w in 𝓝 z, mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + c w • X (u w))
    (hc : DifferentiableAt ℝ c z) (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ (u z))
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) (u z))
    (hρJ : ∀ᶠ w in 𝓝 z, ∀ v, mvfderiv I ρ (u w) (J w (u w) v) = -α (u w) ![v])
    (hαX : ∀ᶠ w in 𝓝 z, α (u w) ![X (u w)] = -ρ (u w))
    (hdαX : ∀ᶠ w in 𝓝 z, ∀ v, mextDeriv α (u w) ![v, X (u w)] = -mvfderiv I ρ (u w) v)
    (htame : ∀ v, 0 ≤ mextDeriv α (u z) ![v, J z (u z) v]) {k : ℝ}
    (hcs : k * fderiv ℝ (ρ ∘ u) z 1 ≤ fderiv ℝ c z 1) (hρ₀ : 0 ≤ ρ (u z)) :
    0 ≤ Δ (ρ ∘ u) z - k * ρ (u z) * fderiv ℝ (ρ ∘ u) z 1 := by
  rw [laplacian_comp_eq_of_mfderiv_eq_add_smul hu hF hc hρ hα hρJ hαX hdαX]
  nlinarith [htame (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)), mul_le_mul_of_nonneg_right hcs hρ₀]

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
  simpa using laplacian_comp_sub_mul_fderiv_nonneg_of_mfderiv_eq_add_smul hu hF hc hρ hα hρJ hαX
    hdαX htame (k := 0) (by simpa using hcs) hρ₀

/-- The drift `-k ρ`, read in `ℂ`, has norm at most `β F` when `|k| ≤ β` and `‖ρ‖ ≤ F`. -/
private theorem norm_ofReal_neg_mul_le {k ρ β F : ℝ} (hk : |k| ≤ β) (hρ : ‖ρ‖ ≤ F) :
    ‖((-(k * ρ) : ℝ) : ℂ)‖ ≤ β * F := by
  rw [Complex.norm_real, norm_neg, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hk hρ (norm_nonneg _) ((abs_nonneg _).trans hk)

/-- `ρ ∘ u` is `C²` and a subsolution of `Δ + b·∇` for the drift `b = -k ρ(u)` along the real
direction, at a point of an open set `U` at which it exceeds `R ≥ 0`, provided `u` is `C²` and
solves the Floer equation at the points of `U` which it maps into `{ρ > R}`, with
`k ∂ₛ(ρ ∘ u) ≤ ∂ₛc` there, and the hypotheses of the maximum principle hold on `{ρ > R}`. -/
private theorem contDiffAt_and_laplacian_add_fderiv_nonneg_of_mfderiv_eq_add_smul {R : ℝ}
    (hR : 0 ≤ R) {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U) {k : ℂ → ℝ}
    (hu : ∀ z ∈ U, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z ∈ U, R < ρ (u z) → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + c z • X (u z))
    (hc : ∀ z ∈ U, R < ρ (u z) → DifferentiableAt ℝ c z)
    (hcs : ∀ z ∈ U, R < ρ (u z) → k z * fderiv ℝ (ρ ∘ u) z 1 ≤ fderiv ℝ c z 1)
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, R < ρ x → α x ![X x] = -ρ x)
    (hdαX : ∀ x, R < ρ x → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v]) (hRz : R < ρ (u z)) :
    ContDiffAt ℝ 2 (ρ ∘ u) z ∧
      0 ≤ Δ (ρ ∘ u) z + fderiv ℝ (ρ ∘ u) z ((-(k z * ρ (u z)) : ℝ) : ℂ) := by
  have hf : ContDiffAt ℝ 2 (ρ ∘ u) z :=
    contMDiffAt_iff_contDiffAt.1 ((hρ _ hRz).comp z (hu z hz hRz))
  -- Near `z` the curve stays in `U` and in `{ρ > R}`, where it solves the equation.
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ U ∧ R < ρ (u y) :=
    Filter.Eventually.and (hU.mem_nhds hz) (hf.continuousAt.eventually (lt_mem_nhds hRz))
  have key := laplacian_comp_sub_mul_fderiv_nonneg_of_mfderiv_eq_add_smul (hu z hz hRz)
    (hnear.mono fun y hy ↦ hF y hy.1 hy.2) (hc z hz hRz) (hρ _ hRz) (hα _ hRz)
    (hnear.mono fun y hy ↦ hρJ y (u y) hy.2) (hnear.mono fun y hy ↦ hαX (u y) hy.2)
    (hnear.mono fun y hy ↦ hdαX (u y) hy.2) (htame z (u z) hRz) (hcs z hz hRz)
    (hR.trans hRz.le)
  refine ⟨hf, ?_⟩
  -- The drift points along the real direction `1`, in which the derivative is `∂ₛ(ρ ∘ u)`.
  rw [show ((-(k z * ρ (u z)) : ℝ) : ℂ) = (-(k z * ρ (u z))) • (1 : ℂ) by
    simp [Complex.real_smul], map_smul, smul_eq_mul]
  linarith

/-- **The maximum principle for solutions of a Floer equation with a solution-dependent slope.**
Let `R ≥ 0`. Suppose that on the region `{ρ > R}` the function `ρ` is `C²`, the one-form `α` is
`C¹`, `α(X) = -ρ`, `dα(v, X) = -dρ(v)`, and for every `w` the structure `J_w` satisfies
`dρ ∘ J_w = -α` and is tamed by `dα`. Let `K ⊆ ℂ` be compact, with `ρ ∘ u` continuous on `K`, and
let `u` be `C²` and solve `∂ₜu = J_w(u) ∂ₛu + c(w) X(u)` at the points `w` of the interior of `K`
which it maps into `{ρ > R}`, where `c` is differentiable and its variation in `s` is bounded
below by a bounded multiple of that of `ρ ∘ u`: `k ∂ₛ(ρ ∘ u) ≤ ∂ₛc` with `|k| ≤ β`. If `u` maps
the frontier of `K` into `{ρ ≤ R}`, then it maps all of `K` into `{ρ ≤ R}`.

The slope of the Hamiltonian `φ ∘ ρ` along `u` is `φ' ∘ ρ ∘ u`, which satisfies the hypothesis
with `k = φ'' ∘ ρ ∘ u`, whatever the sign of `φ''`. -/
theorem comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_frontier {R β : ℝ}
    (hR : 0 ≤ R) {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn (ρ ∘ u) K) {k : ℂ → ℝ}
    (hu : ∀ z ∈ interior K, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z ∈ interior K, R < ρ (u z) → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + c z • X (u z))
    (hc : ∀ z ∈ interior K, R < ρ (u z) → DifferentiableAt ℝ c z)
    (hk : ∀ z ∈ interior K, R < ρ (u z) → |k z| ≤ β)
    (hcs : ∀ z ∈ interior K, R < ρ (u z) → k z * fderiv ℝ (ρ ∘ u) z 1 ≤ fderiv ℝ c z 1)
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, R < ρ x → α x ![X x] = -ρ x)
    (hdαX : ∀ x, R < ρ x → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hbdry : ∀ z ∈ frontier K, ρ (u z) ≤ R) (hz : z ∈ K) : ρ (u z) ≤ R := by
  obtain ⟨F, hFK⟩ := hK.exists_bound_of_continuousOn hf
  have key {w : ℂ} (hw : w ∈ interior K) (hRw : R < ρ (u w)) :=
    contDiffAt_and_laplacian_add_fderiv_nonneg_of_mfderiv_eq_add_smul hR isOpen_interior hw hu
      hF hc hcs hρ hα hρJ hαX hdαX htame hRw
  exact le_of_laplacian_add_fderiv_nonneg_of_lt_le_frontier (β := β * F) hK hf
    (fun _ hw hRw ↦ (key hw hRw).1)
    (fun w hw hRw ↦ norm_ofReal_neg_mul_le (hk w hw hRw) (hFK w (interior_subset hw)))
    (fun _ hw hRw ↦ (key hw hRw).2) (fun w hw ↦ hbdry w hw) hz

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
  comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_frontier (β := 0) (k := 0) hR hK hf hu
    hF hc (fun _ _ _ ↦ by simp) (fun w hw hRw ↦ by simpa using hcs w hw hRw) hρ hα hρJ hαX hdαX
    htame hbdry hz

/-- **No escape for cylinders solving a Floer equation with a solution-dependent slope.** Let
`R ≥ 0`. Suppose that on the region `{ρ > R}` the function `ρ` is `C²`, the one-form `α` is `C¹`,
`α(X) = -ρ`, `dα(v, X) = -dρ(v)`, and for every `w` the structure `J_w` satisfies
`dρ ∘ J_w = -α` and is tamed by `dα`. Let `u : ℂ → M` be periodic of period `I`, a map from the
cylinder `ℝ × (ℝ ⧸ ℤ)`, with `ρ ∘ u` continuous, and let `u` be `C²` and solve
`∂ₜu = J_w(u) ∂ₛu + c(w) X(u)` at the points `w` which it maps into `{ρ > R}`, where `c` is
differentiable and `k ∂ₛ(ρ ∘ u) ≤ ∂ₛc` for a function `k` bounded at these points on each band
`|ℜ w| ≤ S`. If `u` maps the two ends `|ℜ z| ≥ T` of the cylinder into `{ρ ≤ R}`, then it maps
the whole cylinder into `{ρ ≤ R}`. -/
theorem comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends {R T : ℝ}
    (hR : 0 ≤ R) (hper : Function.Periodic u Complex.I) (hf : Continuous (ρ ∘ u)) {k : ℂ → ℝ}
    (hu : ∀ z, R < ρ (u z) → ContMDiffAt 𝓘(ℝ, ℂ) I 2 u z)
    (hF : ∀ z, R < ρ (u z) → mfderiv 𝓘(ℝ, ℂ) I u z (Complex.I : ℂ) =
      J z (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) + c z • X (u z))
    (hc : ∀ z, R < ρ (u z) → DifferentiableAt ℝ c z)
    (hk : ∀ S : ℝ, ∃ β : ℝ, ∀ z : ℂ, |z.re| ≤ S → R < ρ (u z) → |k z| ≤ β)
    (hcs : ∀ z, R < ρ (u z) → k z * fderiv ℝ (ρ ∘ u) z 1 ≤ fderiv ℝ c z 1)
    (hρ : ∀ x, R < ρ x → ContMDiffAt I 𝓘(ℝ) 2 ρ x)
    (hα : ∀ x, R < ρ x → ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) x)
    (hρJ : ∀ w x, R < ρ x → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, R < ρ x → α x ![X x] = -ρ x)
    (hdαX : ∀ x, R < ρ x → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (htame : ∀ w x, R < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hends : ∀ z : ℂ, T ≤ |z.re| → ρ (u z) ≤ R) (z : ℂ) : ρ (u z) ≤ R := by
  have hfper : Function.Periodic (ρ ∘ u) Complex.I := fun w ↦ by simp [hper w]
  have key {w : ℂ} (hRw : R < ρ (u w)) :=
    contDiffAt_and_laplacian_add_fderiv_nonneg_of_mfderiv_eq_add_smul (U := univ) hR isOpen_univ
      (mem_univ w) (fun z _ ↦ hu z) (fun z _ ↦ hF z) (fun z _ ↦ hc z) (fun z _ ↦ hcs z) hρ hα hρJ
      hαX hdαX htame hRw
  -- On each band `|ℜ w| ≤ S` both `k` and `ρ ∘ u` are bounded, hence so is the drift.
  refine le_of_laplacian_add_fderiv_nonneg_of_lt_le_cylinder hf hfper (fun _ hRw ↦ (key hRw).1)
    (fun S ↦ ?_) (fun _ hRw ↦ (key hRw).2) hends z
  obtain ⟨β, hβ⟩ := hk S
  obtain ⟨F, hFS⟩ := hfper.exists_bound_of_continuousOn_reProdIm_univ isCompact_Icc hf.continuousOn
  exact ⟨β * F, fun w hw hRw ↦
    norm_ofReal_neg_mul_le (hβ w hw hRw) (hFS w ⟨abs_le.1 hw, mem_univ _⟩)⟩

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
  comp_le_of_mfderiv_eq_add_smul_of_mul_fderiv_le_of_comp_le_cylinder_ends (k := 0) hR hper hf hu
    hF hc (fun _ ↦ ⟨0, fun _ _ _ ↦ by simp⟩) (fun w hRw ↦ by simpa using hcs w hRw) hρ hα hρJ
    hαX hdαX htame hends z

/-! ### The integrated maximum principle -/

section Integrated

variable {K : M → ℝ} {Y : (x : M) → TangentSpace I x} {h : ℝ → ℝ} {κ : ℂ → ℝ}

/-- **The energy identity.** Along a solution of the Floer equation `∂ₜu = J(u) ∂ₛu + κ Y(u)` at
`w`, where `ι_Y dα = dK`, the curl of the one-form `θ = u^*α + κ K(u) dt` is the energy density
`dα(∂ₛu, J ∂ₛu)` plus `∂ₛκ K(u)`. -/
private theorem fderiv_add_mul_comp_sub_fderiv_eq (hα : IsSmoothForm I 1 α)
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u) (hK : ContMDiff I 𝓘(ℝ) 1 K) {w : ℂ}
    (hκ : DifferentiableAt ℝ κ w)
    (hF : mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + κ w • Y (u w))
    (hdαY : ∀ v, mextDeriv α (u w) ![v, Y (u w)] = -mvfderiv I K (u w) v) :
    fderiv ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)] + κ w * (K ∘ u) w) w 1 -
        fderiv ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)]) w Complex.I =
      mextDeriv α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ),
        J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))] + fderiv ℝ κ w 1 * K (u w) := by
  have hA := hα.contDiff_apply_mfderiv hu Complex.I
  have hB := hα.contDiff_apply_mfderiv hu 1
  have hKu : ContDiff ℝ 1 (K ∘ u) := contMDiff_iff_contDiff.mp (hK.comp (hu.of_le one_le_two))
  have hKs : ∀ v : ℂ,
      fderiv ℝ (K ∘ u) w v = mvfderiv I K (u w) (mfderiv 𝓘(ℝ, ℂ) I u w v) := fun v ↦ by
    rw [← mvfderiv_comp_apply w ((hK.mdifferentiable one_ne_zero) (u w))
      ((hu.mdifferentiable two_ne_zero) w) v]
    exact (mvfderiv_eq_fderiv_apply (K ∘ u) w v).symm
  have hcurl := mextDeriv_apply_mfderiv_eq_fderiv_sub_fderiv (hu w)
    (hα.contMDiff (u w)) ((hA.differentiable one_ne_zero) w) ((hB.differentiable one_ne_zero) w)
  rw [hF, ContinuousAlternatingMap.apply_vecCons_add_right,
    ContinuousAlternatingMap.apply_vecCons_smul_right, hdαY, smul_eq_mul] at hcurl
  have hd : HasFDerivAt
      (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)] + κ w * (K ∘ u) w)
      (fderiv ℝ (fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)]) w +
        (κ w • fderiv ℝ (K ∘ u) w + (K ∘ u) w • fderiv ℝ κ w)) w :=
    ((hA.differentiable one_ne_zero) w).hasFDerivAt.add
      (hκ.hasFDerivAt.mul ((hKu.differentiable one_ne_zero) w).hasFDerivAt)
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hKs 1, Function.comp_apply]
  linarith

/-- **The one-form `θ = u^*α + κ K(u) dt` on the band.** Where `u` maps a neighbourhood of `w` into
`{a < ρ < b}`, on which the Hamiltonian is `h ∘ ρ`, the structures are of contact type and `X` is
the Hamiltonian vector field of `ρ`, the coefficients of `θ` are `-∂ₜ(ρ ∘ u)` and
`∂ₛ(ρ ∘ u) + κ (h(ρ ∘ u) - (ρ ∘ u) h'(ρ ∘ u))`. -/
private theorem apply_mfderiv_eq_of_band {a b : ℝ} (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hρ : ContMDiff I 𝓘(ℝ) 2 ρ) {w : ℂ} (hband : ∀ᶠ y in 𝓝 w, a < ρ (u y) ∧ ρ (u y) < b)
    (hF : ∀ w, a < ρ (u w) → mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + κ w • Y (u w))
    (hKh : ∀ x, a < ρ x → ρ x < b → K x = h (ρ x))
    (hYX : ∀ x, a < ρ x → ρ x < b → Y x = deriv h (ρ x) • X x)
    (hρJ : ∀ w x, a < ρ x → ρ x < b → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, a < ρ x → ρ x < b → α x ![X x] = -ρ x)
    (hdαX : ∀ x, a < ρ x → ρ x < b → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v) :
    α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)] = -fderiv ℝ (ρ ∘ u) w Complex.I ∧
      α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)] + κ w * (K ∘ u) w =
        fderiv ℝ (ρ ∘ u) w 1 +
          κ w * (h ((ρ ∘ u) w) - (ρ ∘ u) w * deriv h ((ρ ∘ u) w)) := by
  obtain ⟨-, ht, hs⟩ := eventually_fderiv_comp_of_mfderiv_eq_add_smul
    (c := fun y ↦ κ y * deriv h (ρ (u y))) (hu w)
    (hband.mono fun y hy ↦ by rw [hF y hy.1, hYX (u y) hy.1 hy.2, smul_smul])
    (hρ (u w)) (hband.mono fun y hy ↦ hρJ y (u y) hy.1 hy.2)
    (hband.mono fun y hy ↦ hαX (u y) hy.1 hy.2) (hband.mono fun y hy ↦ hdαX (u y) hy.1 hy.2)
  have ht' := ht.self_of_nhds
  have hs' := hs.self_of_nhds
  have hKw := hKh (u w) hband.self_of_nhds.1 hband.self_of_nhds.2
  simp only [Function.comp_apply] at ht' hs' ⊢
  refine ⟨by linarith, ?_⟩
  rw [hKw, hs']
  ring

/-- **The integrated maximum principle for Floer and continuation cylinders.** Let `u : ℂ → M` be
a `C²` map, periodic of period `I` (a map from the cylinder `ℝ × (ℝ ⧸ ℤ)`), solving the equation
`∂ₜu = J_w(u) ∂ₛu + κ(w) Y(u)` at the points it maps into `{ρ > a}`, for a `C¹` function `κ` on the
cylinder. Here `Y` is the Hamiltonian vector field of a `C¹` function `K` for the exact form `dα`,
`ι_Y dα = dK`, and `dα` tames every `J_w` on `{ρ > a}`. Suppose that on the band `{a < ρ < b}` the
structures `J_w` are of contact type, `dρ ∘ J_w = -α`, the vector field `X` satisfies `α(X) = -ρ`
and `ι_X dα = dρ`, and the Hamiltonian is a function of `ρ` there: `K = h ∘ ρ` and `Y = h'(ρ) X`
for a `C¹` function `h`. Suppose finally that at every `w` with `ρ(u w) > a`,
`∂ₛκ(w) K(u w) ≥ 0` and `(h(x) - x h'(x)) ∂ₛκ(w) ≤ 0` for every `x` in `(a, b)`. If `u` maps the
ends `|ℜ z| ≥ T` of the cylinder into `{ρ ≤ a}`, it maps the whole cylinder into `{ρ ≤ a}`.

With `κ` nondecreasing in `s`, the sign conditions hold when `K ≥ 0` on `{ρ > a}` and
`h(x) ≤ x h'(x)` on the band; this covers continuation cylinders between the Hamiltonians `κ K` at
the two ends. Beyond these signs, the
equation, `ι_Y dα = dK` and tameness, nothing is assumed about `K`, `Y` or `J_w` on `{ρ ≥ b}`:
the band is a wall which these cylinders cannot cross. This is Lemma 7.2 of Abouzaid and Seidel
for the one-form `κ dt` on the cylinder. -/
theorem comp_le_of_mfderiv_eq_add_smul_of_band_of_comp_le_cylinder_ends {a b T : ℝ} (hab : a < b)
    (hper : Function.Periodic u Complex.I) (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hα : IsSmoothForm I 1 α) (hρ : ContMDiff I 𝓘(ℝ) 2 ρ) (hK : ContMDiff I 𝓘(ℝ) 1 K)
    (hh : ContDiff ℝ 1 h) (hκ : ContDiff ℝ 1 κ)
    (hF : ∀ w, a < ρ (u w) → mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + κ w • Y (u w))
    (hdαY : ∀ x, a < ρ x → ∀ v, mextDeriv α x ![v, Y x] = -mvfderiv I K x v)
    (htame : ∀ w x, a < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hKh : ∀ x, a < ρ x → ρ x < b → K x = h (ρ x))
    (hYX : ∀ x, a < ρ x → ρ x < b → Y x = deriv h (ρ x) • X x)
    (hρJ : ∀ w x, a < ρ x → ρ x < b → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, a < ρ x → ρ x < b → α x ![X x] = -ρ x)
    (hdαX : ∀ x, a < ρ x → ρ x < b → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (hκK : ∀ w, a < ρ (u w) → 0 ≤ fderiv ℝ κ w 1 * K (u w))
    (hκh : ∀ w, a < ρ (u w) → ∀ x, a < x → x < b → (h x - x * deriv h x) * fderiv ℝ κ w 1 ≤ 0)
    (hends : ∀ z : ℂ, T ≤ |z.re| → ρ (u z) ≤ a) (z : ℂ) : ρ (u z) ≤ a := by
  have hu1 : ContMDiff 𝓘(ℝ, ℂ) I 1 u := hu.of_le one_le_two
  have hG : ContDiff ℝ 1 (ρ ∘ u) := contMDiff_iff_contDiff.mp ((hρ.of_le one_le_two).comp hu1)
  -- Apply the analytic core to the one-form `θ = u^*α + κ K(u) dt`, with coefficients
  -- `θₛ = α(∂ₛu)` and `θₜ = α(∂ₜu) + κ K(u)`; its curl is `dα(∂ₛu, J ∂ₛu) + ∂ₛκ K(u)`.
  refine TauCeti.le_of_curl_nonneg_of_le_cylinder_ends (G := ρ ∘ u)
    (θs := fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)])
    (θt := fun w ↦ α (u w) ![mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ)] + κ w * (K ∘ u) w)
    (Ψ := fun x ↦ h x - x * deriv h x) hG (hα.contDiff_apply_mfderiv hu _)
    ((hα.contDiff_apply_mfderiv hu _).add (hκ.mul (contMDiff_iff_contDiff.mp (hK.comp hu1))))
    hκ (hh.continuous.sub (continuous_id.mul (hh.continuous_deriv le_rfl)))
    (fun w ↦ by simp [hper w]) (hper.apply_mfderiv _) hab (fun w hw ↦ ?_)
    (fun w hw₁ hw₂ ↦ ?_) (fun w hw x hx₁ hx₂ ↦ hκh w hw x hx₁ hx₂) ⟨T, hends⟩ z
  · -- The curl of `θ` is the energy density, nonnegative where `dα` tames `J`, plus `∂ₛκ K(u)`.
    rw [fderiv_add_mul_comp_sub_fderiv_eq hα hu hK (hκ.differentiable one_ne_zero w) (hF w hw)
      (hdαY (u w) hw)]
    exact add_nonneg (htame w (u w) hw _) (hκK w hw)
  · exact apply_mfderiv_eq_of_band hu hρ
      ((hG.continuous.continuousAt.eventually (lt_mem_nhds hw₁)).and
        (hG.continuous.continuousAt.eventually (gt_mem_nhds hw₂))) hF hKh hYX hρJ hαX hdαX

/-- **The integrated maximum principle for Floer cylinders.** Let `u : ℂ → M` be a `C²` map,
periodic of period `I` (a map from the cylinder `ℝ × (ℝ ⧸ ℤ)`), solving the Floer equation
`∂ₜu = J_w(u) ∂ₛu + Y(u)` at the points it maps into `{ρ > a}`, where `Y` is the Hamiltonian vector
field of a `C¹` function `K` for the exact form `dα`, `ι_Y dα = dK`, and `dα` tames every `J_w` on
`{ρ > a}`. Suppose that on the band `{a < ρ < b}` the structures `J_w` are of contact type,
`dρ ∘ J_w = -α`, the vector field `X` satisfies `α(X) = -ρ` and `ι_X dα = dρ`, and the Hamiltonian
is a function of `ρ` there: `K = h ∘ ρ` and `Y = h'(ρ) X` for a `C¹` function `h`. If `u` maps the
ends `|ℜ z| ≥ T` of the cylinder into `{ρ ≤ a}`, it maps the whole cylinder into `{ρ ≤ a}`.

Beyond the Floer equation, `ι_Y dα = dK` and tameness, nothing is assumed about `K`, `Y` or `J_w`
on `{ρ ≥ b}`: the band is a wall which Floer cylinders with ends in `{ρ ≤ a}` cannot cross. This is
Lemma 7.2 of Abouzaid and Seidel for the closed one-form `dt` on the cylinder. -/
theorem comp_le_of_mfderiv_eq_add_of_comp_le_cylinder_ends {a b T : ℝ} (hab : a < b)
    (hper : Function.Periodic u Complex.I) (hu : ContMDiff 𝓘(ℝ, ℂ) I 2 u)
    (hα : IsSmoothForm I 1 α) (hρ : ContMDiff I 𝓘(ℝ) 2 ρ) (hK : ContMDiff I 𝓘(ℝ) 1 K)
    (hh : ContDiff ℝ 1 h)
    (hF : ∀ w, a < ρ (u w) → mfderiv 𝓘(ℝ, ℂ) I u w (Complex.I : ℂ) =
      J w (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ)) + Y (u w))
    (hdαY : ∀ x, a < ρ x → ∀ v, mextDeriv α x ![v, Y x] = -mvfderiv I K x v)
    (htame : ∀ w x, a < ρ x → ∀ v, 0 ≤ mextDeriv α x ![v, J w x v])
    (hKh : ∀ x, a < ρ x → ρ x < b → K x = h (ρ x))
    (hYX : ∀ x, a < ρ x → ρ x < b → Y x = deriv h (ρ x) • X x)
    (hρJ : ∀ w x, a < ρ x → ρ x < b → ∀ v, mvfderiv I ρ x (J w x v) = -α x ![v])
    (hαX : ∀ x, a < ρ x → ρ x < b → α x ![X x] = -ρ x)
    (hdαX : ∀ x, a < ρ x → ρ x < b → ∀ v, mextDeriv α x ![v, X x] = -mvfderiv I ρ x v)
    (hends : ∀ z : ℂ, T ≤ |z.re| → ρ (u z) ≤ a) (z : ℂ) : ρ (u z) ≤ a :=
  comp_le_of_mfderiv_eq_add_smul_of_band_of_comp_le_cylinder_ends (κ := fun _ ↦ 1) hab hper hu hα
    hρ hK hh contDiff_const (fun w hw ↦ by rw [hF w hw, one_smul]) hdαY htame hKh hYX hρJ hαX hdαX
    (fun _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp) hends z

end Integrated

end TauCeti.Pseudoholomorphic
