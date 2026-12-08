/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Charts given by a family of pseudoholomorphic discs

Let `J : V → (V →L[ℝ] V)` be an almost complex structure on a real normed space `V`, written in
coordinates, and let `N` be a complex normed space. A map `Φ : ℂ × N → V` is a family of
`J`-holomorphic discs when every slice `z ↦ Φ (z, w)` solves the Cauchy–Riemann equation
`∂ₛu + J(u) ∂ₜu = 0`. In the local theory of pseudoholomorphic curves in an almost complex
four-manifold (McDuff–Salamon, Appendix E.6, the block normalization of E.6.2), such a family is
built from the discs `u_x` with centre `u_x(0) = x`, for `x` running over a complex complement `N`
of a complex tangent line `ℂ ξ₀`, and with fixed first jet `∂ₛu_x(0) = ξ₀`. The family
`Φ (z, x) = u_x(z)` is then inverted, and in the coordinates `Ψ = Φ⁻¹` the structure `J` becomes
block upper triangular:

`Ψ_* J = [[i, J₃], [0, J₄]]`,  `J₃(0) = 0`,  `J₄(0) = i`.

This file proves the statements about the coordinates `Ψ` that only use that the slices of `Φ`
are `J`-holomorphic, together with the centres and the first jet at the base point. The discs
themselves, and the regularity of `Φ`, are inputs.

* **The derivative at a centre.** If `J(Φ p)² = -1` and the slice through `p` solves the
  Cauchy–Riemann equation at `p`, the derivative of `Φ` at `p` is complex linear on the first
  factor: `DΦ (i ζ, 0) = J(Φ p) DΦ (ζ, 0)` (`TauCeti.fderiv_apply_I_mul_mk_zero`). When `V` is a
  complex space and `J(Φ p)` is multiplication by `i`, this is the formula
  `DΦ (ζ, w) = ζ ξ₀ + DΦ (0, w)` with `ξ₀ = ∂ₛΦ(p)` (`TauCeti.fderiv_apply_eq_smul_add`); for
  centres `Φ (0, x) = x` the second term is `x` itself.
* **The chart.** When the tangent line of the central disc and the derivative of the centre map
  are complementary, `Φ` restricts to a partial homeomorphism around the base point which is
  `C^ℓ` with `C^ℓ` inverse (`TauCeti.exists_discFamilyChart`).

The remaining statements hold for every partial homeomorphism `e` with `⇑e = Φ`, so a consumer may
shrink the chart freely. The structure `J` read in the chart is
`e.pullbackEnd J p = DΨ ∘ J(Φ p) ∘ DΦ`.

* **The block form.** At every point of the source whose slice is `J`-holomorphic, the structure
  read in the chart is multiplication by `i` on the horizontal vectors `(ζ, 0)`
  (`OpenPartialHomeomorph.pullbackEnd_apply_mk_zero`), so it is
  `(ζ, w) ↦ (i ζ + J₃ w, J₄ w)` (`OpenPartialHomeomorph.pullbackEnd_apply_mk`), and its normal
  block `J₄ w = (e.pullbackEnd J p (0, w)).2` is an almost complex structure on `N`
  (`OpenPartialHomeomorph.snd_pullbackEnd_apply_zero_snd_pullbackEnd_apply_zero`).
* **The base point.** If the derivative of the centre map is complex linear for `J(Φ p₀)`, the
  structure read in the chart at `p₀` is multiplication by `i`
  (`OpenPartialHomeomorph.pullbackEnd_eq_I_smul`): `J₃(p₀) = 0` and `J₄(p₀) = i`. The derivative
  of the inverse sends the complex tangent line of the central disc onto the horizontal line,
  `DΨ (DΦ (ζ, 0)) = (ζ, 0)` (`OpenPartialHomeomorph.fderiv_symm_apply_fderiv_apply_mk_zero`).
* **The normal component of a curve.** For a `J`-holomorphic map `v`, the normal component `b`
  of `Ψ ∘ v = (a, b)` solves the Cauchy–Riemann equation `∂ₛb + J₄(a, b) ∂ₜb = 0`, in which the
  horizontal component `a` enters only through the coefficient
  (`OpenPartialHomeomorph.fderiv_snd_symm_comp_add_snd_pullbackEnd_eq_zero`). This decoupling is
  what the block normalization is for: a second branch through the same point, written in these
  coordinates, has a normal component that solves a linear Cauchy–Riemann equation of its own.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.6 (Lemma E.6.2 and its proof).
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. (2) 141 (1995), 35–85.
-/

public noncomputable section

open Complex Set Function Filter
open scoped ContDiff Topology

namespace TauCeti

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup N]
  [NormedSpace ℂ N] {J : V → V →L[ℝ] V} {Φ : ℂ × N → V} {p : ℂ × N}

/-- **A family of discs is complex linear along its discs.** Let `J(Φ p)² = -1`, and let the
slice `z ↦ Φ (z, p.2)` through `p` solve the Cauchy–Riemann equation `∂ₛu + J(u) ∂ₜu = 0` at
`p.1`. Then the derivative of `Φ` at `p` intertwines multiplication by `i` on the first factor
with `J(Φ p)`. -/
theorem fderiv_apply_I_mul_mk_zero (hsq : ∀ v, J (Φ p) (J (Φ p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 1 +
      J (Φ p) (fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 I) = 0) (ζ : ℂ) :
    fderiv ℝ Φ p (I * ζ, 0) = J (Φ p) (fderiv ℝ Φ p (ζ, 0)) := by
  -- Where `Φ` is not differentiable both sides vanish.
  by_cases hΦ : DifferentiableAt ℝ Φ p
  swap
  · simp [fderiv_zero_of_not_differentiableAt hΦ]
  have hd : DifferentiableAt ℝ Φ (p.1, p.2) := hΦ
  have h := (LinearMap.forall_apply_I_mul_eq_iff
    (fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 : ℂ →ₗ[ℝ] V) (A := (J (Φ p) : V →ₗ[ℝ] V)) hsq).2 hCR ζ
  simpa [fderiv_slice_left hd] using h

/-- **The derivative of a family of discs at a centre.** Let `V` be a complex normed space and let
the slice of `Φ` through `p` solve the Cauchy–Riemann equation at `p.1` for a structure that is
multiplication by `i` at `Φ p`. Then `DΦ (ζ, w) = ζ ξ₀ + DΦ (0, w)` with `ξ₀ = DΦ (1, 0)`, which
is the first jet `∂ₛΦ(p)` of the slice when `Φ` is differentiable at `p`. For centres
`Φ (p.1, x) = x` the second term is `x`, and the derivative is `(ζ, x) ↦ ζ ξ₀ + x`. -/
theorem fderiv_apply_eq_smul_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {J : V → V →L[ℝ] V} {Φ : ℂ × N → V} (hJ : ∀ v, J (Φ p) v = I • v)
    (hCR : fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 1 +
      J (Φ p) (fderiv ℝ (fun z ↦ Φ (z, p.2)) p.1 I) = 0) (ζ : ℂ) (w : N) :
    fderiv ℝ Φ p (ζ, w) = ζ • fderiv ℝ Φ p (1, 0) + fderiv ℝ Φ p (0, w) := by
  have hI := fderiv_apply_I_mul_mk_zero (fun v ↦ by simp [hJ, smul_smul]) hCR 1
  rw [mul_one, hJ] at hI
  -- Split `(ζ, w)` into its real, imaginary and normal parts.
  have hsplit : ((ζ, w) : ℂ × N) = ζ.re • ((1 : ℂ), (0 : N)) + ζ.im • (I, 0) + (0, w) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, map_smul, hI]
  conv_rhs => rw [← Complex.re_add_im ζ, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- **Charts given by a family of discs.** Let `Φ` be `C^ℓ` on an open set `S ∋ p₀`, with
`1 ≤ ℓ`, let the centre map `w ↦ Φ (p₀.1, w)` have derivative `W` at `p₀.2`, and let the tangent
map `(ζ, w) ↦ Dₛ ζ + W w` be bijective, where `Dₛ` is the derivative at `p₀.1` of the disc
`z ↦ Φ (z, p₀.2)`: the tangent line of the central disc is complementary to the image of `W`.
Then `Φ` restricts to a partial homeomorphism around `p₀` with source in `S`, which is `C^ℓ` with
`C^ℓ` inverse. -/
theorem exists_discFamilyChart [CompleteSpace V] [CompleteSpace N] {S : Set (ℂ × N)}
    {p₀ : ℂ × N} {ℓ : ℕ∞ω} (hS : IsOpen S) (hp₀ : p₀ ∈ S) (hℓ : 1 ≤ ℓ) (hΦ : ContDiffOn ℝ ℓ Φ S)
    {W : N →L[ℝ] V} (hW : HasFDerivAt (fun w ↦ Φ (p₀.1, w)) W p₀.2)
    (hbij : Bijective ((fderiv ℝ (fun z ↦ Φ (z, p₀.2)) p₀.1).coprod W)) :
    ∃ e : OpenPartialHomeomorph (ℂ × N) V, ⇑e = Φ ∧ p₀ ∈ e.source ∧ e.source ⊆ S ∧
      ContDiffOn ℝ ℓ e e.source ∧ ContDiffOn ℝ ℓ e.symm e.target := by
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; exact absurd hℓ (by simp)
  have hd : DifferentiableAt ℝ Φ (p₀.1, p₀.2) :=
    (hΦ.differentiableOn hℓ0).differentiableAt (hS.mem_nhds hp₀)
  -- The derivative of `Φ` at `p₀` is the tangent map of the disc family.
  have hD : fderiv ℝ Φ p₀ = (fderiv ℝ (fun z ↦ Φ (z, p₀.2)) p₀.1).coprod W := by
    refine ContinuousLinearMap.ext fun q ↦ ?_
    rw [ContinuousLinearMap.coprod_apply, ← hW.fderiv]
    exact fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hd q
  obtain ⟨e, he, hp, hsub, hsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ hS hp₀ hℓ
    (e := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2))
    (by rw [ContinuousLinearEquiv.coe_ofBijective, hD])
  exact ⟨e, he, hp, hsub, he ▸ hΦ.mono hsub, hsymm⟩

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {V N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup N]
  [NormedSpace ℂ N] {J : V → V →L[ℝ] V} {e : OpenPartialHomeomorph (ℂ × N) V} {p : ℂ × N}

/-- **The structure read in a disc-family chart is standard on horizontal vectors.** At a point
`p` of the source of a chart `e` whose slice `z ↦ e (z, p.2)` solves the Cauchy–Riemann equation
at `p.1`, with `J(e p)² = -1`, the structure `e.pullbackEnd J p` read in the chart sends `(ζ, 0)`
to `(i ζ, 0)`. -/
theorem pullbackEnd_apply_mk_zero (hp : p ∈ e.source) (he : DifferentiableAt ℝ e p)
    (hs : DifferentiableAt ℝ e.symm (e p)) (hsq : ∀ v, J (e p) (J (e p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p.2)) p.1 1 +
      J (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 I) = 0) (ζ : ℂ) :
    e.pullbackEnd J p (ζ, 0) = (I * ζ, 0) := by
  rw [pullbackEnd_apply, ← fderiv_apply_I_mul_mk_zero hsq hCR,
    e.fderiv_symm_apply_fderiv_apply_of_mem_source hp he hs]

/-- **The block form of the structure read in a disc-family chart.** Under the hypotheses of
`OpenPartialHomeomorph.pullbackEnd_apply_mk_zero`, the structure read in the chart at `p` is
block upper triangular, `(ζ, w) ↦ (i ζ + J₃ w, J₄ w)` with `J₃ w = (e.pullbackEnd J p (0, w)).1`
and `J₄ w = (e.pullbackEnd J p (0, w)).2`. -/
theorem pullbackEnd_apply_mk (hp : p ∈ e.source) (he : DifferentiableAt ℝ e p)
    (hs : DifferentiableAt ℝ e.symm (e p)) (hsq : ∀ v, J (e p) (J (e p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p.2)) p.1 1 +
      J (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 I) = 0) (ζ : ℂ) (w : N) :
    e.pullbackEnd J p (ζ, w) =
      (I * ζ + (e.pullbackEnd J p (0, w)).1, (e.pullbackEnd J p (0, w)).2) := by
  have hζw : ((ζ, w) : ℂ × N) = (ζ, 0) + (0, w) := by simp
  rw [hζw, map_add, pullbackEnd_apply_mk_zero hp he hs hsq hCR, Prod.mk_add_mk, zero_add]

/-- **The normal block is an almost complex structure.** Under the hypotheses of
`OpenPartialHomeomorph.pullbackEnd_apply_mk_zero`, the normal block
`J₄ w = (e.pullbackEnd J p (0, w)).2` of the structure read in the chart squares to `-1`. -/
theorem snd_pullbackEnd_apply_zero_snd_pullbackEnd_apply_zero (hp : p ∈ e.source)
    (he : DifferentiableAt ℝ e p) (hs : DifferentiableAt ℝ e.symm (e p))
    (hsq : ∀ v, J (e p) (J (e p) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p.2)) p.1 1 +
      J (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 I) = 0) (w : N) :
    (e.pullbackEnd J p (0, (e.pullbackEnd J p (0, w)).2)).2 = -w := by
  have h := congrArg Prod.snd (e.pullbackEnd_apply_pullbackEnd_apply hp he hs hsq (0, w))
  rwa [pullbackEnd_apply_mk hp he hs hsq hCR] at h

/-- **The structure read in a disc-family chart at its base point.** Let `p₀` lie in the source
of a chart `e` whose slice `z ↦ e (z, p₀.2)` solves the Cauchy–Riemann equation at `p₀.1`, with
`J(e p₀)² = -1`, and let the centre map `w ↦ e (p₀.1, w)` have a derivative `W` that is complex
linear for `J(e p₀)`. Then the structure read in the chart at `p₀` is multiplication by `i`: in
the block form `(ζ, w) ↦ (i ζ + J₃ w, J₄ w)`, `J₃(p₀) = 0` and `J₄(p₀) = i`. -/
theorem pullbackEnd_eq_I_smul {p₀ : ℂ × N} (hp₀ : p₀ ∈ e.source)
    (he : DifferentiableAt ℝ e p₀) (hs : DifferentiableAt ℝ e.symm (e p₀))
    (hsq : ∀ v, J (e p₀) (J (e p₀) v) = -v)
    (hCR : fderiv ℝ (fun z ↦ e (z, p₀.2)) p₀.1 1 +
      J (e p₀) (fderiv ℝ (fun z ↦ e (z, p₀.2)) p₀.1 I) = 0)
    {W : N →L[ℝ] V} (hW : HasFDerivAt (fun w ↦ e (p₀.1, w)) W p₀.2)
    (hWJ : ∀ w, J (e p₀) (W w) = W (I • w)) :
    e.pullbackEnd J p₀ = I • ContinuousLinearMap.id ℝ (ℂ × N) := by
  have hd : DifferentiableAt ℝ e (p₀.1, p₀.2) := he
  -- On vertical vectors the derivative of `e` is `W`, which is complex linear.
  have hvert (w : N) : e.pullbackEnd J p₀ (0, w) = (0, I • w) := by
    have hw : fderiv ℝ e p₀ (0, w) = W w := by
      simpa [fderiv_slice_right hd] using congrArg (· w) hW.fderiv
    have hIw : fderiv ℝ e p₀ (0, I • w) = W (I • w) := by
      simpa [fderiv_slice_right hd] using congrArg (· (I • w)) hW.fderiv
    rw [pullbackEnd_apply, hw, hWJ, ← hIw,
      e.fderiv_symm_apply_fderiv_apply_of_mem_source hp₀ he hs]
  refine ContinuousLinearMap.ext fun q ↦ ?_
  rw [pullbackEnd_apply_mk hp₀ he hs hsq hCR, hvert]
  ext <;> simp

/-- **The inverse chart flattens the tangent line of the central disc.** At a point `p` of the
source where the disc `z ↦ e (z, p.2)` is differentiable, the derivative of the inverse chart
sends the derivative `Dₛ ζ` of the disc back to the horizontal vector `(ζ, 0)`. When that disc is
`J`-holomorphic at `p.1` and `J(e p)² = -1`, its tangent vectors `Dₛ ζ` form the complex line
`ℂ ξ₀` spanned by its first jet `ξ₀ = Dₛ 1` (`TauCeti.fderiv_apply_I_mul_mk_zero`), so `DΨ` maps
this complex line onto `ℂ × {0}`. -/
theorem fderiv_symm_apply_fderiv_apply_mk_zero (hp : p ∈ e.source)
    (hu : DifferentiableAt ℝ (fun z ↦ e (z, p.2)) p.1) (hs : DifferentiableAt ℝ e.symm (e p))
    (ζ : ℂ) : fderiv ℝ e.symm (e p) (fderiv ℝ (fun z ↦ e (z, p.2)) p.1 ζ) = (ζ, 0) := by
  have hs' : DifferentiableAt ℝ e.symm (e (p.1, p.2)) := hs
  -- The inverse chart undoes the disc near `p.1`, so its derivative undoes the disc's.
  have hloc : (fun z ↦ e.symm (e (z, p.2))) =ᶠ[𝓝 p.1] fun z ↦ (z, p.2) := by
    have hmem : ∀ᶠ z in 𝓝 p.1, (z, p.2) ∈ e.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hp)
    exact hmem.mono fun z hz ↦ e.left_inv hz
  have h := ((hs'.hasFDerivAt.comp p.1 hu.hasFDerivAt).congr_of_eventuallyEq hloc.symm).unique
    (hasFDerivAt_prodMk_left p.1 p.2)
  simpa using congrArg (· ζ) h

/-- **The normal component of a curve solves its own Cauchy–Riemann equation.** Let `v : ℂ → V`
solve the Cauchy–Riemann equation `∂ₛv + J(v) ∂ₜv = 0` at `ζ`, with `v ζ` in the target of a
chart `e`, and let the slice of `e` through `q = e.symm (v ζ)` solve it at `q.1`, with
`J(v ζ)² = -1`. Then the normal component `b = (e.symm ∘ v).2` of the curve read in the chart
solves `∂ₛb + J₄(q) ∂ₜb = 0`, where `J₄(q) w = (e.pullbackEnd J q (0, w)).2` is the normal block
of the structure read in the chart. -/
theorem fderiv_snd_symm_comp_add_snd_pullbackEnd_eq_zero {v : ℂ → V} {ζ : ℂ}
    (ht : v ζ ∈ e.target) (hv : DifferentiableAt ℝ v ζ)
    (he : DifferentiableAt ℝ e (e.symm (v ζ))) (hs : DifferentiableAt ℝ e.symm (v ζ))
    (hsq : ∀ u, J (v ζ) (J (v ζ) u) = -u)
    (hvCR : fderiv ℝ v ζ 1 + J (v ζ) (fderiv ℝ v ζ I) = 0)
    (hCR : fderiv ℝ (fun z ↦ e (z, (e.symm (v ζ)).2)) (e.symm (v ζ)).1 1 +
      J (v ζ) (fderiv ℝ (fun z ↦ e (z, (e.symm (v ζ)).2)) (e.symm (v ζ)).1 I) = 0) :
    fderiv ℝ (fun z ↦ (e.symm (v z)).2) ζ 1 +
      (e.pullbackEnd J (e.symm (v ζ)) (0, fderiv ℝ (fun z ↦ (e.symm (v z)).2) ζ I)).2 = 0 := by
  have hq := e.map_target ht
  have heq : e (e.symm (v ζ)) = v ζ := e.right_inv ht
  have hs' : DifferentiableAt ℝ e.symm (e (e.symm (v ζ))) := by rwa [heq]
  -- The curve read in the chart solves the Cauchy–Riemann equation of the structure read there.
  have h := congrArg Prod.snd (e.fderiv_symm_comp_add_pullbackEnd_eq_zero ht hv he hs hvCR)
  -- Its normal component is the second component of the curve.
  have hsnd (x : ℂ) : fderiv ℝ (fun z ↦ (e.symm (v z)).2) ζ x =
      (fderiv ℝ (fun z ↦ e.symm (v z)) ζ x).2 := by
    have hd : DifferentiableAt ℝ (fun z ↦ e.symm (v z)) ζ := hs.comp ζ hv
    simp [fderiv.snd hd]
  rw [Prod.snd_add, pullbackEnd_apply_mk hq he hs' (by rwa [heq]) (by rwa [heq])] at h
  rwa [hsnd, hsnd]

end OpenPartialHomeomorph
