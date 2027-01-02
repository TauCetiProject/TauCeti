/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.PositiveSpectralBottom
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.EssentialSelfAdjoint

/-!
# Classical eigenfunctions of the hyperbolic Laplacian on `Γ \ ℍ`

Let `Γ ≤ SL(2, ℤ)` have finite index, for instance a congruence subgroup. A classical Maass
eigenfunction is a `Γ`-invariant function `u` of class `C²` on `ℍ` with
`-y² (∂ₓ² + ∂ᵧ²) u = λ u` at every point. This file connects such functions with the
self-adjoint hyperbolic Laplacian `Δ = Subgroup.friedrichsLaplacian Γ` on `L²(Γ \ ℍ, μ_Γ)` and its
positive spectral bottom `λ′₁(Γ) = Subgroup.positiveSpectralBottom Γ`.

A square-integrable eigenfunction is an eigenvector of `Δ`, because the domain of `Δ` is the maximal
domain (`Subgroup.mem_graph_friedrichsLaplacian_of_ae_eq`). Since the kernel of `Δ` consists of the
constants, a square-integrable harmonic function on `Γ \ ℍ` of class `C²` is constant
(`Subgroup.exists_eq_const_of_hyperbolicLaplacian_eq_zero`). For `λ ≠ 0` the eigenvector is
orthogonal to the constants, that is, it has mean zero, so `λ′₁(Γ) ≤ λ`
(`Subgroup.positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_mul`). A bounded, almost everywhere
strongly measurable, `Γ`-invariant function is square-integrable, since `Γ \ ℍ` has finite area
(`Subgroup.exists_Lp_ae_eq_of_ae_norm_le`).

So every nonconstant bounded `Γ`-invariant eigenfunction has eigenvalue at least `λ′₁(Γ)`
(`Subgroup.positiveSpectralBottom_le_of_neg_im_sq_mul_laplacian_eq_mul`, stated with Mathlib's
Laplacian on `ℂ`). This is how a lower bound for `λ′₁(Γ)`, such as the bound `21/100` of Luo,
Rudnick and Sarnak for congruence subgroups, becomes a bound for the eigenvalues of classical Maass
forms. Boundedness cannot simply be dropped: the Eisenstein series `E(z, 3/2)` for `SL(2, ℤ)` is
invariant, nonconstant and satisfies `Δ E = -(3/4) E`, but it is not bounded.

## Main results

* `Subgroup.exists_eq_const_of_hyperbolicLaplacian_eq_zero`: a harmonic function on `ℍ` of class
  `C²` that is the lift of a class in `L²(Γ \ ℍ, μ_Γ)` is constant.
* `Subgroup.positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_mul`: such a nonconstant function
  with `Δ g = λ g` has `λ′₁(Γ) ≤ λ`.
* `Subgroup.positiveSpectralBottom_le_of_neg_im_sq_mul_laplacian_eq_mul`: **a nonconstant bounded
  `Γ`-invariant `C²` solution of `-y² (∂ₓ² + ∂ᵧ²) u = λ u` has `λ′₁(Γ) ≤ λ`.**

## References

* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401, Theorem 1.1.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §4.1.
-/

public section

open MeasureTheory MulAction Filter Topology TauCeti.UpperHalfPlane
open UpperHalfPlane hiding I
open scoped MatrixGroups InnerProductSpace Laplacian

namespace Subgroup

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

omit [Γ.FiniteIndex] in
/-- A continuous function on `ℍ` whose values agree almost everywhere with the lift of a class `u`
that is almost everywhere equal to `c` is the constant `c`. -/
private theorem eq_of_ae_eq_const {u : Lp ℂ 2 Γ.quotientVolume} {g : ℍ → ℂ} (hg : Continuous g)
    (hu : ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z) {c : ℂ}
    (hc : ∀ᵐ x ∂Γ.quotientVolume, u x = c) (z : ℍ) : g z = c := by
  have hae : g =ᵐ[volume] fun _ ↦ c := by
    filter_upwards [hu, Γ.quasiMeasurePreserving_quotientMk.ae hc] with z h1 h2
    rw [← h1, h2]
  exact congrFun ((hg.ae_eq_iff_eq volume continuous_const).1 hae) z

/-- A square-integrable classical eigenfunction is an eigenvector of the hyperbolic Laplacian of
`Γ \ ℍ`: if the lift of `u` is a `C²` function `g` with `Δ g = λ g`, then `u` lies in the domain of
`Δ` and `Δ u = λ u`. -/
private theorem exists_friedrichsLaplacian_eq_smul {u : Lp ℂ 2 Γ.quotientVolume} {g : ℍ → ℂ}
    {lam : ℂ} (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet)
    (hu : ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z)
    (hΔ : ∀ z, hyperbolicLaplacian g z = lam * g z) :
    ∃ v : Γ.friedrichsLaplacian.domain, (v : Lp ℂ 2 Γ.quotientVolume) = u ∧
      Γ.friedrichsLaplacian v = lam • (v : Lp ℂ 2 Γ.quotientVolume) := by
  have hw : ∀ᵐ z : ℍ, (lam • u) (Quotient.mk (orbitRel Γ ℍ) z) = hyperbolicLaplacian g z := by
    filter_upwards [hu, Γ.quasiMeasurePreserving_quotientMk.ae (Lp.coeFn_smul lam u)] with z h1 h2
    rw [h2, Pi.smul_apply, h1, hΔ, smul_eq_mul]
  obtain ⟨v, rfl, hv⟩ :=
    (LinearPMap.mem_graph_iff _).1 (Γ.mem_graph_friedrichsLaplacian_of_ae_eq hg hu hw)
  exact ⟨v, rfl, hv⟩

/-- **Square-integrable harmonic functions on `Γ \ ℍ` are constant.** For `Γ` of finite index, a
function `g` of class `C²` on `ℍ` with `Δ g = 0`, whose values agree almost everywhere with the
lift of a class in `L²(Γ \ ℍ, μ_Γ)`, is constant. -/
theorem exists_eq_const_of_hyperbolicLaplacian_eq_zero {g : ℍ → ℂ}
    (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet)
    (hL2 : ∃ u : Lp ℂ 2 Γ.quotientVolume, ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z)
    (hΔ : ∀ z, hyperbolicLaplacian g z = 0) : ∃ c : ℂ, ∀ z, g z = c := by
  obtain ⟨u, hu⟩ := hL2
  obtain ⟨v, rfl, hv⟩ := exists_friedrichsLaplacian_eq_smul (lam := 0) hg hu (by simpa using hΔ)
  obtain ⟨c, hc⟩ := Γ.friedrichsLaplacian_eq_zero_iff.1 (by rw [hv, zero_smul])
  exact ⟨c, eq_of_ae_eq_const (continuous_of_contDiffOn_comp_ofComplex hg) hu hc⟩

/-- **Eigenvalues of square-integrable eigenfunctions bound the positive spectral bottom.** For `Γ`
of finite index, let `g` be a nonconstant function of class `C²` on `ℍ` with `Δ g = λ g` for a real
`λ`, whose values agree almost everywhere with the lift of a class in `L²(Γ \ ℍ, μ_Γ)`. Then
`λ′₁(Γ) ≤ λ`. -/
theorem positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_mul {g : ℍ → ℂ} {lam : ℝ}
    (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet)
    (hL2 : ∃ u : Lp ℂ 2 Γ.quotientVolume, ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z)
    (hnc : ∃ z w, g z ≠ g w) (hΔ : ∀ z, hyperbolicLaplacian g z = lam * g z) :
    Γ.positiveSpectralBottom ≤ lam := by
  obtain ⟨z₁, z₂, hne⟩ := hnc
  rcases eq_or_ne lam 0 with rfl | hlam
  · -- A harmonic `g` is constant.
    obtain ⟨c, hc⟩ := exists_eq_const_of_hyperbolicLaplacian_eq_zero hg hL2 (by simpa using hΔ)
    exact absurd ((hc z₁).trans (hc z₂).symm) hne
  obtain ⟨u, hu⟩ := hL2
  obtain ⟨v, rfl, hv⟩ := exists_friedrichsLaplacian_eq_smul hg hu hΔ
  refine Γ.positiveSpectralBottom_le_of_apply_eq_smul (fun h0 ↦ hne ?_) hlam hv
  -- The class is nonzero, since its lift is the nonconstant continuous function `g`.
  have hc := continuous_of_contDiffOn_comp_ofComplex hg
  have h0' := Lp.eq_zero_iff_ae_eq_zero.1 h0
  rw [eq_of_ae_eq_const hc hu h0' z₁, eq_of_ae_eq_const hc hu h0' z₂]

/-- **Nonconstant bounded eigenfunctions have eigenvalue at least `λ′₁(Γ)`.** For `Γ` of finite
index, let `u : ℂ → ℂ` be of class `C²` on the upper half-plane, invariant under the action of `Γ`
on `ℍ`, bounded and nonconstant on `ℍ`, with `-y² (∂ₓ² + ∂ᵧ²) u = λ u` on `ℍ` for a real `λ`,
where `∂ₓ² + ∂ᵧ²` is Mathlib's Laplacian on `ℂ`. Then `λ′₁(Γ) ≤ λ`.

In particular a lower bound for `λ′₁(Γ)` is a lower bound for the eigenvalue of every such
function. -/
theorem positiveSpectralBottom_le_of_neg_im_sq_mul_laplacian_eq_mul {u : ℂ → ℂ} {lam : ℝ}
    (hu : ContDiffOn ℝ 2 u {z : ℂ | 0 < z.im})
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, u ((γ • z : ℍ) : ℂ) = u (z : ℂ))
    (hbdd : ∃ C : ℝ, ∀ z : ℍ, ‖u (z : ℂ)‖ ≤ C) (hnc : ∃ z w : ℍ, u (z : ℂ) ≠ u (w : ℂ))
    (heig : ∀ z : ℍ, -((z.im : ℂ) ^ 2) * Δ u (z : ℂ) = (lam : ℂ) * u (z : ℂ)) :
    Γ.positiveSpectralBottom ≤ lam := by
  -- Near each point of `ℍ`, the function `u ∘ coe` read through `ofComplex` is `u` itself.
  have hnhds (w : ℂ) (hw : 0 < w.im) : ((fun z : ℍ ↦ u z) ∘ ofComplex) =ᶠ[𝓝 w] u :=
    (eventuallyEq_coe_comp_ofComplex hw).fun_comp u
  have hg : ContDiffOn ℝ 2 ((fun z : ℍ ↦ u z) ∘ ofComplex) upperHalfPlaneSet :=
    hu.congr fun w hw ↦ (hnhds w hw).eq_of_nhds
  obtain ⟨C, hC⟩ := hbdd
  refine positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_mul hg
    (Γ.exists_Lp_ae_eq_of_ae_norm_le
      (continuous_of_contDiffOn_comp_ofComplex hg).aestronglyMeasurable hinv (.of_forall hC))
    hnc fun z ↦ ?_
  rw [hyperbolicLaplacian_apply,
    (InnerProductSpace.laplacian_congr_nhds (hnhds z z.im_pos)).self_of_nhds, heig z]

end Subgroup
