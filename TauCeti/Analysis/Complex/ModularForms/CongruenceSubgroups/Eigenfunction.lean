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
(`Subgroup.positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_smul`). A bounded invariant function
is square-integrable, since `Γ \ ℍ` has finite area
(`Subgroup.exists_Lp_ae_eq_of_forall_norm_le`).

So every nonconstant bounded `Γ`-invariant eigenfunction has eigenvalue at least `λ′₁(Γ)`
(`Subgroup.positiveSpectralBottom_le_of_laplacian_eq_smul`, stated with Mathlib's Laplacian on `ℂ`).
This is how a lower bound for `λ′₁(Γ)`, such as the bound `21/100` of Luo, Rudnick and Sarnak for
congruence subgroups, becomes a bound for the eigenvalues of classical Maass forms. Boundedness
cannot simply be dropped: the Eisenstein series `E(z, 3/2)` for `SL(2, ℤ)` is invariant,
nonconstant and satisfies `Δ E = -(3/4) E`, but it is not bounded.

## Main results

* `Subgroup.exists_Lp_ae_eq_of_forall_norm_le`: a bounded `Γ`-invariant function on `ℍ` is the lift
  of a class in `L²(Γ \ ℍ, μ_Γ)`.
* `Subgroup.exists_eq_const_of_hyperbolicLaplacian_eq_zero`: a harmonic function on `ℍ` of class
  `C²` that is the lift of a class in `L²(Γ \ ℍ, μ_Γ)` is constant.
* `Subgroup.positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_smul`: such a nonconstant function
  with `Δ g = λ g` has `λ′₁(Γ) ≤ λ`.
* `Subgroup.positiveSpectralBottom_le_of_laplacian_eq_smul`: **a nonconstant bounded `Γ`-invariant
  `C²` solution of `-y² (∂ₓ² + ∂ᵧ²) u = λ u` has `λ′₁(Γ) ≤ λ`.**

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

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-- **Bounded invariant functions are square-integrable on `Γ \ ℍ`.** For `Γ` of finite index, an
almost everywhere strongly measurable, bounded, `Γ`-invariant function `g` on `ℍ` is the lift of a
class `u` in `L²(Γ \ ℍ, μ_Γ)`: `u` takes the value `g z` at the orbit of almost every `z ∈ ℍ`. -/
theorem exists_Lp_ae_eq_of_forall_norm_le {g : ℍ → ℂ} (hg : AEStronglyMeasurable g)
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, g (γ • z) = g z) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    ∃ u : Lp ℂ 2 Γ.quotientVolume, ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z := by
  let f : orbitRel.Quotient Γ ℍ → ℂ := Quotient.lift g <| by
    rintro _ z ⟨γ, rfl⟩
    exact hinv γ γ.property z
  have hf : MemLp f 2 Γ.quotientVolume :=
    .of_bound (Γ.aestronglyMeasurable_of_comp_quotientMk hg) C <| .of_forall fun x ↦ by
      induction x using Quotient.inductionOn with | _ z => exact hC z
  exact ⟨hf.toLp f, Γ.quasiMeasurePreserving_quotientMk.ae hf.coeFn_toLp⟩

variable {Γ}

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

/-- **Square-integrable harmonic functions on `Γ \ ℍ` are constant.** For `Γ` of finite index, a
function `g` of class `C²` on `ℍ` with `Δ g = 0`, whose values agree almost everywhere with the
lift of a class in `L²(Γ \ ℍ, μ_Γ)`, is constant. -/
theorem exists_eq_const_of_hyperbolicLaplacian_eq_zero {g : ℍ → ℂ}
    (hg : ContDiffOn ℝ 2 (g ∘ ofComplex) upperHalfPlaneSet)
    (hL2 : ∃ u : Lp ℂ 2 Γ.quotientVolume, ∀ᵐ z : ℍ, u (Quotient.mk (orbitRel Γ ℍ) z) = g z)
    (hΔ : ∀ z, hyperbolicLaplacian g z = 0) : ∃ c : ℂ, ∀ z, g z = c := by
  obtain ⟨u, hu⟩ := hL2
  have hw : ∀ᵐ z : ℍ, (0 : Lp ℂ 2 Γ.quotientVolume) (Quotient.mk (orbitRel Γ ℍ) z) =
      hyperbolicLaplacian g z := by
    filter_upwards [Γ.quasiMeasurePreserving_quotientMk.ae (Lp.coeFn_zero ℂ 2 Γ.quotientVolume)]
      with z hz
    rw [hz, hΔ, Pi.zero_apply]
  obtain ⟨v, rfl, hv⟩ :=
    (LinearPMap.mem_graph_iff _).1 (Γ.mem_graph_friedrichsLaplacian_of_ae_eq hg hu hw)
  obtain ⟨c, hc⟩ := Γ.friedrichsLaplacian_eq_zero_iff.1 hv
  exact ⟨c, eq_of_ae_eq_const (continuous_of_contDiffOn_comp_ofComplex hg) hu hc⟩

/-- **Eigenvalues of square-integrable eigenfunctions bound the positive spectral bottom.** For `Γ`
of finite index, let `g` be a nonconstant function of class `C²` on `ℍ` with `Δ g = λ g` for a real
`λ`, whose values agree almost everywhere with the lift of a class in `L²(Γ \ ℍ, μ_Γ)`. Then
`λ′₁(Γ) ≤ λ`. -/
theorem positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_smul {g : ℍ → ℂ} {lam : ℝ}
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
  have hw : ∀ᵐ z : ℍ, ((lam : ℂ) • u) (Quotient.mk (orbitRel Γ ℍ) z) =
      hyperbolicLaplacian g z := by
    filter_upwards [hu, Γ.quasiMeasurePreserving_quotientMk.ae (Lp.coeFn_smul (lam : ℂ) u)]
      with z h1 h2
    rw [h2, Pi.smul_apply, h1, hΔ, smul_eq_mul]
  obtain ⟨v, rfl, hv⟩ :=
    (LinearPMap.mem_graph_iff _).1 (Γ.mem_graph_friedrichsLaplacian_of_ae_eq hg hu hw)
  refine Γ.positiveSpectralBottom_le_of_apply_eq_smul (fun h0 ↦ hne ?_) hlam hv
  -- The class is nonzero, since its lift is the nonconstant continuous function `g`.
  have hc := continuous_of_contDiffOn_comp_ofComplex hg
  have h0' : ∀ᵐ x ∂Γ.quotientVolume, (v : Lp ℂ 2 Γ.quotientVolume) x = 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 Γ.quotientVolume] with x hx
    rw [h0, hx, Pi.zero_apply]
  rw [eq_of_ae_eq_const hc hu h0' z₁, eq_of_ae_eq_const hc hu h0' z₂]

/-- **Nonconstant bounded eigenfunctions have eigenvalue at least `λ′₁(Γ)`.** For `Γ` of finite
index, let `u : ℂ → ℂ` be of class `C²` on the upper half-plane, invariant under the action of `Γ`
on `ℍ`, bounded and nonconstant on `ℍ`, with `-y² (∂ₓ² + ∂ᵧ²) u = λ u` on `ℍ` for a real `λ`,
where `∂ₓ² + ∂ᵧ²` is Mathlib's Laplacian on `ℂ`. Then `λ′₁(Γ) ≤ λ`.

In particular a lower bound for `λ′₁(Γ)` is a lower bound for the eigenvalue of every such
function. -/
theorem positiveSpectralBottom_le_of_laplacian_eq_smul {u : ℂ → ℂ} {lam : ℝ}
    (hu : ContDiffOn ℝ 2 u {z : ℂ | 0 < z.im})
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, u ((γ • z : ℍ) : ℂ) = u (z : ℂ))
    (hbdd : ∃ C : ℝ, ∀ z : ℍ, ‖u (z : ℂ)‖ ≤ C) (hnc : ∃ z w : ℍ, u (z : ℂ) ≠ u (w : ℂ))
    (heig : ∀ z : ℍ, -((z.im : ℂ) ^ 2) * Δ u (z : ℂ) = (lam : ℂ) * u (z : ℂ)) :
    Γ.positiveSpectralBottom ≤ lam := by
  -- On `ℍ`, the function `u ∘ coe` read through `ofComplex` is `u` itself.
  have heq : ((fun z : ℍ ↦ u z) ∘ ofComplex) =ᶠ[𝓟 upperHalfPlaneSet] u :=
    eventually_principal.2 fun w hw ↦ by simp [ofComplex_apply_of_im_pos hw]
  have hg : ContDiffOn ℝ 2 ((fun z : ℍ ↦ u z) ∘ ofComplex) upperHalfPlaneSet :=
    hu.congr fun w hw ↦ eventually_principal.1 heq w hw
  obtain ⟨C, hC⟩ := hbdd
  refine positiveSpectralBottom_le_of_hyperbolicLaplacian_eq_smul hg
    (Γ.exists_Lp_ae_eq_of_forall_norm_le
      (continuous_of_contDiffOn_comp_ofComplex hg).aestronglyMeasurable hinv hC) hnc fun z ↦ ?_
  have hnhds : ((fun z : ℍ ↦ u z) ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] u := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    exact eventually_principal.1 heq w hw
  rw [hyperbolicLaplacian_apply, (InnerProductSpace.laplacian_congr_nhds hnhds).self_of_nhds,
    heig z]

end Subgroup
