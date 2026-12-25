/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Cover
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.Compact
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Topology.UniformSpace.Equicontinuity.Prod

/-!
# Generic regularity of conformal Floer solutions near a compact set

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` a connected open set
with a conformal weight `ρ` of bounded geometry, such as the pair of pants `ℂ ∖ {0, 1}` with its
cylindrical weight, `(J, K_s, K_t)` Floer data and `w` a reference map on `U`. When `w` itself
solves the Floer equation of `(J, K_s, K_t)` almost everywhere, the weak Floer solutions near `w`
are the zeros of the conformal Floer section `S` around `w`
(`TauCeti.SymplecticForm.floerConformalSection`) on `W^{1,p}_0(U, V)`, `2 < p < ∞`, and the
derivative of `S` at a zero `x = (ξ, ξ_s, ξ_t)` is the linearized Floer operator `D_u` along
`u = w + ξ` (`hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator`, in the namespace
`TauCeti.SymplecticForm`).
Transversality perturbs `K_s` by finitely many Hamiltonian variations `δK₁, …, δK_N` with weights
`c ∈ ℝᴺ`; for such `w` the weak solutions of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` near `w`
are the zeros at `c` of the perturbed conformal Floer section
(`TauCeti.SymplecticForm.perturbedFloerConformalSection`,
`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_zero_iff`). The theorems below do not
assume that `w` solves the Floer equation: for a general `w` they concern the zeros of these
sections, which at `c = 0` are the solutions of `F(w + ξ) = F(w)`. Below, the solutions and
perturbed solutions are these zeros; they are Floer solutions when `F(J, K_s, K_t)(w) = 0`.

This file proves generic regularity for a compact set `Z` of solutions at which the operator
`D_u` is Fredholm of index at most `0` or at most `1`, together with the hypotheses under which
Hamiltonian variations detect its cokernel. Then there are finitely many smooth variations `δKᵢ`
of compact support in any prescribed neighbourhood of the graphs of these solutions over a
nonempty open subset of `U`, and a neighbourhood `U'` of `Z × {0}` in the increments and weights,
such that for all weights `c` in a residual, hence dense, subset of `ℝᴺ` every perturbed solution
`(x, c) ∈ U'` is regular: the linearized operator of the perturbed data at `x` is onto. For index
at most `0`, as for the rigid pairs of pants counted by the pair-of-pants product, it is then
bijective, and for each such `c` there are only finitely many perturbed solutions `x` with
`(x, c) ∈ U'`
(`exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerConformalSection`, in the
namespace `TauCeti.SymplecticForm`). For index at most `1`, as for the one-dimensional moduli spaces
whose broken ends give the Leibniz rule and the homotopies of the product, it is onto and Fredholm
of index at most `1`, so its kernel, the expected tangent space, has dimension at most `1`
(`exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerConformalSection`, in the
same namespace). The Sard–Smale theorem asks the Fredholm section to be `C^k` with `k` larger than
the index, so index `1` needs the conformal Floer section to be `C²`, which it is when the data
have bounded and uniformly continuous second derivatives in the value
(`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`).

* **Regular zeros near zeros of bounded index.** For any finite family of variations satisfying
  the controls under which the perturbed section is as regular as the conformal Floer sections
  (`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection_of_contDiff`), on any complete
  and second countable space of increments: if the conformal Floer sections are `C^(n+1)`, the
  universal operator, the derivative of the perturbed section in the increment and the weights, is
  onto near `Z × {0}`, and the derivative of `S` is Fredholm of index at most `n` at every point of
  `Z`, then for residually many weights every zero near `Z × {0}` is regular, with a derivative
  Fredholm of index at most `n`
  (`exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerConformalSection`, in the
  namespace `TauCeti.SymplecticForm`). The derivative in the increment is the derivative of the
  conformal Floer section of the perturbed data
  (`TauCeti.SymplecticForm.fderiv_perturbedFloerConformalSection_comp_inl`); it depends
  continuously on the increment and the weights, so it stays Fredholm of index at most `n` near
  `Z × {0}` (`TauCeti.eventually_nhdsSet_isFredholm_and_index`). There the Sard–Smale theorem for
  the perturbed section
  (`mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff`, in the
  namespace `TauCeti.SymplecticForm`) makes every zero regular for residually many weights.
* **Nondegenerate zeros near rigid zeros.** The conformal Floer sections are `C¹`
  (`TauCeti.SymplecticForm.contDiff_floerConformalSection`), so the case `n = 0` applies with no
  further regularity, and a surjective operator of index at most `0` with finite-dimensional kernel
  is bijective, its index being the dimension of its kernel
  (`ContinuousLinearMap.index_of_surjective`). If `Z` is compact, the perturbed section, a family of
  Fredholm problems with finitely many parameters, is proper near `Z × {0}`, so for each of these
  weights the nondegenerate zeros there, which are isolated, are finite in number, by
  `IsCompact.exists_mem_nhdsSet_forall_finite_setOf_eq`
  (`exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerConformalSection`, in the
  namespace `TauCeti.SymplecticForm`).
* **Hamiltonian variations.** On `W^{1,p}_0(U, V)`, which is second countable for `p < ∞`, smooth
  variations of compact support over `U` satisfy these controls, and finitely many of them make
  the universal operator onto near `Z × {0}` as soon as each `D_u`, `x ∈ Z`, has closed range of
  finite codimension, as a Fredholm operator has: the last of the main results of
  `TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.Cover`. With `D_u` Fredholm of index
  at most `0` on `Z`, the case `n = 0` applies
  (`exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerConformalSection`). The
  variations are smooth, so they also keep the controls on second derivatives under which the
  conformal Floer sections of the varied data are `C²`
  (`TauCeti.SymplecticForm.contDiff_two_floerConformalSection_add`); with `D_u` Fredholm of index
  at most `1` on `Z`, the case `n = 1` applies
  (`exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerConformalSection`).

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerConformalSection`: for any finite
  family of variations whose universal operator is onto near `Z × {0}`, `C^(n+1)` conformal Floer
  sections and Fredholm derivatives of index at most `n` on `Z`, the zeros near `Z × {0}` are
  regular for residually many weights.
* `exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerConformalSection`: the same for a
  compact set `Z` and index at most `0`, where the zeros are nondegenerate and finite in number.
* `exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerConformalSection`: for a
  compact set of rigid conformal Floer solutions, finitely many Hamiltonian variations of compact
  support make every perturbed solution near it nondegenerate, and their number finite, for weights
  in a residual set.
* `exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerConformalSection`: for a
  compact set of conformal Floer solutions of index at most `1` and data with bounded, uniformly
  continuous second derivatives, finitely many Hamiltonian variations of compact support make
  every perturbed solution near it regular, for weights in a residual set.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 (the universal moduli space and the choice of
  finitely many perturbations over a compact moduli space), Section 8.1 (perturbed
  pseudoholomorphic curves) and Appendix A.5 (the Sard–Smale theorem).
-/

public section

open MeasureTheory Filter Topology Function Set TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Nondegenerate zeros near a compact set of rigid zeros -/

section Residual

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure (ℝ × ℝ)}
  {X : Submodule ℝ (Lp (V × V × V) p μ)} {U : Set (ℝ × ℝ)} {ω : SymplecticForm V}
  {ρ : ℝ × ℝ → ℝ} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {δK : ι → ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V} {d : ι → Lp V p μ}

/-- **Regular zeros near a set of zeros of bounded index.** Let `X` be complete and second
countable, as `W^{1,p}_0(U, V)` is for `p < ∞`, let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection_of_contDiff`, and let the conformal
Floer sections `S` of `(J, K_s, K_t)` and `Sᵢ` of `(J, K_s + δKᵢ, K_t)` around `w` be `C^(n+1)`.
Let `Z` be a set of increments such that near `Z × {0}` the universal operator, the derivative of
the perturbed conformal Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`, is onto, and at every `x ∈ Z` the
derivative of `S` is Fredholm of index at most `n`.

Then there is a neighbourhood `U'` of `Z × {0}` such that for all weights `c` in a residual subset
of `ℝᴺ` every zero `(x, c) ∈ U'` is regular: the derivative at `x` of the conformal Floer section of
the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto, and it is Fredholm of index at most `n`. -/
theorem exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerConformalSection
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt)) (U ×ˢ univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L)
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i)
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {n : ℕ}
    (hS : ContDiff ℝ (n + 1) (ω.floerConformalSection ρ e J Ks Kt w))
    (hSs : ∀ i,
      ContDiff ℝ (n + 1) (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + δK i z y) Kt w))
    {Z : Set X}
    (hsurj : ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
      Surjective (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) xc))
    (hD : ∀ x ∈ Z, (fderiv ℝ (ω.floerConformalSection ρ e J Ks Kt w) x).IsFredholm ∧
      (fderiv ℝ (ω.floerConformalSection ρ e J Ks Kt w) x).index ≤ n) :
    ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : ι → ℝ | ∀ x, (x, c) ∈ U' →
      ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        Surjective (fderiv ℝ
          (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) ∧
        (fderiv ℝ (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x).IsFredholm ∧
        (fderiv ℝ (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w)
          x).index ≤ n} ∈ residual (ι → ℝ) := by
  set f := ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d
  have hf : ContDiff ℝ (n + 1) f := contDiff_perturbedFloerConformalSection_of_contDiff he hU hJc
    hGc hGsc hρ hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK hS hSs
  have h1 : (n + 1 : WithTop ℕ∞) ≠ 0 := by simp
  -- The derivative in the increment depends continuously on the increment and the weights, and
  -- it is the derivative of the conformal Floer section of the perturbed data.
  set D : X × (ι → ℝ) → X →L[ℝ] Lp V p μ :=
    fun xc ↦ (fderiv ℝ f xc).comp (ContinuousLinearMap.inl ℝ _ _)
  have hDcont : Continuous D := (hf.continuous_fderiv h1).clm_comp continuous_const
  have hDf (x : X) (c : ι → ℝ) : D (x, c) = fderiv ℝ
      (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x :=
    fderiv_perturbedFloerConformalSection_comp_inl (hf.differentiable h1 _)
  have h0 : (fun z y ↦ Ks z y + ∑ i, (0 : ι → ℝ) i * δK i z y) = Ks := by
    funext z y
    simp
  -- So near `Z × {0}` it is Fredholm of index at most `n`.
  have hFred : ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}), (D xc).IsFredholm ∧ (D xc).index ≤ n :=
    eventually_nhdsSet_isFredholm_and_index (P := (· ≤ (n : ℤ)))
      (fun _ _ ↦ hDcont.continuousAt) <| by
      rintro ⟨x, c⟩ ⟨hxZ, rfl : c = 0⟩
      rw [hDf, h0]
      exact hD x hxZ
  -- There the Sard–Smale theorem applies, the sections being `C^(n+1)` and the index at most `n`.
  set U' := {xc | Surjective (fderiv ℝ f xc) ∧ (D xc).IsFredholm ∧ (D xc).index ≤ n}
  refine ⟨U', hsurj.and hFred, Filter.mem_of_superset
    (mem_residual_setOf_forall_surjective_fderiv_floerConformalSection_of_contDiff he hU hJc hGc
      hGsc hρ hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK (n := n + 1) (by exact_mod_cast hS)
      (fun i ↦ by exact_mod_cast hSs i) (U' := U') (fun x c hxc _ ↦ hxc.1)
      (fun x c hxc _ ↦ hDf x c ▸ hxc.2.1) fun x c hxc _ ↦ by
        -- An index at most `n` is below the order `n + 1` of the sections.
        have hle := hDf x c ▸ hxc.2.2
        omega) fun c hc x hxc h0 ↦ ?_⟩
  have hs := hc x hxc h0
  obtain ⟨-, hF, hle⟩ := hxc
  rw [hDf] at hF hle
  exact ⟨hs, hF, hle⟩

/-- **Nondegenerate zeros near a compact set of rigid zeros.** Let `X` be complete and second
countable, as `W^{1,p}_0(U, V)` is for `p < ∞`, and let the data satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_perturbedFloerConformalSection`. Let `Z` be a compact set of
increments such that near `Z × {0}` the universal operator, the derivative of the perturbed
conformal Floer section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ`, is onto, and at every `x ∈ Z` the derivative of
the conformal Floer section `S` of `(J, K_s, K_t)` is Fredholm of index at most `0`.

Then there is a neighbourhood `U'` of `Z × {0}` such that for all weights `c` in a residual subset
of `ℝᴺ` there are finitely many zeros `(x, c) ∈ U'`, and each is nondegenerate: the derivative at
`x` of the conformal Floer section of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is
bijective. -/
theorem exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerConformalSection
    [CompleteSpace X] [SecondCountableTopology X]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U)
    {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {Gs' : ι → ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hGsc : ∀ i, ContinuousOn
      (uncurry (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hGs'c : ∀ i, ContinuousOn (uncurry (Gs' i)) (U ×ˢ univ))
    (hρ : AEMeasurable ρ μ) (hw : AEStronglyMeasurable w μ) {B C : ℝ} {K L : ℝ≥0}
    {Ls : ι → ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hGs : ∀ i z y, HasFDerivAt
      (ω.floerConformalZerothOrder ρ J (fun z y ↦ Ks z y + δK i z y) Kt z) (Gs' i z y) y)
    (hGs'K : ∀ i z y, ‖Gs' i z y‖ ≤ Ls i) (hGs'u : ∀ i, UniformEquicontinuous (Gs' i))
    (hKs : ∀ z, Differentiable ℝ (Ks z)) (hδK : ∀ i z, Differentiable ℝ (δK i z)) {Z : Set X}
    (hZ : IsCompact Z)
    (hsurj : ∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}),
      Surjective (fderiv ℝ (ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d) xc))
    (hD : ∀ x ∈ Z, (fderiv ℝ (ω.floerConformalSection ρ e J Ks Kt w) x).IsFredholm ∧
      (fderiv ℝ (ω.floerConformalSection ρ e J Ks Kt w) x).index ≤ 0) :
    ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : ι → ℝ |
      {x | (x, c) ∈ U' ∧
        ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0}.Finite ∧
      ∀ x, (x, c) ∈ U' → ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d (x, c) = 0 →
        Bijective (fderiv ℝ
          (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x)} ∈
      residual (ι → ℝ) := by
  -- The conformal Floer sections are `C¹`, so zeros of index at most `0` are regular.
  have hS := contDiff_floerConformalSection he hU hJc hGc hJ'c hG'c hρ hw hwB hJC hJ hJ'K hJ'u hG
    hG'K hG'u
  have hSs (i : ι) := contDiff_floerConformalSection he hU hJc (hGsc i) hJ'c (hGs'c i) hρ hw hwB
    hJC hJ hJ'K hJ'u (hGs i) (hGs'K i) (hGs'u i)
  obtain ⟨U', hU', hres⟩ :=
    exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerConformalSection (n := 0) he hU
      hJc hGc hGsc hρ hw hwB hJC hJ hJ'K hG hG'K hGs hGs'K hKs hδK (by simpa using hS)
      (fun i ↦ by simpa using hSs i) hsurj (by simpa using hD)
  -- The perturbed section is a `C¹` family of Fredholm problems near `Z × {0}`, so in a smaller
  -- neighbourhood its zeros at fixed weights are finite in number once they are nondegenerate.
  set f := ω.perturbedFloerConformalSection ρ e J Ks Kt δK w d
  have hf : ContDiff ℝ 1 f := contDiff_perturbedFloerConformalSection he hU hJc hGc hGsc hJ'c hG'c
    hGs'c hρ hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hGs hGs'K hGs'u hKs hδK
  have hDf (x : X) (c : ι → ℝ) := fderiv_perturbedFloerConformalSection_comp_inl
    (hf.differentiable one_ne_zero (x, c))
  obtain ⟨N, hN, hNU, hfin⟩ :=
    (hZ.prod isCompact_singleton).exists_mem_nhdsSet_forall_finite_setOf_eq hU'
      (fun z _ ↦ hf.hasStrictFDerivAt one_ne_zero) <| by
      rintro ⟨x, c⟩ ⟨hxZ, rfl : c = 0⟩
      rw [hDf]
      simpa using (hD x hxZ).1
  refine ⟨N, hN, Filter.mem_of_superset hres fun c hc ↦ ?_⟩
  -- A regular zero has a surjective derivative with finite-dimensional kernel and index at most
  -- `0`, so its kernel vanishes.
  have hbij (x : X) (hxc : (x, c) ∈ N) (h0 : f (x, c) = 0) : Bijective (fderiv ℝ
      (ω.floerConformalSection ρ e J (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) := by
    obtain ⟨hs, hF, hle⟩ := hc x (hNU hxc) h0
    refine ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hF.finite_ker hs
      (le_antisymm (by simpa using hle) ?_)
    rw [ContinuousLinearMap.index_of_surjective _ hs]
    exact Int.natCast_nonneg _
  refine ⟨hfin 0 c _ fun x hxc h0 ↦ ⟨?_, (hbij x hxc h0).injective, ?_⟩, hbij⟩
  · rw [← hDf]
    exact (hf.differentiable one_ne_zero (x, c)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x c)
  · rw [(hbij x hxc h0).surjective.range_eq]
    exact isClosed_univ

end Residual

/-! ### Hamiltonian variations along a compact set of rigid conformal Floer solutions -/

section HamiltonianVariations

/- The operator-space shortcuts of `TauCeti.Analysis.Normed.Operator.Trilinear`, under which
instance search finds the norm on the space `V →L[ℝ] V →L[ℝ] V →L[ℝ] V` of second derivatives of
the first-order coefficient. -/
attribute [local instance] instNormedAddCommGroupBilinOp instNormedSpaceBilinOp
  instNormedAddCommGroupTrilinOp instNormedSpaceTrilinOp

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-- The common first step of the generic regularity theorems below: one finite family of smooth
variations `δKᵢ` of compact support in `W` over `O`, whose universal operator is onto near
`Z × {0}`, together with the bounds `L + Mᵢ` on the derivatives in the value of the zeroth-order
terms of the varied data and, at every `x ∈ Z`, the identification of the derivative of the
conformal Floer section with the linearized operator `D_u`. -/
private theorem exists_hamiltonianVariations_forall_norm_le_and_fderiv_eq_floerConformalW1pOperator
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (ConformalSobolev.W1p V U ρ p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ, ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p hρ x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ U, J z (w z + continuousValue p hρ x z) ∘L
      J z (w z + continuousValue p hρ x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p hρ x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p hρ x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (w + ⇑(continuousValue p hρ x)) z)
    (hD : ∀ x ∈ Z,
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).IsFredholm)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p hρ x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p (areaMeasure U ρ)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
        d i =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ •
          (ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
            ω.floerOperator J Ks Kt w z)) ∧
      (∀ i, tsupport (uncurry (δK i)) ⊆ U ×ˢ univ) ∧
      (∃ Ls : Fin n → ℝ≥0, ∀ i z y,
        ‖G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y‖ ≤ Ls i) ∧
      (∀ᶠ xc in 𝓝ˢ (Z ×ˢ {0}), Surjective (fderiv ℝ
        (ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d) xc)) ∧
      ∀ x ∈ Z, fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w) x =
        ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x)) := by
  -- One finite family of variations, supported in `W` over `O`, makes the universal operator onto
  -- near `Z × {0}`.
  obtain ⟨n, δK, d, hδK, hev⟩ :=
    exists_hamiltonianVariations_eventually_nhdsSet_surjective_fderiv_perturbedFloerConformalSection
      hρ hUc hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hZ hXs hXt hx hxB
      hJu hJJ hKsu hKtu hu (fun x hxZ ↦ (hD x hxZ).isClosed_range)
      (fun x hxZ ↦ (hD x hxZ).finite_coker) hO hOne hOU (W := W ∩ O ×ˢ univ)
      fun x hxZ z hz ↦ inter_mem (hW x hxZ z hz) (prod_mem_nhds (hO.mem_nhds hz) univ_mem)
  -- The variations are `C²` with compact support over `U`, so the derivatives in the value of the
  -- zeroth-order terms of the varied data stay bounded.
  have hδU (i : Fin n) : tsupport (uncurry (δK i)) ⊆ U ×ˢ univ :=
    (hδK i).2.2.1.trans (inter_subset_right.trans (prod_mono hOU subset_rfl))
  choose M hM using fun i ↦
    ω.exists_bound_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ.isWeight
      ((hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)) (hδK i).2.1 (hδU i)
  refine ⟨n, δK, d, hδK, hδU, ⟨fun i ↦ L + M i, fun i z y ↦ (norm_sub_le _ _).trans
    (by push_cast; exact add_le_add (hG'K z y) (hM i z y))⟩, hev, fun x hxZ ↦ ?_⟩
  -- At `x ∈ Z` the derivative of the conformal Floer section is the linearized operator `D_u`.
  obtain ⟨B', hB'⟩ := hxB x hxZ
  exact (hasStrictFDerivAt_floerConformalSection_floerConformalW1pOperator hρ hp hpt hJc hGc hJ'c
    hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u x (hXs x hxZ) (hXt x hxZ) (hx x hxZ)
    hB').hasFDerivAt.fderiv

/-- **Generic regularity of rigid conformal Floer solutions near a compact set.** Let `2 < p < ∞`,
let `V` be uniformly convex, let `U` be connected with a weight `ρ` of bounded geometry, and let the
Floer data `(J, K_s, K_t)` and the reference map `w` satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_floerConformalSection`, with `K_s(z)` differentiable. Let `Z` be a
compact set of increments in `W^{1,p}_0(U, V)`, such as a compact moduli space of Floer solutions
near `w` when `w` is one, at each point `x = (ξ, ξ_s, ξ_t)` of which the map `u = w + ξ` satisfies
the hypotheses of
`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top`, except
that the linearized Floer operator `D_u` on `W^{1,p}_0(U, V)` is now asked to be Fredholm of index
at most `0`. Let `W` be a neighbourhood of the graphs of all these maps `u` over a nonempty open
subset `O` of `U`.

Then there are finitely many smooth variations `δKᵢ` of `K_s`, of compact support in `W` over `O`,
with classes `dᵢ` of the changes `ρ^(-1/2) (F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w))` of the
Floer operator in the orthonormal frame, and a neighbourhood `U'` of `Z × {0}`, such that for all
weights `c` in a residual subset of `ℝᴺ` the perturbed conformal Floer section
`(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ` has finitely many zeros `(x, c) ∈ U'`, and each is nondegenerate: the
derivative at `x` of the conformal Floer section of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)`
is bijective. The theorem does not assume that `w` solves the Floer equation; when
`F(J, K_s, K_t)(w) = 0` almost everywhere, these zeros are the weak Floer solutions of the perturbed
data (`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_zero_iff`). -/
theorem exists_hamiltonianVariations_mem_residual_forall_bijective_fderiv_floerConformalSection
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ'u : UniformEquicontinuous J')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG'u : UniformEquicontinuous G')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (ConformalSobolev.W1p V U ρ p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ, ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p hρ x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ U, J z (w z + continuousValue p hρ x z) ∘L
      J z (w z + continuousValue p hρ x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p hρ x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p hρ x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (w + ⇑(continuousValue p hρ x)) z)
    (hD : ∀ x ∈ Z,
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).IsFredholm)
    (hind : ∀ x ∈ Z,
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).index ≤ 0)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p hρ x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p (areaMeasure U ρ)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
        d i =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ •
          (ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
            ω.floerOperator J Ks Kt w z)) ∧
      ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : Fin n → ℝ |
        {x | (x, c) ∈ U' ∧
          ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) =
            0}.Finite ∧
        ∀ x, (x, c) ∈ U' →
          ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) = 0 →
          Bijective (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x)} ∈ residual (Fin n → ℝ) := by
  obtain ⟨n, δK, d, hδK, hδU, ⟨Ls, hLs⟩, hev, hfd⟩ :=
    exists_hamiltonianVariations_forall_norm_le_and_fderiv_eq_floerConformalW1pOperator
      hρ hUc hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hZ hXs hXt hx hxB
      hJu hJJ hKsu hKtu hu hD hO hOne hOU hW
  refine ⟨n, δK, d, hδK, ?_⟩
  -- The variations are `C²` with compact support over `U`, so they keep the controls on the
  -- zeroth-order term under which the perturbed section is `C¹`.
  have h₂ (i : Fin n) : ContDiff ℝ 2 (uncurry (δK i)) :=
    (hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)
  -- `W^{1,p}_0(U, V)` is second countable for `p < ∞`, as the Sard–Smale theorem needs.
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  refine exists_mem_nhdsSet_mem_residual_forall_bijective_fderiv_floerConformalSection
    (fst_ae_eq_continuousValue hρ hp hpt) (ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet)
    hJc hGc (fun i ↦ continuousOn_floerConformalZerothOrder_add hρ.isWeight hGc hKs
      ((h₂ i).of_le one_le_two)) hJ'c hG'c
    (Gs' := fun i z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y)
    (fun i ↦ hG'c.sub (ω.continuous_inv_sqrt_smul_fderiv_hamiltonianVectorField hρ.isWeight
      (h₂ i) (hδU i)).continuousOn) hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hJ'u hG hG'K
    hG'u (fun i z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) (h₂ i))
    hLs (fun i ↦ hG'u.sub (ω.uniformEquicontinuous_inv_sqrt_smul_fderiv_hamiltonianVectorField
      hρ.isWeight (h₂ i) (hδK i).2.1 (hδU i))) hKs
    (fun i z ↦ ((h₂ i).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
    hZ hev fun x hxZ ↦ ?_
  rw [hfd x hxZ]
  exact ⟨hD x hxZ, hind x hxZ⟩

/-- **Generic regularity of conformal Floer solutions of index at most one near a compact set.**
Let `2 < p < ∞`, let `V` be uniformly convex, let `U` be connected with a weight `ρ` of bounded
geometry, and let the Floer data `(J, K_s, K_t)` and the reference map `w` satisfy the hypotheses of
`TauCeti.SymplecticForm.contDiff_two_floerConformalSection`, with `K_s(z)` differentiable, so that
the conformal Floer section around `w` is `C²`. Let `Z` be a compact set of increments in
`W^{1,p}_0(U, V)`, such as a compact moduli space of Floer solutions near `w` when `w` is one, at
each point `x = (ξ, ξ_s, ξ_t)` of which the map `u = w + ξ` satisfies the hypotheses of
`TauCeti.SymplecticForm.exists_finset_range_fderiv_floerConformalSection_sup_span_eq_top`, except
that the linearized Floer operator `D_u` on `W^{1,p}_0(U, V)` is now asked to be Fredholm of index
at most `1`. Let `W` be a neighbourhood of the graphs of all these maps `u` over a nonempty open
subset `O` of `U`.

Then there are finitely many smooth variations `δKᵢ` of `K_s`, of compact support in `W` over `O`,
with classes `dᵢ` of the changes `ρ^(-1/2) (F(J, K_s + δKᵢ, K_t)(w) - F(J, K_s, K_t)(w))` of the
Floer operator in the orthonormal frame, and a neighbourhood `U'` of `Z × {0}`, such that for all
weights `c` in a residual subset of `ℝᴺ` every zero `(x, c) ∈ U'` of the perturbed conformal Floer
section `(x, c) ↦ S_c(x) + ∑ cᵢ dᵢ` is regular: the derivative at `x` of the conformal Floer
section of the perturbed data `(J, K_s + ∑ cᵢ δKᵢ, K_t)` is onto, and it is Fredholm of index at
most `1`. The theorem does not assume that `w` solves the Floer equation; when
`F(J, K_s, K_t)(w) = 0` almost everywhere, these zeros are the weak Floer solutions of the perturbed
data (`TauCeti.SymplecticForm.perturbedFloerConformalSection_eq_zero_iff`). -/
theorem exists_hamiltonianVariations_mem_residual_forall_surjective_fderiv_floerConformalSection
    [UniformConvexSpace V] (hρ : HasBoundedGeometry U ρ) (hUc : IsPreconnected U) (hp : 2 < p)
    (hpt : p ≠ ∞) {J' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V} {G' : ℝ × ℝ → V → V →L[ℝ] V}
    {J'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V →L[ℝ] V} {G'' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    (hJ'c : ContinuousOn (uncurry J') (U ×ˢ univ)) (hG'c : ContinuousOn (uncurry G') (U ×ˢ univ))
    (hJ''c : ContinuousOn (uncurry J'') (U ×ˢ univ))
    (hG''c : ContinuousOn (uncurry G'') (U ×ˢ univ))
    (hw : AEStronglyMeasurable w (areaMeasure U ρ)) {B C : ℝ} {K L M N : ℝ≥0}
    (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B) (hJC : ∀ z y, ‖J z y‖ ≤ C)
    (hJ : ∀ z y, HasFDerivAt (J z) (J' z y) y) (hJ'K : ∀ z y, ‖J' z y‖ ≤ K)
    (hJ' : ∀ z y, HasFDerivAt (J' z) (J'' z y) y) (hJ''K : ∀ z y, ‖J'' z y‖ ≤ M)
    (hJ''u : UniformEquicontinuous J'')
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hG' : ∀ z y, HasFDerivAt (G' z) (G'' z y) y)
    (hG''K : ∀ z y, ‖G'' z y‖ ≤ N) (hG''u : UniformEquicontinuous G'')
    (hKs : ∀ z, Differentiable ℝ (Ks z)) {Z : Set (ConformalSobolev.W1p V U ρ p)} (hZ : IsCompact Z)
    (hXs : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks z))
      (w z + continuousValue p hρ x z))
    (hXt : ∀ x ∈ Z, ∀ z, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt z))
      (w z + continuousValue p hρ x z))
    (hx : ∀ x ∈ Z, ∀ᵐ z ∂(areaMeasure U ρ),
      (√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1) =
        (√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2)
    (hxB : ∀ x ∈ Z, ∃ B' : ℝ, ∀ᵐ z ∂(areaMeasure U ρ),
      ‖(√(ρ z))⁻¹ • fderiv ℝ (w + ⇑(continuousValue p hρ x)) z (0, 1)‖ ≤ B')
    (hJu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (uncurry J) (z, w z + continuousValue p hρ x z))
    (hJJ : ∀ x ∈ Z, ∀ z ∈ U, J z (w z + continuousValue p hρ x z) ∘L
      J z (w z + continuousValue p hρ x z) = -ContinuousLinearMap.id ℝ V)
    (hKsu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Ks) (z, w z + continuousValue p hρ x z))
    (hKtu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 3 (uncurry Kt) (z, w z + continuousValue p hρ x z))
    (hu : ∀ x ∈ Z, ∀ z ∈ U, ContDiffAt ℝ 2 (w + ⇑(continuousValue p hρ x)) z)
    (hD : ∀ x ∈ Z,
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).IsFredholm)
    (hind : ∀ x ∈ Z,
      (ω.floerConformalW1pOperator U ρ p J Ks Kt (w + ⇑(continuousValue p hρ x))).index ≤ 1)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOU : O ⊆ U)
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ x ∈ Z, ∀ z ∈ O, W ∈ 𝓝 (z, w z + continuousValue p hρ x z)) :
    ∃ (n : ℕ) (δK : Fin n → ℝ × ℝ → V → ℝ) (d : Fin n → Lp V p (areaMeasure U ρ)),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (uncurry (δK i)) ∧ HasCompactSupport (uncurry (δK i)) ∧
        tsupport (uncurry (δK i)) ⊆ W ∩ O ×ˢ univ ∧
        d i =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ •
          (ω.floerOperator J (fun z' y ↦ Ks z' y + δK i z' y) Kt w z -
            ω.floerOperator J Ks Kt w z)) ∧
      ∃ U' ∈ 𝓝ˢ (Z ×ˢ {0}), {c : Fin n → ℝ | ∀ x, (x, c) ∈ U' →
        ω.perturbedFloerConformalSection ρ (continuousValue p hρ) J Ks Kt δK w d (x, c) = 0 →
          Surjective (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x) ∧
          (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).IsFredholm ∧
          (fderiv ℝ (ω.floerConformalSection ρ (continuousValue p hρ) J
            (fun z y ↦ Ks z y + ∑ i, c i * δK i z y) Kt w) x).index ≤ 1} ∈
        residual (Fin n → ℝ) := by
  -- The bounded second derivatives make the first derivatives uniformly Lipschitz in the value.
  have hJ'u : UniformEquicontinuous J' := LipschitzWith.uniformEquicontinuous J' M fun z ↦
    lipschitzWith_of_norm_hasFDerivAt_le (hJ' z) (hJ''K z)
  have hG'u : UniformEquicontinuous G' := LipschitzWith.uniformEquicontinuous G' N fun z ↦
    lipschitzWith_of_norm_hasFDerivAt_le (hG' z) (hG''K z)
  obtain ⟨n, δK, d, hδK, hδU, ⟨Ls, hLs⟩, hev, hfd⟩ :=
    exists_hamiltonianVariations_forall_norm_le_and_fderiv_eq_floerConformalW1pOperator
      hρ hUc hp hpt hJc hGc hJ'c hG'c hw hwB hJC hJ hJ'K hJ'u hG hG'K hG'u hKs hZ hXs hXt hx hxB
      hJu hJJ hKsu hKtu hu hD hO hOne hOU hW
  refine ⟨n, δK, d, hδK, ?_⟩
  -- The variations are smooth with compact support over `U`, so the conformal Floer sections of
  -- the varied data are `C²` as well.
  have h₃ (i : Fin n) : ContDiff ℝ 3 (uncurry (δK i)) :=
    (hδK i).1.of_le (WithTop.coe_le_coe.2 le_top)
  have h₂ (i : Fin n) : ContDiff ℝ 2 (uncurry (δK i)) := (h₃ i).of_le (by norm_num)
  have he := fst_ae_eq_continuousValue (V := V) hρ hp hpt
  have hU := ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet (ρ := ρ)
  have hS := contDiff_two_floerConformalSection he hU hJc hGc hJ'c hG'c hJ''c hG''c
    hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hJ' hJ''K hJ''u hG hG'K hG' hG''K hG''u
  have hSs (i : Fin n) := contDiff_two_floerConformalSection_add hρ.isWeight he hU hJc hGc hJ'c
    hG'c hJ''c hG''c hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hJ' hJ''K hJ''u hG hG'K hG' hG''K
    hG''u hKs (h₃ i) (hδK i).2.1 (hδU i)
  -- `W^{1,p}_0(U, V)` is second countable for `p < ∞`, as the Sard–Smale theorem needs.
  have : Fact (p ≠ ∞) := ⟨hpt⟩
  refine exists_mem_nhdsSet_mem_residual_forall_surjective_fderiv_floerConformalSection (n := 1)
    he hU hJc hGc (fun i ↦ continuousOn_floerConformalZerothOrder_add hρ.isWeight hGc hKs
      ((h₂ i).of_le one_le_two))
    (Gs' := fun i z y ↦ G' z y - (√(ρ z))⁻¹ • fderiv ℝ (ω.hamiltonianVectorField (δK i z)) y)
    hρ.isWeight.aemeasurable hw hwB hJC hJ hJ'K hG hG'K
    (fun i z ↦ hasFDerivAt_floerConformalZerothOrder_add (hG z) (hKs z) (h₂ i))
    hLs hKs (fun i z ↦ ((h₂ i).comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
    (by simpa [one_add_one_eq_two] using hS) (fun i ↦ by simpa [one_add_one_eq_two] using hSs i)
    hev fun x hxZ ↦ ?_
  rw [hfd x hxZ]
  exact ⟨hD x hxZ, by exact_mod_cast hind x hxZ⟩

end HamiltonianVariations

end TauCeti.SymplecticForm
