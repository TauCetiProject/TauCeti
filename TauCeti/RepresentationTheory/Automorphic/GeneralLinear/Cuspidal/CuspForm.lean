/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.CuspForm
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Convergence
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Topology.Algebra.Group.Strict

/-!
# The Fourier expansion of cusp forms on `GLₙ`

Let `K` be a number field with adele ring `𝔸 = K_∞ × 𝔸_f`, and let `e` be an isomorphism of
topological rings from `Mₙ(K_∞)` to a finite-dimensional normed real algebra `R`. It identifies
`GLₙ(𝔸)` with `Rˣ × GLₙ(𝔸_f)` (`TauCeti.GlobalNumberFields.adelicGLEquivUnitsProd`), the group on
which automorphic forms and the spaces `TauCeti.adelicSmoothFunctions.cuspForms` are defined. This
file translates cuspidality along the unipotent radicals of the standard maximal parabolic
subgroups, in the sense of those spaces, into `TauCeti.GlobalNumberFields.HasVanishingConstantTerms`
for the pullback to `GLₙ(𝔸)`.

Let `ψ` be a nontrivial continuous character of `𝔸` trivial on `K`, and let `W_φ` be the Whittaker
coefficient of `φ` for `ψ` (`TauCeti.GlobalNumberFields.whittakerCoefficient`). The comparison shows
that the Fourier expansion of Piatetski-Shapiro and Shalika in terms of `W_φ` holds, with locally
uniform convergence, for invariant functions of uniform moderate growth whose constant terms vanish,
and in particular for cusp forms of uniform moderate growth.

Automorphic forms are only assumed to have moderate growth, so uniform moderate growth, with one
exponent for all derivatives, is a separate hypothesis. For functions finite under a maximal compact
subgroup and the centre of the enveloping algebra it follows from
`TauCeti.adelicSmoothFunctions.mem_uniformGrowth_of_isBigO`.

## Main results

* `TauCeti.GlobalNumberFields.hasVanishingConstantTerms_comp_adelicGLToUnitsProd_iff`: the
  comparison of the two notions of vanishing constant terms.
* `TauCeti.GlobalNumberFields.hasSumLocallyUniformly_whittakerCoefficient_of_constantTerm_eq_zero`:
  the Fourier expansion of an invariant function of uniform moderate growth with vanishing constant
  terms.
* `TauCeti.GlobalNumberFields.hasSumLocallyUniformly_whittakerCoefficient_of_mem_cuspForms`: the
  case of a cusp form.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

noncomputable section

open IsDedekindDomain Matrix Matrix.GeneralLinearGroup NumberField
open scoped ContDiff Manifold NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

section Comparison

variable {R : Type*} [Semiring R] {Γ : Subgroup (Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K])}

/-- A function on `Rˣ × GLₙ₊₁(𝔸_f)` invariant under the image of `GLₙ₊₁(K)` pulls back to a function
on `GLₙ₊₁(𝔸)` invariant under the rational mirabolic subgroup. -/
theorem isLeftMirabolicInvariant_comp_adelicGLToUnitsProd
    {e : Matrix (Fin (n + 1)) (Fin (n + 1)) (InfiniteAdeleRing K) →+* R}
    (hΓ : (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.map (adelicGLToUnitsProd e) ≤ Γ)
    {f : Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K] → ℂ} (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) :
    IsLeftMirabolicInvariant fun g ↦ f (adelicGLToUnitsProd e g) :=
  .of_forall fun γ g ↦ by
    rw [map_mul]
    exact hf _ (hΓ (Subgroup.mem_map_of_mem _ ⟨γ, rfl⟩)) _

variable [TopologicalSpace R] [ContinuousMul R]
  {e : Matrix (Fin (n + 1)) (Fin (n + 1)) (InfiniteAdeleRing K) ≃+* R}

/-- **The two notions of vanishing constant terms agree.** Let `e` be an isomorphism of topological
rings from the matrices over `K_∞` to `R`. Let `Γ` be the image of `GLₙ₊₁(K)` in `Rˣ × GLₙ₊₁(𝔸_f)`,
and `N k` that of the unipotent radical over `𝔸` of the standard maximal parabolic subgroup with
blocks of sizes `k + 1` and `n - k`. The pullback to `GLₙ₊₁(𝔸)` of a continuous left `Γ`-invariant
function `f` has vanishing constant terms exactly when the constant terms of `f` along all the `N k`
vanish. -/
theorem hasVanishingConstantTerms_comp_adelicGLToUnitsProd_iff (he : Continuous e)
    (he' : Continuous e.symm) {N : Fin n → Subgroup (Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K])}
    [∀ k, LocallyCompactSpace (N k)]
    (hΓ : (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.map
      (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R)) = Γ)
    (hN : ∀ k, (unitriangularSubgroup (fun i ↦ decide (¬ i ≤ k.castSucc)) 𝔸[K]).map
      (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R)) = N k)
    {f : Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K] → ℂ} (hc : Continuous f)
    (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) :
    (HasVanishingConstantTerms fun g ↦
        f (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) g)) ↔
      ∀ k, Γ.constantTerm (N k) f = 0 := by
  have hinv := isLeftMirabolicInvariant_comp_adelicGLToUnitsProd hΓ.le hf
  refine (hasVanishingConstantTerms_iff_constantTerm_eq_zero
    (hc.comp (continuous_adelicGLToUnitsProd he)) hinv.upperUnitriangularGroupMap_mul).trans
      (forall_congr' fun k ↦ ?_)
  have : SecondCountableTopology
      (unitriangularSubgroup (fun i ↦ decide (¬ i ≤ k.castSucc)) 𝔸[K]) :=
    (blockUnipotentHomeomorph 𝔸[K] (· ≤ k.castSucc)).symm.isEmbedding.secondCountableTopology
  have h := Subgroup.constantTerm_map_continuousMulEquiv _ _ (adelicGLEquivUnitsProd e he he')
    (by rwa [coe_adelicGLEquivUnitsProd]) (by rw [coe_adelicGLEquivUnitsProd, hN k])
    hc.borel_measurable fun γ hγ ↦ hf γ hγ.1
  rw [funext_iff, funext_iff, (adelicGLEquivUnitsProd e he he').surjective.forall]
  refine forall_congr' fun g ↦ ?_
  rw [h, Pi.zero_apply, Pi.zero_apply]
  simp only [Function.comp_def, adelicGLEquivUnitsProd_apply]

end Comparison

variable {ψ : AddChar 𝔸[K] Circle}
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {e : Matrix (Fin (n + 1)) (Fin (n + 1)) (InfiniteAdeleRing K) ≃+* R}
  {H : Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K] → ℝ}
  {f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ (GL (Fin (n + 1)) 𝔸ᶠ[K])} {r : ℝ}
  {Γ : Subgroup (Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K])}
  {N : Fin n → Subgroup (Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K])} [∀ k, LocallyCompactSpace (N k)]

/-- **The Fourier expansion of a cuspidal function on `Rˣ × GLₙ₊₁(𝔸_f)`.** Let `e` be a continuous
ring isomorphism from the matrices over `K_∞` to a finite-dimensional normed real algebra `R`, and
let `H ≥ 1` be a height on `Rˣ × GLₙ₊₁(𝔸_f)` whose pullback to `GLₙ₊₁(𝔸)` has moderate growth. Let
`Γ` be the image of `GLₙ₊₁(K)`, and `N k` the images of the unipotent radicals of the standard
maximal parabolic subgroups. Let `f` be a left `Γ`-invariant smooth function of finite level whose
constant terms along the `N k` vanish and all of whose derivatives are `O(Hʳ)` for one real `r`, and
let `φ` be its pullback to `GLₙ₊₁(𝔸)`. Let `ψ` be a nontrivial continuous character of `𝔸` trivial
on `K`. Then `φ(g) = ∑_q W_φ([[σ q, 0], [0, 1]] g)`, locally uniformly in `g`, where `W_φ` is the
Whittaker coefficient for `ψ` and `σ q` runs over representatives of `Nₙ(K) \ GLₙ(K)`. -/
theorem hasSumLocallyUniformly_whittakerCoefficient_of_constantTerm_eq_zero (he : Continuous e)
    (hH1 : ∀ x, 1 ≤ H x)
    (hH : HasModerateGrowth dualAugmentedHeight fun g ↦
      H (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) g))
    (hΓ : (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.map
      (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R)) = Γ)
    (hN : ∀ k, (unitriangularSubgroup (fun i ↦ decide (¬ i ≤ k.castSucc)) 𝔸[K]).map
      (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R)) = N k)
    (hf : ∀ γ ∈ Γ, ∀ x, f.val (γ * x) = f.val x) (hcusp : ∀ k, Γ.constantTerm (N k) f.val = 0)
    (hfr : f ∈ adelicSmoothFunctions.uniformGrowth 𝓘(ℝ, R) H r)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {σ : UpperUnitriangularQuotient (Fin n) K → GL (Fin n) K} (hσ : ∀ q, Quotient.mk _ (σ q) = q) :
    HasSumLocallyUniformly (fun q g ↦ whittakerCoefficient ψ
        (fun x ↦ f.val (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) x))
        (leftCornerGL (map (algebraMap K 𝔸[K]) (σ q)) 0 * g))
      fun g ↦ f.val (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) g) := by
  have : ProperSpace R := FiniteDimensional.proper ℝ R
  have : SigmaCompactSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) (InfiniteAdeleRing K)) :=
    inferInstanceAs (SigmaCompactSpace (Fin (n + 1) → Fin (n + 1) → InfiniteAdeleRing K))
  have he' : Continuous e.symm := e.toAddEquiv.continuous_symm_of_sigmaCompact he
  exact hasSumLocallyUniformly_whittakerCoefficient he hH1 hH hfr hψ h1 hK
    (isLeftMirabolicInvariant_comp_adelicGLToUnitsProd hΓ.le hf)
    ((hasVanishingConstantTerms_comp_adelicGLToUnitsProd_iff he he' hΓ hN
      (adelicSmoothFunctions.continuous f) hf).2 hcusp) hσ

/-- **The Fourier expansion of a cusp form on `GLₙ₊₁`.** This is
`hasSumLocallyUniformly_whittakerCoefficient_of_constantTerm_eq_zero` for a cusp form `f` on
`Rˣ × GLₙ₊₁(𝔸_f)`, for the image `Γ` of `GLₙ₊₁(K)` and the images `N k` of the unipotent radicals of
the standard maximal parabolic subgroups, all of whose derivatives are `O(Hʳ)` for one real `r`. The
conditions on `e`, `H` and `ψ` are the same. -/
theorem hasSumLocallyUniformly_whittakerCoefficient_of_mem_cuspForms {C : Subgroup Rˣ}
    [∀ k, SecondCountableTopology (N k)] [∀ k, T2Space (N k)]
    [∀ k, DiscreteTopology (Γ.subgroupOf (N k))] [∀ k, CompactSpace (N k ⧸ Γ.subgroupOf (N k))]
    (he : Continuous e) {hH1 : ∀ x, 1 ≤ H x}
    (hH : HasModerateGrowth dualAugmentedHeight fun g ↦
      H (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) g))
    (hΓ : (GeneralLinearGroup.map (algebraMap K 𝔸[K])).range.map
      (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R)) = Γ)
    (hN : ∀ k, (unitriangularSubgroup (fun i ↦ decide (¬ i ≤ k.castSucc)) 𝔸[K]).map
      (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R)) = N k)
    (hf : f ∈ adelicSmoothFunctions.cuspForms 𝓘(ℝ, R) Γ C N hH1)
    (hfr : f ∈ adelicSmoothFunctions.uniformGrowth 𝓘(ℝ, R) H r)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    {σ : UpperUnitriangularQuotient (Fin n) K → GL (Fin n) K} (hσ : ∀ q, Quotient.mk _ (σ q) = q) :
    HasSumLocallyUniformly (fun q g ↦ whittakerCoefficient ψ
        (fun x ↦ f.val (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) x))
        (leftCornerGL (map (algebraMap K 𝔸[K]) (σ q)) 0 * g))
      fun g ↦ f.val (adelicGLToUnitsProd (e : Matrix _ _ (InfiniteAdeleRing K) →+* R) g) :=
  have h := adelicSmoothFunctions.mem_cuspForms.1 hf
  hasSumLocallyUniformly_whittakerCoefficient_of_constantTerm_eq_zero he hH1 hH hΓ hN
    (adelicSmoothFunctions.mem_leftInvariant_iff.1 h.1.left) h.2 hfr hψ h1 hK hσ

end TauCeti.GlobalNumberFields
