/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Quotient
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.Whittaker
public import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RootBounds.Smooth
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.Cuspidal.FourierExpansion
import TauCeti.RepresentationTheory.Automorphic.GeneralLinear.RootBounds.Coset

/-!
# Convergence of the Fourier expansion of a cuspidal function on `GLₙ(𝔸)`

Let `K` be a number field with adele ring `𝔸`, and let `ψ` be a nontrivial continuous character of
`𝔸` trivial on `K`. This file proves that the Fourier expansion of Piatetski-Shapiro and Shalika

`φ(g) = ∑_γ W_φ([[γ, 0], [0, 1]] g)`, with `γ` in `Nₙ₋₁(K) \ GLₙ₋₁(K)`,

converges absolutely and locally uniformly in `g`, for the pullback `φ` to `GLₙ(𝔸)` of a smooth
function of uniform moderate growth that is invariant under the mirabolic subgroup of `GLₙ(K)` and
has vanishing constant terms.

Only the bounds `TauCeti.GlobalNumberFields.HasRootBounds` of `φ` along root subgroups are used.
They pass from `φ` to its Whittaker coefficient `W_φ`, a mean of left translates of `φ` over a
relatively compact set, and give the rapid decay of `W_φ` along the cosets. The sum is then `φ(g)`
by `TauCeti.GlobalNumberFields.hasSum_whittakerCoefficient`.

## Main results

* `TauCeti.GlobalNumberFields.HasRootBounds.whittakerCoefficient`: root bounds of a continuous
  function `φ` pass to its Whittaker coefficient.
* `TauCeti.GlobalNumberFields.HasRootBounds.exists_summable_norm_whittakerCoefficient_le`: a
  summable majorant of the series, uniform for `g` of bounded height.
* `TauCeti.GlobalNumberFields.HasRootBounds.hasSumLocallyUniformly_whittakerCoefficient`: the
  locally uniform Fourier expansion of a cuspidal function with root bounds.
* `TauCeti.GlobalNumberFields.hasSumLocallyUniformly_whittakerCoefficient`: the case of smooth
  functions of uniform moderate growth.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §1.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193, §5.
-/

public section

noncomputable section

open IsDedekindDomain Matrix Matrix.GeneralLinearGroup NumberField
open scoped Manifold NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {ψ : AddChar 𝔸[K] Circle}

section RootBounds

variable {φ : GL (Fin (n + 1)) 𝔸[K] → ℂ} {M : ℕ}

/-- **Root bounds pass to the Whittaker coefficient**: for continuous `ψ` and `φ`, root bounds of
`φ` give root bounds of `W_φ`, with the same exponent. -/
protected theorem HasRootBounds.whittakerCoefficient (h : HasRootBounds φ M) (hψ : Continuous ψ)
    (hc : Continuous φ) : HasRootBounds (whittakerCoefficient ψ φ) M := by
  obtain ⟨S, hS, hsub⟩ :=
    exists_isCompact_upperUnitriangularFundamentalDomain_subset K (Fin (n + 1))
  obtain ⟨B, hB⟩ := (hS.image continuous_subtypeVal).bddAbove_image
    (continuous_dualAugmentedHeight (K := K)).continuousOn
  have hu (u) (hu : u ∈ upperUnitriangularFundamentalDomain K (Fin (n + 1)))
      (g : GL (Fin (n + 1)) 𝔸[K]) : dualAugmentedHeight ((u : GL (Fin (n + 1)) 𝔸[K]) * g) ^ M ≤
        |B| ^ M * dualAugmentedHeight g ^ M := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (dualAugmentedHeight_pos _).le ((dualAugmentedHeight_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (dualAugmentedHeight_pos g).le)) M
    exact (hB ⟨_, ⟨u, hsub hu, rfl⟩, rfl⟩).trans (le_abs_self B)
  constructor
  · obtain ⟨C, hC, hφC⟩ := h.exists_norm_le
    refine ⟨C * |B| ^ M, by positivity, fun g ↦ ?_⟩
    have := norm_sum_mul_whittakerCoefficient_le hψ hc {()} (fun _ ↦ 1) (fun _ ↦ g)
      (B := C * |B| ^ M * dualAugmentedHeight g ^ M) fun u hu' ↦ by
        rw [Finset.sum_singleton, one_mul, mul_assoc]
        exact (hφC _).trans (mul_le_mul_of_nonneg_left (hu u hu' g) hC)
    simpa using this
  · intro N
    obtain ⟨C, A, hC, hφC⟩ := h.exists_norm_sum_le N
    refine ⟨C * |B| ^ M, A, by positivity, fun g k a b hab t r ht hr₁ hr ↦ ?_⟩
    have hk := (dualAugmentedHeight_pos k).le
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hr₀ : 0 ≤ r := (norm_nonneg _).trans (hr w₀)
    refine norm_sum_mul_whittakerCoefficient_le hψ hc _ _ _ fun u hu' ↦ ?_
    simp only [← mul_assoc (u : GL (Fin (n + 1)) 𝔸[K])]
    refine (hφC (u * g) k hab t r ht hr₁ hr).trans ?_
    calc _ ≤ C * r ^ N * dualAugmentedHeight k ^ A * (|B| ^ M * dualAugmentedHeight g ^ M) :=
          mul_le_mul_of_nonneg_left (hu u hu' g) (by positivity)
      _ = _ := by ring
  · obtain ⟨d, hd, hφd⟩ := h.exists_apply_mul_eq
    refine ⟨d, hd, fun g k a b hab D hD t ht1 ht2 ↦ ?_⟩
    simp only [whittakerCoefficient_def, ← mul_assoc _ g, hφd _ k hab D hD t ht1 ht2]

/-- **A summable majorant of the Fourier expansion.** Let `φ` be continuous, left invariant under
`Nₙ₊₁(K)` and with root bounds. For every `B` there is a summable function `b` on `Nₙ(K) \ GLₙ(K)`
with `‖W_φ([[γ, 0], [0, 1]] g)‖ ≤ b(γ)` for all `γ ∈ GLₙ(K)` and all `g` of height at most `B`. So
the Fourier expansion converges absolutely, uniformly for `g` in a compact set. Cuspidality is not
needed. -/
theorem HasRootBounds.exists_summable_norm_whittakerCoefficient_le (h : HasRootBounds φ M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hc : Continuous φ) (hφ : ∀ (γ : upperUnitriangularGroup (Fin (n + 1)) K) g,
      φ (UpperUnitriangularGroup.map (algebraMap K 𝔸[K]) γ * g) = φ g) (B : ℝ) :
    ∃ b : UpperUnitriangularQuotient (Fin n) K → ℝ, Summable b ∧
      ∀ (γ : GL (Fin n) K) (g : GL (Fin (n + 1)) 𝔸[K]), dualAugmentedHeight g ≤ B →
        ‖whittakerCoefficient ψ φ (leftCornerGL (map (algebraMap K 𝔸[K]) γ) 0 * g)‖ ≤
          b (Quotient.mk _ γ) :=
  (h.whittakerCoefficient hψ hc).exists_summable_norm_leftCornerGL_map_zero_mul_le hψ h1 hK
    (whittakerCoefficient_upperUnitriangularGroup_mul hK hφ) B

/-- **The Fourier expansion of a cuspidal function with root bounds converges locally uniformly.**
Let `φ` be continuous, invariant under the rational mirabolic subgroup, with vanishing constant
terms and with root bounds. Let `σ` choose a representative in `GLₙ(K)` of every coset in
`Nₙ(K) \ GLₙ(K)`. Then `φ(g) = ∑_q W_φ([[σ q, 0], [0, 1]] g)`, locally uniformly in `g`. -/
theorem HasRootBounds.hasSumLocallyUniformly_whittakerCoefficient (h : HasRootBounds φ M)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hc : Continuous φ) (hφ : IsLeftMirabolicInvariant φ) (hcusp : HasVanishingConstantTerms φ)
    {σ : UpperUnitriangularQuotient (Fin n) K → GL (Fin n) K} (hσ : ∀ q, Quotient.mk _ (σ q) = q) :
    HasSumLocallyUniformly (fun q g ↦ whittakerCoefficient ψ φ
      (leftCornerGL (map (algebraMap K 𝔸[K]) (σ q)) 0 * g)) φ := by
  have hmaj (B : ℝ) : ∃ b : UpperUnitriangularQuotient (Fin n) K → ℝ, Summable b ∧
      ∀ q g, dualAugmentedHeight g ≤ B → ‖whittakerCoefficient ψ φ
        (leftCornerGL (map (algebraMap K 𝔸[K]) (σ q)) 0 * g)‖ ≤ b q := by
    obtain ⟨b, hb, hle⟩ := h.exists_summable_norm_whittakerCoefficient_le hψ h1 hK hc
      hφ.upperUnitriangularGroupMap_mul B
    exact ⟨b, hb, fun q g hg ↦ (hle (σ q) g hg).trans_eq (by rw [hσ])⟩
  have hsum (g) := hasSum_whittakerCoefficient hψ h1 hK hc hφ hcusp hσ g <| by
    obtain ⟨b, hb, hle⟩ := hmaj (dualAugmentedHeight g)
    exact hb.of_norm_bounded fun q ↦ hle q g le_rfl
  refine hasSumLocallyUniformly_of_of_forall_exists_nhds fun g ↦
    ⟨{x | dualAugmentedHeight x < dualAugmentedHeight g + 1},
      (isOpen_lt continuous_dualAugmentedHeight continuous_const).mem_nhds (lt_add_one _), ?_⟩
  obtain ⟨b, hb, hle⟩ := hmaj (dualAugmentedHeight g + 1)
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  simpa only [fun x ↦ (hsum x).tsum_eq] using tendstoUniformlyOn_tsum hb fun q x hx ↦
    hle q x (Set.mem_ofPred.1 hx).le

end RootBounds

/-! ### Smooth functions of uniform moderate growth -/

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {e : Matrix (Fin (n + 1)) (Fin (n + 1)) (InfiniteAdeleRing K) →+* R}
  {H : Rˣ × GL (Fin (n + 1)) 𝔸ᶠ[K] → ℝ}
  {f : adelicSmoothFunctions 𝓘(ℝ, R) Rˣ (GL (Fin (n + 1)) 𝔸ᶠ[K])} {r : ℝ}

/-- **The Fourier expansion of a smooth cuspidal function on `GLₙ(𝔸)`.** Let `e` be a continuous
ring homomorphism from the matrices over `K_∞` to a finite-dimensional normed real algebra `R`, and
let `H ≥ 1` be a height on `Rˣ × GLₙ₊₁(𝔸_f)` whose pullback to `GLₙ₊₁(𝔸)` has moderate growth. Let
`f` be a smooth function of finite level all of whose derivatives are `O(Hʳ)`, for one real `r`, and
suppose that its pullback `φ` to `GLₙ₊₁(𝔸)` is invariant under the rational mirabolic subgroup and
has vanishing constant terms. Then `φ(g) = ∑_q W_φ([[σ q, 0], [0, 1]] g)`, locally uniformly in `g`,
where `σ q` runs over representatives of `Nₙ(K) \ GLₙ(K)`. -/
theorem hasSumLocallyUniformly_whittakerCoefficient (he : Continuous e) (hH1 : ∀ x, 1 ≤ H x)
    (hH : HasModerateGrowth dualAugmentedHeight fun g ↦ H (adelicGLToUnitsProd e g))
    (hf : f ∈ adelicSmoothFunctions.uniformGrowth 𝓘(ℝ, R) H r)
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hK : ∀ ξ : K, ψ (algebraMap K 𝔸[K] ξ) = 1)
    (hinv : IsLeftMirabolicInvariant fun g ↦ f.val (adelicGLToUnitsProd e g))
    (hcusp : HasVanishingConstantTerms fun g ↦ f.val (adelicGLToUnitsProd e g))
    {σ : UpperUnitriangularQuotient (Fin n) K → GL (Fin n) K} (hσ : ∀ q, Quotient.mk _ (σ q) = q) :
    HasSumLocallyUniformly (fun q g ↦ whittakerCoefficient ψ
        (fun x ↦ f.val (adelicGLToUnitsProd e x))
        (leftCornerGL (map (algebraMap K 𝔸[K]) (σ q)) 0 * g))
      fun g ↦ f.val (adelicGLToUnitsProd e g) := by
  obtain ⟨M, hM⟩ := exists_hasRootBounds_comp_adelicGLToUnitsProd he hH1 hH hf
  exact hM.hasSumLocallyUniformly_whittakerCoefficient hψ h1 hK
    ((adelicSmoothFunctions.continuous f).comp (continuous_adelicGLToUnitsProd he)) hinv hcusp hσ

end TauCeti.GlobalNumberFields
