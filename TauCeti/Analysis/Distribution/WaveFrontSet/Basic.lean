/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.Restriction
public import TauCeti.Analysis.PositiveDefinite.FourierAtom
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.Convergence
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The wave front set of a distribution

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` and
`T : 𝓓'(Ω, ℂ)` a complex distribution. Cutting `T` off by a test function `φ` gives a compactly
supported distribution `φ T`, whose Fourier transform is the function `η ↦ T (φ e_η)`, where
`e_η x = 𝐞 (-⟪x, η⟫)` is the character of Mathlib's Fourier transform. This file works directly
with that function, `Distribution.localFourier T φ`, defined through the complex-linear extension
`Distribution.complexPairing` of `T` to complex test functions.

A distribution is smooth near `x` exactly when such localized Fourier transforms decay rapidly in
every direction. The **wave front set** records the directions in which this fails: `T` is
*microlocally smooth* at `(x, ξ)` if some test function `φ` with `φ x ≠ 0` has localized Fourier
transform rapidly decreasing in an open cone containing `ξ`, and the wave front set
`Distribution.waveFrontSet T` consists of the `(x, ξ)` with `x ∈ Ω` and `ξ ≠ 0` at which `T` is
not microlocally smooth.

## Main declarations

* `Distribution.localFourier T φ`: the Fourier transform `η ↦ T (φ e_η)` of `φ T`; it is
  continuous (`Distribution.continuous_localFourier`) and converges uniformly on compact sets of
  frequencies when `T` converges in `𝓓'(Ω, ℂ)` (`Distribution.tendstoUniformlyOn_localFourier`).
* `Distribution.IsMicrolocallySmoothAt T x ξ`: microlocal smoothness at `(x, ξ)`.
* `Distribution.waveFrontSet T`: the wave front set.

## Main results

* `Distribution.isOpen_setOf_isMicrolocallySmoothAt`, `Distribution.isOpen_diff_waveFrontSet`:
  the wave front set is closed in `Ω × (E \ {0})`.
* `Distribution.isClosed_insert_zero_image_snd_waveFrontSet_inter`: the frequencies of the wave
  front set over a compact set, together with `0`, form a closed set.
* `Distribution.eventually_forall_mem_waveFrontSet_imp_mem`: the frequencies of the wave front
  set at points near `x` stay in any open neighbourhood of those at `x` with conic complement.
* `Distribution.smul_mem_waveFrontSet_iff`: it is conic in the frequency variable.
* `Distribution.waveFrontSet_subset_dsupport`: it lies over the support of `T`.
* `Distribution.localFourier_eq_of_complexPairing_eq`: multiplication operators commute with
  modulation of the cutoff by the Fourier atom.
* `Distribution.localFourier_smulLeftCLM`, `Distribution.localFourier_smulLeftCLMOfContDiffOn`,
  `Distribution.localFourier_restrictCLM`: the localized Fourier transforms of a smooth multiple,
  also by a function smooth on `Ω` only, and of a restriction, as localized Fourier transforms of
  `T` with modified cutoffs.
* `Distribution.waveFrontSet_smul`, `Distribution.waveFrontSet_conj`: nonzero scalar multiples
  have the same wave front set, and complex conjugation reflects the frequencies.
* `Distribution.isMicrolocallySmoothAt_neg_iff_of_mapCLM_conj_eq`: a real distribution is
  microlocally smooth at `(x, -ξ)` exactly when it is at `(x, ξ)`.
* `Distribution.localFourier_eq_fourier`: where `T` is a locally integrable function `f`, the
  localized Fourier transform is the Fourier transform of `φ f`.
* `Distribution.isMicrolocallySmoothAt_of_apply_eq_integral`: there is no wave front set over an
  open set on which `T` is a smooth function; in particular
  `Distribution.waveFrontSet_ofFun_eq_empty` for a function smooth on `Ω`.
* `Distribution.waveFrontSet_delta`: the point mass at `x₀ ∈ Ω` has wave front set
  `{x₀} × (E \ {0})`.
* `Distribution.waveFrontSet_ofFun_one_map_subtype`: the surface measure of a subspace `V`, that
  is, Lebesgue measure of `V` pushed forward to `E`, has wave front set `(Ω ∩ V) × (Vᗮ \ {0})`,
  the conormal set of `V`. Its localized Fourier transform is computed by
  `Distribution.localFourier_ofFun_one_map_subtype` as a Fourier transform on `V`.
* `Distribution.waveFrontSet_ofFun_one_map_of_injective`: an additive Haar measure pushed forward
  along an injective linear map `L` has wave front set the conormal set of `range L`. By uniqueness
  of Haar measure it is a positive multiple of the surface measure of `range L`; this is how a
  measure on a submanifold reads in charts in which the submanifold is a linear subspace.
* `Distribution.waveFrontSet_transportCLM`: the wave front set is invariant under linear changes
  of coordinates, with covectors transforming by the transpose. If a linear isomorphism
  `e : E' ≃L[ℝ] E` between possibly different spaces identifies `Ω'` with `Ω`, then `(x, ξ)` lies
  in the wave front set of the transport `e^* T = φ ↦ T (φ ∘ e⁻¹)` exactly when
  `(e x, (e⁻¹)ᵀ ξ)` lies in that of `T`. The underlying identity
  `Distribution.localFourier_transportCLM` moves localized Fourier transforms. For a linear
  isometry `L`, `(L⁻¹)ᵀ = L`; a typical use is the swap of the factors of a Euclidean product.
* `Distribution.waveFrontSet_compCLMOfContinuousLinearEquiv`: the same for the pullback along a
  linear automorphism of `E`, a nonzero multiple of the transport; its localized Fourier
  transforms are rescaled by `|det e|⁻¹`
  (`Distribution.localFourier_compCLMOfContinuousLinearEquiv`).

## Implementation notes

The cutoffs `φ` are complex test functions, as in Hörmander's definition. Rapid decay on a set
`Γ` means a bound `(1 + ‖η‖) ^ N * ‖localFourier T φ η‖ ≤ C` on `Γ` for every `N`, and an open
cone is an open set closed under multiplication by positive reals. The complex conjugate of `T`
is `mapCLM conjCLE T`, and the complex point mass at `x₀` is `mapCLM ofRealCLM (delta x₀)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §8.1,
  Definition 8.1.2, and §8.2, Theorem 8.2.4 (the wave front set of a pullback, here along a
  linear change of coordinates).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, Lecture I, §7.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform RealInnerProductSpace ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}

/-- The **localized Fourier transform** `η ↦ T (φ e_η)` of a complex distribution `T` on `Ω`, cut
off by a complex test function `φ`, where `e_η x = 𝐞 (-⟪x, η⟫)`. It is the Fourier transform of
the compactly supported distribution `φ T`. -/
def localFourier (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) : ℂ :=
  T.complexPairing
    (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ)

/-- The defining equation of `Distribution.localFourier`: `T` paired with the product of `φ` and
the Fourier atom `e_η`. -/
theorem localFourier_def (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    T.localFourier φ η = T.complexPairing
      (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ) := by
  rw [localFourier]

/-- The localized Fourier transform at `η` pairs `T` with any test function equal to
`x ↦ φ x * 𝐞 (-⟪x, η⟫)`. -/
theorem localFourier_eq (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) {η : E} {ψ : 𝓓(Ω, ℂ)}
    (hψ : ∀ x, ψ x = φ x * 𝐞 (-⟪x, η⟫)) : T.localFourier φ η = T.complexPairing ψ := by
  rw [localFourier]
  congr 1
  ext x
  simp [hψ, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply]

/-- The localized Fourier transform is additive in the distribution. -/
@[simp]
theorem localFourier_add (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (T + S).localFourier φ η = T.localFourier φ η + S.localFourier φ η :=
  complexPairing_add T S _

/-- The localized Fourier transform is complex-linear in the distribution. -/
@[simp]
theorem localFourier_smul (c : ℂ) (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (c • T).localFourier φ η = c * T.localFourier φ η :=
  complexPairing_smul c T _

/-- The localized Fourier transform of the negative of a distribution is the negative. -/
@[simp]
theorem localFourier_neg (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (-T).localFourier φ η = -T.localFourier φ η := by
  rw [← neg_one_smul ℂ T, localFourier_smul, neg_one_mul]

/-- The localized Fourier transform of a difference of distributions is the difference. -/
@[simp]
theorem localFourier_sub (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (T - S).localFourier φ η = T.localFourier φ η - S.localFourier φ η := by
  rw [sub_eq_add_neg, localFourier_add, localFourier_neg, ← sub_eq_add_neg]

/-- The localized Fourier transform of the zero distribution vanishes. -/
@[simp]
theorem localFourier_zero (φ : 𝓓(Ω, ℂ)) (η : E) : (0 : 𝓓'(Ω, ℂ)).localFourier φ η = 0 := by
  rw [← zero_smul ℂ (0 : 𝓓'(Ω, ℂ)), localFourier_smul, zero_mul]

/-- The localized Fourier transform of a finite sum of distributions is the sum of their localized
Fourier transforms. -/
@[simp]
theorem localFourier_sum {ι : Type*} (s : Finset ι) (T : ι → 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (∑ i ∈ s, T i).localFourier φ η = ∑ i ∈ s, (T i).localFourier φ η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The localized Fourier transform is additive in the cutoff. -/
@[simp]
theorem localFourier_add_cutoff (T : 𝓓'(Ω, ℂ)) (φ ψ : 𝓓(Ω, ℂ)) (η : E) :
    T.localFourier (φ + ψ) η = T.localFourier φ η + T.localFourier ψ η := by
  simp only [localFourier, map_add]

/-- The localized Fourier transform is complex-linear in the cutoff. -/
@[simp]
theorem localFourier_smul_cutoff (T : 𝓓'(Ω, ℂ)) (c : ℂ) (φ : 𝓓(Ω, ℂ)) (η : E) :
    T.localFourier (c • φ) η = c * T.localFourier φ η := by
  rw [localFourier_eq T (c • φ) (ψ := c • bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
    (TauCeti.contDiff_fourierAtom η) φ) fun x => ?_, map_smul, smul_eq_mul,
    localFourier]
  simp [bilinLeftCLM_apply, mul_assoc, TauCeti.fourierAtom_eq_fourierChar,
    -TauCeti.fourierAtom_apply]

/-- The localized Fourier transform with zero cutoff vanishes. -/
@[simp]
theorem localFourier_zero_cutoff (T : 𝓓'(Ω, ℂ)) (η : E) : T.localFourier 0 η = 0 := by
  simpa using localFourier_smul_cutoff T 0 0 η

/-- The localized Fourier transform is additive in the cutoff over finite sums. -/
@[simp]
theorem localFourier_sum_cutoff {ι : Type*} (T : 𝓓'(Ω, ℂ)) (s : Finset ι) (φ : ι → 𝓓(Ω, ℂ))
    (η : E) : T.localFourier (∑ i ∈ s, φ i) η = ∑ i ∈ s, T.localFourier (φ i) η :=
  map_sum (AddMonoidHom.mk' (fun ψ ↦ T.localFourier ψ η)
    fun ψ ψ' ↦ localFourier_add_cutoff T ψ ψ' η) φ s

/-- At the zero frequency the localized Fourier transform is the pairing `T φ` with the cutoff. -/
@[simp]
theorem localFourier_at_zero (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    T.localFourier φ 0 = T.complexPairing φ :=
  localFourier_eq T φ fun x ↦ by simp

/-- Modulating a cutoff by Fourier atoms `η ↦ φ e_η` depends continuously on the frequency. -/
private theorem continuous_bilinLeftCLM_fourierAtom (φ : 𝓓(Ω, ℂ)) :
    Continuous fun η : E ↦
      bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ := by
  refine continuous_of_contDiff_uncurry
    φ.hasCompactSupport.isCompact φ.tsupport_subset (fun η ↦ ?_) ?_
  · simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact tsupport_mul_subset_left
  · simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply']
    exact (φ.contDiff.comp contDiff_snd).mul TauCeti.contDiff_uncurry_fourierAtom

/-- The localized Fourier transform `η ↦ T (φ e_η)` is continuous in the frequency. -/
theorem continuous_localFourier (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    Continuous (T.localFourier φ) :=
  T.complexPairing.continuous.comp (continuous_bilinLeftCLM_fourierAtom φ)

/-- Convergence of distributions in `𝓓'(Ω, ℂ)` gives uniform convergence of localized Fourier
transforms on compact sets of frequencies. -/
theorem tendstoUniformlyOn_localFourier {α : Type*} {l : Filter α} {f : α → 𝓓'(Ω, ℂ)}
    {T : 𝓓'(Ω, ℂ)} (h : Tendsto f l (𝓝 T)) (φ : 𝓓(Ω, ℂ)) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun a η ↦ (f a).localFourier φ η) (T.localFourier φ) l K := by
  set ψ : E → 𝓓(Ω, ℂ) := fun η ↦
    bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ
  have hψ : Continuous ψ := continuous_bilinLeftCLM_fourierAtom φ
  have hcomp (L : ℂ →L[ℝ] ℝ) :
      TendstoUniformlyOn (fun a η ↦ f a (postcompCLM (𝕜 := ℝ) L (ψ η)))
        (fun η ↦ T (postcompCLM (𝕜 := ℝ) L (ψ η))) l K :=
    (((UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn _ _ _).1 h _
      (hK.image ((postcompCLM (𝕜 := ℝ) L).continuous.comp hψ))).comp
      (fun η ↦ postcompCLM (𝕜 := ℝ) L (ψ η))).mono (subset_preimage_image _ _)
  have hsum := (hcomp reCLM).add
    ((uniformContinuous_const_smul I).comp_tendstoUniformlyOn (hcomp imCLM))
  refine (hsum.congr_right fun η _ ↦ ?_).congr (.of_forall fun a η _ ↦ ?_)
  · simp [ψ, localFourier_def, complexPairing_apply]
  · simp [ψ, localFourier_def, complexPairing_apply]

/-- If `S` pairs with each complex test function `ψ` as `T` with `P ψ`, where `P` acts as
multiplication by `g`, then the localized Fourier transform of `S` with cutoff `φ` is that of `T`
with cutoff `P φ`: multiplication by `g` commutes with modulation by the Fourier atom. -/
theorem localFourier_eq_of_complexPairing_eq {S T : 𝓓'(Ω, ℂ)} {P : 𝓓(Ω, ℂ) → 𝓓(Ω, ℂ)}
    {g : E → ℝ} (hS : ∀ ψ, S.complexPairing ψ = T.complexPairing (P ψ))
    (hP : ∀ ψ x, P ψ x = g x • ψ x) (φ : 𝓓(Ω, ℂ)) (η : E) :
    S.localFourier φ η = T.localFourier (P φ) η := by
  rw [localFourier, localFourier, hS]
  congr 1
  ext x
  simp [bilinLeftCLM_apply, hP, mul_assoc]

/-- The localized Fourier transform of a smooth multiple `g T` with cutoff `φ` is that of `T` with
cutoff `g φ`. -/
@[simp]
theorem localFourier_smulLeftCLM (T : 𝓓'(Ω, ℂ)) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (φ : 𝓓(Ω, ℂ)) (η : E) :
    (smulLeftCLM hg T).localFourier φ η = T.localFourier (TestFunction.smulLeftCLM Ω ℂ ⊤ g φ) η :=
  localFourier_eq_of_complexPairing_eq (complexPairing_smulLeftCLM hg T)
    (TestFunction.smulLeftCLM_apply_apply hg) φ η

/-- The localized Fourier transform of a multiple `g T`, for `g` smooth on `Ω` only, with cutoff
`φ` is that of `T` with cutoff `g φ`. -/
@[simp]
theorem localFourier_smulLeftCLMOfContDiffOn [FiniteDimensional ℝ E] (T : 𝓓'(Ω, ℂ)) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (smulLeftCLMOfContDiffOn hg T).localFourier φ η =
      T.localFourier (TestFunction.smulLeftCLMOfContDiffOn hg φ) η :=
  localFourier_eq_of_complexPairing_eq (complexPairing_smulLeftCLMOfContDiffOn hg T)
    (TestFunction.smulLeftCLMOfContDiffOn_apply hg) φ η

/-- Modulating the cutoff by the Fourier atom `e_ζ` shifts the localized Fourier transform by `ζ`:
`T ((φ e_ζ) e_η) = T (φ e_(ζ + η))`. -/
@[simp]
theorem localFourier_bilinLeftCLM_fourierAtom (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (ζ η : E) :
    T.localFourier (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom ζ)
      φ) η = T.localFourier φ (ζ + η) := by
  rw [localFourier_def, localFourier_def]
  congr 1
  ext x
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', TauCeti.fourierAtom_add_left]
  ring

/-- The localized Fourier transform of a restriction `T|_{Ω'}` with cutoff `φ` is that of `T`
with cutoff `φ` extended by zero. -/
@[simp]
theorem localFourier_restrictCLM {Ω' : Opens E} (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω', ℂ)) (η : E) :
    (restrictCLM T : 𝓓'(Ω', ℂ)).localFourier φ η =
      T.localFourier (TestFunction.monoCLM ℝ φ) η := by
  rw [localFourier, localFourier, complexPairing_restrictCLM]
  congr 1
  ext x
  by_cases h : Ω' ≤ Ω <;> simp [h, bilinLeftCLM_apply]

/-- A complex distribution `T` is **microlocally smooth** at `(x, ξ)` if some complex test
function `φ` with `φ x ≠ 0` has localized Fourier transform `localFourier T φ` rapidly
decreasing in an open cone `Γ` containing `ξ`. -/
def IsMicrolocallySmoothAt (T : 𝓓'(Ω, ℂ)) (x ξ : E) : Prop :=
  ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
    (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
    ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C

/-- Unfolds `IsMicrolocallySmoothAt` into its cutoff, cone and decay witnesses. -/
theorem isMicrolocallySmoothAt_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    T.IsMicrolocallySmoothAt x ξ ↔
      ∃ φ : 𝓓(Ω, ℂ), φ x ≠ 0 ∧ ∃ Γ : Set E, IsOpen Γ ∧ ξ ∈ Γ ∧
        (∀ t : ℝ, 0 < t → ∀ η ∈ Γ, t • η ∈ Γ) ∧
        ∀ N : ℕ, ∃ C, ∀ η ∈ Γ, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C :=
  Iff.rfl

/-- The **wave front set** of a complex distribution `T` on `Ω`: the pairs `(x, ξ)` with `x ∈ Ω`
and `ξ ≠ 0` at which `T` is not microlocally smooth. -/
def waveFrontSet (T : 𝓓'(Ω, ℂ)) : Set (E × E) :=
  {p | p.1 ∈ Ω ∧ p.2 ≠ 0 ∧ ¬ T.IsMicrolocallySmoothAt p.1 p.2}

@[simp]
theorem mem_waveFrontSet_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    (x, ξ) ∈ T.waveFrontSet ↔ x ∈ Ω ∧ ξ ≠ 0 ∧ ¬ T.IsMicrolocallySmoothAt x ξ :=
  Iff.rfl

/-- A distribution is microlocally smooth at every point `(x, ξ)` of `Ω × (E \ {0})` outside its
wave front set. -/
theorem isMicrolocallySmoothAt_of_notMem_waveFrontSet {T : 𝓓'(Ω, ℂ)} {x ξ : E} (hx : x ∈ Ω)
    (hξ : ξ ≠ 0) (h : (x, ξ) ∉ T.waveFrontSet) : T.IsMicrolocallySmoothAt x ξ :=
  not_not.1 fun hs => h ⟨hx, hξ, hs⟩

/-- Microlocal smoothness passes to a distribution with a smaller wave front set: if
`WF(S) ⊆ WF(T)` and `T` is microlocally smooth at `(x, ξ)` with `x ∈ Ω` and `ξ ≠ 0`, then so is
`S`. -/
theorem IsMicrolocallySmoothAt.of_waveFrontSet_subset {S T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (hST : S.waveFrontSet ⊆ T.waveFrontSet) (hx : x ∈ Ω) (hξ : ξ ≠ 0)
    (h : T.IsMicrolocallySmoothAt x ξ) : S.IsMicrolocallySmoothAt x ξ :=
  isMicrolocallySmoothAt_of_notMem_waveFrontSet hx hξ fun hm ↦ (hST hm).2.2 h

/-- The wave front set lies in `Ω × (E \ {0})`. -/
theorem waveFrontSet_subset (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet ⊆ (Ω : Set E) ×ˢ {0}ᶜ :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

/-- Microlocal smoothness depends only on the ray through the frequency. -/
theorem isMicrolocallySmoothAt_smul_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} {t : ℝ} (ht : 0 < t) :
    T.IsMicrolocallySmoothAt x (t • ξ) ↔ T.IsMicrolocallySmoothAt x ξ := by
  -- An open cone contains `ξ` exactly when it contains `t • ξ`.
  have key {s : ℝ} (hs : 0 < s) {ζ : E} :
      T.IsMicrolocallySmoothAt x ζ → T.IsMicrolocallySmoothAt x (s • ζ) := by
    rintro ⟨φ, hφ, Γ, hΓ, hζ, hcone, hdecay⟩
    exact ⟨φ, hφ, Γ, hΓ, hcone s hs ζ hζ, hcone, hdecay⟩
  refine ⟨fun h => ?_, key ht⟩
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using key (inv_pos.2 ht) h

/-- The wave front set is conic in the frequency variable. -/
theorem smul_mem_waveFrontSet_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} {t : ℝ} (ht : 0 < t) :
    (x, t • ξ) ∈ T.waveFrontSet ↔ (x, ξ) ∈ T.waveFrontSet := by
  simp [isMicrolocallySmoothAt_smul_iff ht, ht.ne']

/-- The set of points at which a distribution is microlocally smooth is open. -/
theorem isOpen_setOf_isMicrolocallySmoothAt (T : 𝓓'(Ω, ℂ)) :
    IsOpen {p : E × E | T.IsMicrolocallySmoothAt p.1 p.2} := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨φ, hφ, Γ, hΓ, hξ, hcone, hdecay⟩ => ?_
  have hU : IsOpen {y : E | φ y ≠ 0} := isOpen_ne_fun φ.continuous continuous_const
  filter_upwards [(hU.prod hΓ).mem_nhds ⟨hφ, hξ⟩] with q hq
  exact ⟨φ, hq.1, Γ, hΓ, hq.2, hcone, hdecay⟩

/-- The wave front set is closed in `Ω × (E \ {0})`. -/
theorem isOpen_diff_waveFrontSet (T : 𝓓'(Ω, ℂ)) :
    IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ T.waveFrontSet) := by
  have h : ((Ω : Set E) ×ˢ {0}ᶜ) \ T.waveFrontSet =
      ((Ω : Set E) ×ˢ {0}ᶜ) ∩ {p : E × E | T.IsMicrolocallySmoothAt p.1 p.2} := by
    ext ⟨x, ξ⟩
    simp only [waveFrontSet, Set.mem_sdiff, mem_inter_iff, mem_prod, mem_compl_iff, mem_ofPred_eq]
    tauto
  rw [h]
  exact (Ω.isOpen.prod isOpen_compl_singleton).inter T.isOpen_setOf_isMicrolocallySmoothAt

/-- The frequencies of the wave front set of `T` over a compact set `K ⊆ Ω`, together with `0`,
form a closed set: microlocal smoothness is an open condition, and `K` is compact. -/
theorem isClosed_insert_zero_image_snd_waveFrontSet_inter {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (T : 𝓓'(Ω, ℂ)) :
    IsClosed (insert 0 (Prod.snd '' (T.waveFrontSet ∩ K ×ˢ univ))) := by
  have hmem (ζ : E) : ζ ∈ (insert 0 (Prod.snd '' (T.waveFrontSet ∩ K ×ˢ univ)))ᶜ ↔
      ¬ζ = 0 ∧ ∀ x, (x, ζ) ∈ T.waveFrontSet → x ∉ K := by
    simp only [mem_compl_iff, mem_insert_iff, mem_image, mem_inter_iff, mem_prod, mem_univ,
      and_true, Prod.exists, exists_eq_right, not_or, not_exists, not_and]
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun ζ hζ ↦ ?_)
  obtain ⟨hζ0, hζK⟩ := (hmem ζ).1 hζ
  -- Near `ζ`, the distribution is microlocally smooth at every point of `K`.
  have hsmooth : ∀ x ∈ K, ∀ᶠ p : E × E in 𝓝 (ζ, x), T.IsMicrolocallySmoothAt p.2 p.1 := by
    intro x hx
    have hx' : T.IsMicrolocallySmoothAt x ζ := by
      by_contra hns
      exact hζK x (mem_waveFrontSet_iff.2 ⟨hKΩ hx, hζ0, hns⟩) hx
    exact ((isOpen_setOf_isMicrolocallySmoothAt T).preimage continuous_swap).mem_nhds hx'
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun ζ' x ↦ T.IsMicrolocallySmoothAt x ζ') hsmooth,
    isOpen_ne.mem_nhds hζ0] with ζ' hζ' hζ'0
  exact (hmem ζ').2 ⟨hζ'0, fun x hx hxK ↦ (mem_waveFrontSet_iff.1 hx).2.2 (hζ' x hxK)⟩

/-! ### Scalar multiples and conjugation -/

/-- A scalar multiple of `T` is microlocally smooth wherever `T` is. -/
theorem IsMicrolocallySmoothAt.smul {T : 𝓓'(Ω, ℂ)} {x ξ : E} (h : T.IsMicrolocallySmoothAt x ξ)
    (c : ℂ) : (c • T).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, Γ, hΓ, hξ, hcone, hdecay⟩ := h
  refine ⟨φ, hφ, Γ, hΓ, hξ, hcone, fun N => ?_⟩
  obtain ⟨C, hC⟩ := hdecay N
  refine ⟨‖c‖ * C, fun η hη => ?_⟩
  rw [localFourier_smul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC η hη) (norm_nonneg c)

/-- A real multiple of `T` is microlocally smooth wherever `T` is: `IsMicrolocallySmoothAt.smul`
for the real scalar action on complex distributions. -/
theorem IsMicrolocallySmoothAt.real_smul {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (h : T.IsMicrolocallySmoothAt x ξ) (r : ℝ) : (r • T).IsMicrolocallySmoothAt x ξ :=
  Complex.coe_smul r T ▸ h.smul (r : ℂ)

/-- A nonzero scalar multiple of `T` is microlocally smooth exactly where `T` is. -/
theorem isMicrolocallySmoothAt_smul_iff_of_ne_zero {T : 𝓓'(Ω, ℂ)} {x ξ : E} {c : ℂ}
    (hc : c ≠ 0) : (c • T).IsMicrolocallySmoothAt x ξ ↔ T.IsMicrolocallySmoothAt x ξ := by
  refine ⟨fun h => ?_, fun h => h.smul c⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹

/-- A scalar multiple of `T` has wave front set contained in that of `T`. -/
theorem waveFrontSet_smul_subset (c : ℂ) (T : 𝓓'(Ω, ℂ)) :
    (c • T).waveFrontSet ⊆ T.waveFrontSet :=
  fun _ ⟨hx, hξ, hT⟩ => ⟨hx, hξ, fun h => hT (h.smul c)⟩

/-- A nonzero scalar multiple of `T` has the same wave front set as `T`. -/
@[simp]
theorem waveFrontSet_smul {c : ℂ} (hc : c ≠ 0) (T : 𝓓'(Ω, ℂ)) :
    (c • T).waveFrontSet = T.waveFrontSet := by
  refine (waveFrontSet_smul_subset c T).antisymm ?_
  simpa [smul_smul, inv_mul_cancel₀ hc] using waveFrontSet_smul_subset c⁻¹ (c • T)

/-- The negative of `T` has the same wave front set as `T`. -/
@[simp]
theorem waveFrontSet_neg (T : 𝓓'(Ω, ℂ)) : (-T).waveFrontSet = T.waveFrontSet := by
  rw [← neg_one_smul ℂ T, waveFrontSet_smul (neg_ne_zero.2 one_ne_zero)]

/-- The localized Fourier transform of the complex conjugate distribution is the conjugate of the
localized Fourier transform at the opposite frequency, with conjugate cutoff. -/
theorem localFourier_conj (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (mapCLM conjCLE.toContinuousLinearMap T).localFourier φ η =
      conj (T.localFourier (postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap φ) (-η)) := by
  set ψ := bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ
  set ψ' := postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap ψ
  rw [localFourier_eq _ _ (ψ := ψ) fun x => TauCeti.fourierAtom_eq_fourierChar η x ▸ rfl,
    localFourier_eq _ _ (ψ := ψ') fun x => ?_]
  · have hre : postcompCLM (𝕜 := ℝ) reCLM ψ' = postcompCLM (𝕜 := ℝ) reCLM ψ := by
      ext x
      simp [ψ']
    have him : postcompCLM (𝕜 := ℝ) imCLM ψ' = -postcompCLM (𝕜 := ℝ) imCLM ψ := by
      ext x
      simp [ψ']
    simp only [complexPairing_apply, hre, him, map_neg, mapCLM_apply,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply, map_add, map_mul, conj_I, mul_neg, neg_mul]
    ring
  · simp only [ψ', postcompCLM_apply, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      conjCLE_apply, ψ, bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', map_mul,
      TauCeti.fourierAtom_eq_fourierChar, inner_neg_right, neg_neg]
    rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

/-- The complex conjugate of `T` is microlocally smooth at `(x, ξ)` exactly when `T` is
microlocally smooth at `(x, -ξ)`. -/
theorem isMicrolocallySmoothAt_conj_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E} :
    (mapCLM conjCLE.toContinuousLinearMap T).IsMicrolocallySmoothAt x ξ ↔
      T.IsMicrolocallySmoothAt x (-ξ) := by
  -- Conjugating the cutoff and reflecting the cone transfers the decay from `T` to its conjugate.
  have key {S : 𝓓'(Ω, ℂ)} {ζ : E} (h : S.IsMicrolocallySmoothAt x (-ζ)) :
      (mapCLM conjCLE.toContinuousLinearMap S).IsMicrolocallySmoothAt x ζ := by
    obtain ⟨φ, hφ, Γ, hΓ, hζ, hcone, hdecay⟩ := h
    refine ⟨postcompCLM (𝕜 := ℝ) conjCLE.toContinuousLinearMap φ, by simpa using hφ,
      Neg.neg ⁻¹' Γ, hΓ.preimage continuous_neg, hζ, fun t ht η hη => ?_, fun N => ?_⟩
    · simpa [smul_neg] using hcone t ht (-η) hη
    · obtain ⟨C, hC⟩ := hdecay N
      exact ⟨C, fun η hη => by simpa [localFourier_conj] using hC (-η) hη⟩
  refine ⟨fun h => ?_, key⟩
  rw [← mapCLM_conj_mapCLM_conj T]
  exact key (by rwa [neg_neg])

/-- Complex conjugation reflects the wave front set in the frequency variable. -/
theorem waveFrontSet_conj (T : 𝓓'(Ω, ℂ)) :
    (mapCLM conjCLE.toContinuousLinearMap T).waveFrontSet =
      Prod.map id Neg.neg ⁻¹' T.waveFrontSet := by
  ext ⟨x, ξ⟩
  simp [isMicrolocallySmoothAt_conj_iff]

/-- A real distribution, one fixed by complex conjugation, is microlocally smooth at `(x, -ξ)`
exactly when it is microlocally smooth at `(x, ξ)`. -/
theorem isMicrolocallySmoothAt_neg_iff_of_mapCLM_conj_eq {T : 𝓓'(Ω, ℂ)}
    (hT : mapCLM conjCLE.toContinuousLinearMap T = T) {x ξ : E} :
    T.IsMicrolocallySmoothAt x (-ξ) ↔ T.IsMicrolocallySmoothAt x ξ := by
  conv_rhs => rw [← hT]
  exact isMicrolocallySmoothAt_conj_iff.symm

/-! ### Support, smooth functions and point masses -/

/-- A distribution whose localized Fourier transform, for a cutoff not vanishing at `x`, decays
rapidly on all of `E` is microlocally smooth at `x` in every direction. -/
theorem isMicrolocallySmoothAt_of_forall_decay {T : 𝓓'(Ω, ℂ)} {x : E} {φ : 𝓓(Ω, ℂ)}
    (hφ : φ x ≠ 0) (h : ∀ N : ℕ, ∃ C, ∀ η, (1 + ‖η‖) ^ N * ‖T.localFourier φ η‖ ≤ C) (ξ : E) :
    T.IsMicrolocallySmoothAt x ξ :=
  ⟨φ, hφ, univ, isOpen_univ, mem_univ ξ, fun _ _ _ _ => mem_univ _,
    fun N => (h N).imp fun _ hC η _ => hC η⟩

/-- The localized Fourier transform of the complex point mass at `x₀`. -/
@[simp]
theorem localFourier_delta (x₀ : E) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))).localFourier φ η = φ x₀ * 𝐞 (-⟪x₀, η⟫) := by
  simp [localFourier, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- **The wave front set is upper semicontinuous in the base point.** If the frequencies of the
wave front set of `T` at a point `x ∈ Ω` lie in an open set `U` whose complement is closed under
multiplication by positive reals, then so do the frequencies of the wave front set of `T` at every
point near `x`. -/
theorem eventually_forall_mem_waveFrontSet_imp_mem {T : 𝓓'(Ω, ℂ)} {x : E} (hx : x ∈ Ω)
    {U : Set E} (hU : IsOpen U) (hcU : ∀ t : ℝ, 0 < t → ∀ ξ ∈ Uᶜ, t • ξ ∈ Uᶜ)
    (h : ∀ ξ, (x, ξ) ∈ T.waveFrontSet → ξ ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ ξ, (y, ξ) ∈ T.waveFrontSet → ξ ∈ U := by
  -- `T` is microlocally smooth at `x` in every direction of the compact set of unit vectors
  -- outside `U`, and microlocal smoothness is an open condition.
  have hK : IsCompact (Uᶜ ∩ Metric.sphere (0 : E) 1) :=
    (isCompact_sphere 0 1).inter_left hU.isClosed_compl
  have hsmooth : ∀ ν ∈ Uᶜ ∩ Metric.sphere (0 : E) 1,
      ∀ᶠ p : E × E in 𝓝 (x, ν), T.IsMicrolocallySmoothAt p.1 p.2 := by
    rintro ν ⟨hνU, hν⟩
    refine T.isOpen_setOf_isMicrolocallySmoothAt.mem_nhds (by_contra fun hns ↦ hνU (h ν ?_))
    exact mem_waveFrontSet_iff.2 ⟨hx, Metric.ne_of_mem_sphere hν one_ne_zero, hns⟩
  filter_upwards [hK.eventually_forall_of_forall_eventually hsmooth] with y hy ξ hξ
  -- Otherwise the unit vector `‖ξ‖⁻¹ ξ` lies outside `U`, and `T` is microlocally smooth at
  -- `(y, ξ)`.
  by_contra hξU
  obtain ⟨-, hξ0, hns⟩ := mem_waveFrontSet_iff.1 hξ
  have hpos : 0 < ‖ξ‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hξ0)
  refine hns ((isMicrolocallySmoothAt_smul_iff hpos).1 (hy _ ⟨hcU _ hpos ξ hξU, ?_⟩))
  simpa using norm_smul_inv_norm (𝕜 := ℝ) hξ0

omit [FiniteDimensional ℝ E] in
/-- The localized Fourier transform vanishes for a cutoff whose support is disjoint from the
support of the distribution. -/
theorem localFourier_eq_zero_of_disjoint_dsupport {T : 𝓓'(Ω, ℂ)} {φ : 𝓓(Ω, ℂ)}
    (h : Disjoint (tsupport φ) (dsupport T)) (η : E) : T.localFourier φ η = 0 := by
  rw [localFourier, ← map_zero T.complexPairing]
  -- The cut-off test function vanishes on the open neighbourhood `(tsupport φ)ᶜ` of the support.
  refine complexPairing_eq_of_eventuallyEq T ?_
  refine eventuallyEq_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhdsSet.2
    h.subset_compl_left) fun y hy => ?_
  simp [image_eq_zero_of_notMem_tsupport hy]

omit [FiniteDimensional ℝ E] in
/-- The localized Fourier transform vanishes for a cutoff supported in a set on which the
distribution vanishes. -/
theorem localFourier_eq_zero_of_isVanishingOn {T : 𝓓'(Ω, ℂ)} {U : Set E}
    (h : IsVanishingOn ⇑T U) {φ : 𝓓(Ω, ℂ)} (hφ : tsupport φ ⊆ U) (η : E) :
    T.localFourier φ η = 0 := by
  -- The real and imaginary parts of `φ e_η` are supported in `supp φ`.
  have hsupp (g : ℂ →L[ℝ] ℝ) : tsupport (postcompCLM (𝕜 := ℝ) g
      (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (TauCeti.contDiff_fourierAtom η) φ)) ⊆ U := by
    refine (closure_mono fun x hx ↦ ?_).trans hφ
    rw [Function.mem_support] at hx ⊢
    exact fun h0 ↦ hx (by simp [postcompCLM_apply, bilinLeftCLM_apply, h0])
  rw [localFourier_def, complexPairing_apply, h _ (hsupp _), h _ (hsupp _), mul_zero, add_zero]

/-- A distribution is microlocally smooth in every direction at a point of `Ω` outside its
support. -/
theorem isMicrolocallySmoothAt_of_notMem_dsupport {T : 𝓓'(Ω, ℂ)} {x : E} (hx : x ∈ Ω)
    (hxT : x ∉ dsupport T) (ξ : E) : T.IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
    (inter_mem (isClosed_dsupport.isOpen_compl.mem_nhds hxT) (Ω.isOpen.mem_nhds hx))
    inter_subset_right (1 : ℂ)
  refine isMicrolocallySmoothAt_of_forall_decay (φ := φ) (by simp [hφx])
    (fun N => ⟨0, fun η => ?_⟩) ξ
  simp [localFourier_eq_zero_of_disjoint_dsupport
    (disjoint_left.2 fun _ hy => (hφ hy).1 : Disjoint (tsupport φ) (dsupport T)) η]

/-- The zero distribution is microlocally smooth in every direction at every point of `Ω`. -/
theorem isMicrolocallySmoothAt_zero {x : E} (hx : x ∈ Ω) (ξ : E) :
    (0 : 𝓓'(Ω, ℂ)).IsMicrolocallySmoothAt x ξ :=
  isMicrolocallySmoothAt_of_notMem_dsupport hx (by simp) ξ

/-- The wave front set lies over the support of the distribution. -/
theorem waveFrontSet_subset_dsupport (T : 𝓓'(Ω, ℂ)) :
    T.waveFrontSet ⊆ dsupport T ×ˢ univ := by
  rintro ⟨x, ξ⟩ ⟨hx, -, hT⟩
  exact ⟨by_contra fun hxT => hT (isMicrolocallySmoothAt_of_notMem_dsupport hx hxT ξ), trivial⟩

omit [FiniteDimensional ℝ E] in
/-- Near a point of the support of `T` there are complex cutoffs `φ` with `T φ ≠ 0`, that is, with
localized Fourier transform nonzero at the zero frequency. -/
theorem exists_tsupport_subset_localFourier_at_zero_ne_zero {T : 𝓓'(Ω, ℂ)} {x : E}
    (hx : x ∈ dsupport T) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U ∧ T.localFourier φ 0 ≠ 0 := by
  obtain ⟨θ, hθ, hTθ⟩ := (mem_dsupport_iff_forall_exists_ne x).1 hx (interior U)
    (mem_interior_iff_mem_nhds.2 hU) isOpen_interior
  exact ⟨postcompCLM (𝕜 := ℝ) ofRealCLM θ,
    (tsupport_postcompCLM_subset _ θ).trans (hθ.trans interior_subset), by simpa using hTθ⟩

/-- The zero distribution has empty wave front set. -/
@[simp]
theorem waveFrontSet_zero : (0 : 𝓓'(Ω, ℂ)).waveFrontSet = ∅ := by
  have h : dsupport ⇑(0 : 𝓓'(Ω, ℂ)) = ∅ := (dsupport_eq_empty_iff _).2 rfl
  refine subset_empty_iff.1 ((waveFrontSet_subset_dsupport 0).trans ?_)
  rw [h, empty_prod]

/-- The point mass at `x₀ ∈ Ω` has wave front set `{x₀} × (E \ {0})`: it is singular at `x₀` in
every direction. -/
theorem waveFrontSet_delta {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    (mapCLM ofRealCLM (delta x₀ : 𝓓'(Ω, ℝ))).waveFrontSet = {x₀} ×ˢ {0}ᶜ := by
  ext ⟨x, ξ⟩
  refine ⟨fun ⟨hx, hξ, hT⟩ => ⟨by_contra fun hne => hT ?_, hξ⟩, fun ⟨hx, hξ⟩ => ?_⟩
  · -- Away from `x₀`, a cutoff vanishing at `x₀` kills the localized Fourier transform.
    obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
      (inter_mem (isOpen_compl_singleton.mem_nhds hne) (Ω.isOpen.mem_nhds hx)) inter_subset_right
      (1 : ℂ)
    have hφx₀ : φ x₀ = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφ h).1 rfl
    exact isMicrolocallySmoothAt_of_forall_decay (φ := φ) (by simp [hφx])
      (fun N => ⟨0, fun η => by simp [hφx₀]⟩) ξ
  · -- At `x₀` the localized Fourier transform has constant modulus `‖φ x₀‖` on every ray.
    rw [mem_singleton_iff] at hx
    subst hx
    refine ⟨hx₀, hξ, fun ⟨φ, hφ, Γ, _, hξΓ, hcone, hdecay⟩ => ?_⟩
    obtain ⟨C, hC⟩ := hdecay 1
    have ha : 0 < ‖φ x‖ := norm_pos_iff.2 hφ
    have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set t := |C| / (‖φ x‖ * ‖ξ‖) + 1
    have ht : 0 < t := by positivity
    have hbound := hC (t • ξ) (hcone t ht ξ hξΓ)
    simp only [localFourier_delta, norm_mul, Circle.norm_coe, mul_one, pow_one, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht] at hbound
    have htξ : t * ‖ξ‖ * ‖φ x‖ = |C| + ‖ξ‖ * ‖φ x‖ := by
      simp only [t]
      field_simp
    nlinarith [le_abs_self C, mul_pos hξ' ha]

variable [MeasurableSpace E] [BorelSpace E]

/-- If `T` coincides on a set `U` with a locally integrable function `f`, in the sense that
`T φ = ∫ φ • f` for every real test function `φ` supported in `U`, then for a cutoff `φ` supported
in `U` the localized Fourier transform of `T` is the Fourier transform of `φ f`. -/
theorem localFourier_eq_fourier {T : 𝓓'(Ω, ℂ)} {U : Set E} {f : E → ℂ}
    (hf : MeasureTheory.LocallyIntegrableOn f U)
    (hT : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) {φ : 𝓓(Ω, ℂ)}
    (hφ : tsupport φ ⊆ U) (η : E) : T.localFourier φ η = 𝓕 (fun y => φ y * f y) η := by
  have hψ : tsupport (bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.contDiff_fourierAtom η) φ) ⊆ U := by
    rw [bilinLeftCLM_apply]
    exact (tsupport_mul_subset_left (f := φ)).trans hφ
  rw [localFourier, complexPairing_eq_integral hf hT hψ, Real.fourier_eq]
  simp only [bilinLeftCLM_apply, ContinuousLinearMap.mul_apply', Circle.smul_def, smul_eq_mul,
    TauCeti.fourierAtom_eq_fourierChar]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- For a locally integrable function `f` on `Ω`, the localized Fourier transform of `f` cut off by
`φ` is the Fourier transform of `φ f`. -/
theorem localFourier_ofFun {f : E → ℂ} (hf : MeasureTheory.LocallyIntegrableOn f Ω)
    (φ : 𝓓(Ω, ℂ)) (η : E) :
    (ofFun Ω f MeasureTheory.volume ⊤).localFourier φ η = 𝓕 (fun x => φ x * f x) η :=
  localFourier_eq_fourier hf (fun _ _ => ofFun_apply hf) φ.tsupport_subset η

/-- **Microlocal smoothness over the smooth part.** If `T` coincides on an open set `U` with a
function `f` smooth on `U`, in the sense that `T φ = ∫ φ • f` for every real test function `φ`
supported in `U`, then `T` is microlocally smooth at every point of `U ∩ Ω` in every direction. -/
theorem isMicrolocallySmoothAt_of_apply_eq_integral {T : 𝓓'(Ω, ℂ)} {U : Set E} (hU : IsOpen U)
    {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hT : ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ U → T φ = ∫ y, φ y • f y) {x : E} (hxU : x ∈ U)
    (hxΩ : x ∈ Ω) (ξ : E) : T.IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
    (inter_mem (hU.mem_nhds hxU) (Ω.isOpen.mem_nhds hxΩ)) inter_subset_right (1 : ℂ)
  have hφU : tsupport φ ⊆ U := hφ.trans inter_subset_left
  -- The product `φ f` is smooth and compactly supported, so its Fourier transform decays rapidly.
  have hg : ContDiff ℝ ∞ fun y => φ y * f y := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · exact φ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hφU h)] with z hz
      simp [hz]
  refine isMicrolocallySmoothAt_of_forall_decay (φ := φ) (by simp [hφx]) (fun N => ?_) ξ
  simpa only [localFourier_eq_fourier (hf.continuousOn.locallyIntegrableOn hU.measurableSet) hT
    hφU] using TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hg
      φ.hasCompactSupport.mul_right N

/-- A function smooth on `Ω` is microlocally smooth at every point of `Ω` in every direction. -/
theorem isMicrolocallySmoothAt_ofFun {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) {x : E}
    (hx : x ∈ Ω) (ξ : E) : (ofFun Ω f MeasureTheory.volume ⊤).IsMicrolocallySmoothAt x ξ :=
  isMicrolocallySmoothAt_of_apply_eq_integral Ω.isOpen hf
    (fun _ _ => ofFun_apply (hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)) hx hx ξ

/-- A function smooth on `Ω` has empty wave front set. -/
theorem waveFrontSet_ofFun_eq_empty {f : E → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) :
    (ofFun Ω f MeasureTheory.volume ⊤).waveFrontSet = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨hx, _, h⟩ => h (isMicrolocallySmoothAt_ofFun hf hx _)

/-! ### The surface measure of a subspace -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The restriction of a test function on `Ω` to a subspace `V` is smooth and compactly
supported. -/
private theorem contDiff_and_hasCompactSupport_restrict (V : Submodule ℝ E) (φ : 𝓓(Ω, ℂ)) :
    ContDiff ℝ ∞ (fun v : V => φ v) ∧ HasCompactSupport (fun v : V => φ v) :=
  ⟨φ.contDiff.comp V.subtypeL.contDiff, φ.hasCompactSupport.comp_isClosedEmbedding
    (V.isClosedEmbedding_subtype V.isClosed_of_finiteDimensional)⟩

/-- The localized Fourier transform of the surface measure of a subspace `V`, that is, Lebesgue
measure of `V` pushed forward to `E`, is the Fourier transform on `V` of the restriction of the
cutoff to `V`, evaluated at the orthogonal projection of the frequency onto `V`. -/
@[simp]
theorem localFourier_ofFun_one_map_subtype (V : Submodule ℝ E) (φ : 𝓓(Ω, ℂ)) (η : E) :
    (ofFun Ω 1 (MeasureTheory.volume.map ((↑) : V → E)) ⊤).localFourier φ η =
      𝓕 (fun v : V => φ v) (V.orthogonalProjectionOnto η) := by
  have hce : Topology.IsClosedEmbedding ((↑) : V → E) :=
    V.isClosedEmbedding_subtype V.isClosed_of_finiteDimensional
  -- The pushed-forward measure is finite on compact sets, so constants are locally integrable.
  have := MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_of_isProperMap MeasureTheory.volume
    hce.isProperMap
  rw [localFourier,
    complexPairing_ofFun (f := 1) ((MeasureTheory.locallyIntegrable_const 1).locallyIntegrableOn _),
    hce.measurableEmbedding.integral_map, Real.fourier_eq]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v => ?_)
  beta_reduce
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  simp [bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply,
    Circle.smul_def, mul_comm]

/-- Away from `V` the surface measure of `V` is microlocally smooth in every direction. -/
private theorem isMicrolocallySmoothAt_ofFun_one_map_subtype_of_notMem (V : Submodule ℝ E)
    {x : E} (hx : x ∈ Ω) (hxV : x ∉ V) (ξ : E) :
    (ofFun Ω 1 (MeasureTheory.volume.map ((↑) : V → E)) ⊤).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤)
    (inter_mem (V.isClosed_of_finiteDimensional.isOpen_compl.mem_nhds hxV) (Ω.isOpen.mem_nhds hx))
    inter_subset_right (1 : ℂ)
  -- The cutoff vanishes on `V`, so the localized Fourier transform vanishes identically.
  have hg : (fun v : V => φ v) = 0 :=
    funext fun v => image_eq_zero_of_notMem_tsupport fun h => (hφ h).1 v.property
  exact isMicrolocallySmoothAt_of_forall_decay (φ := φ) (by simp [hφx])
    (fun N => ⟨0, fun η => by simp [hg, Real.fourier_eq]⟩) ξ

/-- At a frequency `ξ` which is not orthogonal to `V`, the surface measure of `V` is microlocally
smooth: its localized Fourier transform decays rapidly in the open cone of frequencies `η` with
`‖P ξ‖ ‖η‖ < 2 ‖ξ‖ ‖P η‖`, where `P` is the orthogonal projection onto `V`. -/
private theorem isMicrolocallySmoothAt_ofFun_one_map_subtype_of_notMem_orthogonal
    (V : Submodule ℝ E) {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ∉ Vᗮ) :
    (ofFun Ω 1 (MeasureTheory.volume.map ((↑) : V → E)) ⊤).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, -, hφx⟩ := exists_tsupport_subset_apply_eq (n := ⊤) (Ω.isOpen.mem_nhds hx)
    subset_rfl (1 : ℂ)
  set P := V.orthogonalProjectionOnto
  have hPξ : 0 < ‖P ξ‖ :=
    norm_pos_iff.2 <| by rwa [ne_eq, Submodule.orthogonalProjectionOnto_eq_zero_iff]
  have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 fun h => hξ (h ▸ Vᗮ.zero_mem)
  refine ⟨φ, by simp [hφx], {η | ‖P ξ‖ * ‖η‖ < 2 * ‖ξ‖ * ‖P η‖},
    isOpen_lt (by fun_prop) (by fun_prop),
    by simp only [mem_ofPred_eq]; nlinarith [mul_pos hPξ hξ0], fun t ht η hη => ?_, fun N => ?_⟩
  · simp only [mem_ofPred_eq, map_smul, norm_smul, Real.norm_of_nonneg ht.le] at hη ⊢
    nlinarith [mul_lt_mul_of_pos_left hη ht]
  · -- On the cone `1 + ‖η‖ ≤ (1 + b) (1 + ‖P η‖)`, and the restriction of `φ` to `V` is a test
    -- function, whose Fourier transform decays rapidly.
    obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le
      (contDiff_and_hasCompactSupport_restrict V φ).1
      (contDiff_and_hasCompactSupport_restrict V φ).2 N
    set b := 2 * ‖ξ‖ / ‖P ξ‖
    refine ⟨(1 + b) ^ N * C, fun η hη => ?_⟩
    have hb : 0 ≤ b := by positivity
    have hηb : ‖η‖ ≤ b * ‖P η‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hPξ]
      exact mul_comm ‖η‖ _ ▸ hη.le
    have h1 : 1 + ‖η‖ ≤ (1 + b) * (1 + ‖P η‖) := by nlinarith [norm_nonneg (P η)]
    rw [localFourier_ofFun_one_map_subtype]
    calc (1 + ‖η‖) ^ N * ‖𝓕 (fun v : V => φ v) (P η)‖
        ≤ ((1 + b) * (1 + ‖P η‖)) ^ N * ‖𝓕 (fun v : V => φ v) (P η)‖ := by gcongr
      _ = (1 + b) ^ N * ((1 + ‖P η‖) ^ N * ‖𝓕 (fun v : V => φ v) (P η)‖) := by
          rw [mul_pow]; ring
      _ ≤ (1 + b) ^ N * C := by gcongr; exact hC _

/-- At a point of `V` the surface measure of `V` is not microlocally smooth in any nonzero
direction `ξ ∈ Vᗮ`: every open cone around `ξ` contains the frequencies `t • ξ + w` for `w ∈ V`
and `t` large, at which the localized Fourier transform takes the value `𝓕 (φ|_V) w`
independently of `t`, so rapid decay forces `φ|_V = 0`. -/
private theorem not_isMicrolocallySmoothAt_ofFun_one_map_subtype (V : Submodule ℝ E) {x ξ : E}
    (hxV : x ∈ V) (hξ : ξ ∈ Vᗮ) (hξ0 : ξ ≠ 0) :
    ¬ (ofFun Ω 1 (MeasureTheory.volume.map ((↑) : V → E)) ⊤).IsMicrolocallySmoothAt x ξ := by
  rintro ⟨φ, hφ, Γ, hΓ, hξΓ, hcone, hdecay⟩
  obtain ⟨C, hC⟩ := hdecay 1
  -- The Fourier transform of the restriction of the cutoff to `V` vanishes at each `w ∈ V`: it is
  -- the value of the localized Fourier transform all along the line `t ↦ t • ξ + w`.
  have hF : 𝓕 (fun v : V => φ v) = 0 := by
    ext w
    refine hΓ.eq_zero_of_forall_smul_add_eq (g := localFourier _ φ) (w := (w : E)) hξΓ hξ0 hcone
      (fun η hη => by simpa only [pow_one] using hC η hη) fun t => ?_
    rw [localFourier_ofFun_one_map_subtype, map_add, map_smul,
      (Submodule.orthogonalProjectionOnto_eq_zero_iff).2 hξ, smul_zero, zero_add,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  -- By Fourier inversion the restriction vanishes, contradicting `φ x ≠ 0`.
  have hg := contDiff_and_hasCompactSupport_restrict V φ
  exact hφ (congrFun (hg.1.continuous.eq_zero_of_fourier_eq_zero
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2) hF) ⟨x, hxV⟩)

/-- **The wave front set of the surface measure of a subspace is its conormal set.** The surface
measure of a subspace `V`, that is, Lebesgue measure of `V` pushed forward to `E`, is singular
exactly at the points of `V` in `Ω`, and there exactly in the nonzero directions orthogonal to
`V`. For `V = ⊤` the measure is Lebesgue measure and the wave front set is empty; for `V = ⊥` it
is the point mass at the origin, singular in every direction. -/
theorem waveFrontSet_ofFun_one_map_subtype (V : Submodule ℝ E) :
    (ofFun Ω 1 (MeasureTheory.volume.map ((↑) : V → E)) ⊤).waveFrontSet =
      ((Ω : Set E) ∩ V) ×ˢ ((Vᗮ : Set E) \ {0}) := by
  ext ⟨x, ξ⟩
  simp only [mem_waveFrontSet_iff, mem_prod, mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe,
    mem_singleton_iff]
  refine ⟨fun ⟨hx, hξ, hT⟩ => ⟨⟨hx, ?_⟩, ?_, hξ⟩, fun ⟨⟨hx, hxV⟩, hξV, hξ⟩ =>
    ⟨hx, hξ, not_isMicrolocallySmoothAt_ofFun_one_map_subtype V hxV hξV hξ⟩⟩
  · exact by_contra fun hxV =>
      hT (isMicrolocallySmoothAt_ofFun_one_map_subtype_of_notMem V hx hxV ξ)
  · exact by_contra fun hξV =>
      hT (isMicrolocallySmoothAt_ofFun_one_map_subtype_of_notMem_orthogonal V hx hξV)

/-! ### Haar measure on the image of an injective linear map -/

section LinearImage

open MeasureTheory
open scoped NNReal

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **The wave front set of a Haar measure carried by a subspace.** For an injective continuous
linear map `L : E' → E` and an additive Haar measure `μ` on `E'`, the measure `L_* μ` is singular
exactly at the points `L u` in `Ω`, and there exactly in the nonzero directions orthogonal to the
range of `L`. -/
theorem waveFrontSet_ofFun_one_map_of_injective (μ : Measure E') [μ.IsAddHaarMeasure]
    {L : E' →L[ℝ] E} (hL : Function.Injective L) (Ω : Opens E) :
    (ofFun Ω (1 : E → ℂ) (μ.map L) ⊤).waveFrontSet =
      {p : E × E | p.1 ∈ Ω ∧ (∃ u, L u = p.1) ∧ p.2 ≠ 0 ∧ ∀ u, ⟪p.2, L u⟫ = 0} := by
  set V := LinearMap.range (L : E' →ₗ[ℝ] E)
  -- `L` is an isomorphism onto `V`, which carries `μ` to a Haar measure of `V`, a positive multiple
  -- `c` of the volume of `V`.
  let L' : E' ≃L[ℝ] V := (LinearEquiv.ofInjective (L : E' →ₗ[ℝ] E) hL).toContinuousLinearEquiv
  have := L'.isAddHaarMeasure_map μ
  set c := Measure.addHaarScalarFactor (μ.map L') volume
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hL' : (L : E' → E) = ((↑) : V → E) ∘ L' :=
    funext fun u ↦ (LinearEquiv.ofInjective_apply (L : E' →ₗ[ℝ] E) (h := hL) u).symm
  have hμ : μ.map L = c • volume.map ((↑) : V → E) := by
    rw [hL', ← Measure.map_map continuous_subtypeVal.measurable L'.continuous.measurable,
      ← Measure.map_smul]
    · exact congrArg (Measure.map _) (Measure.isAddLeftInvariant_eq_smul (μ.map L') volume)
    · exact continuous_subtypeVal.aemeasurable
  have hce : Topology.IsClosedEmbedding ((↑) : V → E) :=
    V.isClosedEmbedding_subtype V.isClosed_of_finiteDimensional
  have := Measure.isFiniteMeasureOnCompacts_map_of_isProperMap volume hce.isProperMap
  -- Scaling the measure by `c` scales the distribution by `c`.
  have hS : ofFun Ω (1 : E → ℂ) (μ.map L) ⊤ =
      ((c : ℝ) : ℂ) • ofFun Ω (1 : E → ℂ) (volume.map ((↑) : V → E)) ⊤ := by
    ext φ
    rw [hμ, smul_apply, ofFun_apply (f := 1) ((locallyIntegrable_const 1).locallyIntegrableOn _),
      ofFun_apply (f := 1) ((locallyIntegrable_const 1).locallyIntegrableOn _),
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, smul_eq_mul]
  rw [hS, waveFrontSet_smul (Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 hc.ne')),
    waveFrontSet_ofFun_one_map_subtype]
  ext ⟨x, ξ⟩
  simp only [mem_prod, mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff, mem_singleton_iff,
    Submodule.mem_orthogonal', mem_ofPred_eq]
  have hξ : (∀ v ∈ V, ⟪ξ, v⟫ = 0) ↔ ∀ u, ⟪ξ, L u⟫ = 0 :=
    ⟨fun h u ↦ h _ ⟨u, rfl⟩, fun h _ ⟨u, hu⟩ ↦ hu ▸ h u⟩
  rw [LinearMap.mem_range, hξ]
  tauto

end LinearImage

end FiniteDimensional

/-! ### Linear changes of coordinates -/

section LinearEquiv

open scoped InnerProduct

section Transport

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [CompleteSpace E]
  [CompleteSpace E'] {Ω' : Opens E'}

/-- **Localized Fourier transforms under transport.** The localized Fourier transform of the
transport `e^* T = φ ↦ T (φ ∘ e⁻¹)` along `e : E' ≃L[ℝ] E` with cutoff `φ`, at the frequency `η`,
is that of `T` with the transported cutoff `φ ∘ e⁻¹`, at the frequency `(e⁻¹)ᵀ η`. -/
theorem localFourier_transportCLM (e : E' ≃L[ℝ] E) (h : MapsTo e Ω' Ω) (T : 𝓓'(Ω, ℂ))
    (φ : 𝓓(Ω', ℂ)) (η : E') :
    (transportCLM e h T).localFourier φ η =
      T.localFourier (e.transportTestFunction ℝ h φ) (((e.symm : E →L[ℝ] E')†) η) := by
  rw [localFourier_def, complexPairing_transportCLM]
  refine (localFourier_eq _ _ fun y ↦ ?_).symm
  simp [bilinLeftCLM_apply, TauCeti.fourierAtom_eq_fourierChar, -TauCeti.fourierAtom_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- If `T` is microlocally smooth at `(e x, (e⁻¹)ᵀ ξ)`, then its transport along `e` is
microlocally smooth at `(x, ξ)`. Here `e` identifies `Ω'` with `Ω`. -/
theorem IsMicrolocallySmoothAt.transportCLM {T : 𝓓'(Ω, ℂ)} {x ξ : E'} (e : E' ≃L[ℝ] E)
    (h : MapsTo e Ω' Ω) (h' : MapsTo e.symm Ω Ω')
    (hT : T.IsMicrolocallySmoothAt (e x) (((e.symm : E →L[ℝ] E')†) ξ)) :
    (transportCLM e h T).IsMicrolocallySmoothAt x ξ := by
  obtain ⟨φ, hφ, Γ, hΓ, hξ, hcone, hdecay⟩ := hT
  set A : E' →L[ℝ] E := (e.symm : E →L[ℝ] E')†
  -- The cutoff `φ ∘ e` and the cone `A⁻¹ Γ` carry the decay of `T` over to its transport.
  refine ⟨e.symm.transportTestFunction ℝ h' φ, by simpa using hφ, A ⁻¹' Γ,
    hΓ.preimage A.continuous, hξ, fun t ht η hη => ?_, fun N => ?_⟩
  · simpa only [mem_preimage, map_smul] using hcone t ht (A η) hη
  obtain ⟨C, hC⟩ := hdecay N
  refine ⟨(1 + ‖(e : E' →L[ℝ] E)‖) ^ N * C, fun η hη => ?_⟩
  -- Since `eᵀ` inverts `A`, `‖η‖ ≤ ‖eᵀ‖ ‖A η‖ = ‖e‖ ‖A η‖`.
  have hηe : ‖η‖ ≤ ‖(e : E' →L[ℝ] E)‖ * ‖A η‖ := by
    have h := e.symm.adjoint_symm_adjoint_apply η
    rw [ContinuousLinearEquiv.symm_symm] at h
    calc ‖η‖ = ‖((e : E' →L[ℝ] E)†) (A η)‖ := by rw [h]
      _ ≤ ‖(e : E' →L[ℝ] E)†‖ * ‖A η‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(e : E' →L[ℝ] E)‖ * ‖A η‖ := by rw [LinearIsometryEquiv.norm_map]
  have hηA : 1 + ‖η‖ ≤ (1 + ‖(e : E' →L[ℝ] E)‖) * (1 + ‖A η‖) := by
    nlinarith [norm_nonneg (A η), norm_nonneg (e : E' →L[ℝ] E)]
  rw [localFourier_transportCLM,
    ContinuousLinearEquiv.transportTestFunction_transportTestFunction_symm]
  calc (1 + ‖η‖) ^ N * ‖T.localFourier φ (A η)‖
      ≤ ((1 + ‖(e : E' →L[ℝ] E)‖) * (1 + ‖A η‖)) ^ N * ‖T.localFourier φ (A η)‖ := by
        gcongr
    _ = (1 + ‖(e : E' →L[ℝ] E)‖) ^ N * ((1 + ‖A η‖) ^ N * ‖T.localFourier φ (A η)‖) := by
        rw [mul_pow, mul_assoc]
    _ ≤ (1 + ‖(e : E' →L[ℝ] E)‖) ^ N * C := by
        gcongr
        exact hC (A η) hη

/-- **Microlocal smoothness under transport.** When `e : E' ≃L[ℝ] E` identifies `Ω'` with `Ω`,
the transport `e^* T` is microlocally smooth at `(x, ξ)` exactly when `T` is microlocally smooth
at `(e x, (e⁻¹)ᵀ ξ)`. -/
theorem isMicrolocallySmoothAt_transportCLM_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E'} (e : E' ≃L[ℝ] E)
    (h : MapsTo e Ω' Ω) (h' : MapsTo e.symm Ω Ω') :
    (transportCLM e h T).IsMicrolocallySmoothAt x ξ ↔
      T.IsMicrolocallySmoothAt (e x) (((e.symm : E →L[ℝ] E')†) ξ) := by
  refine ⟨fun hT ↦ ?_, fun hT ↦ hT.transportCLM e h h'⟩
  -- Transport `e^* T` back along `e⁻¹`, which gives back `T`.
  have hT' : (transportCLM e h T).IsMicrolocallySmoothAt (e.symm (e x))
      (((e.symm.symm : E' →L[ℝ] E)†) (((e.symm : E →L[ℝ] E')†) ξ)) := by
    simpa only [ContinuousLinearEquiv.adjoint_symm_adjoint_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hT
  have hT'' := hT'.transportCLM e.symm h' (by simpa using h)
  rwa [transportCLM_symm_transportCLM] at hT''

/-- **The wave front set under transport.** When `e : E' ≃L[ℝ] E` identifies `Ω'` with `Ω`, the
wave front set of the transport `e^* T` consists of the `(x, ξ)` with `(e x, (e⁻¹)ᵀ ξ)` in the
wave front set of `T`: positions move by `e⁻¹` and covectors by the transpose `eᵀ`. For a linear
isometry `L`, the transpose inverse `(L⁻¹)ᵀ` is `L` itself
(`LinearIsometryEquiv.adjoint_toContinuousLinearEquiv_symm`), so positions and covectors both
move by `L⁻¹`. -/
theorem waveFrontSet_transportCLM (e : E' ≃L[ℝ] E) (h : MapsTo e Ω' Ω)
    (h' : MapsTo e.symm Ω Ω') (T : 𝓓'(Ω, ℂ)) :
    (transportCLM e h T).waveFrontSet =
      Prod.map e ((e.symm : E →L[ℝ] E')†) ⁻¹' T.waveFrontSet := by
  ext ⟨x, ξ⟩
  have hx : x ∈ Ω' ↔ e x ∈ Ω := ⟨fun hx => h hx, fun hx => by simpa using h' hx⟩
  have hξ : ξ ≠ 0 ↔ ((e.symm : E →L[ℝ] E')†) ξ ≠ 0 := by
    refine ⟨fun hne h0 => hne ?_, fun hne h0 => hne (by simp [h0])⟩
    rw [← e.symm.adjoint_symm_adjoint_apply ξ, h0, map_zero]
  simp only [mem_waveFrontSet_iff, mem_preimage, Prod.map_apply, hx, hξ,
    isMicrolocallySmoothAt_transportCLM_iff e h h']

end Transport

variable {V : Opens E}

/-- The Jacobian factor `|det e|⁻¹` of an automorphism `e` is nonzero. -/
private theorem ofReal_abs_det_inv_ne_zero (e : E ≃L[ℝ] E) :
    ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) ≠ 0 := by
  simpa using LinearEquiv.isUnit_det' e.toLinearEquiv |>.ne_zero

/-- The pullback of a complex-valued distribution along an automorphism `e` is the transport
along `e`, scaled by the complex number `|det e|⁻¹`. -/
private theorem compCLMOfContinuousLinearEquiv_apply_eq_smul_transportCLM (e : E ≃L[ℝ] E)
    (hVO : MapsTo e V Ω) (T : 𝓓'(Ω, ℂ)) :
    compCLMOfContinuousLinearEquiv e hVO T =
      ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ) • transportCLM e hVO T := by
  rw [compCLMOfContinuousLinearEquiv_eq_smul_transportCLM, _root_.smul_apply]
  exact (Complex.coe_smul _ _).symm

variable [FiniteDimensional ℝ E]

/-- **Localized Fourier transforms under a linear change of coordinates.** The localized Fourier
transform of the pullback `e^* T` with cutoff `φ`, at the frequency `η`, is `|det e|⁻¹` times that
of `T` with the transported cutoff `φ ∘ e⁻¹`, at the frequency `(e⁻¹)ᵀ η`. -/
theorem localFourier_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) (hVO : MapsTo e V Ω)
    (T : 𝓓'(Ω, ℂ)) (φ : 𝓓(V, ℂ)) (η : E) :
    (compCLMOfContinuousLinearEquiv e hVO T).localFourier φ η =
      (|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) *
        T.localFourier (e.transportTestFunction ℝ hVO φ) (((e.symm : E →L[ℝ] E)†) η) := by
  rw [compCLMOfContinuousLinearEquiv_apply_eq_smul_transportCLM, localFourier_smul,
    localFourier_transportCLM]

/-- If `T` is microlocally smooth at `(e x, (e⁻¹)ᵀ ξ)`, then its pullback along `e` is
microlocally smooth at `(x, ξ)`. Here `e` identifies `V` with `Ω`. -/
theorem IsMicrolocallySmoothAt.compCLMOfContinuousLinearEquiv {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (e : E ≃L[ℝ] E) (hVO : MapsTo e V Ω) (hOV : MapsTo e.symm Ω V)
    (h : T.IsMicrolocallySmoothAt (e x) (((e.symm : E →L[ℝ] E)†) ξ)) :
    (compCLMOfContinuousLinearEquiv e hVO T).IsMicrolocallySmoothAt x ξ := by
  -- The pullback is a scalar multiple of the transport.
  rw [compCLMOfContinuousLinearEquiv_apply_eq_smul_transportCLM]
  exact (h.transportCLM e hVO hOV).smul _

/-- **Microlocal smoothness under a linear change of coordinates.** When `e` identifies `V` with
`Ω`, the pullback `e^* T` is microlocally smooth at `(x, ξ)` exactly when `T` is microlocally
smooth at `(e x, (e⁻¹)ᵀ ξ)`. -/
theorem isMicrolocallySmoothAt_compCLMOfContinuousLinearEquiv_iff {T : 𝓓'(Ω, ℂ)} {x ξ : E}
    (e : E ≃L[ℝ] E) (hVO : MapsTo e V Ω) (hOV : MapsTo e.symm Ω V) :
    (compCLMOfContinuousLinearEquiv e hVO T).IsMicrolocallySmoothAt x ξ ↔
      T.IsMicrolocallySmoothAt (e x) (((e.symm : E →L[ℝ] E)†) ξ) := by
  -- The pullback is a nonzero scalar multiple of the transport.
  rw [compCLMOfContinuousLinearEquiv_apply_eq_smul_transportCLM,
    isMicrolocallySmoothAt_smul_iff_of_ne_zero (ofReal_abs_det_inv_ne_zero e),
    isMicrolocallySmoothAt_transportCLM_iff e hVO hOV]

/-- **The wave front set under a linear change of coordinates.** When `e` identifies `V` with
`Ω`, the wave front set of the pullback `e^* T` consists of the `(x, ξ)` with
`(e x, (e⁻¹)ᵀ ξ)` in the wave front set of `T`: positions move by `e⁻¹` and covectors by the
transpose `eᵀ`. -/
theorem waveFrontSet_compCLMOfContinuousLinearEquiv (e : E ≃L[ℝ] E) (hVO : MapsTo e V Ω)
    (hOV : MapsTo e.symm Ω V) (T : 𝓓'(Ω, ℂ)) :
    (compCLMOfContinuousLinearEquiv e hVO T).waveFrontSet =
      Prod.map e ((e.symm : E →L[ℝ] E)†) ⁻¹' T.waveFrontSet := by
  -- The pullback is a nonzero scalar multiple of the transport.
  rw [compCLMOfContinuousLinearEquiv_apply_eq_smul_transportCLM,
    waveFrontSet_smul (ofReal_abs_det_inv_ne_zero e), waveFrontSet_transportCLM e hVO hOV]

end LinearEquiv

end Distribution
