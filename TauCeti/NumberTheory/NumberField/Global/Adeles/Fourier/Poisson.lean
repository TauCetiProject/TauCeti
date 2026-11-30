/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Poisson summation on the adeles of a number field

Let `K` be a number field with adeles `𝔸_K = K_∞ × 𝔸_f`, `S(𝔸_K)` the adelic Schwartz–Bruhat
space and `𝓕 f (y) = ∫ ψ (-x y) f (x) dμ_𝔸 (x)` the adelic Fourier transform of
`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat`, for the standard
character `ψ` and the normalized Haar measure `μ_𝔸 = μ_∞ × μ_f`. This file proves **Poisson
summation** for the lattice `K ⊂ 𝔸_K`: for `f ∈ S(𝔸_K)` both `γ ↦ f γ` and `γ ↦ 𝓕 f γ` are
summable over `K`, and
`∑_{γ ∈ K} 𝓕 f (γ) = |d_K|^(1/2) ∑_{γ ∈ K} f (γ)` (`tsum_adeleFourier_algebraMap`).

The constant `|d_K|^(1/2)` is the covolume of `K` in `𝔸_K` for the normalized measure, although
that volume is not computed here: it appears through the covolumes of ideal lattices. For the
self-dual measure `|d_K|^(-1/2) μ_𝔸`, whose transform is `f̂ = |d_K|^(-1/2) 𝓕 f`, the
identity reads `∑_{γ ∈ K} f (γ) = ∑_{γ ∈ K} f̂ (γ)` (`tsum_algebraMap_eq_tsum_adeleFourier`).

The proof reduces to generators. Both sides are linear in `f`, and a generator `φ ⊗ 1_{a + L}`
is a finite combination of tensors `φ ⊗ 1_{b + I Ô}` with `I` a fractional ideal and, by the
density of `K` in `𝔸_f`, `b ∈ K`. For such a tensor the `K`-points of the support are `b + I`,
so the left sum is `∑_{x ∈ I} φ (σ (b + x))` over the lattice `σ(I)` of the mixed space. The
finite transform is `μ_f(I Ô) ψ_f (-b y) 1_{𝔇⁻¹ I⁻¹ Ô} (y)`, whose `K`-points are the trace dual
`I^∨ = 𝔇⁻¹ I⁻¹`, and on `K` the phase `ψ_f (-b γ)` is `exp (-2πi Tr (b γ))`. The Euclidean
dual of `σ(I)` is `traceToEuclidean K (σ(I^∨))`
(`TauCeti.NumberField.mixedEmbedding.mixedDual_idealLattice`), so Poisson summation on the mixed
space (`TauCeti.NumberField.mixedEmbedding.tsum_eq_tsum_mixedDual_mixedFourier`) applies. The
constants combine as `μ_f(I Ô) · 2^{r₂} · covol σ(I) = N(I)⁻¹ · 2^{r₂} · N(I) 2^{-r₂} |d_K|^(1/2)`,
using `μ_f(I Ô) = N(I)⁻¹` (`TauCeti.GlobalNumberFields.finiteAdeleHaar_real_finiteAdelicIdeal`,
added to `TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar`) and Mathlib's
`NumberField.mixedEmbedding.covolume_idealLattice`.

## Main results

* `TauCeti.GlobalNumberFields.summable_algebraMap_of_mem_adeleSchwartzBruhat`,
  `TauCeti.GlobalNumberFields.summable_adeleFourier_algebraMap`: summability over `K`.
* `TauCeti.GlobalNumberFields.tsum_adeleFourier_algebraMap`: Poisson summation,
  `∑_{γ ∈ K} 𝓕 f (γ) = |d_K|^(1/2) ∑_{γ ∈ K} f (γ)`.
* `TauCeti.GlobalNumberFields.tsum_algebraMap_eq_tsum_adeleFourier`: the same identity in the
  self-dual normalization, `∑_{γ ∈ K} f (γ) = ∑_{γ ∈ K} |d_K|^(-1/2) 𝓕 f (γ)`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.2.
* A. Weil, *Basic Number Theory*, Chapter VII, §2.
* D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*, Graduate Texts in
  Mathematics 186, Springer, 1999, Chapter 5.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory NumberField
  NumberField.mixedEmbedding NumberField.InfinitePlace SchwartzMap Set Function
open TauCeti.NumberField.mixedEmbedding
open scoped NumberField.AdeleRing nonZeroDivisors Real

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K

local notation "eMixed" => InfiniteAdeleRing.continuousAddEquivMixedSpace K

/-- The inverse different `𝔇⁻¹ = FractionalIdeal.dual ℤ ℚ 1` of `K`, as a unit. -/
local notation "𝔇⁻¹" => Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))
  (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-! ### The points of `K` -/

/-- The infinite part of `γ ∈ K`, read in the mixed space, is the mixed embedding of `γ`. -/
private theorem continuousAddEquivMixedSpace_algebraMap_fst (γ : K) :
    eMixed (algebraMap K 𝔸[K] γ).1 = mixedEmbedding K γ := by
  rw [AdeleRing.algebraMap_fst_def, InfiniteAdeleRing.continuousAddEquivMixedSpace_apply,
    InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]

/-- The finite transform of the indicator of a coset `a + I Ô`:
`𝓕_f 1_{a + I Ô} (y) = ψ_f (-a y) μ_f(I Ô) 1_{𝔇⁻¹ I⁻¹ Ô} (y)`. -/
private theorem finiteAdeleFourier_indicator_sub (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (a y : 𝔸f) :
    finiteAdeleFourier K (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - a)) y =
      finiteAdeleAddChar K (-(a * y)) •
        (finiteAdelicIdeal (𝔇⁻¹ * I⁻¹) : Set 𝔸f).indicator
          (fun _ ↦ (((finiteAdeleHaar K).real (finiteAdelicIdeal I) : ℝ) : ℂ)) y := by
  have h := congrFun (VectorFourier.fourierIntegral_indicator_addSubgroup_comp_sub_right
    (finiteAdeleAddChar K) (finiteAdeleHaar K) (LinearMap.mul 𝔸f 𝔸f)
    (U := (finiteAdelicIdeal I).toAddSubgroup) (isOpen_finiteAdelicIdeal I).measurableSet
    (1 : ℂ) a) y
  rw [characterAnnihilator_finiteAdelicIdeal] at h
  simp only [Submodule.coe_toAddSubgroup, LinearMap.mul_apply', Complex.real_smul, mul_one] at h
  rw [finiteAdeleFourier_apply, ← h]
  rfl

/-- The trace dual of `I` is `𝔇⁻¹ I⁻¹`. -/
private theorem coe_dual_mul_inv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((𝔇⁻¹ * I⁻¹ : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
    ← FractionalIdeal.dual_eq_mul_inv]

/-! ### Poisson summation for a generator -/

open scoped Classical in
/-- **Poisson summation for `φ ⊗ 1_{b + I Ô}` with `b ∈ K`**, both sums as `HasSum`: the
`K`-sum of the function is the lattice sum `∑_{ℓ ∈ σ(I)} φ (σ b + ℓ)`, and the `K`-sum of its
transform is `|d_K|^(1/2)` times it. -/
private theorem hasSum_adeleTensor_indicator_algebraMap (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : K) :
    HasSum (fun γ : K ↦ adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b))
        (algebraMap K 𝔸[K] γ))
      (∑' ℓ : idealLattice K I, φ (mixedEmbedding K b + ℓ)) ∧
    HasSum (fun γ : K ↦ adeleFourier K (adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b)))
        (algebraMap K 𝔸[K] γ))
      ((√|(discr K : ℝ)| : ℂ) * ∑' ℓ : idealLattice K I, φ (mixedEmbedding K b + ℓ)) := by
  set σ := mixedEmbedding K
  set Iset : Set K := ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K)
  set J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := 𝔇⁻¹ * I⁻¹
  have hJ := coe_dual_mul_inv I
  set Jset : Set K := ((J : FractionalIdeal (𝓞 K)⁰ K) : Set K)
  set μI : ℝ := (finiteAdeleHaar K).real (finiteAdelicIdeal I)
  set r : ℂ := 2 ^ nrComplexPlaces K
  set T := traceToEuclidean K
  set S : Set K := {γ | γ - b ∈ Iset}
  set G : K → ℂ := fun γ ↦ (μI : ℂ) * (r * mixedFourier K φ (-T (σ γ)) *
    Complex.exp (2 * π * Complex.I * mixedInner K (σ b) (-T (σ γ))))
  have hσinj : Injective σ := (mixedEmbedding K).injective
  -- The values of the function and of its transform at the points of `K`.
  have hf : (fun γ : K ↦ adeleTensor K φ
      (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b))
      (algebraMap K 𝔸[K] γ)) = fun γ ↦ if γ ∈ S then φ (σ γ) else 0 := by
    funext γ
    rw [adeleTensor_apply, continuousAddEquivMixedSpace_algebraMap_fst,
      AdeleRing.algebraMap_snd_def, ← map_sub]
    by_cases h : γ ∈ S
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_mem ((algebraMap_mem_finiteAdelicIdeal_iff I _).2 h),
        Pi.one_apply, mul_one]
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_notMem
        (fun h' ↦ h ((algebraMap_mem_finiteAdelicIdeal_iff I _).1 h')), mul_zero]
  have hF : (fun γ : K ↦ adeleFourier K (adeleTensor K φ
      (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b)))
      (algebraMap K 𝔸[K] γ)) = fun γ ↦ if γ ∈ Jset then G γ else 0 := by
    funext γ
    rw [adeleFourier_adeleTensor, adeleTensor_apply, continuousAddEquivMixedSpace_algebraMap_fst,
      AdeleRing.algebraMap_snd_def, finiteAdeleFourier_indicator_sub, mixedSchwartzFourier_apply]
    by_cases h : γ ∈ Jset
    · simp only [h, ↓reduceIte, G, σ, T, μI, r]
      rw [Set.indicator_of_mem ((algebraMap_mem_finiteAdelicIdeal_iff J _).2 h),
        show -(algebraMap K 𝔸f b * algebraMap K 𝔸f γ) = algebraMap K 𝔸f (-(b * γ)) by
          rw [map_neg, map_mul],
        finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply, Circle.smul_def,
        Real.fourierChar_apply, mixedInner_neg_right, mixedInner_mixedEmbedding_traceToEuclidean]
      simp only [smul_eq_mul, map_neg, Rat.cast_neg]
      push_cast
      ring_nf
    · simp only [h, ↓reduceIte]
      rw [Set.indicator_of_notMem
        (fun h' ↦ h ((algebraMap_mem_finiteAdelicIdeal_iff J _).1 h')), smul_zero, mul_zero]
  -- `b + I` is in bijection with `σ(I)` by `γ ↦ σ (γ - b)`.
  let eI : S ≃ idealLattice K I :=
    Equiv.ofBijective
      (fun γ ↦ ⟨σ (γ - b), (mem_idealLattice K I).2 ⟨_, (γ.property : (γ : K) - b ∈ Iset), rfl⟩⟩)
      ⟨fun γ δ h ↦ Subtype.ext (by simpa using hσinj (congrArg Subtype.val h)), fun ℓ ↦ by
        obtain ⟨x, hx, hxℓ⟩ := (mem_idealLattice K I).1 ℓ.property
        exact ⟨⟨x + b, show x + b - b ∈ Iset by rwa [add_sub_cancel_right]⟩,
          Subtype.ext (by simpa using hxℓ)⟩⟩
  -- `I^∨` is in bijection with the Euclidean dual of `σ(I)` by `γ ↦ -T (σ γ)`.
  have hdual := mixedDual_idealLattice (K := K) hJ
  have hneg {x : K} (hx : x ∈ Jset) : -x ∈ Jset :=
    FractionalIdeal.mem_coeToSubmodule.1
      (Submodule.neg_mem _ (FractionalIdeal.mem_coeToSubmodule.2 hx))
  let eJ : Jset ≃ mixedDual K (idealLattice K I) :=
    Equiv.ofBijective (fun γ ↦ ⟨-T (σ γ), by
        rw [hdual, ← map_neg, ← map_neg]
        exact ⟨σ (-γ), (mem_idealLattice K J).2 ⟨-γ, hneg γ.property, rfl⟩, rfl⟩⟩)
      ⟨fun γ δ h ↦ Subtype.ext (hσinj (T.injective (neg_injective (congrArg Subtype.val h)))),
        fun m ↦ by
          obtain ⟨y, hy, hym⟩ := Submodule.mem_map.1 ((SetLike.ext_iff.1 hdual _).1 m.property)
          obtain ⟨δ, hδ, rfl⟩ := (mem_idealLattice K J).1 hy
          refine ⟨⟨-δ, hneg hδ⟩, Subtype.ext ?_⟩
          simpa [map_neg] using hym⟩
  -- The left side.
  have hleft : HasSum (fun γ : K ↦ if γ ∈ S then φ (σ γ) else 0)
      (∑' ℓ : idealLattice K I, φ (σ b + ℓ)) := by
    have hsupp : support (fun γ : K ↦ if γ ∈ S then φ (σ γ) else 0) ⊆ S := fun γ hγ ↦
      by_contra fun h ↦ hγ (ite_eq_right_iff.2 fun h' ↦ (h h').elim)
    refine (hasSum_subtype_iff_of_support_subset hsupp).1 ?_
    have h := (eI.hasSum_iff (f := fun ℓ : idealLattice K I ↦ φ (σ b + ℓ))).2
      (ZLattice.summable_poisson_left (idealLattice K I) φ (σ b)).hasSum
    convert h using 1
    funext γ
    simp [eI, γ.property]
  -- The right side.
  have hright : HasSum (fun γ : K ↦ if γ ∈ Jset then G γ else 0)
      ((μI : ℂ) * r * ∑' m : mixedDual K (idealLattice K I),
        mixedFourier K φ m * Complex.exp (2 * π * Complex.I * mixedInner K (σ b) m)) := by
    have hsupp : support (fun γ : K ↦ if γ ∈ Jset then G γ else 0) ⊆ Jset := fun γ hγ ↦
      by_contra fun h ↦ hγ (ite_eq_right_iff.2 fun h' ↦ (h h').elim)
    -- Summability: the summands are bounded by `‖μI‖ ‖mixedSchwartzFourier K φ (σ γ)‖`.
    have hsum : Summable fun γ : Jset ↦ G γ := by
      let eσ : Jset ≃ idealLattice K J :=
        Equiv.ofBijective (fun γ ↦ ⟨σ γ, (mem_idealLattice K J).2 ⟨_, γ.property, rfl⟩⟩)
          ⟨fun γ δ h ↦ Subtype.ext (hσinj (congrArg Subtype.val h)), fun ℓ ↦ by
            obtain ⟨x, hx, hxℓ⟩ := (mem_idealLattice K J).1 ℓ.property
            exact ⟨⟨x, hx⟩, Subtype.ext hxℓ⟩⟩
      have h0 := (eσ.summable_iff.2
        (ZLattice.summable_norm_poisson_left (idealLattice K J) (mixedSchwartzFourier K φ) 0))
      refine Summable.of_norm_bounded (h0.mul_left ‖(μI : ℂ)‖) fun γ ↦ le_of_eq ?_
      have he : ‖Complex.exp (2 * π * Complex.I * mixedInner K (σ b) (-T (σ γ)))‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      simp only [G, comp_apply, zero_add, mixedSchwartzFourier_apply, norm_mul, _root_.norm_smul,
        he, mul_one]
      rfl
    have hval : ∑' γ : Jset, G γ = (μI : ℂ) * r * ∑' m : mixedDual K (idealLattice K I),
        mixedFourier K φ m * Complex.exp (2 * π * Complex.I * mixedInner K (σ b) m) := by
      rw [← eJ.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun γ ↦ ?_
      change G γ = (μI : ℂ) * r * (mixedFourier K φ (-T (σ γ)) *
        Complex.exp (2 * π * Complex.I * mixedInner K (σ b) (-T (σ γ))))
      simp only [G]
      ring
    have h2 := hsum.hasSum
    rw [hval] at h2
    refine (hasSum_subtype_iff_of_support_subset hsupp).1 ?_
    convert h2 using 1
    funext γ
    simp [γ.property]
  have hP := tsum_eq_tsum_mixedDual_mixedFourier K (idealLattice K I) φ (σ b)
  have hconst : (√|(discr K : ℝ)| : ℂ) * (ZLattice.covolume (idealLattice K I) : ℂ)⁻¹ =
      (μI : ℂ) * r := by
    rw [covolume_idealLattice K I,
      show μI = _ from finiteAdeleHaar_real_finiteAdelicIdeal I]
    have hs : (√|(discr K : ℝ)| : ℝ) ≠ 0 :=
      (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))).ne'
    simp only [r]
    push_cast
    field_simp
    rw [div_self (by exact_mod_cast hs), ← mul_pow]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact hleft
  · rw [hF, hP, ← mul_assoc, hconst]
    exact hright

open scoped Classical in
/-- Poisson summation for `φ ⊗ 1_{y + I Ô}` with `y` any finite adele: since `K` is dense in
`𝔸_f`, the coset `y + I Ô` is `b + I Ô` for some `b ∈ K`. -/
private theorem exists_hasSum_adeleTensor_indicator (φ : 𝓢(mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (y : 𝔸f) :
    ∃ S : ℂ, HasSum (fun γ : K ↦ adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - y)) (algebraMap K 𝔸[K] γ)) S ∧
      HasSum (fun γ : K ↦ adeleFourier K (adeleTensor K φ
        (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - y))) (algebraMap K 𝔸[K] γ))
        ((√|(discr K : ℝ)| : ℂ) * S) := by
  obtain ⟨b, hb⟩ : ∃ b : K, algebraMap K 𝔸f b - y ∈ finiteAdelicIdeal I :=
    (denseRange_algebraMap (𝓞 K) K).exists_mem_open
      ((isOpen_finiteAdelicIdeal I).preimage (continuous_sub_right y)) ⟨y, by simp⟩
  have heq : (fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator (1 : 𝔸f → ℂ) (x - y)) =
      fun x ↦ (finiteAdelicIdeal I : Set 𝔸f).indicator 1 (x - algebraMap K 𝔸f b) := by
    ext x
    have hiff : x - y ∈ finiteAdelicIdeal I ↔ x - algebraMap K 𝔸f b ∈ finiteAdelicIdeal I := by
      constructor <;> intro h
      · convert sub_mem h hb using 1
        abel
      · convert add_mem h hb using 1
        abel
    by_cases h : x - y ∈ finiteAdelicIdeal I
    · rw [Set.indicator_of_mem (SetLike.mem_coe.2 h),
        Set.indicator_of_mem (SetLike.mem_coe.2 (hiff.1 h))]
      rfl
    · rw [Set.indicator_of_notMem (fun h' ↦ h (SetLike.mem_coe.1 h')),
        Set.indicator_of_notMem (fun h' ↦ h (hiff.2 (SetLike.mem_coe.1 h')))]
  rw [heq]
  exact ⟨_, hasSum_adeleTensor_indicator_algebraMap φ I b⟩

/-! ### Poisson summation on `S(𝔸_K)` -/

open scoped Classical in
/-- Poisson summation on `S(𝔸_K)`, with the sum of `f` over `K` as an existential: both
`K`-sums converge and the transform's sum is `|d_K|^(1/2)` times the function's. -/
private theorem exists_hasSum_of_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) :
    ∃ S : ℂ, HasSum (fun γ : K ↦ f (algebraMap K 𝔸[K] γ)) S ∧
      HasSum (fun γ : K ↦ adeleFourier K f (algebraMap K 𝔸[K] γ))
        ((√|(discr K : ℝ)| : ℂ) * S) := by
  induction hf using adeleSchwartzBruhat_induction with
  | tensor φ L a hL =>
    -- Expand `1_{a + L}` in cosets of one adelic ideal `t Ô` and use the generator case.
    obtain ⟨t, s, hs⟩ := exists_eq_sum_indicator_finiteAdelicIdeal
      (g := fun x ↦ (L : Set 𝔸f).indicator (1 : 𝔸f → ℂ) (x - a))
      (L.isLocallyConstant_indicator_sub a) (hL.hasCompactSupport_indicator_sub 1 a)
    set g : 𝔸f → ℂ := fun x ↦ (L : Set 𝔸f).indicator 1 (x - a)
    set U := finiteAdelicIdeal (toFractionalIdeal t)
    set F : 𝔸f → 𝔸[K] → ℂ := fun y ↦ adeleTensor K φ fun x ↦ (U : Set 𝔸f).indicator 1 (x - y)
    have hFmem (y : 𝔸f) : F y ∈ adeleSchwartzBruhat K :=
      adeleTensor_mem_adeleSchwartzBruhat φ
        (OpenAddSubgroup.isLocallyConstant_indicator_sub
          ⟨U.toAddSubgroup, isOpen_finiteAdelicIdeal _⟩ y)
        ((Units.isCompact_finiteAdelicIdeal (toFractionalIdeal t)).hasCompactSupport_indicator_sub
          1 y)
    have heq : adeleTensor K φ g = ∑ y ∈ s, g y • F y := by
      ext x
      rw [adeleTensor_apply]
      simp only [g]
      rw [hs x.2, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, F, adeleTensor_apply]
      by_cases hy : x.2 - y ∈ U
      · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hy),
          Set.indicator_of_mem (SetLike.mem_coe.2 hy), Pi.one_apply]
        ring
      · rw [Set.indicator_of_notMem (fun h ↦ hy (SetLike.mem_coe.1 h)),
          Set.indicator_of_notMem (fun h ↦ hy (SetLike.mem_coe.1 h))]
        ring
    have hlin : adeleFourier K (∑ y ∈ s, g y • F y) = ∑ y ∈ s, g y • adeleFourier K (F y) := by
      have h := congrArg Subtype.val (map_sum (adeleSchwartzBruhatFourier K)
        (fun y ↦ g y • (⟨F y, hFmem y⟩ : adeleSchwartzBruhat K)) s)
      simpa only [map_smul, Submodule.coe_sum, Submodule.coe_smul,
        coe_adeleSchwartzBruhatFourier] using h
    choose S hS using fun y ↦ exists_hasSum_adeleTensor_indicator φ (toFractionalIdeal t) y
    refine ⟨∑ y ∈ s, g y * S y, ?_, ?_⟩
    · rw [heq]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hasSum_sum fun y _ ↦ (hS y).1.mul_left (g y)
    · rw [heq, hlin, Finset.mul_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine hasSum_sum fun y _ ↦ ?_
      rw [mul_left_comm]
      exact (hS y).2.mul_left (g y)
  | zero => exact ⟨0, by simp [hasSum_zero], by simp [hasSum_zero]⟩
  | add f g hf hg hFf hFg =>
    obtain ⟨S, h1, h2⟩ := hFf
    obtain ⟨T, h3, h4⟩ := hFg
    refine ⟨S + T, h1.add h3, ?_⟩
    rw [adeleFourier_add (integrable_of_mem_adeleSchwartzBruhat hf)
      (integrable_of_mem_adeleSchwartzBruhat hg), mul_add]
    exact h2.add h4
  | smul c f _ hFf =>
    obtain ⟨S, h1, h2⟩ := hFf
    refine ⟨c * S, h1.mul_left c, ?_⟩
    rw [adeleFourier_smul, mul_left_comm]
    exact h2.mul_left c

/-- **Adelic Schwartz–Bruhat functions are summable over `K`.** -/
theorem summable_algebraMap_of_mem_adeleSchwartzBruhat {f : 𝔸[K] → ℂ}
    (hf : f ∈ adeleSchwartzBruhat K) : Summable fun γ : K ↦ f (algebraMap K 𝔸[K] γ) :=
  (exists_hasSum_of_mem_adeleSchwartzBruhat hf).choose_spec.1.summable

/-- **The adelic transform of a Schwartz–Bruhat function is summable over `K`.** -/
theorem summable_adeleFourier_algebraMap {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    Summable fun γ : K ↦ adeleFourier K f (algebraMap K 𝔸[K] γ) :=
  (exists_hasSum_of_mem_adeleSchwartzBruhat hf).choose_spec.2.summable

/-- **Poisson summation on the adeles**, as a `HasSum`: for `f ∈ S(𝔸_K)`, the transform `𝓕 f`
for the normalized measure sums over `K` to `|d_K|^(1/2) ∑_{γ ∈ K} f (γ)`. -/
theorem hasSum_adeleFourier_algebraMap {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    HasSum (fun γ : K ↦ adeleFourier K f (algebraMap K 𝔸[K] γ))
      ((√|(discr K : ℝ)| : ℂ) * ∑' γ : K, f (algebraMap K 𝔸[K] γ)) := by
  obtain ⟨S, h1, h2⟩ := exists_hasSum_of_mem_adeleSchwartzBruhat hf
  rwa [h1.tsum_eq]

/-- **Poisson summation on the adeles.** For an adelic Schwartz–Bruhat function `f` and its
transform `𝓕 f (y) = ∫ ψ (-x y) f (x) dμ_𝔸 (x)` for the standard character and the normalized Haar
measure, `∑_{γ ∈ K} 𝓕 f (γ) = |d_K|^(1/2) ∑_{γ ∈ K} f (γ)`; both series converge
(`summable_algebraMap_of_mem_adeleSchwartzBruhat`, `summable_adeleFourier_algebraMap`). The
factor `|d_K|^(1/2)` is the covolume of `K` in `𝔸_K` for the normalized measure; it comes out of
`μ_f(I Ô) = N(I)⁻¹` and the covolume `N(I) 2^{-r₂} |d_K|^(1/2)` of `σ(I)` in the mixed space. -/
theorem tsum_adeleFourier_algebraMap {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' γ : K, adeleFourier K f (algebraMap K 𝔸[K] γ) =
      (√|(discr K : ℝ)| : ℂ) * ∑' γ : K, f (algebraMap K 𝔸[K] γ) :=
  (hasSum_adeleFourier_algebraMap hf).tsum_eq

/-- **Poisson summation in the self-dual normalization.** For the self-dual measure
`|d_K|^(-1/2) μ_𝔸` the transform is `f̂ = |d_K|^(-1/2) 𝓕 f`, and
`∑_{γ ∈ K} f (γ) = ∑_{γ ∈ K} f̂ (γ)`. -/
theorem tsum_algebraMap_eq_tsum_adeleFourier {f : 𝔸[K] → ℂ} (hf : f ∈ adeleSchwartzBruhat K) :
    ∑' γ : K, f (algebraMap K 𝔸[K] γ) =
      ∑' γ : K, (√|(discr K : ℝ)| : ℂ)⁻¹ * adeleFourier K f (algebraMap K 𝔸[K] γ) := by
  have hs : (√|(discr K : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (Real.sqrt_pos.2 (abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K)))).ne'
  rw [tsum_mul_left, tsum_adeleFourier_algebraMap hf, inv_mul_cancel_left₀ hs]

end TauCeti.GlobalNumberFields
