/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.RieszDerivBlock
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Realised homogeneous Sobolev spaces `\dot W^{s,p}`

Let `φ` be a bump function on a finite-dimensional real inner product space `E`, let `Pⱼ`,
`j ∈ ℤ`, be its homogeneous Littlewood–Paley blocks, and let `𝓢'_h` be the tempered distributions
vanishing at low frequencies (`TemperedDistribution.vanishingAtLowFrequencies`), each of which is
the sum of its blocks. For a real order `s` and `1 ≤ p ≤ ∞`, the **realised homogeneous Sobolev
space** `\dot W^{s,p}` consists of the `u ∈ 𝓢'_h` that have an `Lᵖ` Riesz derivative of order
`s`: a function `g ∈ Lᵖ`, also in `𝓢'_h`, with

`Pⱼ g = |D|^s Pⱼ u` for every `j ∈ ℤ`,

where `|D|^s Pⱼ` is the Fourier multiplier by `(2π‖ξ‖)^s ψⱼ ξ`
(`TemperedDistribution.rieszDerivBlock`): on the Fourier side, `𝓕 g = (2π‖ξ‖)^s 𝓕 u` on the
support of each cutoff `ψⱼ`. Write `g = |D|^s u`; the norm is `‖u‖_{\dot W^{s,p}} = ‖|D|^s u‖_p`.

Requiring both `u` and `g` to vanish at low frequencies is what makes this a normed space of
distributions rather than of classes modulo polynomials. The Riesz derivative is unique
(`TauCeti.HomogeneousSobolevSpace.ext`): two candidates lie in `𝓢'_h` and have the same blocks,
so they are equal (`TemperedDistribution.eq_of_forall_homogeneousLittlewoodPaleyBlock_eq`). And
`|D|^s u` determines `u` (`TauCeti.HomogeneousSobolevSpace.rieszDeriv_injective`): its blocks
determine the blocks `|D|^s Pⱼ u`, from which `|D|^{-s}` recovers the blocks of `u`
(`TemperedDistribution.eq_of_forall_rieszDerivBlock_eq`). Without the condition on `g` the norm
would not be determined: the step function `sign x₁` and the functions `sign x₁ + c`, `c` constant,
have the same blocks, and only the first vanishes at low frequencies.

So `u ↦ |D|^s u` is an injective linear map into `Lᵖ`, the space is a complex normed space for the
induced norm, and `TauCeti.HomogeneousSobolevSpace.rieszDerivₗᵢ` is a linear isometry into `Lᵖ`.
At order `0` the Riesz derivative is the distribution itself
(`TauCeti.HomogeneousSobolevSpace.toTemperedDistribution_rieszDeriv_eq_toDistr_of_orderZero`),
and for `p < ∞` on a nontrivial space, where every `Lᵖ` function vanishes at low frequencies,
`\dot W^{0,p}` is `Lᵖ` (`TauCeti.HomogeneousSobolevSpace.orderZeroEquivLp`).

On a single dyadic block the norm is explicit up to constants. Since `|D|^s Pⱼ` is bounded on
`Lᵖ` with norm `O(2^{js})` (`TemperedDistribution.exists_rieszDerivBlock_eq_and_norm_le`), an
`Lᵖ` function `f = Pₖ v` lies in `\dot W^{s,p}` with `‖f‖_{\dot W^{s,p}} ≤ C 2^{ks} ‖f‖_p`, and an
element `u = Pₖ v` of `\dot W^{s,p}` is an `Lᵖ` function with
`‖u‖_p ≤ C 2^{-ks} ‖u‖_{\dot W^{s,p}}`, with `C` depending only on `φ` and `s`. So frequency
envelopes in `\dot W^{s,p}` may be formed with either quantity.

## Main declarations

* `TauCeti.HomogeneousSobolevSpace F φ s p`: the space `\dot W^{s,p}`, whose elements carry their
  distribution `toDistr` and Riesz derivative `rieszDeriv`.
* `TauCeti.HomogeneousSobolevSpace.ext`: an element is determined by its distribution.
* `TauCeti.HomogeneousSobolevSpace.rieszDeriv_injective`: and by its Riesz derivative.
* `TauCeti.HomogeneousSobolevSpace.rieszDerivBlock_rieszDeriv`: `|D|^r Pⱼ` of the Riesz derivative
  `|D|^s u` is `|D|^{s+r} Pⱼ u`.
* `TauCeti.HomogeneousSobolevSpace.toDistrₗ`: the inclusion `\dot W^{s,p} → 𝓢'` as a linear map.
* `TauCeti.HomogeneousSobolevSpace.rieszDerivₗᵢ`: the Riesz derivative as a linear isometry
  `\dot W^{s,p} → Lᵖ`.
* `TauCeti.HomogeneousSobolevSpace.orderZeroEquivLp`: `\dot W^{0,p} = Lᵖ` for `p < ∞`.
* `TauCeti.HomogeneousSobolevSpace.exists_toDistr_eq_and_norm_le` and
  `TauCeti.HomogeneousSobolevSpace.exists_toTemperedDistribution_eq_toDistr_and_norm_le`: on a
  single block `Pₖ v`, the norm of `\dot W^{s,p}` is comparable to `2^{ks} ‖·‖_p`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Chapters 1 and 2
  (homogeneous Sobolev spaces, the space `𝓢'_h` of Definition 1.26, and homogeneous spaces
  realised in it).
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Section 3 (the
  spaces `\dot W^{σ,p}` on `ℝ⁴` and their frequency envelopes).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Distribution
open scoped ENNReal SchwartzMap

namespace TauCeti

open TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The **realised homogeneous Sobolev space** `\dot W^{s,p}` built from the Littlewood–Paley
partition of the bump function `φ`: the tempered distributions `u` vanishing at low frequencies
that have an `Lᵖ` Riesz derivative `|D|^s u` of order `s`, that is, an `Lᵖ` function `g` vanishing
at low frequencies whose homogeneous blocks are `Pⱼ g = |D|^s Pⱼ u`. An element stores `u` and
`g`, each of which determines the other. The norm is `‖u‖ = ‖g‖_p`. -/
structure HomogeneousSobolevSpace (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] where
  /-- The underlying tempered distribution. -/
  toDistr : 𝓢'(E, F)
  /-- The distribution vanishes at low frequencies. -/
  mem_vanishingAtLowFrequencies_toDistr : toDistr ∈ vanishingAtLowFrequencies F φ
  /-- The Riesz derivative `|D|^s u`, an `Lᵖ` function. -/
  rieszDeriv : Lp F p (volume : Measure E)
  /-- The Riesz derivative vanishes at low frequencies. -/
  mem_vanishingAtLowFrequencies_rieszDeriv :
    (rieszDeriv : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ
  /-- The blocks of the Riesz derivative are the Riesz derivatives of the blocks:
  `Pⱼ (|D|^s u) = |D|^s Pⱼ u`. -/
  homogeneousLittlewoodPaleyBlock_rieszDeriv : ∀ j : ℤ,
    homogeneousLittlewoodPaleyBlock F φ j (rieszDeriv : 𝓢'(E, F)) =
      rieszDerivBlock F φ s j toDistr

namespace HomogeneousSobolevSpace

variable {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Uniqueness of the Riesz derivative.** An element of `\dot W^{s,p}` is determined by its
tempered distribution: a distribution has at most one Riesz derivative of order `s` in `Lᵖ`
vanishing at low frequencies. -/
@[ext]
theorem ext {u v : HomogeneousSobolevSpace F φ s p} (h : u.toDistr = v.toDistr) : u = v := by
  obtain ⟨u, hu, g, hg, hgu⟩ := u
  obtain ⟨v, hv, g', hg', hgv⟩ := v
  obtain rfl : u = v := h
  obtain rfl : g = g' := Lp.toTemperedDistribution_injective <|
    eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ hg hg' fun j ↦ by rw [hgu, hgv]
  rfl

/-- **The Riesz derivative determines the distribution.** Two elements of `\dot W^{s,p}` with the
same Riesz derivative are equal. -/
theorem rieszDeriv_injective :
    Function.Injective (rieszDeriv : HomogeneousSobolevSpace F φ s p → _) := fun u v h ↦
  ext <| eq_of_forall_rieszDerivBlock_eq φ u.mem_vanishingAtLowFrequencies_toDistr
    v.mem_vanishingAtLowFrequencies_toDistr fun j ↦ by
      rw [← u.homogeneousLittlewoodPaleyBlock_rieszDeriv,
        ← v.homogeneousLittlewoodPaleyBlock_rieszDeriv, h]

/-- Two elements of `\dot W^{s,p}` are equal exactly when their Riesz derivatives are. -/
theorem rieszDeriv_inj {u v : HomogeneousSobolevSpace F φ s p} :
    u.rieszDeriv = v.rieszDeriv ↔ u = v :=
  rieszDeriv_injective.eq_iff

/-- **Riesz derivatives add their orders.** The Riesz derivative of order `r` of the block
`Pⱼ (|D|^s u)` is that of order `s + r` of `Pⱼ u`. -/
theorem rieszDerivBlock_rieszDeriv (r : ℝ) (j : ℤ) (u : HomogeneousSobolevSpace F φ s p) :
    rieszDerivBlock F φ r j (u.rieszDeriv : 𝓢'(E, F)) =
      rieszDerivBlock F φ (s + r) j u.toDistr := by
  refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
    (rieszDerivBlock_mem_vanishingAtLowFrequencies φ r j _)
    (rieszDerivBlock_mem_vanishingAtLowFrequencies φ (s + r) j _) fun k ↦ ?_
  rw [← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
    ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
    u.homogeneousLittlewoodPaleyBlock_rieszDeriv, rieszDerivBlock_rieszDerivBlock]

instance : Zero (HomogeneousSobolevSpace F φ s p) where
  zero := ⟨0, zero_mem _, 0, by simp, fun j ↦ by simp⟩

instance : Add (HomogeneousSobolevSpace F φ s p) where
  add u v := ⟨u.toDistr + v.toDistr,
    add_mem u.mem_vanishingAtLowFrequencies_toDistr v.mem_vanishingAtLowFrequencies_toDistr,
    u.rieszDeriv + v.rieszDeriv, by
      rw [Lp.toTemperedDistribution_add]
      exact add_mem u.mem_vanishingAtLowFrequencies_rieszDeriv
        v.mem_vanishingAtLowFrequencies_rieszDeriv,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_add, map_add, map_add,
        u.homogeneousLittlewoodPaleyBlock_rieszDeriv, v.homogeneousLittlewoodPaleyBlock_rieszDeriv]⟩

instance : Neg (HomogeneousSobolevSpace F φ s p) where
  neg u := ⟨-u.toDistr, neg_mem u.mem_vanishingAtLowFrequencies_toDistr, -u.rieszDeriv, by
      rw [Lp.toTemperedDistribution_neg]
      exact neg_mem u.mem_vanishingAtLowFrequencies_rieszDeriv,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_neg, map_neg, map_neg,
        u.homogeneousLittlewoodPaleyBlock_rieszDeriv]⟩

instance : Sub (HomogeneousSobolevSpace F φ s p) where
  sub u v := ⟨u.toDistr - v.toDistr,
    sub_mem u.mem_vanishingAtLowFrequencies_toDistr v.mem_vanishingAtLowFrequencies_toDistr,
    u.rieszDeriv - v.rieszDeriv, by
      rw [Lp.toTemperedDistribution_sub]
      exact sub_mem u.mem_vanishingAtLowFrequencies_rieszDeriv
        v.mem_vanishingAtLowFrequencies_rieszDeriv,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_sub, map_sub, map_sub,
        u.homogeneousLittlewoodPaleyBlock_rieszDeriv, v.homogeneousLittlewoodPaleyBlock_rieszDeriv]⟩

instance : SMul ℂ (HomogeneousSobolevSpace F φ s p) where
  smul c u := ⟨c • u.toDistr, Submodule.smul_mem _ c u.mem_vanishingAtLowFrequencies_toDistr,
    c • u.rieszDeriv, by
      rw [Lp.toTemperedDistribution_smul]
      exact Submodule.smul_mem _ c u.mem_vanishingAtLowFrequencies_rieszDeriv,
    fun j ↦ by
      rw [Lp.toTemperedDistribution_smul, map_smul, map_smul,
        u.homogeneousLittlewoodPaleyBlock_rieszDeriv]⟩

instance : SMul ℕ (HomogeneousSobolevSpace F φ s p) where
  smul n u := (n : ℂ) • u

instance : SMul ℤ (HomogeneousSobolevSpace F φ s p) where
  smul n u := (n : ℂ) • u

@[simp]
theorem toDistr_zero : (0 : HomogeneousSobolevSpace F φ s p).toDistr = 0 := (rfl)

@[simp]
theorem rieszDeriv_zero : (0 : HomogeneousSobolevSpace F φ s p).rieszDeriv = 0 := (rfl)

@[simp]
theorem toDistr_add (u v : HomogeneousSobolevSpace F φ s p) :
    (u + v).toDistr = u.toDistr + v.toDistr := (rfl)

@[simp]
theorem rieszDeriv_add (u v : HomogeneousSobolevSpace F φ s p) :
    (u + v).rieszDeriv = u.rieszDeriv + v.rieszDeriv := (rfl)

@[simp]
theorem toDistr_neg (u : HomogeneousSobolevSpace F φ s p) : (-u).toDistr = -u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_neg (u : HomogeneousSobolevSpace F φ s p) :
    (-u).rieszDeriv = -u.rieszDeriv := (rfl)

@[simp]
theorem toDistr_sub (u v : HomogeneousSobolevSpace F φ s p) :
    (u - v).toDistr = u.toDistr - v.toDistr := (rfl)

@[simp]
theorem rieszDeriv_sub (u v : HomogeneousSobolevSpace F φ s p) :
    (u - v).rieszDeriv = u.rieszDeriv - v.rieszDeriv := (rfl)

@[simp]
theorem toDistr_smul (c : ℂ) (u : HomogeneousSobolevSpace F φ s p) :
    (c • u).toDistr = c • u.toDistr := (rfl)

@[simp]
theorem rieszDeriv_smul (c : ℂ) (u : HomogeneousSobolevSpace F φ s p) :
    (c • u).rieszDeriv = c • u.rieszDeriv := (rfl)

@[simp]
theorem toDistr_nsmul (n : ℕ) (u : HomogeneousSobolevSpace F φ s p) :
    (n • u).toDistr = n • u.toDistr :=
  Nat.cast_smul_eq_nsmul ℂ n u.toDistr

@[simp]
theorem rieszDeriv_nsmul (n : ℕ) (u : HomogeneousSobolevSpace F φ s p) :
    (n • u).rieszDeriv = n • u.rieszDeriv :=
  Nat.cast_smul_eq_nsmul ℂ n u.rieszDeriv

@[simp]
theorem toDistr_zsmul (n : ℤ) (u : HomogeneousSobolevSpace F φ s p) :
    (n • u).toDistr = n • u.toDistr :=
  Int.cast_smul_eq_zsmul ℂ n u.toDistr

@[simp]
theorem rieszDeriv_zsmul (n : ℤ) (u : HomogeneousSobolevSpace F φ s p) :
    (n • u).rieszDeriv = n • u.rieszDeriv :=
  Int.cast_smul_eq_zsmul ℂ n u.rieszDeriv

instance : AddCommGroup (HomogeneousSobolevSpace F φ s p) :=
  fast_instance% Function.Injective.addCommGroup toDistr (fun _ _ ↦ ext) toDistr_zero
    toDistr_add toDistr_neg toDistr_sub (fun u n ↦ toDistr_nsmul n u) fun u n ↦ toDistr_zsmul n u

instance : Module ℂ (HomogeneousSobolevSpace F φ s p) :=
  fast_instance% Function.Injective.module ℂ
    (⟨⟨toDistr, toDistr_zero⟩, toDistr_add⟩ : HomogeneousSobolevSpace F φ s p →+ 𝓢'(E, F))
    (fun _ _ ↦ ext) toDistr_smul

variable (F φ s p) in
/-- The inclusion `u ↦ u` of `\dot W^{s,p}` into the tempered distributions, as an injective
linear map `\dot W^{s,p} → 𝓢'`. -/
def toDistrₗ : HomogeneousSobolevSpace F φ s p →ₗ[ℂ] 𝓢'(E, F) where
  toFun := toDistr
  map_add' := toDistr_add
  map_smul' := toDistr_smul

@[simp]
theorem toDistrₗ_apply (u : HomogeneousSobolevSpace F φ s p) :
    toDistrₗ F φ s p u = u.toDistr := (rfl)

@[simp]
theorem toDistr_sum {ι : Type*} (t : Finset ι) (u : ι → HomogeneousSobolevSpace F φ s p) :
    (∑ i ∈ t, u i).toDistr = ∑ i ∈ t, (u i).toDistr :=
  map_sum (toDistrₗ F φ s p) u t

variable (F φ s p) in
/-- The Riesz derivative `u ↦ |D|^s u`, as an injective linear map `\dot W^{s,p} → Lᵖ`. -/
def rieszDerivₗ : HomogeneousSobolevSpace F φ s p →ₗ[ℂ] Lp F p (volume : Measure E) where
  toFun := rieszDeriv
  map_add' := rieszDeriv_add
  map_smul' := rieszDeriv_smul

@[simp]
theorem rieszDerivₗ_apply (u : HomogeneousSobolevSpace F φ s p) :
    rieszDerivₗ F φ s p u = u.rieszDeriv := (rfl)

@[simp]
theorem rieszDeriv_sum {ι : Type*} (t : Finset ι) (u : ι → HomogeneousSobolevSpace F φ s p) :
    (∑ i ∈ t, u i).rieszDeriv = ∑ i ∈ t, (u i).rieszDeriv :=
  map_sum (rieszDerivₗ F φ s p) u t

/-- `\dot W^{s,p}` is normed by the `Lᵖ` norm of the Riesz derivative, `‖u‖ = ‖|D|^s u‖_p`. -/
instance : NormedAddCommGroup (HomogeneousSobolevSpace F φ s p) :=
  fast_instance% NormedAddCommGroup.induced _ _ (rieszDerivₗ F φ s p) fun _ _ h ↦
    rieszDeriv_injective (by simpa only [rieszDerivₗ_apply] using h)

/-- The norm of `\dot W^{s,p}` is the `Lᵖ` norm of the Riesz derivative. -/
@[simp]
theorem norm_rieszDeriv (u : HomogeneousSobolevSpace F φ s p) : ‖u.rieszDeriv‖ = ‖u‖ := by rfl

instance : NormedSpace ℂ (HomogeneousSobolevSpace F φ s p) where
  norm_smul_le c u := by simp [← norm_rieszDeriv, norm_smul]

variable (F φ s p) in
/-- The Riesz derivative `u ↦ |D|^s u`, as a linear isometry `\dot W^{s,p} → Lᵖ`. -/
def rieszDerivₗᵢ : HomogeneousSobolevSpace F φ s p →ₗᵢ[ℂ] Lp F p (volume : Measure E) where
  toLinearMap := rieszDerivₗ F φ s p
  norm_map' := norm_rieszDeriv

@[simp]
theorem rieszDerivₗᵢ_apply (u : HomogeneousSobolevSpace F φ s p) :
    rieszDerivₗᵢ F φ s p u = u.rieszDeriv := (rfl)

/-! ### Single blocks -/

/-- **Single blocks of `Lᵖ` functions lie in `\dot W^{s,p}`.** There is `C`, depending only on `φ`
and `s`, such that every `Lᵖ` function `f`, `1 ≤ p ≤ ∞`, that is a homogeneous block `Pₖ v` of a
tempered distribution is an element of `\dot W^{s,p}` with
`‖f‖_{\dot W^{s,p}} ≤ C 2^{ks} ‖f‖_p`. -/
theorem exists_toDistr_eq_and_norm_le (s : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℤ) (v : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)),
      (f : 𝓢'(E, F)) = homogeneousLittlewoodPaleyBlock F φ k v →
        ∃ u : HomogeneousSobolevSpace F φ s p, u.toDistr = f ∧
          ‖u‖ ≤ C * 2 ^ (s * k) * ‖f‖ := by
  obtain ⟨L, hL⟩ := exists_eq_sum_Ico_of_eq_homogeneousLittlewoodPaleyBlock (F := F) φ φ
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ s
  refine ⟨2 * L * max C 0 * 2 ^ (|s| * L), fun {p} _ k v f hf ↦ ?_⟩
  -- `f = Pₖ v` is the sum of its own blocks `Pⱼ f` with `|j - k| ≤ L`.
  have hfsum := hL k v f hf
  -- Its Riesz derivative is `∑ⱼ |D|^s Pⱼ f`, a sum of `Lᵖ` functions.
  choose h hh hhn using fun j : ℤ ↦ hC j f
  have hblock (i : ℤ) : homogeneousLittlewoodPaleyBlock F φ i
      ((∑ j ∈ Finset.Ico (k - L) (k + L), h j : Lp F p (volume : Measure E)) : 𝓢'(E, F)) =
        rieszDerivBlock F φ s i f := by
    rw [Lp.toTemperedDistribution_sum, map_sum]
    simp_rw [← hh, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
      rieszDerivBlock_homogeneousLittlewoodPaleyBlock_eq φ s _ i]
    rw [← map_sum, ← hfsum]
  have hmem : ((∑ j ∈ Finset.Ico (k - L) (k + L), h j : Lp F p (volume : Measure E)) :
      𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ := by
    rw [Lp.toTemperedDistribution_sum]
    exact sum_mem fun j _ ↦ by
      rw [← hh j]
      exact rieszDerivBlock_mem_vanishingAtLowFrequencies φ s j _
  refine ⟨⟨f, hf ▸ homogeneousLittlewoodPaleyBlock_mem_vanishingAtLowFrequencies φ k v,
    ∑ j ∈ Finset.Ico (k - L) (k + L), h j, hmem, hblock⟩, rfl, ?_⟩
  rw [← norm_rieszDeriv]
  refine (TauCeti.norm_sum_Ico_le_of_norm_le_mul_rpow (s := s) (C := max C 0 * ‖f‖)
    (by positivity) fun j _ ↦ (hhn j).trans ?_).trans_eq (by ring)
  rw [mul_right_comm]
  gcongr
  exact le_max_left C 0

/-- **Single blocks of `\dot W^{s,p}` are `Lᵖ` functions.** There is `C`, depending only on `φ` and
`s`, such that every element `u` of `\dot W^{s,p}`, `1 ≤ p ≤ ∞`, that is a homogeneous block
`Pₖ v` of a tempered distribution is an `Lᵖ` function with `‖u‖_p ≤ C 2^{-ks} ‖u‖_{\dot W^{s,p}}`.
With the reverse bound `TauCeti.HomogeneousSobolevSpace.exists_toDistr_eq_and_norm_le`, on a
single block the norm of `\dot W^{s,p}` is comparable to `2^{ks} ‖·‖_p`. -/
theorem exists_toTemperedDistribution_eq_toDistr_and_norm_le (s : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℤ) (v : 𝓢'(E, F))
      (u : HomogeneousSobolevSpace F φ s p),
      u.toDistr = homogeneousLittlewoodPaleyBlock F φ k v →
        ∃ f : Lp F p (volume : Measure E), (f : 𝓢'(E, F)) = u.toDistr ∧
          ‖f‖ ≤ C * 2 ^ (-(s * k)) * ‖u‖ := by
  obtain ⟨L, hL⟩ := exists_eq_sum_Ico_of_eq_homogeneousLittlewoodPaleyBlock (F := F) φ φ
  obtain ⟨C, hC⟩ := exists_rieszDerivBlock_eq_and_norm_le (F := F) φ (-s)
  refine ⟨2 * L * max C 0 * 2 ^ (|-s| * L), fun {p} _ k v u hu ↦ ?_⟩
  -- `u = Pₖ v` is the sum of its own blocks `Pⱼ u` with `|j - k| ≤ L`.
  have husum := hL k v u.toDistr hu
  -- So `u = ∑ⱼ |D|^{-s} Pⱼ (|D|^s u)`, a sum of `Lᵖ` functions.
  choose h hh hhn using fun j : ℤ ↦ hC j u.rieszDeriv
  have heq : ((∑ j ∈ Finset.Ico (k - L) (k + L), h j : Lp F p (volume : Measure E)) :
      𝓢'(E, F)) = u.toDistr := by
    rw [Lp.toTemperedDistribution_sum]
    refine eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ
      (sum_mem fun j _ ↦ by
        rw [← hh j]
        exact rieszDerivBlock_mem_vanishingAtLowFrequencies φ (-s) j _)
      u.mem_vanishingAtLowFrequencies_toDistr fun i ↦ ?_
    rw [map_sum]
    simp_rw [← hh, ← rieszDerivBlock_homogeneousLittlewoodPaleyBlock_comm,
      u.homogeneousLittlewoodPaleyBlock_rieszDeriv, rieszDerivBlock_neg_rieszDerivBlock,
      homogeneousLittlewoodPaleyBlock_comm φ φ _ i]
    rw [← map_sum, ← husum]
  refine ⟨∑ j ∈ Finset.Ico (k - L) (k + L), h j, heq, ?_⟩
  rw [← norm_rieszDeriv]
  refine (TauCeti.norm_sum_Ico_le_of_norm_le_mul_rpow (s := -s) (C := max C 0 * ‖u.rieszDeriv‖)
    (by positivity) fun j _ ↦ (hhn j).trans ?_).trans_eq (by rw [neg_mul]; ring)
  rw [mul_right_comm]
  gcongr
  exact le_max_left C 0

/-! ### Order zero -/

/-- At order `0` the Riesz derivative of `u` is `u` itself: `\dot W^{0,p}` consists of the `Lᵖ`
functions vanishing at low frequencies. -/
theorem toTemperedDistribution_rieszDeriv_eq_toDistr_of_orderZero
    (u : HomogeneousSobolevSpace F φ 0 p) : (u.rieszDeriv : 𝓢'(E, F)) = u.toDistr :=
  eq_of_forall_homogeneousLittlewoodPaleyBlock_eq φ u.mem_vanishingAtLowFrequencies_rieszDeriv
    u.mem_vanishingAtLowFrequencies_toDistr fun j ↦ by
      rw [u.homogeneousLittlewoodPaleyBlock_rieszDeriv, rieszDerivBlock_zero_left]

variable (φ) in
/-- An `Lᵖ` function vanishing at low frequencies, as an element of `\dot W^{0,p}`. -/
def ofLp (g : Lp F p (volume : Measure E))
    (hg : (g : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ) : HomogeneousSobolevSpace F φ 0 p :=
  ⟨g, hg, g, hg, fun j ↦ by rw [rieszDerivBlock_zero_left]⟩

@[simp]
theorem toDistr_ofLp (g : Lp F p (volume : Measure E))
    (hg : (g : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ) :
    (ofLp φ g hg).toDistr = g := (rfl)

@[simp]
theorem rieszDeriv_ofLp (g : Lp F p (volume : Measure E))
    (hg : (g : 𝓢'(E, F)) ∈ vanishingAtLowFrequencies F φ) :
    (ofLp φ g hg).rieszDeriv = g := (rfl)

variable (F φ p) in
/-- **`\dot W^{0,p} = Lᵖ` for `p < ∞`.** On a nontrivial space every `Lᵖ` function with `p < ∞`
vanishes at low frequencies, so the Riesz derivative of order `0` is a linear isometric
equivalence of `\dot W^{0,p}` with `Lᵖ`, inverse to the inclusion of `Lᵖ` into the tempered
distributions. -/
def orderZeroEquivLp [Nontrivial E] (hp : p ≠ ∞) :
    HomogeneousSobolevSpace F φ 0 p ≃ₗᵢ[ℂ] Lp F p (volume : Measure E) :=
  LinearIsometryEquiv.ofSurjective (rieszDerivₗᵢ F φ 0 p) fun g ↦
    ⟨ofLp φ g ((mem_vanishingAtLowFrequencies_iff φ).2
      (tendsto_fourierMultiplierCLM_two_zpow_atBot φ hp g)), rfl⟩

@[simp]
theorem orderZeroEquivLp_apply [Nontrivial E] (hp : p ≠ ∞)
    (u : HomogeneousSobolevSpace F φ 0 p) :
    orderZeroEquivLp F φ p hp u = u.rieszDeriv := (rfl)

@[simp]
theorem toDistr_orderZeroEquivLp_symm [Nontrivial E] (hp : p ≠ ∞)
    (g : Lp F p (volume : Measure E)) :
    ((orderZeroEquivLp F φ p hp).symm g).toDistr = g := by
  rw [← toTemperedDistribution_rieszDeriv_eq_toDistr_of_orderZero, ← orderZeroEquivLp_apply hp,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem rieszDeriv_orderZeroEquivLp_symm [Nontrivial E] (hp : p ≠ ∞)
    (g : Lp F p (volume : Measure E)) :
    ((orderZeroEquivLp F φ p hp).symm g).rieszDeriv = g := by
  rw [← orderZeroEquivLp_apply hp, LinearIsometryEquiv.apply_symm_apply]

end HomogeneousSobolevSpace

end TauCeti
