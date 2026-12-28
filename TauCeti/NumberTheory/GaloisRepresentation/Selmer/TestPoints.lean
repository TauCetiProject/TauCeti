/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.LinearAlgebra.Pi.Detection
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
public import TauCeti.NumberTheory.NumberField.PrimeIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.LocalPowers
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import TauCeti.NumberTheory.ClassFieldTheory.Global.DetectingPoints
import TauCeti.NumberTheory.EffectiveBounds.ClassNumber.Cyclotomic

/-!
# Few elements detect the cocycles unramified outside `ℓ`

Let `E` be a number field inside an algebraically closed field `Ω`, normal over `E`, `ℓ` a prime
and `G_E = Gal(Ω/E)`. For a `ℤ_ℓ`-algebra `O` and `n, e ≥ 0`, `G_E` acts on the Tate twist
`(O/ℓ^n)(−e)` through `cyc^{−e}` (`TauCeti.GaloisRep.tateTwistChar`). This file finds a finite set
`s ⊆ G_E`, independent of `O`, `n` and `e`, at which every locally constant cocycle
`z : G_E → (O/ℓ^n)(−e)` unramified outside `ℓ` is tested: if `z` vanishes on `s`, then `z = 0`
(`Submodule.IsDetectedBy`). When `E ⊆ ℚ(μ_N)`, the set has at most `y ^ 20` elements as soon as
`N ≤ y` and `ℓ ≤ y ^ 2`.

Let `F` be a totally complex number field between `E` and `Ω` that contains the `ℓ`-th roots of
unity, and `M` a multiple of `ℓ` such that the finite ideles of `F` that are `M`-th powers at
the places above `ℓ` have finite index. The set `s` consists of representatives of the cosets of
`G_F` in `G_E`, one for each `E`-embedding of `F` into `Ω`, and of the images in `G_E` of the
detecting points of `G_F` for the characters killed by `M` and unramified outside `ℓ`
(`TauCeti.ClassFieldTheory.exists_detectingPoints`). By induction on `n`, a cocycle `z` vanishing on
`s` is zero: its reduction modulo `ℓ^(n-1)` vanishes on `s`, hence is zero, so that `z` takes
values killed by `ℓ`. On these values `G_F` acts trivially, since `ℓ` divides `cyc(g) − 1` for
`g ∈ G_F`, so `z` is a homomorphism on `G_F`, killed by `M` and unramified outside `ℓ`. It
vanishes at the detecting points, hence on `G_F`, and then on every coset `r G_F` with `r ∈ s`.
For `E ⊆ ℚ(μ_N)` take `M = N ℓ²` and `F = ℚ(μ_M)`: there are at most `[F : ℚ] ≤ M` cosets and,
by the bound `2 ^ (M³ + 5 M² + M)` for the class number of `ℚ(μ_M)` times the index of the local
`M`-th powers above `ℓ`
(`TauCeti.IsCyclotomicExtension.Rat.classNumber_mul_index_localPowerSubgroup_le`), at most
`M³ + 5 M² + M` detecting points.

The coboundaries `g ↦ cyc(g)^{−e} • y − y` are such cocycles, so the detection has the form of
statements on classes: an element of `(O/ℓ^n)(−e)` fixed by `s` is fixed by `G_E`, and a cocycle
that agrees on `s` with a coboundary `∂y` is `∂y`, that is, the joint evaluation of the classes
unramified outside `ℓ` at the elements of `s` is injective.

If moreover `g₀ ∈ G_E` generates `G_E` modulo the kernel of `cyc`, in the sense that `cyc(g₀)`
generates a dense subgroup of `cyc(G_E)`, the elements `q` of the set above can be replaced by
elements `h_q = c_q⁻¹ q` of the kernel of `cyc`, with `c_q` in the closure of the powers of `g₀`:
a cocycle vanishing at `g₀` vanishes on that closure
(`TauCeti.apply_eq_zero_of_mem_closure_zpowers`), so `g₀` and the `h_q` detect the cocycles
unramified outside `ℓ`.

## Main results

* `TauCeti.GaloisRep.exists_finset_isDetectedBy_of_isScalarTower`: for `F` as above, a set of at
  most `[F : E] + log₂ (h_F · i)` elements detecting the cocycles unramified outside `ℓ`, where
  `i` is the index of the local `M`-th powers above `ℓ`.
* `TauCeti.GaloisRep.exists_testPoints`: for `E ⊆ ℚ(μ_N)`, a set `s` with `#s ≤ y ^ 20` whenever
  `N ≤ y` and `ℓ ≤ y ^ 2`, detecting the cocycles unramified outside `ℓ`; an element fixed by `s`
  is fixed by `G_E`, and a cocycle unramified outside `ℓ` agreeing on `s` with a coboundary is
  that coboundary.
* `TauCeti.GaloisRep.exists_testPoints_cyclotomicCharacter_eq_one`: for `g₀` generating `G_E`
  modulo the kernel of `cyc`, such a set inside the kernel of `cyc` detecting with `g₀` the
  cocycles unramified outside `ℓ`; a cocycle unramified outside `ℓ` that agrees at `g₀` with a
  coboundary and vanishes on `s` is that coboundary.

## Provenance

The statements follow `New.OddPart.exists_detecting_points_cocycles` and
`New.OddPart.exists_detecting_points_mem_ker` in `src/Lib/Cyclotomic/OddSha` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). **Adapted, not copied**: here `Ω` is any algebraically
closed field normal over `E`, the general step is stated for any totally complex field `F`
containing the `ℓ`-th roots of unity, and the generator `g₀` is assumed to generate the image of
`cyc` topologically.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.NumberField

universe u

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)]

omit [NumberField E] in
/-- **A cocycle with values killed by `ℓ` is a homomorphism on `G_F`.** Let `F` be a field between
`E` and `Ω` containing the `ℓ`-th roots of unity, and `z` a cocycle in `(O/ℓ^(n+1))(−e)` whose
reduction modulo `ℓ ^ n` is zero. Then `z` is additive on `G_F`. -/
private theorem apply_mul_restrictScalars {F : Type} [Field F] [Algebra E F] [Algebra F Ω]
    [IsScalarTower E F Ω] (hF : ∀ t : Ω, t ^ ℓ = 1 → t ∈ Set.range (algebraMap F Ω))
    {O : Type u} [CommRing O] [Algebra ℤ_[ℓ] O] {n e : ℕ}
    {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ (n + 1)}}
    (hz : z ∈ cocycleSelmerModule O _ (tateTwistChar ℓ E Ω O e) ∅ ∅)
    (hπ : ∀ g, Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (ℓ : O) n.le_succ)) (z g) = 0) (g h : Ω ≃ₐ[F] Ω) :
    z ((g * h).restrictScalars E) = z (g.restrictScalars E) + z (h.restrictScalars E) := by
  rw [show (g * h).restrictScalars E = g.restrictScalars E * h.restrictScalars E from rfl,
    apply_mul_of_mem_cocycleSelmerModule hz]
  congr 1
  -- `ℓ` divides `cyc(g) − 1`, and kills `z h`
  refine tateTwistChar_smul_eq_self_of_pow_smul_eq_zero (ν := 1)
    ((pow_dvd_cyclotomicCharacter_sub_one_iff (R := E) (g := g.restrictScalars E)).mpr
      fun t ht ↦ ?_) (by rw [pow_one]; exact Ideal.Quotient.smul_eq_zero_of_factor_eq_zero (hπ _))
  obtain ⟨y, rfl⟩ := hF t (by simpa using ht)
  exact (AlgEquiv.restrictScalars_apply E g _).trans (g.commutes y)

omit [NumberField E] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] in
/-- **Coset representatives of `G_F` in `G_E`.** For a finite extension `F` of `E` inside an
algebraically closed field `Ω`, there are at most `[F : E]` elements `r ∈ G_E` such that every
`g ∈ G_E` is `r h` for one of them and some `h ∈ G_F`: one for each `E`-embedding of `F` into `Ω`
that extends to `Ω`. -/
private theorem exists_finset_eq_mul_restrictScalars [IsAlgClosed Ω] [CharZero E] (F : Type)
    [Field F] [Algebra E F] [Algebra F Ω] [IsScalarTower E F Ω] [FiniteDimensional E F] :
    ∃ R : Finset (Ω ≃ₐ[E] Ω), R.card ≤ Module.finrank E F ∧
      ∀ g : Ω ≃ₐ[E] Ω, ∃ r ∈ R, ∃ h : Ω ≃ₐ[F] Ω, g = r * h.restrictScalars E := by
  classical
  have hrep (φ : F →ₐ[E] Ω) : ∃ r : Ω ≃ₐ[E] Ω,
      (∃ g : Ω ≃ₐ[E] Ω, (g : Ω →ₐ[E] Ω).comp (IsScalarTower.toAlgHom E F Ω) = φ) →
        (r : Ω →ₐ[E] Ω).comp (IsScalarTower.toAlgHom E F Ω) = φ := by
    by_cases h : ∃ g : Ω ≃ₐ[E] Ω, (g : Ω →ₐ[E] Ω).comp (IsScalarTower.toAlgHom E F Ω) = φ
    exacts [⟨h.choose, fun _ ↦ h.choose_spec⟩, ⟨1, fun h' ↦ absurd h' h⟩]
  choose r hr using hrep
  refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by rw [Finset.card_univ, AlgHom.card]),
    fun g ↦ ⟨r ((g : Ω →ₐ[E] Ω).comp (IsScalarTower.toAlgHom E F Ω)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  -- `r φ⁻¹ g` fixes `F`, for the restriction `φ` of `g` to `F`
  set φ := (g : Ω →ₐ[E] Ω).comp (IsScalarTower.toAlgHom E F Ω)
  have hfix (y : F) : ((r φ)⁻¹ * g) (algebraMap F Ω y) = algebraMap F Ω y := by
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact (DFunLike.congr_fun (hr φ ⟨g, rfl⟩) y).symm
  exact ⟨AlgEquiv.ofCommutes ((r φ)⁻¹ * g).toRingEquiv hfix, by ext x; simp⟩

/-- **A cocycle vanishing at the detecting points of `G_F` vanishes on `G_F`.** Let `F` be a field
between `E` and `Ω` containing the `ℓ`-th roots of unity, `M` a multiple of `ℓ`, and `p i ∈ G_F`
elements detecting the characters of `G_F` killed by `M` and unramified outside `ℓ`. A cocycle in
`(O/ℓ^(n+1))(−e)` unramified outside `ℓ` whose reduction modulo `ℓ ^ n` is zero and which vanishes
at the `p i` vanishes on `G_F`. -/
private theorem apply_restrictScalars_eq_zero {F : Type} [Field F] [NumberField F] [Algebra E F]
    [Algebra F Ω] [IsScalarTower E F Ω] (hF : ∀ t : Ω, t ^ ℓ = 1 → t ∈ Set.range (algebraMap F Ω))
    {M : ℕ} (hM : ℓ ∣ M) {ι : Type} {p : ι → Ω ≃ₐ[F] Ω}
    (hdet : ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [T1Space G]
      (χ : (Ω ≃ₐ[F] Ω) →ₜ* G), (∀ g, χ g ^ M = 1) →
        (∀ g ∈ inertiaAbove F Ω (heightOneSpectrumPrimesOverFinset F ℓ :
          Set (HeightOneSpectrum (𝓞 F)))ᶜ, χ g = 1) → (∀ i, χ (p i) = 1) → ∀ g, χ g = 1)
    {O : Type u} [CommRing O] [Algebra ℤ_[ℓ] O] {n e : ℕ}
    {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ (n + 1)}}
    (hz : z ∈ cocycleSelmerModule O _ (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅)
    (hπ : ∀ g, Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (ℓ : O) n.le_succ)) (z g) = 0)
    (hp : ∀ i, z ((p i).restrictScalars E) = 0) (g : Ω ≃ₐ[F] Ω) :
    z (g.restrictScalars E) = 0 := by
  have hadd := apply_mul_restrictScalars hF
    (cocycleSelmerModule_anti (Set.empty_subset _) le_rfl hz) hπ
  -- `z` restricts to a character of `G_F`, killed by `M` and unramified outside `ℓ`
  let _ : TopologicalSpace (Multiplicative (O ⧸ Ideal.span {(ℓ : O) ^ (n + 1)})) := ⊥
  have : DiscreteTopology (Multiplicative (O ⧸ Ideal.span {(ℓ : O) ^ (n + 1)})) := ⟨rfl⟩
  let χ : (Ω ≃ₐ[F] Ω) →ₜ* Multiplicative (O ⧸ Ideal.span {(ℓ : O) ^ (n + 1)}) :=
    { toFun g := Multiplicative.ofAdd (z (g.restrictScalars E))
      map_one' := by
        have h1 := hadd 1 1
        rw [mul_one, left_eq_add] at h1
        rw [h1, ofAdd_zero]
      map_mul' g h := by rw [hadd, ofAdd_add]
      continuous_toFun := (((isLocallyConstant_of_mem_cocycleSelmerModule hz).comp_continuous
        (AlgEquiv.continuous_restrictScalarsHom E F Ω)).comp Multiplicative.ofAdd).continuous }
  have hχ (g : Ω ≃ₐ[F] Ω) : χ g = Multiplicative.ofAdd (z (g.restrictScalars E)) := rfl
  refine congrArg Multiplicative.toAdd (hdet χ (fun g ↦ ?_) (fun g hg ↦ ?_) (fun i ↦ ?_) g)
  · obtain ⟨c, rfl⟩ := hM
    have hℓ : ℓ • z (g.restrictScalars E) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul O]
      exact Ideal.Quotient.smul_eq_zero_of_factor_eq_zero (hπ _)
    rw [hχ, ← ofAdd_nsmul, mul_nsmul, hℓ, nsmul_zero, ofAdd_zero]
  · refine (hχ g).trans ?_
    rw [apply_eq_zero_of_mem_cocycleSelmerModule hz (restrictScalars_mem_inertiaAbove
      (fun w hw h ↦ (Set.mem_compl_iff _ _).mp hw ?_) hg), ofAdd_zero]
    exact under_mem_heightOneSpectrumPrimesOverFinset_iff.mp
      (mem_heightOneSpectrumPrimesOverFinset_iff.mpr h)
  · rw [hχ, hp, ofAdd_zero]

/-- **Detecting the cocycles unramified outside `ℓ` through a totally complex field.** Let `F` be
a totally complex number field between `E` and `Ω` containing the `ℓ`-th roots of unity, and `M` a
multiple of `ℓ` such that the finite ideles of `F` that are `M`-th powers at the places above `ℓ`
have finite index `i`. There is a set `s ⊆ G_E` of at most `[F : E] + log₂ (h_F · i)` elements
such that, for every `ℤ_ℓ`-algebra `O` and all `n, e`, a locally constant cocycle
`G_E → (O/ℓ^n)(−e)` unramified outside `ℓ` that vanishes on `s` is zero. -/
theorem exists_finset_isDetectedBy_of_isScalarTower [IsAlgClosed Ω] (F : Type) [Field F]
    [NumberField F] [IsTotallyComplex F] [Algebra E F] [Algebra F Ω] [IsScalarTower E F Ω]
    [Normal F Ω] (hF : ∀ t : Ω, t ^ ℓ = 1 → t ∈ Set.range (algebraMap F Ω)) {M : ℕ} (hM : ℓ ∣ M)
    (hS : (localPowerSubgroup F (heightOneSpectrumPrimesOverFinset F ℓ :
      Set (HeightOneSpectrum (𝓞 F))) M).index ≠ 0) :
    ∃ s : Finset (Ω ≃ₐ[E] Ω), s.card ≤ Module.finrank E F + Nat.log 2 (classNumber F *
        (localPowerSubgroup F (heightOneSpectrumPrimesOverFinset F ℓ :
          Set (HeightOneSpectrum (𝓞 F))) M).index) ∧
      ∀ (O : Type u) [CommRing O] [Algebra ℤ_[ℓ] O] (n e : ℕ),
        (cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ n}) (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅).IsDetectedBy s := by
  classical
  have : Module.Finite E F := Module.Finite.of_restrictScalars_finite ℚ E F
  obtain ⟨ι, _, p, k, hk, hdvd, hdet⟩ := ClassFieldTheory.exists_detectingPoints.{0, u} (Ω := Ω)
    (heightOneSpectrumPrimesOverFinset F ℓ : Set (HeightOneSpectrum (𝓞 F))) M hS
  obtain ⟨R, hR, hgR⟩ := exists_finset_eq_mul_restrictScalars (E := E) (Ω := Ω) F
  refine ⟨R ∪ Finset.univ.image fun i ↦ (p i).restrictScalars E,
    (Finset.card_union_le _ _).trans (add_le_add hR ?_), fun O _ _ n e ↦ ?_⟩
  · -- `2 ^ #ι ≤ ∏ k i ≤ h_F · i`
    refine Finset.card_image_le.trans (Finset.card_univ.trans_le
      (Nat.le_log_of_pow_le one_lt_two ?_))
    calc 2 ^ Fintype.card ι = ∏ _i : ι, 2 := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i, k i := Finset.prod_le_prod fun i _ ↦ hk i
      _ ≤ _ := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (classNumber_ne_zero F) hS)) hdvd
  -- by induction on `n`: the reduction modulo `ℓ ^ n` of a cocycle vanishing on `s` is zero, so
  -- it vanishes on `G_F`, and on its cosets `r G_F`
  rw [Submodule.isDetectedBy_iff]
  induction n with
  | zero =>
    intro z _ _
    funext g
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z g)
    rw [Pi.zero_apply, ← ha, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.span_singleton_one]
    trivial
  | succ n ih =>
  intro z hz hzs
  have hle : Ideal.span {(ℓ : O) ^ (n + 1)} ≤ Ideal.span {(ℓ : O) ^ n} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ n.le_succ)
  have hπ (g) : Ideal.Quotient.factor hle (z g) = 0 := congrFun (ih _
    (comp_mem_cocycleSelmerModule (f := (Ideal.Quotient.factorₐ O hle).toLinearMap) hz)
    fun g hg ↦ by simp [hzs g hg]) g
  have hzF := apply_restrictScalars_eq_zero hF hM (fun χ hχM hχI ↦ (hdet χ hχM hχI).2) hz hπ
    fun i ↦ hzs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  funext g
  obtain ⟨r, hr, h, rfl⟩ := hgR g
  rw [apply_mul_of_mem_cocycleSelmerModule hz, hzF, smul_zero, add_zero, Pi.zero_apply]
  exact hzs _ (Finset.mem_union_left _ hr)

/-- **The size of the test points.** If `M = N ℓ²` with `N ≤ y` and `ℓ ≤ y ^ 2` for a prime `ℓ`,
then `M + (M³ + 5 M² + M) ≤ y ^ 20`. -/
private theorem add_le_pow_twenty {N y : ℕ} (hN : N ≠ 0) (hNy : N ≤ y) (hℓy : ℓ ≤ y ^ 2) :
    N * ℓ ^ 2 + ((N * ℓ ^ 2) ^ 3 + 5 * (N * ℓ ^ 2) ^ 2 + N * ℓ ^ 2) ≤ y ^ 20 := by
  have hℓ := (Fact.out : ℓ.Prime).two_le
  set M := N * ℓ ^ 2
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hN (by positivity))
  have hy2 : 2 ≤ y := by
    by_contra h
    have := Nat.pow_le_pow_left (Nat.le_of_lt_succ (Nat.lt_of_not_le h)) 2
    omega
  have hMy : M ≤ y ^ 5 := calc
    M ≤ y * (y ^ 2) ^ 2 := Nat.mul_le_mul hNy (Nat.pow_le_pow_left hℓy 2)
    _ = y ^ 5 := by ring
  have h1 : M ≤ M ^ 3 := by simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ 3 by norm_num)
  have h2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
  have h8 : 8 ≤ y ^ 5 := (show 8 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_left hy2 5)
  calc M + (M ^ 3 + 5 * M ^ 2 + M) ≤ 8 * M ^ 3 := by linarith
    _ ≤ y ^ 5 * (y ^ 5) ^ 3 := Nat.mul_le_mul h8 (Nat.pow_le_pow_left hMy 3)
    _ = y ^ 20 := by ring

/-- **Few elements detect the cocycles unramified outside `ℓ`.** Let `E ⊆ ℚ(μ_N)` be a number
field inside an algebraically closed field `Ω`, normal over `E`, and `ℓ` a prime. There is a finite
set `s ⊆ G_E` with `#s ≤ y ^ 20` whenever `N ≤ y` and `ℓ ≤ y ^ 2` such that, for every
`ℤ_ℓ`-algebra `O` and all `n, e`, with `χ = cyc^{−e}` the character of `(O/ℓ^n)(−e)`:
* a locally constant cocycle `G_E → (O/ℓ^n)(−e)` unramified outside `ℓ` that vanishes on `s` is
  zero;
* an element of `(O/ℓ^n)(−e)` fixed by `s` is fixed by `G_E`;
* such a cocycle that agrees on `s` with a coboundary `g ↦ χ(g) • x − x` is that coboundary: the
  joint evaluation at `s` of the classes unramified outside `ℓ` is injective. -/
theorem exists_testPoints [IsAlgClosed Ω] [Normal E Ω] {N : ℕ} [NeZero N]
    (hE : ∀ x : E, algebraMap E Ω x ∈ Subfield.closure {y : Ω | y ^ N = 1}) :
    ∃ s : Finset (Ω ≃ₐ[E] Ω), (∀ y : ℕ, N ≤ y → ℓ ≤ y ^ 2 → s.card ≤ y ^ 20) ∧
      ∀ (O : Type u) [CommRing O] [Algebra ℤ_[ℓ] O] (n e : ℕ),
        (cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ n}) (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅).IsDetectedBy s ∧
        (∀ x : O ⧸ Ideal.span {(ℓ : O) ^ n}, (∀ g ∈ s, tateTwistChar ℓ E Ω O e g • x = x) →
          ∀ g, tateTwistChar ℓ E Ω O e g • x = x) ∧
        ∀ z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ n}) (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅, ∀ x,
          (∀ g ∈ s, z g = tateTwistChar ℓ E Ω O e g • x - x) →
            z = fun g ↦ tateTwistChar ℓ E Ω O e g • x - x := by
  have hℓ : ℓ.Prime := Fact.out
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  -- `F = ℚ(μ_M)` for `M = N ℓ²`, a totally complex field containing `E` and `μ_ℓ`
  set M := N * ℓ ^ 2 with hM
  have : NeZero M := ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 hℓ.ne_zero)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω M
  let F := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {M} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField F := IsCyclotomicExtension.numberField {M} ℚ F
  have : IsTotallyComplex F := IsCyclotomicExtension.Rat.isTotallyComplex (n := M) F
    (by nlinarith [hℓ.two_le, Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)])
  have hroot {t : Ω} (ht : t ^ M = 1) : t ∈ F := by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ht
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
  have hEF (x : E) : algebraMap E Ω x ∈ F :=
    (Subfield.closure_le (s := {y : Ω | y ^ N = 1}) (t := F.toSubfield)).mpr (fun y hy ↦
      hroot (by rw [hM, pow_mul, hy, one_pow])) (hE x)
  let _ : Algebra E F := ((algebraMap E Ω).codRestrict F hEF).toAlgebra
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Normal F Ω := Normal.tower_top_of_normal E F Ω
  have hℓM : ℓ ∣ M := ⟨N * ℓ, by ring⟩
  have hF (t : Ω) (ht : t ^ ℓ = 1) : t ∈ Set.range (algebraMap F Ω) := by
    obtain ⟨c, hc⟩ := hℓM
    exact ⟨⟨t, hroot (by rw [hc, pow_mul, ht, one_pow])⟩, rfl⟩
  obtain ⟨s, hcard, hdet⟩ := exists_finset_isDetectedBy_of_isScalarTower (E := E) F hF hℓM
    Subgroup.FiniteIndex.index_ne_zero
  refine ⟨s, fun y hNy hℓy ↦ hcard.trans ((add_le_add ?_ ?_).trans
    (add_le_pow_twenty (NeZero.ne N) hNy hℓy)), fun O _ _ n e ↦ ?_⟩
  · -- `[F : E] ≤ [F : ℚ] = φ(M) ≤ M`
    calc Module.finrank E F ≤ Module.finrank ℚ E * Module.finrank E F :=
          Nat.le_mul_of_pos_left _ Module.finrank_pos
      _ = Module.finrank ℚ F := Module.finrank_mul_finrank ℚ E F
      _ = M.totient := IsCyclotomicExtension.Rat.finrank M F
      _ ≤ M := Nat.totient_le M
  · -- `log₂ (h_F · i) ≤ M³ + 5 M² + M`
    refine (Nat.log_mono_right
      (TauCeti.IsCyclotomicExtension.Rat.classNumber_mul_index_localPowerSubgroup_le hℓ _
        fun v hv ↦ mem_heightOneSpectrumPrimesOverFinset_iff.mp hv)).trans ?_
    rw [Nat.log_pow one_lt_two]
  -- the coboundaries are unramified outside `ℓ`, so the detection gives the statements on classes
  have hcob (x : O ⧸ Ideal.span {(ℓ : O) ^ n}) :=
    smul_sub_mem_cocycleSelmerModule_inertiaAbove (E := E) (Ω := Ω) (e := e)
      (T := {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) (fun _ hv ↦ hv) x
  refine ⟨hdet O n e, fun x hx g ↦ ?_, fun z hz x hzx ↦ (hdet O n e).eq_of_eqOn hz (hcob x) hzx⟩
  have h0 := (hdet O n e).eq_of_eqOn (hcob x) (Submodule.zero_mem _) fun g hg ↦ by
    simp only [Pi.zero_apply]
    rw [hx g hg, sub_self]
  exact sub_eq_zero.mp (congrFun h0 g)

/-- **Test points in the kernel of the cyclotomic character.** Let `E ⊆ ℚ(μ_N)` be a number field
inside an algebraically closed field `Ω`, normal over `E`, `ℓ` a prime, and `g₀ ∈ G_E` generating
`G_E` modulo the kernel of `cyc`: the powers of `cyc(g₀)` are dense in `cyc(G_E)`. There is a finite
set `s` of elements of `G_E` with `cyc = 1`, with `#s ≤ y ^ 20` whenever `N ≤ y` and `ℓ ≤ y ^ 2`,
such that, for every `ℤ_ℓ`-algebra `O` and all `n, e`, with `χ = cyc^{−e}`:
* a locally constant cocycle `G_E → (O/ℓ^n)(−e)` unramified outside `ℓ` that vanishes at `g₀` and
  on `s` is zero;
* such a cocycle that agrees at `g₀` with a coboundary `g ↦ χ(g) • x − x` and vanishes on `s` is
  that coboundary: a class unramified outside `ℓ` with `ev_{g₀}` and the values on `s` zero is
  zero. -/
theorem exists_testPoints_cyclotomicCharacter_eq_one [IsAlgClosed Ω] [Normal E Ω] {N : ℕ}
    [NeZero N] (hE : ∀ x : E, algebraMap E Ω x ∈ Subfield.closure {y : Ω | y ^ N = 1})
    {g₀ : Ω ≃ₐ[E] Ω} (hg₀ : ∀ g : Ω ≃ₐ[E] Ω, cyclotomicCharacter Ω ℓ g.toRingEquiv ∈
      closure (Subgroup.zpowers (cyclotomicCharacter Ω ℓ g₀.toRingEquiv) : Set ℤ_[ℓ]ˣ)) :
    ∃ s : Finset (Ω ≃ₐ[E] Ω), (∀ g ∈ s, cyclotomicCharacter Ω ℓ g.toRingEquiv = 1) ∧
      (∀ y : ℕ, N ≤ y → ℓ ≤ y ^ 2 → s.card ≤ y ^ 20) ∧
      ∀ (O : Type u) [CommRing O] [Algebra ℤ_[ℓ] O] (n e : ℕ),
        (cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ n}) (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅).IsDetectedBy (insert g₀ ↑s) ∧
        ∀ z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ n}) (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅, ∀ x,
          z g₀ = tateTwistChar ℓ E Ω O e g₀ • x - x → (∀ g ∈ s, z g = 0) →
            z = fun g ↦ tateTwistChar ℓ E Ω O e g • x - x := by
  classical
  obtain ⟨s, hcard, hs⟩ := exists_testPoints (ℓ := ℓ) hE
  -- each `q ∈ G_E` is `c q * h` with `c q` in the closure of the powers of `g₀` and `cyc h = 1`:
  -- the image of that compact closure under `cyc` is closed and contains the powers of `cyc(g₀)`
  have : Algebra.IsSeparable E Ω := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois E Ω := {}
  let f := (cyclotomicCharacter Ω ℓ).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[E] Ω) Ω)
  have hdec (q : Ω ≃ₐ[E] Ω) :
      ∃ c ∈ closure (Subgroup.zpowers g₀ : Set (Ω ≃ₐ[E] Ω)), f (c⁻¹ * q) = 1 := by
    have hK := isClosed_closure.isCompact.image (cyclotomicCharacter.continuous ℓ E Ω)
      (s := closure (Subgroup.zpowers g₀ : Set (Ω ≃ₐ[E] Ω)))
    obtain ⟨c, hc, hcq⟩ := closure_minimal (s := (Subgroup.zpowers (f g₀) : Set ℤ_[ℓ]ˣ))
      (by rintro _ ⟨k, rfl⟩; exact ⟨g₀ ^ k, subset_closure ⟨k, rfl⟩, map_zpow f g₀ k⟩)
      hK.isClosed (hg₀ q)
    exact ⟨c, hc, by rw [map_mul, map_inv, hcq]; exact inv_mul_cancel _⟩
  choose c hc hcq using hdec
  refine ⟨s.image fun q ↦ (c q)⁻¹ * q, Finset.forall_mem_image.mpr fun q _ ↦ hcq q,
    fun y hNy hℓy ↦ Finset.card_image_le.trans (hcard y hNy hℓy), fun O _ _ n e ↦ ?_⟩
  -- a cocycle vanishing at `g₀` vanishes at `c q`, so `z q = z (c q) + χ(c q) • z ((c q)⁻¹ q)`
  have hdet : (cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ n}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅).IsDetectedBy
        (insert g₀ ↑(s.image fun q ↦ (c q)⁻¹ * q)) := by
    refine Submodule.isDetectedBy_iff.mpr fun z hz hzs ↦
      Submodule.isDetectedBy_iff.mp (hs O n e).1 z hz fun q hq ↦ ?_
    have h0 : z (c q) = 0 := apply_eq_zero_of_mem_closure_zpowers hz
      (fun x ↦ by rw [map_one, one_smul]) (hzs g₀ (Set.mem_insert _ _)) (hc q)
    have hmul := apply_mul_of_mem_cocycleSelmerModule hz (c q) ((c q)⁻¹ * q)
    rwa [mul_inv_cancel_left, h0, hzs _ (Set.mem_insert_of_mem _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))), smul_zero, add_zero] at hmul
  -- the coboundaries are unramified outside `ℓ` and vanish where `cyc = 1`
  refine ⟨hdet, fun z hz x hz₀ hzs ↦ hdet.eq_of_eqOn hz
    (smul_sub_mem_cocycleSelmerModule_inertiaAbove (E := E) (Ω := Ω) (e := e)
      (T := {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) (fun _ hv ↦ hv) x) ?_⟩
  rintro g (rfl | hg)
  · exact hz₀
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hg
  have h1 : cyclotomicCharacter Ω ℓ ((c q)⁻¹ * q).toRingEquiv = 1 := hcq q
  rw [hzs _ hg]
  beta_reduce
  rw [tateTwistChar_apply, h1]
  simp

end TauCeti.GaloisRep
