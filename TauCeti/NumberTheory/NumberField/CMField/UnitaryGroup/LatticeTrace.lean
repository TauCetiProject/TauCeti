/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.FrameMatrix
public import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.RingTheory.Trace.RingHom

/-!
# Relative trace pairing of a Weil lattice

When the imaginary scalar of the Weil datum generates the extended absolute inverse different
of the base field, the relative trace pairing of two Weil lattice vectors is a base integer.
If the CM type consists of all extensions of a fixed base embedding, the Hermitian pairing in
complex coordinates is the image of that integer. This gives base periods when computing
translations of products of theta functions along a frame: if `Λ ⊂ ℂ` is stable under the base
integers and `b * conj δ ∈ Λ`, then a row `(j, k)` of the frame matrix with `w j` and `γ k` in the
Weil lattice sends the real image of `star δ • γ` into `Λ`
(`TauCeti.WeilData.frameMatrix_mulVec_realImage_star_smul_mem`).

The integral pairing is the one in `New.Parameters.sum_mul_conj_mem_quadInt` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of lsernau/grh-lean (commit `72fead1`). The
periods of the frame forms are adapted from `New.Parameters.mul_sum_mul_conj_mem_lattice` in
`src/New/Derivatives/Vacuum/TightFrames.lean` of
https://github.com/leanprover-community/riemann-hypothesis at revision `bc0e48a9c6` (Apache 2.0,
descended from lsernau/grh-lean), generalized from the host of the prime-sum bound to arbitrary
Weil data and from its CM lattice to any subgroup of `ℂ` stable under the base integers.
-/

public section

open IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open scoped NumberField nonZeroDivisors ComplexConjugate

namespace TauCeti.WeilData

variable {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
  [IsCMField E] {Φ : CMType E}

/-- The image under `ι` of the relative trace `Tr_{E/K}(x · star y)` is the finite sum over the
CM type `Φ` of `φ x · conj (φ y)`, when `Φ` consists of all extensions of `ι`. -/
theorem apply_trace_mul_star_eq_finsum (ι : K →+* ℂ)
    (hΦ : (Φ : Set (E →+* ℂ)) = {φ | φ.comp (algebraMap K E) = ι}) (x y : E) :
    ι (Algebra.trace K E (x * star y)) = ∑ᶠ φ ∈ (Φ : Set (E →+* ℂ)), φ x * star (φ y) := by
  let : FiniteDimensional K E := FiniteDimensional.right ℚ K E
  rw [ι.apply_trace_eq_finsum, hΦ]
  refine finsum_mem_congr rfl fun φ _ ↦ ?_
  simp only [map_mul, star_eq_complexConj, complexEmbedding_complexConj, Complex.star_def]

/-- The complex Hermitian pairing in the CM coordinates of the Weil lattice is the image of a
base integer if the imaginary scalar generates the extended absolute inverse different of the
base and the CM type consists of all extensions of the chosen base embedding. -/
theorem exists_apply_ringOfIntegers_eq_finsum_mul_star (W : WeilData Φ)
    (hbase : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).extendedHom E (𝓞 E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ W.j)
    (ι : K →+* ℂ) (hΦ : (Φ : Set (E →+* ℂ)) = {φ | φ.comp (algebraMap K E) = ι})
    {x y : E} (hx : x ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E))
    (hy : y ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E)) :
    ∃ a : 𝓞 K, ι (a : K) = ∑ᶠ φ ∈ (Φ : Set (E →+* ℂ)), φ x * star (φ y) := by
  let : FiniteDimensional K E := FiniteDimensional.right ℚ K E
  have hint := W.isIntegral_trace_mul_star_of_mem_weil_lattice hbase hx hy
  refine ⟨⟨Algebra.trace K E (x * star y), hint⟩, ?_⟩
  calc
    ι (↑(⟨Algebra.trace K E (x * star y), hint⟩ : 𝓞 K)) =
        ι (Algebra.trace K E (x * star y)) := congrArg ι (RingOfIntegers.coe_mk hint)
    _ = _ := apply_trace_mul_star_eq_finsum ι hΦ x y

/-- **Torsion points from ring-of-integers stability.** If `Λ ⊂ ℂ` is stable under the integers
of the number field `K` acting through `ι : K →+* ℂ`, and `p ∈ Λ`, then `ι t * p` is a torsion
point modulo `Λ` for every `t ∈ K`: a nonzero multiple of `t` is a base integer, which clears the
denominator of `t`. -/
theorem mem_torsionPoints_of_ringOfIntegers_stable (ι : K →+* ℂ) {Λ : Submodule ℤ ℂ}
    (hΛ : ∀ a : 𝓞 K, ∀ l ∈ Λ, ι (a : K) * l ∈ Λ) {p : ℂ} (hp : p ∈ Λ) (t : K) :
    ι t * p ∈ Λ.torsionPoints := by
  obtain ⟨m, hm, hint⟩ := exists_integral_multiples ℤ ℚ ({t} : Finset K)
  have hintt : IsIntegral ℤ (m • t) := hint _ (Finset.mem_singleton_self _)
  have hmem : m • (ι t * p) ∈ Λ := by
    have hcoe : ((⟨m • t, hintt⟩ : 𝓞 K) : K) = m • t := RingOfIntegers.coe_mk hintt
    have heq : m • (ι t * p) = ι ((⟨m • t, hintt⟩ : 𝓞 K) : K) * p := by
      rw [hcoe, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
    rw [heq]
    exact hΛ ⟨m • t, hintt⟩ p hp
  exact Submodule.mem_torsionPoints_of_zsmul_mem hm hmem

/-- **Periods of the frame forms.** Suppose the imaginary scalar generates the extended absolute
inverse different of the base and the CM type consists of all extensions of `ι : K →+* ℂ`. Let
`Λ ⊂ ℂ` be stable under the base integers, let `b * conj (ι δ) ∈ Λ` for some `δ ∈ K`, and let
`i = (j, k)` be a row index with `w j` and `γ k` in the Weil lattice. Then row `i` of the frame
matrix at scale `b` sends the real image of `star δ • γ` into `Λ`. -/
theorem frameMatrix_mulVec_realImage_star_smul_mem {n I : Type*} [Fintype n] [DecidableEq n]
    (W : WeilData Φ)
    (hbase : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)).extendedHom E (𝓞 E) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ W.j)
    (ι : K →+* ℂ) (hΦ : (Φ : Set (E →+* ℂ)) = {φ | φ.comp (algebraMap K E) = ι})
    {Λ : Submodule ℤ ℂ} (hΛ : ∀ a : 𝓞 K, ∀ l ∈ Λ, ι (a : K) * l ∈ Λ)
    {b : ℂ} {δ : K} (hb : b * conj (ι δ) ∈ Λ) {w : I → E} {γ : n → E} (i : I × n)
    (hw : w i.1 ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E))
    (hγ : γ i.2 ∈ (toFractionalIdeal W.α : FractionalIdeal (𝓞 E)⁰ E)) :
    (W.frameMatrix n b w *ᵥ W.realImage (star (algebraMap K E δ) • γ)) i ∈ Λ := by
  obtain ⟨j, k⟩ := i
  obtain ⟨a, ha⟩ := W.exists_apply_ringOfIntegers_eq_finsum_mul_star hbase ι hΦ hγ hw
  have hsum : ∑ τ, Φ.embedding τ ((star (algebraMap K E δ) • γ) k) *
      conj (Φ.embedding τ (w j)) = conj (ι δ) * ι (a : K) := by
    rw [ha, Φ.finsum_mem_eq_sum_embedding, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hτ : Φ.embedding τ (algebraMap K E δ) = ι δ := by
      rw [← RingHom.comp_apply, (Set.ext_iff.mp hΦ _).mp (Φ.embedding_mem τ)]
    rw [Pi.smul_apply, smul_eq_mul, map_mul, star_eq_complexConj, complexEmbedding_complexConj, hτ,
      Complex.star_def]
    ring
  rw [frameMatrix_mulVec_realImage, hsum, ← mul_assoc, mul_comm]
  exact hΛ a _ hb

/-- **Torsion periods of the frame forms.** Suppose the CM type consists of all extensions of
`ι : K →+* ℂ`, let `Λ ⊂ ℂ` be stable under the base integers, and let `b * ι c ∈ Λ` for some
nonzero `c ∈ K`. Then, with no integrality condition on the frame vector or on the rational
vector, row `i` of the frame matrix at scale `b` sends the real image of every rational vector
`γ` to a torsion point of `Λ`: some positive multiple lands in `Λ`. -/
theorem frameMatrix_mulVec_realImage_mem_torsionPoints {n I : Type*} [Fintype n] [DecidableEq n]
    (W : WeilData Φ) (ι : K →+* ℂ)
    (hΦ : (Φ : Set (E →+* ℂ)) = {φ | φ.comp (algebraMap K E) = ι})
    {Λ : Submodule ℤ ℂ} (hΛ : ∀ a : 𝓞 K, ∀ l ∈ Λ, ι (a : K) * l ∈ Λ)
    {b : ℂ} {c : K} (hc : c ≠ 0) (hb : b * ι c ∈ Λ) {w : I → E} {γ : n → E} (i : I × n) :
    (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ Λ.torsionPoints := by
  obtain ⟨j, k⟩ := i
  set t : K := Algebra.trace K E (γ k * star (w j)) with ht
  -- The Hermitian pairing in the complex coordinates is the image of the relative trace `t`.
  have hsum : ∑ τ, Φ.embedding τ (γ k) * conj (Φ.embedding τ (w j)) = ι t := by
    rw [ht, apply_trace_mul_star_eq_finsum ι hΦ, Φ.finsum_mem_eq_sum_embedding]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Complex.star_def]
  rw [frameMatrix_mulVec_realImage, hsum]
  -- Write `b * ι t` as `ι (t / c) · (b * ι c)` and apply the general torsion lemma.
  have hιc : ι c ≠ 0 := by simpa using (map_ne_zero_iff ι ι.injective).2 hc
  have hcancel : b * ι t = ι (t / c) * (b * ι c) := by rw [map_div₀]; field_simp
  rw [hcancel]
  exact mem_torsionPoints_of_ringOfIntegers_stable ι hΛ hb _

end TauCeti.WeilData
