/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.RCLike.Extend
import TauCeti.Data.Int.Interval
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Gaussian integers as a lattice in `ℂ`

The Gaussian integers `ℤ[i]`, embedded in `ℂ` by `GaussianInt.toComplex`, form a lattice: their
image is discrete, in the strong sense that only finitely many Gaussian integers lie in any compact
subset of `ℂ`, and it is cocompact, since every complex number differs from a Gaussian integer by an
element of the half-open unit square `[0, 1) × [0, 1)`.

These are the two inputs needed to show that a group built from Gaussian integers acts properly
discontinuously and cocompactly on a complex vector space, as for the Iwasawa manifold.

Every nonzero Gaussian integer has norm at least one in `ℂ`. Hence a square matrix over `ℤ[i]`
that is congruent to the identity modulo a non-unit `m`, for instance `m = 2`, has a determinant of
norm at least one: the determinant is congruent to one modulo `m`, so it is not zero.

Quantitatively, the points `h g` of the Gaussian lattice of mesh `h` in a closed disc of radius `R`
number at most `(2 R / h + 3)²`, which bounds the lattices used to round complex numbers.

The real linear forms on `ℂ^ι` that are integral on the vectors of Gaussian integers are given by
vectors of Gaussian integers, through the real part of the bilinear pairing `∑ i, p i * v i`.

The prime of `ℤ[i]` above `2` is `(1 + i)`: a Gaussian integer `a + b i` is a multiple of `1 + i`
exactly when `a + b` is even, so `(1 + i)` is a maximal ideal, and it meets `ℤ` in `(2)`.

## Main results

* `GaussianInt.tendsto_toComplex_cofinite_cocompact`: the embedding `GaussianInt → ℂ` tends to
  infinity along the cofinite filter.
* `GaussianInt.exists_sub_mem_reProdIm_Ico`: every complex number differs from a Gaussian integer
  by an element of the half-open unit square.
* `GaussianInt.one_le_norm_toComplex`: a nonzero Gaussian integer has norm at least one.
* `GaussianInt.one_le_norm_toComplex_det_of_dvd_sub_one`: a matrix over `ℤ[i]` congruent to the
  identity modulo a non-unit has a determinant of norm at least one.
* `GaussianInt.exists_finset_card_le_of_norm_le`: the points of the Gaussian lattice of mesh `h`
  in the closed disc of radius `R` lie in a set of at most `(2 R / h + 3)²` points.
* `GaussianInt.isClosed_range_toComplex`: the Gaussian integers form a closed subset of `ℂ`.
* `Module.Dual.exists_gaussianInt_forall_apply_eq_re_sum`: a real linear form on `ℂ^ι` with integer
  values on the vectors of Gaussian integers is `v ↦ re (∑ i, p i * v i)` for a vector `p` of
  Gaussian integers.
* `GaussianInt.mem_span_one_add_sqrtd_iff`: `a + b i ∈ (1 + i)` if and only if `a + b` is even.
* `GaussianInt.isMaximal_span_one_add_sqrtd`: `(1 + i)` is a maximal ideal of `ℤ[i]`.
* `GaussianInt.comap_span_one_add_sqrtd`: the prime `(1 + i)` of `ℤ[i]` lies over `(2)`.
-/

public section

open Filter Set
open scoped Finset

namespace GaussianInt

/-- The Gaussian integers are discrete in `ℂ`: the embedding `GaussianInt → ℂ` tends to infinity
along the cofinite filter, so only finitely many Gaussian integers lie in a compact subset of
`ℂ`. -/
theorem tendsto_toComplex_cofinite_cocompact :
    Tendsto ((↑) : GaussianInt → ℂ) cofinite (cocompact ℂ) := by
  have hcast : Tendsto (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ)) cofinite (cocompact (ℝ × ℝ)) := by
    simpa only [coprod_cofinite, coprod_cocompact] using
      Int.tendsto_coe_cofinite.prodMap_coprod Int.tendsto_coe_cofinite
  have hinj : Function.Injective fun z : GaussianInt ↦ (z.re, z.im) := fun z w h ↦
    Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Complex.equivRealProdCLM.toHomeomorph.comap_cocompact, tendsto_comap_iff]
  convert hcast.comp hinj.tendsto_cofinite using 1
  funext z
  exact Prod.ext (intCast_re z).symm (intCast_im z).symm

/-- A nonzero Gaussian integer has norm at least one in `ℂ`. -/
theorem one_le_norm_toComplex {x : GaussianInt} (hx : x ≠ 0) : 1 ≤ ‖(x : ℂ)‖ := by
  have h1 : (1 : ℝ) ≤ x.norm := by
    have := norm_pos.mpr hx
    exact_mod_cast (show (1 : ℤ) ≤ x.norm by omega)
  rwa [intCast_real_norm, Complex.one_le_normSq_iff] at h1

/-- A square matrix over `ℤ[i]` that is congruent to the identity modulo a non-unit `m`, such as
`m = 2`, has a nonzero determinant, of norm at least one in `ℂ`. -/
theorem one_le_norm_toComplex_det_of_dvd_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {m : GaussianInt} (hm : ¬IsUnit m) {A : Matrix n n GaussianInt}
    (hA : ∀ i j, m ∣ (A - 1) i j) : 1 ≤ ‖(A.det : ℂ)‖ :=
  one_le_norm_toComplex <| Matrix.det_ne_zero_of_sub_one_mem (Ideal.span_singleton_ne_top hm)
    fun i j ↦ Ideal.mem_span_singleton.2 (hA i j)

/-- Every complex number differs from a Gaussian integer by an element of the half-open unit square
`[0, 1) × [0, 1)`. -/
theorem exists_sub_mem_reProdIm_Ico (w : ℂ) :
    ∃ g : GaussianInt, w - g ∈ Ico (0 : ℝ) 1 ×ℂ Ico 0 1 := by
  refine ⟨⟨⌊w.re⌋, ⌊w.im⌋⟩, ?_⟩
  simp only [Complex.mem_reProdIm, Complex.sub_re, Complex.sub_im, re_toComplex, im_toComplex,
    Int.self_sub_floor, mem_Ico]
  exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The points `h g` of the Gaussian lattice of mesh `h ≥ 0` in the closed disc of radius `R` lie in
a set of at most `(2 R / h + 3)²` complex numbers. -/
theorem exists_finset_card_le_of_norm_le {h : ℝ} (hh : 0 ≤ h) (R : ℝ) :
    ∃ G : Finset ℂ, (∀ g : GaussianInt, ‖h * (g : ℂ)‖ ≤ R → h * (g : ℂ) ∈ G) ∧
      (#G : ℝ) ≤ (2 * (R / h) + 3) ^ 2 := by
  classical
  rcases lt_or_ge R 0 with hR | hR
  · refine ⟨∅, fun g hg ↦ (hR.not_ge ((_root_.norm_nonneg _).trans hg)).elim, ?_⟩
    rw [Finset.card_empty, Nat.cast_zero]
    positivity
  rcases hh.eq_or_lt with rfl | hh
  · exact ⟨{0}, fun g _ ↦ by simp, by norm_num⟩
  set M : ℕ := ⌈R / h⌉₊
  refine ⟨((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)).image
    fun z ↦ h * ((z.1 : ℂ) + z.2 * Complex.I), fun g hg ↦ ?_, ?_⟩
  · have hgR : ‖(g : ℂ)‖ ≤ R / h := by
      rw [le_div_iff₀ hh, mul_comm]
      simpa [norm_mul, abs_of_pos hh] using hg
    have hb (x : ℤ) (hx : |(x : ℝ)| ≤ ‖(g : ℂ)‖) : x ∈ Finset.Icc (-(M : ℤ)) M := by
      have : |(x : ℝ)| ≤ M := hx.trans (hgR.trans (Nat.le_ceil _))
      rw [Finset.mem_Icc, ← abs_le]
      exact_mod_cast this
    refine Finset.mem_image.2 ⟨(g.re, g.im), Finset.mem_product.2 ⟨hb _ ?_, hb _ ?_⟩, by
      rw [toComplex_def]⟩
    · simpa using Complex.abs_re_le_norm (g : ℂ)
    · simpa using Complex.abs_im_le_norm (g : ℂ)
  · have hM : (M : ℝ) ≤ R / h + 1 := (Nat.ceil_lt_add_one (div_nonneg hR hh.le)).le
    have hcard : #((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)) = (2 * M + 1) ^ 2 := by
      rw [Finset.card_product, Int.card_Icc_neg_natCast_natCast, sq]
    calc (#_ : ℝ) ≤ #((Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M)) := by
          exact_mod_cast Finset.card_image_le
      _ = (2 * M + 1) ^ 2 := by exact_mod_cast hcard
      _ ≤ (2 * (R / h) + 3) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- The Gaussian integers form a closed subset of `ℂ`. -/
theorem isClosed_range_toComplex : IsClosed (range ((↑) : GaussianInt → ℂ)) :=
  Metric.isClosed_of_pairwise_le_dist one_pos <| by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [dist_eq_norm, ← toComplex_sub]
    exact one_le_norm_toComplex (sub_ne_zero.mpr (ne_of_apply_ne _ h))

section PrimeAboveTwo

open Zsqrtd

/-- A Gaussian integer `a + b i` is a multiple of `1 + i` exactly when `a + b` is even, since
`(c + e i) (1 + i) = (c - e) + (c + e) i`. -/
theorem mem_span_one_add_sqrtd_iff (x : GaussianInt) :
    x ∈ Ideal.span {1 + sqrtd} ↔ Even (x.re + x.im) := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.re, by simp; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, x.im - k⟩, ?_⟩
    ext
    · simp
      omega
    · simp

/-- `1 + i` generates a maximal ideal of `ℤ[i]`: modulo `1 + i`, every Gaussian integer is
congruent to `0` or `1`. -/
theorem isMaximal_span_one_add_sqrtd :
    (Ideal.span {1 + sqrtd} : Ideal GaussianInt).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [mem_span_one_add_sqrtd_iff], fun J x hle hx hxJ ↦ ?_⟩
  have h1 : x - 1 ∈ J := hle <| by
    rw [mem_span_one_add_sqrtd_iff] at hx ⊢
    rw [Int.not_even_iff_odd] at hx
    simpa [show x.re - 1 + x.im = x.re + x.im - 1 by ring] using hx.sub_odd odd_one
  simpa using J.sub_mem hxJ h1

/-- The prime `(1 + i)` of `ℤ[i]` lies over the prime `(2)` of `ℤ`. -/
theorem comap_span_one_add_sqrtd :
    (Ideal.span {1 + sqrtd} : Ideal GaussianInt).comap (algebraMap ℤ GaussianInt) =
      Ideal.span {2} := by
  ext n
  rw [Ideal.mem_comap, mem_span_one_add_sqrtd_iff, Ideal.mem_span_singleton]
  simp [even_iff_two_dvd]

end PrimeAboveTwo

end GaussianInt

namespace Module.Dual

open Complex

variable {ι : Type*} [Fintype ι]

/-- A real linear form on `ℂ^ι` that takes integer values on the vectors of Gaussian integers is
`v ↦ re (∑ i, p i * v i)` for a vector `p` of Gaussian integers: `p i` is the value at the `i`-th
basis vector of the complex linear form `Module.Dual.extendRCLike f` with real part `f`. -/
theorem exists_gaussianInt_forall_apply_eq_re_sum (f : Dual ℝ (ι → ℂ))
    (hf : ∀ g : ι → GaussianInt, ∃ k : ℤ, f (fun i ↦ (g i : ℂ)) = k) :
    ∃ p : ι → GaussianInt, ∀ v, f v = (∑ i, (p i : ℂ) * v i).re := by
  classical
  have hint (i : ι) (w : GaussianInt) : ∃ k : ℤ, f (fun j ↦ if i = j then (w : ℂ) else 0) = k := by
    simpa [apply_ite] using hf fun j ↦ if i = j then w else 0
  choose a ha using fun i ↦ hint i 1
  choose b hb using fun i ↦ hint i ⟨0, 1⟩
  refine ⟨fun i ↦ ⟨a i, -b i⟩, fun v ↦ ?_⟩
  rw [← re_extendRCLike_apply (𝕜 := ℂ), LinearMap.pi_apply_eq_sum_univ]
  refine congrArg re (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hai := ha i
  have hbi := hb i
  simp only [GaussianInt.toComplex_one, GaussianInt.toComplex_def', Int.cast_zero, zero_add,
    Int.cast_one, one_mul] at hai hbi
  have hI : (I • fun j ↦ if i = j then (1 : ℂ) else 0) = fun j ↦ if i = j then I else 0 := by
    ext j
    simp
  rw [smul_eq_mul, mul_comm, extendRCLike_apply, RCLike.I_to_complex, hI, hai, hbi,
    GaussianInt.toComplex_def']
  push_cast
  ring

end Module.Dual
