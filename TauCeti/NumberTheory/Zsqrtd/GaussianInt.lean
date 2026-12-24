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
  rw [intCast_real_norm, Complex.normSq_eq_norm_sq] at h1
  nlinarith [_root_.norm_nonneg (x : ℂ)]

/-- **Unit determinants.** A square matrix over `ℤ[i]` that is congruent to the identity modulo a
non-unit `m`, such as `m = 2`, has a nonzero determinant, of norm at least one in `ℂ`. -/
theorem one_le_norm_toComplex_det_of_dvd_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {m : GaussianInt} (hm : ¬IsUnit m) {A : Matrix n n GaussianInt}
    (hA : ∀ i j, m ∣ (A - 1) i j) : 1 ≤ ‖(A.det : ℂ)‖ := by
  refine one_le_norm_toComplex fun h0 ↦ hm (isUnit_of_dvd_one ?_)
  have h := Matrix.det_one_sub_sub_one_mem (I := Ideal.span {m}) (A := 1 - A) fun i j ↦ by
    rw [Ideal.mem_span_singleton, ← neg_sub, Matrix.neg_apply, dvd_neg]
    exact hA i j
  rw [sub_sub_cancel, h0, zero_sub, Ideal.mem_span_singleton, dvd_neg] at h
  exact h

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

end GaussianInt
