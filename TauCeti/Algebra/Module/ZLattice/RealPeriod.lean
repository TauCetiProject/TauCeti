/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Archimedean
import TauCeti.Topology.Algebra.Order.Archimedean

/-!
# Real periods of lattices in the complex plane

The real periods of a lattice `Λ ⊆ ℂ` are the real numbers in `Λ`. When `Λ` is discrete and has a
nonzero real element, they form the multiples of the **least positive real period**
`Λ.leastPositiveRealPeriod`, the infimum of the positive real elements of `Λ`
(`Submodule.ofReal_mem_iff_exists_intCast_mul`). This holds for every lattice stable under complex
conjugation: for `z ∈ Λ` the real number `z + conj z = 2 Re z` lies in `Λ`
(`Submodule.ofReal_two_mul_re_mem`), and it cannot vanish for all `z` since `Λ` spans `ℂ` over `ℝ`.
Such a lattice has one of exactly two shapes (`Submodule.exists_eq_span_rectangular_or_rhombic`):
with `x` its least positive real period and some `y > 0`, it is either **rectangular**,
`Λ = ℤ x ⊕ ℤ y i`, or **rhombic**, `Λ = ℤ x ⊕ ℤ (x / 2 + y i)`.

These are the shapes of the period lattice of an elliptic curve over `ℝ`, which is stable under
complex conjugation.

## Main definitions

* `Submodule.leastPositiveRealPeriod`: the least positive real element of a lattice in `ℂ`.

## Main results

* `Submodule.isLeast_leastPositiveRealPeriod`, `Submodule.ofReal_mem_iff_exists_intCast_mul`: for a
  discrete `Λ` with a nonzero real element, the least positive real period is attained and the real
  elements of `Λ` are its integer multiples.
* `Submodule.ofReal_notMem_of_lt_leastPositiveRealPeriod`: no real number strictly between `0`
  and the least positive real period lies in `Λ`.
* `Submodule.exists_ofReal_mem_ne_zero_of_conj_mem`: a subgroup of `ℂ` that is stable under complex
  conjugation and spans `ℂ` over `ℝ` has a nonzero real element;
  `Submodule.leastPositiveRealPeriod_pos_of_conj_mem` and
  `Submodule.ofReal_leastPositiveRealPeriod_mem_of_conj_mem`: if it is discrete, its least positive
  real period is a positive element.
* `Submodule.exists_eq_span_rectangular_or_rhombic`: a full lattice stable under complex conjugation
  is rectangular or rhombic.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate

namespace Submodule

/-! ### The least positive real period of a lattice -/

variable (Λ : Submodule ℤ ℂ)

/-- The **least positive real period** of a subgroup `Λ` of `ℂ`: the infimum of the positive real
numbers in `Λ`. It is attained, and the real elements of `Λ` are its integer multiples, when `Λ` is
discrete with a nonzero real element (`Submodule.isLeast_leastPositiveRealPeriod`,
`Submodule.ofReal_mem_iff_exists_intCast_mul`); otherwise it is the junk value `0` or need not be
attained. -/
def leastPositiveRealPeriod : ℝ :=
  sInf {x : ℝ | 0 < x ∧ (x : ℂ) ∈ Λ}

/-- The least positive real period is the infimum of the positive real elements of `Λ`. -/
theorem leastPositiveRealPeriod_def :
    Λ.leastPositiveRealPeriod = sInf {x : ℝ | 0 < x ∧ (x : ℂ) ∈ Λ} := (rfl)

/-- The real periods of `Λ`, as an additive subgroup of `ℝ`. -/
private def realPeriods : AddSubgroup ℝ := Λ.toAddSubgroup.comap ofRealHom.toAddMonoidHom

variable {Λ}

@[simp] private lemma mem_realPeriods {x : ℝ} : x ∈ realPeriods Λ ↔ (x : ℂ) ∈ Λ := Iff.rfl

/-- The positive real periods of `Λ`, as a subset of the subgroup of real periods. -/
private lemma setOf_mem_realPeriods_and_pos :
    {x : ℝ | x ∈ realPeriods Λ ∧ 0 < x} = {x : ℝ | 0 < x ∧ (x : ℂ) ∈ Λ} := by
  ext
  simp [and_comm]

/-- The least positive real period is the least positive element of the subgroup of real periods
when `Λ` is discrete with a nonzero real element. -/
private theorem isLeast_realPeriods [DiscreteTopology Λ] (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) :
    IsLeast {x : ℝ | x ∈ realPeriods Λ ∧ 0 < x} Λ.leastPositiveRealPeriod := by
  -- The real periods form a discrete subgroup of `ℝ`, which embeds continuously and injectively
  -- into the discrete `Λ`.
  have : DiscreteTopology (realPeriods Λ) := DiscreteTopology.of_continuous_injective
    (f := fun x : realPeriods Λ ↦ (⟨x, mem_realPeriods.mp x.property⟩ : Λ)) (by fun_prop)
    fun x x' hxx' ↦ Subtype.ext (ofReal_injective (congrArg Subtype.val hxx'))
  obtain ⟨x, hx, hxΛ⟩ := h
  obtain ⟨a, ha⟩ := AddSubgroup.exists_isLeast_pos_of_discreteTopology (H := realPeriods Λ)
    fun hbot ↦ hx (by simpa [hbot] using (mem_realPeriods (Λ := Λ)).mpr hxΛ)
  rwa [leastPositiveRealPeriod_def, ← setOf_mem_realPeriods_and_pos, ha.csInf_eq]

/-- The least positive real period is nonnegative. -/
theorem leastPositiveRealPeriod_nonneg : 0 ≤ Λ.leastPositiveRealPeriod :=
  Real.sInf_nonneg fun _ hx ↦ hx.1.le

/-- The least positive real period is at most every positive real element. -/
theorem leastPositiveRealPeriod_le {x : ℝ} (hx : 0 < x) (hxΛ : (x : ℂ) ∈ Λ) :
    Λ.leastPositiveRealPeriod ≤ x :=
  csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hx, hxΛ⟩

/-- A real number strictly between `0` and the least positive real period does not lie in `Λ`. -/
theorem ofReal_notMem_of_lt_leastPositiveRealPeriod {x : ℝ} (hx : 0 < x)
    (hxΛ : x < Λ.leastPositiveRealPeriod) : (x : ℂ) ∉ Λ :=
  fun h ↦ (leastPositiveRealPeriod_le hx h).not_gt hxΛ

/-- A lower bound for the positive real elements of `Λ`, when there is one, is at most the least
positive real period. -/
theorem le_leastPositiveRealPeriod {a : ℝ} (h : ∃ x : ℝ, 0 < x ∧ (x : ℂ) ∈ Λ)
    (ha : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ Λ → a ≤ x) : a ≤ Λ.leastPositiveRealPeriod :=
  le_csInf h fun x hx ↦ ha x hx.1 hx.2

/-- The trivial subgroup has no positive real element, so its least positive real period is the
junk value `0`. -/
@[simp] theorem leastPositiveRealPeriod_bot : (⊥ : Submodule ℤ ℂ).leastPositiveRealPeriod = 0 := by
  rw [leastPositiveRealPeriod_def, ← Real.sInf_empty]
  congr 1
  ext x
  simpa using fun hx ↦ hx.ne'

/-- **The least positive real period is attained**: for a discrete `Λ` with a nonzero real element,
it is the least positive real element of `Λ`. -/
theorem isLeast_leastPositiveRealPeriod [DiscreteTopology Λ] (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) :
    IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ Λ} Λ.leastPositiveRealPeriod :=
  setOf_mem_realPeriods_and_pos ▸ isLeast_realPeriods h

/-- The least positive real period of a discrete `Λ` with a nonzero real element is positive. -/
theorem leastPositiveRealPeriod_pos [DiscreteTopology Λ] (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) :
    0 < Λ.leastPositiveRealPeriod :=
  (isLeast_leastPositiveRealPeriod h).1.1

/-- The least positive real period of a discrete `Λ` with a nonzero real element lies in `Λ`. -/
theorem ofReal_leastPositiveRealPeriod_mem [DiscreteTopology Λ]
    (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) : (Λ.leastPositiveRealPeriod : ℂ) ∈ Λ :=
  (isLeast_leastPositiveRealPeriod h).1.2

/-- **The real periods are the multiples of the least positive one**: for a discrete `Λ` with a
nonzero real element, `Λ ∩ ℝ = ℤ · Λ.leastPositiveRealPeriod`. -/
theorem ofReal_mem_iff_exists_intCast_mul [DiscreteTopology Λ]
    (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) {x : ℝ} :
    (x : ℂ) ∈ Λ ↔ ∃ n : ℤ, n * Λ.leastPositiveRealPeriod = x := by
  -- The least positive real period generates the subgroup of real periods.
  rw [← mem_realPeriods, ← AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos (isLeast_realPeriods h),
    AddSubgroup.mem_zmultiples_iff]
  simp_rw [zsmul_eq_mul]

/-- If `Λ` is stable under complex conjugation, then it contains `2 Re z = z + conj z` for every
`z ∈ Λ`. -/
theorem ofReal_two_mul_re_mem (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) {z : ℂ} (hz : z ∈ Λ) :
    ((2 * z.re : ℝ) : ℂ) ∈ Λ := by
  rw [← add_conj]
  exact add_mem hz (hΛ z hz)

/-- **A conjugation-stable subgroup spanning `ℂ` over `ℝ` has a nonzero real element**; this
applies to every full lattice stable under complex conjugation. -/
theorem exists_ofReal_mem_ne_zero_of_conj_mem (hspan : span ℝ (Λ : Set ℂ) = ⊤)
    (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) :
    ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ := by
  by_contra! h
  -- Every element of `Λ` is purely imaginary, so `re` vanishes on the span of `Λ`, which is `ℂ`.
  have hre : reLm = 0 := LinearMap.ext_on hspan fun z hz ↦ by
    by_contra hz0
    exact h _ (by simpa using hz0) (ofReal_two_mul_re_mem hΛ hz)
  simpa using LinearMap.congr_fun hre 1

/-- The least positive real period of a discrete conjugation-stable subgroup spanning `ℂ` over `ℝ`
is positive. -/
theorem leastPositiveRealPeriod_pos_of_conj_mem [DiscreteTopology Λ]
    (hspan : span ℝ (Λ : Set ℂ) = ⊤) (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) : 0 < Λ.leastPositiveRealPeriod :=
  leastPositiveRealPeriod_pos (exists_ofReal_mem_ne_zero_of_conj_mem hspan hΛ)

/-- The least positive real period of a discrete conjugation-stable subgroup spanning `ℂ` over `ℝ`
lies in it. -/
theorem ofReal_leastPositiveRealPeriod_mem_of_conj_mem [DiscreteTopology Λ]
    (hspan : span ℝ (Λ : Set ℂ) = ⊤) (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) :
    (Λ.leastPositiveRealPeriod : ℂ) ∈ Λ :=
  ofReal_leastPositiveRealPeriod_mem (exists_ofReal_mem_ne_zero_of_conj_mem hspan hΛ)

/-! ### Rectangular and rhombic lattices -/

/-- The imaginary parts of the elements of a conjugation-stable full lattice `Λ` are the multiples
of the imaginary part `y > 0` of some `z₀ ∈ Λ`. -/
private theorem exists_im_mem_forall_im_eq_intCast_mul [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) :
    ∃ y : ℝ, 0 < y ∧ (∃ z₀ ∈ Λ, z₀.im = y) ∧ ∀ z ∈ Λ, ∃ n : ℤ, n * y = z.im := by
  -- The imaginary parts form a subgroup `T` of `ℝ`, with `2 T i ⊆ Λ`.
  set T : AddSubgroup ℝ := Λ.toAddSubgroup.map imAddGroupHom
  have hT (t : ℝ) : t ∈ T ↔ ∃ z ∈ Λ, z.im = t := by simp [T]
  have h2T (t : T) : ((2 * t : ℝ) : ℂ) * I ∈ Λ := by
    obtain ⟨z, hz, hzt⟩ := (hT t).mp t.property
    rw [← hzt, ← sub_conj]
    exact sub_mem hz (hΛ z hz)
  -- So `T` is discrete, and nontrivial since `Λ` spans `ℂ` over `ℝ`: it is generated by its least
  -- positive element `y`.
  have : DiscreteTopology T := DiscreteTopology.of_continuous_injective
    (f := fun t : T ↦ (⟨_, h2T t⟩ : Λ)) (by fun_prop) fun t t' htt' ↦ by
      simpa using congrArg (fun w : Λ ↦ (w : ℂ).im) htt'
  have hTbot : T ≠ ⊥ := by
    intro hbot
    have him : imLm = 0 := LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ)) fun z hz ↦ by
      simpa [hbot] using (hT z.im).mpr ⟨z, hz, rfl⟩
    simpa using LinearMap.congr_fun him I
  obtain ⟨y, hy⟩ := AddSubgroup.exists_isLeast_pos_of_discreteTopology hTbot
  have hTy := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hy
  refine ⟨y, hy.1.2, (hT y).mp hy.1.1, fun z hz ↦ ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hTy ▸ (hT z.im).mpr ⟨z, hz, rfl⟩)
  exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- If the imaginary parts of the elements of `Λ` are the multiples of `Im z₁` for some `z₁ ∈ Λ`,
then `Λ` is spanned by `z₁` and its least positive real period. -/
private theorem eq_span_leastPositiveRealPeriod [DiscreteTopology Λ]
    (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) {z₁ : ℂ} (hz₁ : z₁ ∈ Λ)
    (him : ∀ z ∈ Λ, ∃ n : ℤ, n * z₁.im = z.im) :
    Λ = span ℤ {(Λ.leastPositiveRealPeriod : ℂ), z₁} := by
  refine le_antisymm (fun z hz ↦ ?_) (span_le.mpr (Set.insert_subset
    (ofReal_leastPositiveRealPeriod_mem h) (by simpa using hz₁)))
  -- With `Im z = n Im z₁`, `z - n z₁` is a real period `m ℓ`.
  obtain ⟨n, hn⟩ := him z hz
  have hre : ((z - n * z₁).re : ℂ) = z - n * z₁ := Complex.ext (ofReal_re _) (by simp [← hn])
  have hw : ((z - n * z₁).re : ℂ) ∈ Λ := by
    rw [hre]
    simpa using sub_mem hz (zsmul_mem hz₁ n)
  obtain ⟨m, hm⟩ := (ofReal_mem_iff_exists_intCast_mul h).mp hw
  refine mem_span_pair.mpr ⟨m, n, ?_⟩
  rw [zsmul_eq_mul, zsmul_eq_mul, ← eq_sub_iff_add_eq, ← hre, ← hm]
  norm_cast

/-- **A conjugation-stable full lattice is rectangular or rhombic**: with `x` its least positive
real period, there is `y > 0` with `Λ = ℤ x ⊕ ℤ y i` or `Λ = ℤ x ⊕ ℤ (x / 2 + y i)`. -/
theorem exists_eq_span_rectangular_or_rhombic [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) :
    ∃ y : ℝ, 0 < y ∧
      (Λ = span ℤ {(Λ.leastPositiveRealPeriod : ℂ), (y : ℂ) * I} ∨
        Λ = span ℤ {(Λ.leastPositiveRealPeriod : ℂ),
          ((Λ.leastPositiveRealPeriod / 2 : ℝ) : ℂ) + (y : ℂ) * I}) := by
  set ℓ := Λ.leastPositiveRealPeriod
  have hreal := exists_ofReal_mem_ne_zero_of_conj_mem IsZLattice.span_top hΛ
  obtain ⟨y, hy, ⟨z₀, hz₀, hz₀im⟩, him⟩ := exists_im_mem_forall_im_eq_intCast_mul hΛ
  -- `2 Re z₀ = z₀ + conj z₀` is a real period `k ℓ`; subtracting `⌊k / 2⌋ ℓ` from `z₀` leaves
  -- `z₁ ∈ Λ` with imaginary part `y` and real part `(k mod 2) ℓ / 2`.
  obtain ⟨k, hk⟩ := (ofReal_mem_iff_exists_intCast_mul hreal).mp (ofReal_two_mul_re_mem hΛ hz₀)
  set z₁ := z₀ - ((k / 2 : ℤ) : ℂ) * ℓ
  have hz₁ : z₁ ∈ Λ :=
    sub_mem hz₀ (by simpa using zsmul_mem (ofReal_leastPositiveRealPeriod_mem hreal) (k / 2))
  have hz₁im : z₁.im = y := by simp [z₁, hz₀im]
  have hz₁re : z₁.re = (k % 2 : ℤ) * ℓ / 2 := by
    rw [← Int.emod_add_mul_ediv k 2] at hk
    push_cast at hk
    simp only [z₁, sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
      sub_zero]
    linarith
  have hspan := eq_span_leastPositiveRealPeriod hreal hz₁ (hz₁im ▸ him)
  refine ⟨y, hy, ?_⟩
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · have hz₁eq : z₁ = (y : ℂ) * I := Complex.ext (by simp [hz₁re, h0]) (by simp [hz₁im])
    rw [hz₁eq] at hspan
    exact .inl hspan
  · have hz₁eq : z₁ = ((ℓ / 2 : ℝ) : ℂ) + (y : ℂ) * I :=
      Complex.ext (by simp [hz₁re, h1]) (by simp [hz₁im])
    rw [hz₁eq] at hspan
    exact .inr hspan

end Submodule
