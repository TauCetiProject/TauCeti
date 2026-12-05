/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Conjugation
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
import TauCeti.Topology.Algebra.Order.Archimedean

/-!
# The period lattice of a real elliptic curve

The real periods of a lattice `Λ ⊆ ℂ` are the real numbers in `Λ`. When `Λ` is discrete and has a
nonzero real element, they form the multiples of the **least positive real period**
`Λ.leastPositiveRealPeriod`, the infimum of the positive real elements of `Λ`
(`Submodule.ofReal_mem_iff_exists_intCast_mul`). This holds for every lattice stable under complex
conjugation: for `z ∈ Λ` the real number `z + conj z = 2 Re z` lies in `Λ`, and it cannot vanish for
all `z` since `Λ` spans `ℂ` over `ℝ`. Such a lattice has one of exactly two shapes
(`Submodule.exists_eq_span_rectangular_or_rhombic`): with `x` its least positive real period and
some `y > 0`, it is either **rectangular**, `Λ = ℤ x ⊕ ℤ y i`, or **rhombic**,
`Λ = ℤ x ⊕ ℤ (x / 2 + y i)`.

The shape is read off from the sign of the discriminant `Δ = g₂³ - 27 g₃²`, which is real for such a
lattice. With `eᵢ = ℘(uᵢ)` the values of the Weierstrass function at the three points of order two,
`Δ = 16 ((e₁ - e₂) (e₁ - e₃) (e₂ - e₃))²`. Since `℘` commutes with complex conjugation, in the
rectangular case all three `eᵢ` are real and `Δ > 0`
(`PeriodPair.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg`), while in the rhombic case conjugation
swaps two of them and `Δ < 0` (`PeriodPair.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub`).

For an elliptic curve `W` over `ℝ`, the period lattice of `W` over `ℂ` is stable under complex
conjugation, and its discriminant is `Δ(W)`. So it is rectangular when `Δ(W) > 0`
(`WeierstrassCurve.periodLattice_rectangular_of_pos`) and rhombic when `Δ(W) < 0`
(`WeierstrassCurve.periodLattice_rhombic_of_neg`). Classically, these are the cases in which `W(ℝ)`
has two connected components and one connected component respectively.

## Main definitions

* `Submodule.leastPositiveRealPeriod`: the least positive real element of a lattice in `ℂ`.

## Main results

* `Submodule.isLeast_leastPositiveRealPeriod`, `Submodule.ofReal_mem_iff_exists_intCast_mul`: for a
  discrete `Λ` with a nonzero real element, the least positive real period is attained and the real
  elements of `Λ` are its integer multiples.
* `Submodule.exists_ofReal_mem_ne_zero_of_conj_mem`: a full lattice stable under complex
  conjugation has a nonzero real element.
* `Submodule.exists_eq_span_rectangular_or_rhombic`: a full lattice stable under complex conjugation
  is rectangular or rhombic.
* `PeriodPair.weierstrassP_conj`: `℘` of a conjugation-stable lattice commutes with complex
  conjugation.
* `PeriodPair.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg`,
  `PeriodPair.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub`: the sign of the discriminant of a
  rectangular and of a rhombic lattice.
* `WeierstrassCurve.leastPositiveRealPeriod_pos`,
  `WeierstrassCurve.ofReal_leastPositiveRealPeriod_mem`: the least positive real period of an
  elliptic curve over `ℝ` is a positive period.
* `WeierstrassCurve.periodLattice_rectangular_of_pos`,
  `WeierstrassCurve.periodLattice_rhombic_of_neg`: the shape of the period lattice of an elliptic
  curve over `ℝ`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §V.2.
-/

public noncomputable section

open Complex
open scoped ComplexConjugate ComplexOrder

/-! ### The least positive real period of a lattice -/

namespace Submodule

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

/-- **A conjugation-stable full lattice has a nonzero real element.** -/
theorem exists_ofReal_mem_ne_zero_of_conj_mem [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hΛ : ∀ z ∈ Λ, conj z ∈ Λ) :
    ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ := by
  by_contra! h
  -- Every element of `Λ` is purely imaginary, so `re` vanishes on the span of `Λ`, which is `ℂ`.
  have hre : reLm = 0 := LinearMap.ext_on (IsZLattice.span_top (K := ℝ) (L := Λ)) fun z hz ↦ by
    have h2 : ((2 * z.re : ℝ) : ℂ) ∈ Λ := by
      rw [← add_conj]
      exact add_mem hz (hΛ z hz)
    by_contra hz0
    exact h _ (by simpa using hz0) h2
  simpa using LinearMap.congr_fun hre 1

end Submodule

/-! ### The sign of the discriminant of a conjugation-stable lattice -/

namespace PeriodPair

variable (L : PeriodPair)

/-- The product `(e₁ - e₂) (e₁ - e₃) (e₂ - e₃)` of the differences of the values `e₁ = ℘(ω₁ / 2)`,
`e₂ = ℘(ω₂ / 2)` and `e₃ = ℘((ω₁ + ω₂) / 2)` at the three points of order two. -/
private def halfPeriodsProd : ℂ :=
  (℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 2)) * (℘[L] (L.ω₁ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2)) *
    (℘[L] (L.ω₂ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2))

/-- The discriminant of `L` is `16 p²` for `p = L.halfPeriodsProd`. -/
private theorem weierstrassCurve_Δ_eq_halfPeriodsProd :
    L.weierstrassCurve.Δ = 16 * L.halfPeriodsProd ^ 2 := by
  -- Every point below is `(m ω₁ + n ω₂) / 2` with `m` or `n` odd.
  have hnot (m n : ℤ) (hmn : ¬(Even m ∧ Even n)) {u : ℂ} (hu : u = (m * L.ω₁ + n * L.ω₂) / 2) :
      u ∉ L.lattice := hu ▸ (L.div_two_mem_lattice_iff m n).not.mpr hmn
  have h2 (u : ℂ) (hu : u ∈ L.lattice) : 2 * (u / 2) ∈ L.lattice := by
    rwa [mul_div_cancel₀ _ two_ne_zero]
  exact L.weierstrassCurve_Δ_eq_sixteen_mul_sq L.ω₁_div_two_notMem_lattice
    L.ω₂_div_two_notMem_lattice (hnot 1 1 (by decide) (by push_cast; ring))
    (h2 _ L.ω₁_mem_lattice) (h2 _ L.ω₂_mem_lattice)
    (h2 _ (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice))
    (hnot 1 (-1) (by decide) (by push_cast; ring)) (hnot 0 (-1) (by decide) (by push_cast; ring))
    (hnot (-1) 0 (by decide) (by push_cast; ring))

/-- If `p = s conj p` for `p = L.halfPeriodsProd` and a real `s`, then the discriminant of `L` is
the real number `s · 16 |p|²`, with `|p|² > 0`. -/
private theorem weierstrassCurve_Δ_eq_ofReal_mul_normSq {s : ℝ}
    (hs : L.halfPeriodsProd = s * conj L.halfPeriodsProd) :
    L.weierstrassCurve.Δ = (s * (16 * normSq L.halfPeriodsProd) : ℝ) ∧
      0 < 16 * normSq L.halfPeriodsProd := by
  have hp0 : L.halfPeriodsProd ≠ 0 := fun hp0 ↦
    L.weierstrassCurve_Δ_ne_zero (by rw [weierstrassCurve_Δ_eq_halfPeriodsProd, hp0]; ring)
  refine ⟨?_, mul_pos (by norm_num) (normSq_pos.mpr hp0)⟩
  rw [weierstrassCurve_Δ_eq_halfPeriodsProd, sq]
  nth_rw 1 [hs]
  push_cast
  rw [normSq_eq_conj_mul_self]
  ring

/-- **`℘` of a conjugation-stable lattice commutes with complex conjugation**:
`℘(conj z) = conj ℘(z)`. -/
theorem weierstrassP_conj (h : ∀ z ∈ L.lattice, conj z ∈ L.lattice) (z : ℂ) :
    ℘[L] (conj z) = conj (℘[L] z) := by
  have hstar : (star L).lattice = L.lattice := by
    ext w
    rw [mem_lattice_star_iff]
    exact ⟨fun hw ↦ by simpa using h _ hw, h w⟩
  rw [← weierstrassP_star, weierstrassP_eq_of_lattice_eq hstar]

/-- **A rectangular lattice has positive discriminant**: if `ω₁` is real and `ω₂` is purely
imaginary, then `Δ = g₂³ - 27 g₃²` is positive. -/
theorem weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg (h₁ : conj L.ω₁ = L.ω₁)
    (h₂ : conj L.ω₂ = -L.ω₂) : 0 < L.weierstrassCurve.Δ := by
  have hc (z : ℂ) := (L.weierstrassP_conj (fun _ ↦ conj_mem_lattice_of_conj_mem
    (by rw [h₁]; exact L.ω₁_mem_lattice) (by rw [h₂]; exact neg_mem L.ω₂_mem_lattice)) z).symm
  have he₁ : conj (℘[L] (L.ω₁ / 2)) = ℘[L] (L.ω₁ / 2) := by
    rw [hc, map_div₀, h₁, map_ofNat]
  have he₂ : conj (℘[L] (L.ω₂ / 2)) = ℘[L] (L.ω₂ / 2) := by
    rw [hc, map_div₀, h₂, map_ofNat, neg_div, weierstrassP_neg]
  have he₃ : conj (℘[L] ((L.ω₁ + L.ω₂) / 2)) = ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
    rw [hc, map_div₀, map_add, h₁, h₂, map_ofNat]
    convert L.weierstrassP_sub_coe ((L.ω₁ + L.ω₂) / 2) ⟨L.ω₂, L.ω₂_mem_lattice⟩ using 2
    ring
  -- So `p = (e₁ - e₂) (e₁ - e₃) (e₂ - e₃)` is real, and `Δ = 16 p² = 16 |p|²`.
  obtain ⟨hΔ, hpos⟩ := L.weierstrassCurve_Δ_eq_ofReal_mul_normSq (s := 1) <| by
    simp [halfPeriodsProd, he₁, he₂, he₃]
  rw [hΔ, zero_lt_real, one_mul]
  exact hpos

/-- **A rhombic lattice has negative discriminant**: if `ω₁` is real and `conj ω₂ = ω₁ - ω₂`, then
`Δ = g₂³ - 27 g₃²` is negative. -/
theorem weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub (h₁ : conj L.ω₁ = L.ω₁)
    (h₂ : conj L.ω₂ = L.ω₁ - L.ω₂) : L.weierstrassCurve.Δ < 0 := by
  have hc (z : ℂ) := (L.weierstrassP_conj (fun _ ↦ conj_mem_lattice_of_conj_mem
    (by rw [h₁]; exact L.ω₁_mem_lattice)
    (by rw [h₂]; exact sub_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)) z).symm
  have he₁ : conj (℘[L] (L.ω₁ / 2)) = ℘[L] (L.ω₁ / 2) := by
    rw [hc, map_div₀, h₁, map_ofNat]
  have he₂ : conj (℘[L] (L.ω₂ / 2)) = ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
    rw [hc, map_div₀, h₂, map_ofNat]
    convert (L.weierstrassP_add_coe (-((L.ω₁ + L.ω₂) / 2)) ⟨L.ω₁, L.ω₁_mem_lattice⟩).trans
      (L.weierstrassP_neg _) using 2
    ring
  have he₃ : conj (℘[L] ((L.ω₁ + L.ω₂) / 2)) = ℘[L] (L.ω₂ / 2) := by
    rw [← he₂, conj_conj]
  -- So `p = (e₁ - e₂) (e₁ - e₃) (e₂ - e₃)` satisfies `conj p = -p`, and `Δ = 16 p² = -16 |p|²`.
  obtain ⟨hΔ, hpos⟩ := L.weierstrassCurve_Δ_eq_ofReal_mul_normSq (s := -1) <| by
    simp [halfPeriodsProd, he₁, he₂, he₃]
    ring
  rw [hΔ, ← ofReal_zero, real_lt_real, neg_one_mul, neg_neg_iff_pos]
  exact hpos

end PeriodPair

/-! ### Rectangular and rhombic lattices -/

namespace Submodule

variable {Λ : Submodule ℤ ℂ}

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
  have hreal := exists_ofReal_mem_ne_zero_of_conj_mem hΛ
  obtain ⟨y, hy, ⟨z₀, hz₀, hz₀im⟩, him⟩ := exists_im_mem_forall_im_eq_intCast_mul hΛ
  -- `2 Re z₀ = z₀ + conj z₀` is a real period `k ℓ`; subtracting `⌊k / 2⌋ ℓ` from `z₀` leaves
  -- `z₁ ∈ Λ` with imaginary part `y` and real part `(k mod 2) ℓ / 2`.
  obtain ⟨k, hk⟩ := (ofReal_mem_iff_exists_intCast_mul hreal).mp
    (by rw [← add_conj]; exact add_mem hz₀ (hΛ z₀ hz₀) : ((2 * z₀.re : ℝ) : ℂ) ∈ Λ)
  set z₁ := z₀ - ((k / 2 : ℤ) : ℂ) * ℓ
  have hz₁ : z₁ ∈ Λ :=
    sub_mem hz₀ (by simpa using zsmul_mem (ofReal_leastPositiveRealPeriod_mem hreal) (k / 2))
  have hz₁im : z₁.im = y := by simp [z₁, hz₀im]
  have hz₁re : z₁.re = (k % 2 : ℤ) * ℓ / 2 := by
    rw [← Int.emod_add_mul_ediv k 2] at hk
    push_cast at hk
    simp [z₁]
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

/-! ### The period lattice of an elliptic curve over `ℝ` -/

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) [W.IsElliptic]

/-- The period lattice of `W` over `ℂ` has a nonzero real element. -/
private theorem exists_ofReal_mem_periodLattice_ne_zero :
    ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ (W.map (algebraMap ℝ ℂ)).periodLattice :=
  Submodule.exists_ofReal_mem_ne_zero_of_conj_mem fun _ hz ↦
    (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz

/-- **The least positive real period of an elliptic curve over `ℝ` is positive.** -/
theorem leastPositiveRealPeriod_pos :
    0 < (W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod :=
  Submodule.leastPositiveRealPeriod_pos W.exists_ofReal_mem_periodLattice_ne_zero

/-- **The least positive real period of an elliptic curve over `ℝ` is a period.** -/
theorem ofReal_leastPositiveRealPeriod_mem :
    ((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod : ℂ) ∈
      (W.map (algebraMap ℝ ℂ)).periodLattice :=
  Submodule.ofReal_leastPositiveRealPeriod_mem W.exists_ofReal_mem_periodLattice_ne_zero

/-- The discriminant of the curve `W` over `ℂ`, a real number, is that of a period pair spanning its
period lattice. -/
private theorem ofReal_Δ_eq {L : PeriodPair}
    (hL : (W.map (algebraMap ℝ ℂ)).periodLattice = L.lattice) :
    (W.Δ : ℂ) = L.weierstrassCurve.Δ := by
  rw [PeriodPair.weierstrassCurve_Δ, ← Δ_eq_of_periodLattice_eq hL, map_Δ, Complex.coe_algebraMap]

/-- **The period lattice of a real elliptic curve with positive discriminant is rectangular**: with
`x` its least positive real period, there is `y > 0` with `Λ = ℤ x ⊕ ℤ y i`. -/
theorem periodLattice_rectangular_of_pos (h : 0 < W.Δ) :
    ∃ y : ℝ, 0 < y ∧ (W.map (algebraMap ℝ ℂ)).periodLattice =
      Submodule.span ℤ {((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod : ℂ),
        (y : ℂ) * I} := by
  set Λ := (W.map (algebraMap ℝ ℂ)).periodLattice
  have hΛ (z : ℂ) (hz : z ∈ Λ) : conj z ∈ Λ := (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz
  obtain ⟨y, hy, hrect | hrhomb⟩ := Submodule.exists_eq_span_rectangular_or_rhombic hΛ
  · exact ⟨y, hy, hrect⟩
  -- A rhombic period lattice would have negative discriminant.
  exfalso
  set L := PeriodPair.ofReal Λ.leastPositiveRealPeriod
    (((Λ.leastPositiveRealPeriod / 2 : ℝ) : ℂ) + (y : ℂ) * I) W.leastPositiveRealPeriod_pos.ne'
    (by simp [hy.ne'])
  have hneg := L.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub (by simp [L]) <| by
    apply Complex.ext
    · simp [L, map_ofNat]
      ring
    · simp [L, map_ofNat]
  rw [← W.ofReal_Δ_eq (hrhomb.trans (PeriodPair.lattice_ofReal ..).symm), ← ofReal_zero,
    real_lt_real] at hneg
  exact hneg.not_gt h

/-- **The period lattice of a real elliptic curve with negative discriminant is rhombic**: with `x`
its least positive real period, there is `y > 0` with `Λ = ℤ x ⊕ ℤ (x / 2 + y i)`. -/
theorem periodLattice_rhombic_of_neg (h : W.Δ < 0) :
    ∃ y : ℝ, 0 < y ∧ (W.map (algebraMap ℝ ℂ)).periodLattice =
      Submodule.span ℤ {((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod : ℂ),
        (((W.map (algebraMap ℝ ℂ)).periodLattice.leastPositiveRealPeriod / 2 : ℝ) : ℂ) +
          (y : ℂ) * I} := by
  set Λ := (W.map (algebraMap ℝ ℂ)).periodLattice
  have hΛ (z : ℂ) (hz : z ∈ Λ) : conj z ∈ Λ := (conj_mem_periodLattice_map_algebraMap_iff W).mpr hz
  obtain ⟨y, hy, hrect | hrhomb⟩ := Submodule.exists_eq_span_rectangular_or_rhombic hΛ
  swap
  · exact ⟨y, hy, hrhomb⟩
  -- A rectangular period lattice would have positive discriminant.
  exfalso
  set L := PeriodPair.ofReal Λ.leastPositiveRealPeriod ((y : ℂ) * I)
    W.leastPositiveRealPeriod_pos.ne' (by simp [hy.ne'])
  have hpos := L.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg (by simp [L]) <| by
    simp [L]
  rw [← W.ofReal_Δ_eq (hrect.trans (PeriodPair.lattice_ofReal ..).symm), zero_lt_real] at hpos
  exact hpos.not_gt h

end WeierstrassCurve
