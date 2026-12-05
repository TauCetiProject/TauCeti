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

variable {Λ}

/-- The least positive real period is at most every positive real element. -/
theorem leastPositiveRealPeriod_le {x : ℝ} (hx : 0 < x) (hxΛ : (x : ℂ) ∈ Λ) :
    Λ.leastPositiveRealPeriod ≤ x :=
  csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hx, hxΛ⟩

/-- **The least positive real period is attained**: for a discrete `Λ` with a nonzero real element,
it is the least positive real element of `Λ`. -/
theorem isLeast_leastPositiveRealPeriod [DiscreteTopology Λ] (h : ∃ x : ℝ, x ≠ 0 ∧ (x : ℂ) ∈ Λ) :
    IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ Λ} Λ.leastPositiveRealPeriod := by
  -- The real elements of `Λ` form a discrete subgroup `H` of `ℝ`, which embeds continuously and
  -- injectively into the discrete `Λ`.
  set H := Λ.toAddSubgroup.comap ofRealHom.toAddMonoidHom
  have hH (x : ℝ) : x ∈ H ↔ (x : ℂ) ∈ Λ := by simp [H]
  have : DiscreteTopology H := DiscreteTopology.of_continuous_injective
    (f := fun x : H ↦ (⟨x, (hH x).mp x.property⟩ : Λ)) (by fun_prop)
    fun x x' hxx' ↦ Subtype.ext (ofReal_injective (congrArg Subtype.val hxx'))
  obtain ⟨x, hx, hxΛ⟩ := h
  obtain ⟨a, ha⟩ := AddSubgroup.exists_isLeast_pos_of_discreteTopology (H := H) fun hbot ↦
    hx (by simpa [hbot] using (hH x).mpr hxΛ)
  have hset : {x : ℝ | x ∈ H ∧ 0 < x} = {x : ℝ | 0 < x ∧ (x : ℂ) ∈ Λ} := by
    ext x
    simp [hH, and_comm]
  rw [hset] at ha
  rwa [leastPositiveRealPeriod, ha.csInf_eq]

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
  set H := Λ.toAddSubgroup.comap ofRealHom.toAddMonoidHom
  have hH (x : ℝ) : (x : ℂ) ∈ Λ ↔ x ∈ H := by simp [H]
  -- The least positive element of `H` generates it.
  have hl : IsLeast {x : ℝ | x ∈ H ∧ 0 < x} Λ.leastPositiveRealPeriod := by
    convert isLeast_leastPositiveRealPeriod h using 1
    ext x
    simp [hH, and_comm]
  simp_rw [hH, ← AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hl,
    AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]

/-- **A conjugation-stable full lattice has a nonzero real element**: for `z ∈ Λ` the real number
`z + conj z = 2 Re z` lies in `Λ`, and it cannot vanish for every `z` since `Λ` spans `ℂ` over
`ℝ`. -/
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

/-- The discriminant of `L` through the values `e₁ = ℘(ω₁ / 2)`, `e₂ = ℘(ω₂ / 2)` and
`e₃ = ℘((ω₁ + ω₂) / 2)` at the three points of order two. -/
private theorem weierstrassCurve_Δ_eq_halfPeriods :
    L.weierstrassCurve.Δ = 16 * ((℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 2)) *
      (℘[L] (L.ω₁ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2)) *
        (℘[L] (L.ω₂ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2))) ^ 2 := by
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

/-- If complex conjugation maps `ω₁` and `ω₂` into the lattice, it preserves the lattice. -/
private theorem conj_mem_lattice_of_conj_mem (h₁ : conj L.ω₁ ∈ L.lattice)
    (h₂ : conj L.ω₂ ∈ L.lattice) {z : ℂ} (hz : z ∈ L.lattice) : conj z ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  simpa [← zsmul_eq_mul] using add_mem (zsmul_mem h₁ m) (zsmul_mem h₂ n)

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
imaginary, then the values of `℘` at the three points of order two are real, and
`Δ = g₂³ - 27 g₃²` is positive. -/
theorem weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg (h₁ : conj L.ω₁ = L.ω₁)
    (h₂ : conj L.ω₂ = -L.ω₂) : 0 < L.weierstrassCurve.Δ := by
  have hc (z : ℂ) := (L.weierstrassP_conj (fun _ ↦ L.conj_mem_lattice_of_conj_mem
    (by rw [h₁]; exact L.ω₁_mem_lattice) (by rw [h₂]; exact neg_mem L.ω₂_mem_lattice)) z).symm
  have he₁ : conj (℘[L] (L.ω₁ / 2)) = ℘[L] (L.ω₁ / 2) := by
    rw [hc, map_div₀, h₁, map_ofNat]
  have he₂ : conj (℘[L] (L.ω₂ / 2)) = ℘[L] (L.ω₂ / 2) := by
    rw [hc, map_div₀, h₂, map_ofNat, neg_div, weierstrassP_neg]
  have he₃ : conj (℘[L] ((L.ω₁ + L.ω₂) / 2)) = ℘[L] ((L.ω₁ + L.ω₂) / 2) := by
    rw [hc, map_div₀, map_add, h₁, h₂, map_ofNat]
    convert L.weierstrassP_sub_coe ((L.ω₁ + L.ω₂) / 2) ⟨L.ω₂, L.ω₂_mem_lattice⟩ using 2
    ring
  -- `Δ = 16 p²` for a real `p ≠ 0`, so `Δ = 16 p conj p = 16 |p|²`.
  have hΔ := L.weierstrassCurve_Δ_eq_halfPeriods
  set p := (℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 2)) * (℘[L] (L.ω₁ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2)) *
    (℘[L] (L.ω₂ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2))
  have hp : conj p = p := by simp only [p, map_mul, map_sub, he₁, he₂, he₃]
  have hp0 : p ≠ 0 := fun hp0 ↦ L.weierstrassCurve_Δ_ne_zero (by rw [hΔ, hp0]; ring)
  rw [hΔ, sq]
  nth_rw 2 [← hp]
  rw [mul_conj, ← ofReal_ofNat, ← ofReal_mul, zero_lt_real]
  exact mul_pos (by norm_num) (normSq_pos.mpr hp0)

/-- **A rhombic lattice has negative discriminant**: if `ω₁` is real and `conj ω₂ = ω₁ - ω₂`, then
complex conjugation fixes the value of `℘` at `ω₁ / 2` and swaps its values at the two other points
of order two, and `Δ = g₂³ - 27 g₃²` is negative. -/
theorem weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub (h₁ : conj L.ω₁ = L.ω₁)
    (h₂ : conj L.ω₂ = L.ω₁ - L.ω₂) : L.weierstrassCurve.Δ < 0 := by
  have hc (z : ℂ) := (L.weierstrassP_conj (fun _ ↦ L.conj_mem_lattice_of_conj_mem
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
  -- `Δ = 16 p²` for `p ≠ 0` with `conj p = -p`, so `Δ = -16 p conj p = -16 |p|²`.
  have hΔ := L.weierstrassCurve_Δ_eq_halfPeriods
  set p := (℘[L] (L.ω₁ / 2) - ℘[L] (L.ω₂ / 2)) * (℘[L] (L.ω₁ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2)) *
    (℘[L] (L.ω₂ / 2) - ℘[L] ((L.ω₁ + L.ω₂) / 2))
  have hp : -conj p = p := by
    simp only [p, map_mul, map_sub, he₁, he₂, he₃]
    ring
  have hp0 : p ≠ 0 := fun hp0 ↦ L.weierstrassCurve_Δ_ne_zero (by rw [hΔ, hp0]; ring)
  rw [hΔ, sq]
  nth_rw 2 [← hp]
  rw [mul_neg, mul_conj, mul_neg, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_neg, ← ofReal_zero,
    real_lt_real, neg_neg_iff_pos]
  exact mul_pos (by norm_num) (normSq_pos.mpr hp0)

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
      have := congrArg (fun w : Λ ↦ (w : ℂ).im) htt'
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero] at this
      exact Subtype.ext (by linarith)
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
  have hw : ((z - n * z₁).re : ℂ) ∈ Λ := by
    rw [show ((z - n * z₁).re : ℂ) = z - n * z₁ from Complex.ext rfl (by simp [← hn])]
    simpa using sub_mem hz (zsmul_mem hz₁ n)
  obtain ⟨m, hm⟩ := (ofReal_mem_iff_exists_intCast_mul h).mp hw
  refine mem_span_pair.mpr ⟨m, n, ?_⟩
  rw [zsmul_eq_mul, zsmul_eq_mul]
  apply Complex.ext
  · simp only [sub_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero] at hm
    simp only [add_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero]
    linarith
  · simp [← hn]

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
    have := Int.emod_add_mul_ediv k 2
    simp only [z₁, sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
      sub_zero]
    rw [← this] at hk
    push_cast at hk
    linarith
  have hspan := eq_span_leastPositiveRealPeriod hreal hz₁ (hz₁im ▸ him)
  refine ⟨y, hy, ?_⟩
  rcases Int.emod_two_eq_zero_or_one k with h0 | h1
  · left
    convert hspan using 4
    apply Complex.ext <;> simp [hz₁re, hz₁im, h0]
  · right
    convert hspan using 4
    apply Complex.ext <;> simp [hz₁re, hz₁im, h1]

end Submodule

/-! ### The period lattice of an elliptic curve over `ℝ` -/

namespace WeierstrassCurve

variable (W : WeierstrassCurve ℝ) [W.IsElliptic]

/-- The period pair `(x, w)` of a nonzero real number `x` and a non-real `w`. -/
private def realPeriodPair (x : ℝ) (w : ℂ) (hx : x ≠ 0) (hw : w.im ≠ 0) : PeriodPair where
  ω₁ := x
  ω₂ := w
  indep := LinearIndependent.pair_iff.mpr fun s t hst ↦ by
    have him := congrArg im hst
    have hre := congrArg re hst
    simp only [real_smul, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add,
      add_im, zero_im, add_re, mul_re, zero_mul, sub_zero, zero_re] at him hre
    have ht : t = 0 := by simpa [hw] using him
    subst ht
    simpa [hx] using hre

private theorem lattice_realPeriodPair (x : ℝ) (w : ℂ) (hx : x ≠ 0) (hw : w.im ≠ 0) :
    (realPeriodPair x w hx hw).lattice = Submodule.span ℤ {(x : ℂ), w} := by
  rw [PeriodPair.lattice]
  rfl

/-- The discriminant of the curve `W` over `ℂ`, a real number, is that of a period pair spanning its
period lattice. -/
private theorem ofReal_Δ_eq {L : PeriodPair}
    (hL : (W.map (algebraMap ℝ ℂ)).periodLattice = L.lattice) :
    (W.Δ : ℂ) = L.weierstrassCurve.Δ := by
  rw [PeriodPair.weierstrassCurve_Δ, ← Δ_eq_of_periodLattice_eq hL, map_Δ]
  rfl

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
  have hℓ := Submodule.leastPositiveRealPeriod_pos
    (Submodule.exists_ofReal_mem_ne_zero_of_conj_mem hΛ)
  set L := realPeriodPair Λ.leastPositiveRealPeriod
    (((Λ.leastPositiveRealPeriod / 2 : ℝ) : ℂ) + (y : ℂ) * I) hℓ.ne' (by simp [hy.ne'])
  have hneg := L.weierstrassCurve_Δ_neg_of_conj_ω₂_eq_sub (conj_ofReal _) <| by
    apply Complex.ext
    · simp [L, realPeriodPair, map_ofNat]
      ring
    · simp [L, realPeriodPair, map_ofNat]
  rw [← W.ofReal_Δ_eq (hrhomb.trans (lattice_realPeriodPair ..).symm), ← ofReal_zero,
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
  have hℓ := Submodule.leastPositiveRealPeriod_pos
    (Submodule.exists_ofReal_mem_ne_zero_of_conj_mem hΛ)
  set L := realPeriodPair Λ.leastPositiveRealPeriod ((y : ℂ) * I) hℓ.ne' (by simp [hy.ne'])
  have hpos := L.weierstrassCurve_Δ_pos_of_conj_ω₂_eq_neg (conj_ofReal _) <| by
    simp [L, realPeriodPair]
  rw [← W.ofReal_Δ_eq (hrect.trans (lattice_realPeriodPair ..).symm), zero_lt_real] at hpos
  exact hpos.not_gt h

end WeierstrassCurve
