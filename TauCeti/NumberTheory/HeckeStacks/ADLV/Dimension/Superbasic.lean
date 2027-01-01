/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeStacks.ADLV.Dimension.Basic
import TauCeti.Algebra.BigOperators.Fin.IncreasingPairs
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Affine
import TauCeti.NumberTheory.HeckeStacks.ADLV.Chart.Morphism
import TauCeti.NumberTheory.NumericalSemigroup.ChartIndices
import TauCeti.NumberTheory.NumericalSemigroup.DimensionBound

/-!
# The dimension formula for superbasic affine Deligne–Lusztig varieties of `GL_h`

Let `k` be a field of characteristic `p`, let `m` be coprime to `h`, and let `b` be the superbasic
element of slope `m / h` in `GL_h(W(k)[1/p])`, with `b e_i = e_{i+m}` and `e_{i+h} = p e_i`. This
file computes the dimension of the affine Deligne–Lusztig variety `X_μ(b)`, for every cocharacter
`μ` of `GL_h`. It is empty unless `∑ᵢ μᵢ = m`, and then

`dim X_μ(b) = ⟨ρ, μ - ν⟩ - (h - 1) / 2`,

where `μ` is dominant and `ν = (m / h, …, m / h)` is the Newton point of `b`. In the increasing
convention of Viehmann `ρ = ((1 - h) / 2, (3 - h) / 2, …, (h - 1) / 2)`. For an arbitrary `μ` the
number `2 ⟨ρ, μ⟩` of the dominant rearrangement of `μ` is the sum of the positive differences
`max (μⱼ - μᵢ) 0` over all pairs `(i, j)`, so no order on the entries of `μ` has to be chosen. For
instance, `h = 2`, `m = 1` and `μ = (0, 1)` give the dimension `0`, and `μ = (-1, 2)` gives `1`.

The locus `X_μ(b)` is the disjoint union of its determinant components, the loci of lattices of
degree `d`, and the formula holds for each of them. It also holds for `X_{≤μ}(b)`.

For `μ` with nonnegative entries, each determinant component is stratified by the finitely many
extended semi-modules `E` for `μ`. The chart of the stratum of `E` is bijective on points over
perfect fields, and its domain is a nonempty open subset of the affine space with coordinates
indexed by the chart indices of `E`, so the stratum has the number of chart indices as its
dimension. Viehmann's combinatorial theorem gives the largest number of chart indices. The general
case follows by the central shift `(m, μ) ↦ (m + n h, μ + (n, …, n))`.

## Main results

* `TauCeti.ADLV.dimension_superbasicStratum`: the dimension of the stratum of an extended
  semi-module is its number of chart indices.
* `TauCeti.ADLV.exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq`: the dimension
  formula for `X_μ(b)`, with the sum of the positive differences of the entries of `μ`;
  `TauCeti.ADLV.exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq_of_monotone` is the
  formula with `⟨ρ, μ - ν⟩`, for increasing `μ`.
* `TauCeti.ADLV.dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot_iff`: the dimension is
  `⊥`, that is, `X_μ(b)` has no points over perfect fields, exactly when `∑ᵢ μᵢ ≠ m`; the
  emptiness `TauCeti.ADLV.dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot` holds for
  any `m`.
* `TauCeti.ADLV.dimension_wittSphericalLocus_wittSuperbasicElement_inf_degree`: all determinant
  components of `X_μ(b)` have the dimension of `X_μ(b)`.
* `TauCeti.ADLV.dimension_wittBoundedSphericalLocus_wittSuperbasicElement`: `X_{≤μ}(b)` and
  `X_μ(b)` have the same dimension.

## References

* [Vie06] E. Viehmann, *The dimension of some affine Deligne–Lusztig varieties*,
  Ann. Sci. École Norm. Sup. (4) 39 (2006), 513–526, Theorem 4.3, Proposition 5.2 and Theorem 5.3.
* [Zhu17] X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*,
  Ann. of Math. 185 (2017), 403–492, Proposition 3.3.
-/

public section

open CategoryTheory Matrix TauCeti.FunctorOfPoints.Perfect TauCeti.CommAlgCat

namespace TauCeti.ADLV

open AffineGrassmannian ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {k : Type u} {m h r : ℕ} [NeZero h]

local notation "𝕎" => WittVector p

/-! ### Determinant components -/

/-- By a central shift, every locus `X_μ(b)` for the superbasic element of slope `m / h` is the
locus `X_ν(b')` for a tuple `ν = μ + (n, …, n)` of natural numbers and the superbasic element `b'`
of slope `(m + n h) / h`. -/
private theorem exists_wittSphericalLocus_eq_natCast [CommRing k] (μ : Fin h → ℤ) :
    ∃ (n : ℕ) (ν : Fin h → ℕ), (∀ i, (ν i : ℤ) = μ i + n) ∧
      wittSphericalLocus.{w, u} r (wittSuperbasicElement p h m k) μ =
        wittSphericalLocus r (wittSuperbasicElement p h (m + n * h) k) (fun i ↦ (ν i : ℤ)) := by
  obtain ⟨n, hn⟩ := Finite.bddAbove_range fun i ↦ (-μ i).toNat
  replace hn (i : Fin h) : 0 ≤ μ i + n := by
    have := hn ⟨i, rfl⟩
    lia
  refine ⟨n, fun i ↦ (μ i + n).toNat, fun i ↦ Int.toNat_of_nonneg (hn i), ?_⟩
  simp only [Int.toNat_of_nonneg (hn _)]
  exact (wittSphericalLocus_wittSuperbasicElement_add_mul n).symm

/-- **All determinant components have the same dimension.** For the superbasic element `b` of slope
`m / h` and every degree `d`, the lattices of degree `d` in `X_μ(b)` form a locus of the dimension
of `X_μ(b)`. -/
theorem dimension_wittSphericalLocus_wittSuperbasicElement_inf_degree [Field k] (μ : Fin h → ℤ)
    (d : ℤ) :
    dimension (wittSphericalLocus.{w, u} r (wittSuperbasicElement p h m k) μ ⊓
        perfectAlgebraWittDegreeSubfunctor p h k d).toFunctor =
      dimension (wittSphericalLocus.{w, u} r (wittSuperbasicElement p h m k) μ).toFunctor := by
  obtain ⟨n, ν, -, h⟩ := exists_wittSphericalLocus_eq_natCast.{w, u} (p := p) (k := k) (r := r)
    (m := m) μ
  rw [h, dimension_wittSphericalLocus_wittSuperbasicElement d]
  refine dimension_toFunctor_eq_iSup (fun E ↦ isFieldwiseEmbedding_superbasicStratum_ι d E)
    (fun E ↦ le_inf superbasicStratum_le_wittSphericalLocus fun S Λ hΛ ↦
      mem_perfectAlgebraWittDegreeSubfunctor.2 fun K _ _ _ φ ↦
        (mem_superbasicStratum.1 hΛ φ).degree_eq) fun K hK Λ hΛ ↦ ?_
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  obtain ⟨E, hE⟩ := exists_mem_superbasicStratum_degree hΛ.1
  rw [mem_perfectAlgebraWittDegreeSubfunctor_field_iff.1 hΛ.2] at hE
  exact Set.mem_iUnion.2 ⟨E, hE⟩

/-! ### The dimension formula -/

variable [Field k] [CharP k p]

/-- **The dimension of the stratum of an extended semi-module** ([Vie06, Theorem 4.3]): for `m`
coprime to `h`, the stratum of `E` in `X_μ(b)` has the number of chart indices of `E` as its
dimension, in every degree `d`. -/
theorem dimension_superbasicStratum (hmh : m.Coprime h) {μ : Fin h → ℕ} (d : ℤ)
    (E : ExtendedSemiModule m h μ) :
    dimension (superbasicStratum.{u, u} (p := p) r d E k).toFunctor = E.chartIndices.ncard := by
  have hf (K : PerfectFpAlgCat.{u} p k) (hK : IsField K.obj) :
      Function.Bijective ((E.superbasicStratumChart k hmh r).app K) := by
    obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
    exact ExtendedSemiModule.bijective_superbasicStratumChart_app _
  -- The domain of the chart is a nonempty open subset of the affine space.
  have hk := isDomain_perfection_obj (p := p) (A := .of k k) (by simp [Ideal.isPrime_bot])
  rw [dimension_superbasicStratum_eq d 0, ← dimension_eq_of_bijective _ hf,
    dimension_toFunctor_eq_card_of_exists_ideal
      ExtendedSemiModule.exists_ideal_map_mem_superbasicChartDomain_iff
      ⟨_, hk.toNontrivial, ExtendedSemiModule.nonempty_superbasicChartDomain_obj _⟩]
  exact congrArg _ (E.finite_chartIndices hmh).cast_ncard_eq.symm

/-- The dimension formula for increasing tuples of natural numbers. -/
private theorem exists_dimension_eq_of_monotone (hmh : m.Coprime h) {μ : Fin h → ℕ}
    (hμ : Monotone μ) (hsum : ∑ i, μ i = m) :
    ∃ d : ℕ, dimension (wittSphericalLocus.{u, u} r (wittSuperbasicElement p h m k)
        (fun i ↦ (μ i : ℤ))).toFunctor = d ∧
      2 * (d : ℤ) = ∑ i : Fin h, (2 * (i : ℤ) + 1 - h) * (μ i : ℤ) - ((h : ℤ) - 1) := by
  obtain ⟨E, -, -, hE⟩ := ExtendedSemiModule.exists_isCyclic_chartIndices_eq hmh hμ hsum
  refine ⟨E.chartIndices.ncard, ?_, hE⟩
  rw [dimension_wittSphericalLocus_wittSuperbasicElement 0]
  simp only [dimension_superbasicStratum hmh]
  refine le_antisymm (iSup_le fun E' ↦ ?_)
    (le_iSup (fun E : ExtendedSemiModule m h μ ↦ (E.chartIndices.ncard : WithBot ℕ∞)) E)
  have := (E'.chartIndices_bound hmh hμ).2
  exact_mod_cast (by omega : E'.chartIndices.ncard ≤ E.chartIndices.ncard)

/-- **The dimension formula for the superbasic locus** ([Vie06, Proposition 5.2 and Theorem 5.3]).
Let `m` be coprime to `h` and let `b` be the superbasic element of slope `m / h`. If `∑ i, μ i = m`,
then `dim X_μ(b)` is the natural number `d` such that `2 d + (h - 1)` is the sum of the positive
differences `max (μ j - μ i) 0` over all pairs `(i, j)`. By
`TauCeti.ADLV.dimension_wittSphericalLocus_wittSuperbasicElement_inf_degree` this is also the
dimension of each determinant component. -/
theorem exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq (hmh : m.Coprime h)
    {μ : Fin h → ℤ} (hμ : ∑ i, μ i = m) :
    ∃ d : ℕ, dimension (wittSphericalLocus.{u, u} r (wittSuperbasicElement p h m k) μ).toFunctor =
        d ∧ 2 * (d : ℤ) + (h - 1) = ∑ i, ∑ j, max (μ j - μ i) 0 := by
  let σ := Tuple.sort μ
  obtain ⟨n, ν, hν, hX⟩ := exists_wittSphericalLocus_eq_natCast.{u, u} (p := p) (k := k) (r := r)
    (m := m) (μ ∘ σ)
  have hmono : Monotone ν := fun i j hij ↦ by
    have := Tuple.monotone_sort μ hij
    zify
    simpa only [hν, add_le_add_iff_right]
  have hsum : ∑ i, ν i = m + n * h := by
    zify
    simp only [hν, Finset.sum_add_distrib, Function.comp_apply, Equiv.sum_comp σ, hμ]
    simp [mul_comm]
  obtain ⟨d, hd, hd'⟩ := exists_dimension_eq_of_monotone (k := k) (p := p) (r := r)
    ((Nat.coprime_add_mul_right_left m h n).2 hmh) hmono hsum
  refine ⟨d, by rw [← hd, ← hX, wittSphericalLocus_comp_perm], ?_⟩
  have hν' := Fin.sum_sum_max_sub_of_monotone
    (Nat.mono_cast.comp hmono : Monotone fun i ↦ (ν i : ℤ))
  simp only [Function.comp_apply, hν, add_sub_add_right_eq_sub, smul_eq_mul] at hν' hd'
  rw [hd', ← hν', sub_add_cancel, Equiv.sum_comp σ fun i ↦ ∑ j, max (μ (σ j) - μ i) 0]
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ fun j ↦ max (μ j - μ i) 0

omit [CharP k p] in
/-- **Emptiness of the superbasic locus.** Let `b` be the superbasic element of slope `m / h`, for
any `m`. If `∑ i, μ i ≠ m`, then `X_μ(b)` has no points over perfect fields, so its dimension is
`⊥`. -/
theorem dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot {μ : Fin h → ℤ}
    (hμ : ∑ i, μ i ≠ m) :
    dimension (wittSphericalLocus.{w, u} r (wittSuperbasicElement p h m k) μ).toFunctor = ⊥ := by
  refine dimension_eq_bot_iff.2 fun K hK ↦ ⟨fun Λ ↦ hμ ?_⟩
  obtain ⟨K, _, _, _, _, _, rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  exact sum_eq_of_mem_wittBoundedSphericalLocus_wittSuperbasicElement
    (wittSphericalLocus_le_wittBoundedSphericalLocus _ Λ.property)

/-- **Nonemptiness of the superbasic locus.** Let `m` be coprime to `h` and let `b` be the
superbasic element of slope `m / h`. The dimension of `X_μ(b)` is `⊥`, that is, `X_μ(b)` has no
points over perfect fields, exactly when `∑ i, μ i ≠ m`. -/
theorem dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot_iff (hmh : m.Coprime h)
    {μ : Fin h → ℤ} :
    dimension (wittSphericalLocus.{u, u} r (wittSuperbasicElement p h m k) μ).toFunctor = ⊥ ↔
      ∑ i, μ i ≠ m := by
  refine ⟨fun h₀ hμ ↦ ?_, dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot⟩
  obtain ⟨d, hd, -⟩ := exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq (k := k)
    (p := p) (r := r) hmh hμ
  exact WithBot.coe_ne_bot (hd.symm.trans h₀)

/-- **The dimension formula for increasing tuples.** Let `m` be coprime to `h` and let `b` be the
superbasic element of slope `m / h`. If `μ` is increasing with `∑ i, μ i = m`, then
`dim X_μ(b) = ⟨ρ, μ - ν⟩ - (h - 1) / 2`, for `ρ = ((1 - h) / 2, …, (h - 1) / 2)` and the Newton
point `ν = (m / h, …, m / h)` of `b`. -/
theorem exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq_of_monotone
    (hmh : m.Coprime h) {μ : Fin h → ℤ} (hmono : Monotone μ) (hμ : ∑ i, μ i = m) :
    ∃ d : ℕ, dimension (wittSphericalLocus.{u, u} r (wittSuperbasicElement p h m k) μ).toFunctor =
        d ∧ (d : ℚ) = ∑ i : Fin h, (2 * (i : ℚ) + 1 - h) / 2 * (μ i - m / h) - (h - 1) / 2 := by
  obtain ⟨d, hd, hd'⟩ := exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq (k := k)
    (p := p) (r := r) hmh hμ
  refine ⟨d, hd, ?_⟩
  have hρ : ∑ i : Fin h, (2 * (i : ℚ) + 1 - h) = 0 := by
    simpa using (Fin.sum_sum_ite_lt_sub fun _ : Fin h ↦ (1 : ℚ)).symm
  have hsum : ∑ i : Fin h, (2 * (i : ℚ) + 1 - h) / 2 * (μ i - m / h) =
      (∑ i : Fin h, (2 * (i : ℚ) + 1 - h) * μ i) / 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, div_mul_eq_mul_div, ← Finset.sum_div,
      ← Finset.sum_mul, hρ, zero_mul, zero_div, sub_zero]
  rw [Fin.sum_sum_max_sub_of_monotone hmono] at hd'
  simp only [smul_eq_mul] at hd'
  have := congrArg (Int.cast : ℤ → ℚ) hd'
  push_cast at this
  rw [hsum, ← this]
  ring

omit [CharP k p] in
/-- **The bounded superbasic locus.** For `m` coprime to `h` and the superbasic element `b` of slope
`m / h`, the closed locus `X_{≤μ}(b)` has the dimension of `X_μ(b)`. Both are `⊥` if
`∑ i, μ i ≠ m`. -/
theorem dimension_wittBoundedSphericalLocus_wittSuperbasicElement (hmh : m.Coprime h)
    (μ : Fin h → ℤ) :
    dimension (wittBoundedSphericalLocus.{u, u} r (wittSuperbasicElement p h m k) μ).toFunctor =
      dimension (wittSphericalLocus.{u, u} r (wittSuperbasicElement p h m k) μ).toFunctor := by
  refine le_antisymm (dimension_le_iff.2 fun x ↦ ?_) dimension_wittSphericalLocus_le
  have : CharP k p := x.charP
  refine (trdeg_le_dimension x).trans ?_
  rw [dimension_wittBoundedSphericalLocus_eq_iSup]
  refine iSup_le fun ⟨ν, hν⟩ ↦ ?_
  by_cases hμ : ∑ i, μ i = m
  · have key (ν : Fin h → ℤ) := exists_dimension_wittSphericalLocus_wittSuperbasicElement_eq
      (k := k) (p := p) (r := r) hmh (μ := ν)
    obtain ⟨d, hd, hd'⟩ := key μ hμ
    obtain ⟨e, he, he'⟩ := key ν (hν.sum.trans hμ)
    rw [hd, he]
    have := hν.sum_sum_max_sub_le
    exact_mod_cast (by lia : e ≤ d)
  · rw [(dimension_wittSphericalLocus_wittSuperbasicElement_eq_bot_iff hmh).2 (hν.sum.trans_ne hμ)]
    exact bot_le

end TauCeti.ADLV
