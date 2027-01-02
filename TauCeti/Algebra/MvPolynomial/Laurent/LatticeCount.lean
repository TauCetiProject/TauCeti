/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Newton.Polytope
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Star
import TauCeti.LinearAlgebra.Basis.IntSpan
import TauCeti.NumberTheory.GeometryOfNumbers.ResidueClassCount

/-!
# Counting the monomials of the Newton filtration

Let `φ` be a Laurent polynomial in finitely many variables `K`, with Newton polytope
`Δ = Δ(φ) ⊆ K → ℝ` (`TauCeti.LaurentRing.newtonPolytope`). The step `F_a` of the Newton
filtration (`TauCeti.LaurentRing.newtonFiltration`) is spanned by the monomials `x^m` whose
exponent lies in the cone over `Δ` with Newton height at most `a`, that is, for `a ≥ 0`, by the
monomials whose exponent lies in the dilate `a • Δ`. This file counts them.

* `F_a` is a free module on these monomials, of finite rank
  (`TauCeti.LaurentRing.finrank_newtonFiltration`): its rank is the number of lattice points in the
  cone over `Δ` of height at most `a`, which for `a ≥ 0` is the number of lattice points of `a • Δ`
  (`TauCeti.LaurentRing.finrank_newtonFiltration_of_nonneg`).
* As only finitely many exponents have height at most `a`, statements about the `F_a` can be
  proved by induction on the Newton height (`TauCeti.LaurentRing.newtonFiltration_induction`).
* The number of lattice points of `a • Δ` is asymptotic to `vol(Δ) a^n`, with `n` the number of
  variables and the volume normalised so that `ℤ^n` has covolume one
  (`TauCeti.LaurentRing.tendsto_card_latticePoint_mem_smul_newtonPolytope_div_pow`). Hence the
  Hilbert function of the Newton filtration has leading coefficient `vol(Δ)`:
  `rank F_a / a^n → vol(Δ)` as `a → ∞`
  (`TauCeti.LaurentRing.tendsto_finrank_newtonFiltration_div_pow`).
* The leading coefficient is positive exactly when `Δ` is full dimensional
  (`TauCeti.LaurentRing.measureReal_newtonPolytope_pos_iff`).

This is the lattice-point count in Kouchnirenko's computation of the dimension of the twisted de
Rham cohomology of a nondegenerate Laurent polynomial: if the graded ring of the Newton filtration
is free over the polynomial ring on the leading forms of `x_1 ∂φ/∂x_1, …, x_n ∂φ/∂x_n`, which have
Newton degree one, then comparing the rank of `F_k` with this asymptotic gives the dimension
`n! vol(Δ)` of the quotient. For `φ = ∑ᵢ (x_i + x_i⁻¹)` the volume of the cross-polytope is
`2^n / n!` (`TauCeti.LaurentRing.measureReal_newtonPolytope_sum_X_add_inv`), so `n! vol(Δ) = 2^n`.

The asymptotic is Mathlib's `tendsto_card_div_pow_atTop_volume'`, applied to the Newton polytope,
which is compact, convex (so its frontier is Lebesgue-null by `Convex.addHaar_frontier`) and
star-convex about the origin, so that its dilates increase (`StarConvex.smul_mono`).

## References

* A. G. Kouchnirenko, *Polyèdres de Newton et nombres de Milnor*, Invent. Math. 32 (1976), §2.
-/

public section

open AddMonoidAlgebra Filter MeasureTheory Module Topology
open scoped Pointwise

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### Lattice points of the dilates of the Newton polytope -/

section Lattice

/-- The lattice points of `K → ℝ` are the `ℤ`-span of the standard basis. -/
theorem range_latticePoint [Finite K] :
    Set.range (latticePoint (K := K)) = Submodule.span ℤ (Set.range (Pi.basisFun ℝ K)) := by
  rw [Pi.coe_span_int_basisFun, ← Finsupp.equivFunOnFinite.surjective.range_comp]
  congr 1
  ext m i
  simp

/-- A bounded set contains only finitely many lattice points. -/
theorem finite_setOf_latticePoint_mem [Finite K] {s : Set (K → ℝ)}
    (hs : Bornology.IsBounded s) : {m : K →₀ ℤ | latticePoint m ∈ s}.Finite :=
  (hs.finite_setOf_intCast_mem.preimage DFunLike.coe_injective.injOn).subset fun m hm => by
    simpa [funext (latticePoint_apply m)] using hm

variable [Semiring R]

/-- Only finitely many exponents lie in the cone over the Newton polytope with Newton height at
most `a`: they are lattice points of the bounded set `a • Δ(φ)`. -/
theorem finite_setOf_mem_hull_newtonPolytope_and_gauge_le [Finite K] (φ : LaurentRing R K)
    (a : ℝ) : {m : K →₀ ℤ | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
      gauge (newtonPolytope φ) (latticePoint m) ≤ a}.Finite :=
  have := Fintype.ofFinite K
  (finite_setOf_latticePoint_mem ((isCompact_newtonPolytope φ).smul a).isBounded).subset
    fun _ hm => ((mem_hull_newtonPolytope_and_gauge_le_iff φ).1 hm).2

/-- **Induction on the Newton height.** For finitely many variables, a property of submodules that
holds for `0`, and holds for `F_b` as soon as it holds for every `F_c` with `c < b`, holds for every
`F_b`. This is well-founded because only finitely many exponents have height at most `b`: `F_b`
equals `F_{b₀}` for the largest height `b₀ ≤ b` of an exponent in the cone, and every `F_c` with
`c < b₀` misses the monomials of height `b₀`. -/
theorem newtonFiltration_induction [Finite K] {φ : LaurentRing R K}
    {P : Submodule R (LaurentRing R K) → Prop} (hbot : P ⊥)
    (hstep : ∀ b, (∀ c < b, P (newtonFiltration φ c)) → P (newtonFiltration φ b)) (b : ℝ) :
    P (newtonFiltration φ b) := by
  set T : ℝ → Set (K →₀ ℤ) := fun b => {m | latticePoint m ∈
    ConvexCone.hull ℝ (newtonPolytope φ) ∧ gauge (newtonPolytope φ) (latticePoint m) ≤ b}
  induction hN : (T b).ncard using Nat.strong_induction_on generalizing b with
  | _ N ih =>
  rcases (T b).eq_empty_or_nonempty with hT | hT
  · -- no exponent has height at most `b`
    suffices h : newtonFiltration φ b = ⊥ by rw [h]; exact hbot
    refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot R).2 ?_
    by_contra hne
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 (mt AddMonoidAlgebra.coeff_eq_zero.1 hne)
    exact (Set.eq_empty_iff_forall_notMem.1 hT) m (mem_newtonFiltration_iff.1 hf m hm)
  · obtain ⟨m₀, hm₀, hmax⟩ := Set.exists_max_image (T b)
      (fun m => gauge (newtonPolytope φ) (latticePoint m))
      (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ b) hT
    have heq : newtonFiltration φ (gauge (newtonPolytope φ) (latticePoint m₀)) =
        newtonFiltration φ b :=
      le_antisymm (newtonFiltration_mono φ hm₀.2) fun f hf => mem_newtonFiltration_iff.2
        fun m hm => ⟨(mem_newtonFiltration_iff.1 hf m hm).1,
          hmax m (mem_newtonFiltration_iff.1 hf m hm)⟩
    rw [← heq]
    refine hstep _ fun c hc => ih _ ?_ c rfl
    -- `m₀` has height at most `b` but not at most `c`
    rw [← hN]
    exact Set.ncard_lt_ncard ⟨fun m hm => ⟨hm.1, hm.2.trans (hc.le.trans hm₀.2)⟩,
      fun h => (not_le.2 hc) (h hm₀).2⟩ (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ b)

/-- For `a ≠ 0`, the lattice points of the dilate `a • s` are in bijection with the points of `s`
on the refined lattice `a⁻¹ ℤ^K`. -/
private theorem card_latticePoint_mem_smul [Finite K] (s : Set (K → ℝ)) {a : ℝ} (ha : a ≠ 0) :
    Nat.card {m : K →₀ ℤ // latticePoint m ∈ a • s} =
      Nat.card ↥(s ∩ a⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ K)) : Set (K → ℝ))) := by
  rw [← Nat.card_image_of_injective (smul_right_injective (K → ℝ) ha), Set.image_smul,
    Set.smul_set_inter₀ ha, smul_inv_smul₀ ha, ← range_latticePoint,
    ← Set.image_preimage_eq_inter_range, Nat.card_image_of_injective latticePoint_injective]
  -- `↥(latticePoint ⁻¹' t)` is by definition the subtype `{m // latticePoint m ∈ t}`
  rfl

end Lattice

/-! ### The volume of the Newton polytope -/

section Volume

variable [Semiring R] [Fintype K]

/-- The volume of the Newton polytope is positive exactly when the polytope is full dimensional. -/
theorem measureReal_newtonPolytope_pos_iff {φ : LaurentRing R K} :
    0 < volume.real (newtonPolytope φ) ↔ affineSpan ℝ (newtonPolytope φ) = ⊤ := by
  rw [measureReal_def, ENNReal.toReal_pos_iff,
    and_iff_left (isCompact_newtonPolytope φ).measure_lt_top]
  exact (convex_newtonPolytope φ).addHaar_pos_iff_affineSpan_eq_top

/-- The number of lattice points of the dilate `a • Δ(φ)` of the Newton polytope is asymptotic to
`vol(Δ(φ)) aⁿ`, with `n` the number of variables and the volume normalised so that `ℤⁿ` has
covolume one. -/
theorem tendsto_card_latticePoint_mem_smul_newtonPolytope_div_pow (φ : LaurentRing R K) :
    Tendsto (fun a : ℝ =>
        (Nat.card {m : K →₀ ℤ // latticePoint m ∈ a • newtonPolytope φ} : ℝ) /
          a ^ Fintype.card K)
      atTop (𝓝 (volume.real (newtonPolytope φ))) := by
  refine (tendsto_card_div_pow_atTop_volume' (newtonPolytope φ)
      (isCompact_newtonPolytope φ).isBounded (isClosed_newtonPolytope φ).measurableSet
      ((convex_newtonPolytope φ).addHaar_frontier volume)
      fun _ _ ha hab => ((convex_newtonPolytope φ).starConvex (zero_mem_newtonPolytope φ)).smul_mono
        ha.le hab).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [card_latticePoint_mem_smul _ ha.ne']

/-- The volume of the cross-polytope `Δ(∑ᵢ (x_i + x_i⁻¹))` is `2ⁿ / n!`, so `n! vol(Δ) = 2ⁿ`. -/
theorem measureReal_newtonPolytope_sum_X_add_inv [Nontrivial R] :
    volume.real (newtonPolytope (∑ i, (X i +
      (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)) : LaurentRing R K)) =
      2 ^ Fintype.card K / (Fintype.card K).factorial := by
  rw [newtonPolytope_sum_X_add_inv, measureReal_def, volume_l1Ball,
    ENNReal.toReal_ofReal (by positivity)]

end Volume

/-! ### The rank of the Newton filtration -/

section Rank

variable [Semiring R]

/-- `F_a` is a free module on the monomials it contains. -/
instance newtonFiltration.free (φ : LaurentRing R K) (a : ℝ) :
    Module.Free R (newtonFiltration φ a) :=
  .of_equiv ((LinearEquiv.ofEq _ _ (newtonFiltration_def φ a)).trans
    (supportedEquivFinsupp (R := R) _)).symm

/-- For finitely many variables, `F_a` is a finitely generated module: it is spanned by the
monomials whose exponents are lattice points of the bounded set `a • Δ(φ)`. -/
instance newtonFiltration.finite [Finite K] (φ : LaurentRing R K) (a : ℝ) :
    Module.Finite R (newtonFiltration φ a) := by
  have := (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ a).to_subtype
  exact .equiv ((LinearEquiv.ofEq _ _ (newtonFiltration_def φ a)).trans
    (supportedEquivFinsupp (R := R) _)).symm

variable [StrongRankCondition R]

section Finite

variable [Finite K]

/-- The rank of `F_a` is the number of lattice points in the cone over the Newton polytope of
Newton height at most `a`. -/
theorem finrank_newtonFiltration (φ : LaurentRing R K) (a : ℝ) :
    finrank R (newtonFiltration φ a) =
      Nat.card {m : K →₀ ℤ // latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
        gauge (newtonPolytope φ) (latticePoint m) ≤ a} := by
  have := (finite_setOf_mem_hull_newtonPolytope_and_gauge_le φ a).fintype
  rw [newtonFiltration_def, (supportedEquivFinsupp (R := R) _).finrank_eq,
    finrank_finsupp_self, Nat.card_eq_fintype_card]
  -- the coercion of the set `{m | p m}` to a type is by definition the subtype `{m // p m}`
  rfl

/-- For `a ≥ 0`, the rank of `F_a` is the number of lattice points of the dilate `a • Δ(φ)`. -/
theorem finrank_newtonFiltration_of_nonneg (φ : LaurentRing R K) {a : ℝ} (ha : 0 ≤ a) :
    finrank R (newtonFiltration φ a) =
      Nat.card {m : K →₀ ℤ // latticePoint m ∈ a • newtonPolytope φ} := by
  rw [finrank_newtonFiltration]
  congr! 3 with m
  rw [mem_hull_newtonPolytope_and_gauge_le_iff, and_iff_right ha]

end Finite

/-- The Hilbert function of the Newton filtration has leading coefficient the volume of the Newton
polytope: `rank F_a / aⁿ → vol(Δ(φ))` as `a → ∞`, with `n` the number of variables and the volume
normalised so that `ℤⁿ` has covolume one. -/
theorem tendsto_finrank_newtonFiltration_div_pow [Fintype K] (φ : LaurentRing R K) :
    Tendsto (fun a : ℝ => (finrank R (newtonFiltration φ a) : ℝ) / a ^ Fintype.card K)
      atTop (𝓝 (volume.real (newtonPolytope φ))) := by
  refine (tendsto_card_latticePoint_mem_smul_newtonPolytope_div_pow φ).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with a ha
  rw [finrank_newtonFiltration_of_nonneg φ ha]

end Rank

end TauCeti.LaurentRing
