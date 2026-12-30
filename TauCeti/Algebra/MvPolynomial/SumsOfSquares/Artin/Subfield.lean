/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.FieldTheory.RealClosure.OrderExtension
import Mathlib.Algebra.Order.CompleteField
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.MvPolynomial
public import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Artin.Basic
import TauCeti.Algebra.Ring.Semireal
import TauCeti.Data.Rat.SumSquares
import TauCeti.FieldTheory.RealClosure.Basic

/-!
# Artin's theorem with coefficients in a subfield

Let `K` be an ordered subfield of an ordered real closed field `R`, and let `f` be a polynomial over
`K`. Then `f` is nonnegative at every point with coordinates in `R` exactly when
`f = ∑ cᵢ rᵢ²` with positive `cᵢ` in `K` and rational functions `rᵢ` over `K`. The weights `cᵢ`
cannot be left out: in `ℚ(√2)` the constant `√2` is positive and is not a sum of squares of rational
functions.

If `K` is Archimedean, it suffices that `f` is nonnegative at the points with coordinates in `K`.
Over `ℚ` the weights are sums of squares, so a polynomial over `ℚ` is a sum of squares of rational
functions exactly when it is nonnegative at every rational point.

The sums `∑ cᵢ rᵢ²` form the cone `TauCeti.RealClosure.extensionCone` of the inclusion of `K` in the
field of rational functions. If `f` does not lie in this cone, then some ordering of the field of
rational functions contains the cone and makes `f` negative. This ordering extends that of `K`, and
the variables are a point at which `f` is negative. By transfer over the common ordered subfield `K`
(`StrictMono.exists_sign_eval_map`), `f` is negative at a point with coordinates in `R`.

## Main results

* `StrictMono.algebraMap_mem_extensionCone_iff_forall_eval₂_nonneg`: Artin's theorem for
  an ordered field `K` with an order embedding in an ordered real closed field.
* `TauCeti.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg`: the sum `∑ cᵢ rᵢ²` written out.
* `TauCeti.MvPolynomial.algebraMap_mem_extensionCone_iff_forall_eval_nonneg`,
  `TauCeti.MvPolynomial.exists_sum_pos_mul_sq_of_nonneg_of_archimedean`: the case of an Archimedean
  ordered field.
* `TauCeti.MvPolynomial.isSumSq_algebraMap_rat_iff`: the case of the rational numbers.

The one-sided forms `algebraMap_mem_extensionCone_of_forall_eval₂_nonneg` and
`algebraMap_mem_extensionCone_of_forall_eval_nonneg` hold in every field that is an algebra over the
polynomials, and `eval₂_nonneg_of_algebraMap_mem_extensionCone` for every ordered field `R`.

## References

* J. Bochnak, M. Coste and M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, Theorem 6.1.3 and
  Corollary 6.1.6, p. 104.

The statements are adapted from B. Braams, `lean-POLY`, <https://github.com/bjbraams/lean-POLY>,
`POLY/Positivity/Artin.lean`.
-/

public section

namespace TauCeti.MvPolynomial

open _root_.MvPolynomial RealClosure

section OrderedField

variable {σ K R F : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f : MvPolynomial σ K} {i : K →+* R}

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K] [CommSemiring F] [Algebra (MvPolynomial σ K) F]
  [IsFractionRing (MvPolynomial σ K) F]

private theorem mem_extensionCone_of_fractionRing
    (h : algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).comp C)) :
    algebraMap (MvPolynomial σ K) F f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) := by
  let e := IsLocalization.algEquiv (nonZeroDivisors (MvPolynomial σ K))
    (FractionRing (MvPolynomial σ K)) F
  have he : e.toRingHom.comp ((algebraMap (MvPolynomial σ K) _).comp C) =
      (algebraMap (MvPolynomial σ K) F).comp C := by
    ext a
    exact e.commutes (C a)
  rw [← he, ← e.commutes f]
  exact extensionCone.map_mem_comp _ e.toRingHom h

/-- Let `i` be a monotone ring hom from a partially ordered field `K` to an ordered field `R`. If
a polynomial over `K` is a finite sum of squares of rational functions with nonnegative weights
from `K`, then it is nonnegative at every point with coordinates in `R`. -/
theorem _root_.Monotone.eval₂_nonneg_of_algebraMap_mem_extensionCone
    (hi : Monotone i) (hf : algebraMap (MvPolynomial σ K) F f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) F).comp C)) (x : σ → R) :
    0 ≤ eval₂ i x f := by
  -- Pass to the rational functions over a real closure `S` of `R`, where the weights are squares.
  obtain ⟨S, _, _, _, _, g, hg, -⟩ := RealClosure.exists_realClosure R
  let k : K →+* S := g.comp i
  have hk : Monotone k := hg.monotone.comp hi
  let E := FractionRing (MvPolynomial σ S)
  let ψ : F →+* E := IsLocalization.map E (MvPolynomial.map (σ := σ) k)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (map_injective k k.injective))
  have hψ (p : MvPolynomial σ K) :
      ψ (algebraMap _ F p) = algebraMap (MvPolynomial σ S) E (p.map k) :=
    IsLocalization.map_eq _ p
  have hcone : ψ.comp ((algebraMap (MvPolynomial σ K) F).comp C) =
      ((algebraMap (MvPolynomial σ S) E).comp C).comp k := by
    ext a
    simp only [RingHom.comp_apply, hψ, map_C]
  have hs := extensionCone.map_mem_comp _ ψ hf
  rw [hcone] at hs
  have hsum : IsSumSq (ψ (algebraMap _ F f)) := by
    refine RingHom.isSumSq_of_mem_extensionCone _ (fun a ha ↦ ?_) hs
    have hka : IsSquare (k a) := .of_nonneg (by simpa only [map_zero] using hk ha)
    exact hka.isSumSq.map ((algebraMap (MvPolynomial σ S) E).comp C)
  rw [hψ] at hsum
  have h := hsum.eval_nonneg_of_algebraMap (g ∘ x)
  rw [eval_map, ← eval₂_comp_left, ← map_zero g] at h
  exact hg.le_iff_le.1 h

end PartialOrder

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Artin's theorem with coefficients in a subfield** (Bochnak–Coste–Roy, Theorem 6.1.3): let `K`
be an ordered field with an order embedding `i` in an ordered real closed field `R`. A polynomial
over `K` is a finite sum of squares of rational functions over `K` with nonnegative weights from `K`
exactly when it is nonnegative at every point with coordinates in `R`. -/
theorem _root_.StrictMono.algebraMap_mem_extensionCone_iff_forall_eval₂_nonneg [IsRealClosed R]
    [CommSemiring F] [Algebra (MvPolynomial σ K) F]
    [IsFractionRing (MvPolynomial σ K) F] (hi : StrictMono i) :
    algebraMap (MvPolynomial σ K) F f ∈
        extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) ↔
      ∀ x : σ → R, 0 ≤ eval₂ i x f :=
  ⟨hi.monotone.eval₂_nonneg_of_algebraMap_mem_extensionCone,
    fun h ↦ mem_extensionCone_of_fractionRing
      (hi.algebraMap_mem_extensionCone_of_forall_eval₂_nonneg h)⟩

variable (F) [Field F] [Algebra (MvPolynomial σ K) F]

/-- **Artin's theorem with coefficients in a subfield**, with the sum written out: if a polynomial
`f` over an ordered field `K` is nonnegative at every point with coordinates in an ordered real
closed field `R` that contains `K` as an ordered subfield, then its image in any field `F` that
is an algebra over the polynomials, such as the rational function field, is a sum `∑ cᵢ rᵢ²` with
positive `cᵢ` in `K` and `rᵢ` in `F`. -/
theorem exists_sum_pos_mul_sq_of_nonneg [IsRealClosed R] (hi : StrictMono i)
    (hf : ∀ x : σ → R, 0 ≤ eval₂ i x f) :
    ∃ (n : ℕ) (c : Fin n → K) (r : Fin n → F), (∀ k, 0 < c k) ∧
      algebraMap (MvPolynomial σ K) F f =
        ∑ k, algebraMap (MvPolynomial σ K) F (C (c k)) * r k ^ 2 :=
  mem_extensionCone_iff_exists_sum.1 (hi.algebraMap_mem_extensionCone_of_forall_eval₂_nonneg hf)

variable {F} [Archimedean K]

/-- Let `K` be an Archimedean ordered field and let `F` be a field that is an algebra over the
polynomials over `K`. If a polynomial over `K` is nonnegative at every point with coordinates in
`K`, then its image in `F` is a finite sum of squares with nonnegative weights from `K`. -/
theorem algebraMap_mem_extensionCone_of_forall_eval_nonneg (hf : ∀ x : σ → K, 0 ≤ eval x f) :
    algebraMap (MvPolynomial σ K) F f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) := by
  -- `K` embeds in `ℝ` with dense image, so `f` is nonnegative at every real point.
  let j : K →+*o ℝ := ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ
  have hj : StrictMono (j : K →+* ℝ) := j.monotone'.strictMono_of_injective (RingHom.injective _)
  have hd : DenseRange (j : K →+* ℝ) := Rat.denseRange_cast.mono <|
    Set.range_subset_iff.2 fun q : ℚ ↦ ⟨(q : K), map_ratCast (j : K →+* ℝ) q⟩
  refine hj.algebraMap_mem_extensionCone_of_forall_eval₂_nonneg fun x ↦ ?_
  rw [← eval_map]
  refine (DenseRange.piMap fun _ : σ ↦ hd).induction_on (p := fun x ↦ 0 ≤ eval x (f.map _)) x
    (isClosed_le continuous_const (continuous_eval _)) fun y ↦ ?_
  have h := hj.monotone (hf y)
  rw [map_zero, eval₂_comp, ← eval_map] at h
  exact h

/-- **Artin's theorem over an Archimedean ordered field** (Bochnak–Coste–Roy, Corollary 6.1.6, for
subfields of `ℝ`): a polynomial over `K` is a finite sum of squares of rational functions over `K`
with nonnegative weights from `K` exactly when it is nonnegative at every point with coordinates in
`K`. -/
theorem algebraMap_mem_extensionCone_iff_forall_eval_nonneg {E : Type*} [CommSemiring E]
    [Algebra (MvPolynomial σ K) E] [IsFractionRing (MvPolynomial σ K) E] :
    algebraMap (MvPolynomial σ K) E f ∈
        extensionCone ((algebraMap (MvPolynomial σ K) E).comp C) ↔
      ∀ x : σ → K, 0 ≤ eval x f :=
  ⟨fun h x ↦ by simpa only [eval₂_id] using
    Monotone.eval₂_nonneg_of_algebraMap_mem_extensionCone (i := RingHom.id K) monotone_id h x,
    fun h ↦ mem_extensionCone_of_fractionRing
      (algebraMap_mem_extensionCone_of_forall_eval_nonneg h)⟩

variable (F) in
/-- **Artin's theorem over an Archimedean ordered field**, with the sum written out: a polynomial
over `K` nonnegative on all `K`-points has image `∑ cᵢ rᵢ²` in any field `F` that is an algebra
over the polynomials, such as the rational function field. Here `cᵢ` is positive in `K` and
`rᵢ` belongs to `F`. -/
theorem exists_sum_pos_mul_sq_of_nonneg_of_archimedean (hf : ∀ x : σ → K, 0 ≤ eval x f) :
    ∃ (n : ℕ) (c : Fin n → K) (r : Fin n → F), (∀ k, 0 < c k) ∧
      algebraMap (MvPolynomial σ K) F f =
        ∑ k, algebraMap (MvPolynomial σ K) F (C (c k)) * r k ^ 2 :=
  mem_extensionCone_iff_exists_sum.1 (algebraMap_mem_extensionCone_of_forall_eval_nonneg hf)

end OrderedField

/-- **Artin's theorem over the rational numbers**: a polynomial over `ℚ` is a sum of squares of
rational functions over `ℚ` exactly when it is nonnegative at every rational point. -/
theorem isSumSq_algebraMap_rat_iff {σ F : Type*} [CommSemiring F] [Algebra (MvPolynomial σ ℚ) F]
    [IsFractionRing (MvPolynomial σ ℚ) F] {f : MvPolynomial σ ℚ} :
    IsSumSq (algebraMap (MvPolynomial σ ℚ) F f) ↔ ∀ x : σ → ℚ, 0 ≤ eval x f :=
  ⟨IsSumSq.eval_nonneg_of_algebraMap, fun hf ↦ RingHom.isSumSq_of_mem_extensionCone _
    (fun _ ha ↦ (Rat.isSumSq_iff_nonneg.2 ha).map _)
    (algebraMap_mem_extensionCone_iff_forall_eval_nonneg.2 hf)⟩

end TauCeti.MvPolynomial
