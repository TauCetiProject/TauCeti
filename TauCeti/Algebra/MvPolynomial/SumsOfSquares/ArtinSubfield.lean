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
import TauCeti.Algebra.MvPolynomial.SumsOfSquares.Artin
import TauCeti.Algebra.Order.Ring.Ordering.Space
import TauCeti.Algebra.Ring.PythagorasNumber.Rat
import TauCeti.Algebra.Ring.Semireal
import TauCeti.FieldTheory.RealClosure.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Uniform.Transfer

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
(`TauCeti.exists_sign_eval_map_of_strictMono`), `f` is negative at a point with coordinates in `R`.

## Main results

* `TauCeti.MvPolynomial.algebraMap_mem_extensionCone_iff_forall_eval₂_nonneg`: Artin's theorem for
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

variable {σ K R F : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Field F] [Algebra (MvPolynomial σ K) F]
  {f : MvPolynomial σ K} {i : K →+* R}

/-- Let `K` be an ordered field with an order embedding `i` in an ordered real closed field `R`, and
let `F` be a field that is an algebra over the polynomials over `K`, for instance the field of
rational functions. If a polynomial over `K` is nonnegative at every point with coordinates in `R`,
then its image in `F` is a finite sum of squares with nonnegative weights from `K`. -/
theorem algebraMap_mem_extensionCone_of_forall_eval₂_nonneg [IsRealClosed R] (hi : StrictMono i)
    (hf : ∀ x : σ → R, 0 ≤ eval₂ i x f) :
    algebraMap (MvPolynomial σ K) F f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) := by
  let φ : K →+* F := (algebraMap (MvPolynomial σ K) F).comp C
  have : NeZero (2 : F) := NeZero.nat_of_injective (n := 2) φ.injective
  refine (OrderingSpace.mem_iff_forall_mem_cone (extensionCone.sumSq_le φ)).2 fun P hP ↦ ?_
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hφ : StrictMono φ :=
    extensionCone.strictMono φ fun x hx ↦ P.linearOrder_nonneg_iff.2 (hP hx)
  rw [← P.linearOrder_nonneg_iff]
  by_contra! h
  -- The images of the variables form a point at which `f` takes the value `algebraMap _ F f`.
  have hgen : eval (algebraMap (MvPolynomial σ K) F ∘ X) (f.map φ) = algebraMap _ F f := by
    simp only [φ, eval_map, RingHom.eval₂_comp_C_comp_X]
  obtain ⟨x, hx⟩ := exists_sign_eval_map_of_strictMono hi hφ (fun _ : Unit ↦ f) (· () = -1)
    ⟨_, sign_eq_neg_one_iff.2 (hgen.trans_lt h)⟩
  exact (hf x).not_gt (eval_map i x f ▸ sign_eq_neg_one_iff.1 hx)

/-- Let `i` be a monotone homomorphism from an ordered field `K` to an ordered field `R`. If a
polynomial over `K` is a finite sum of squares of rational functions with nonnegative weights from
`K`, then it is nonnegative at every point with coordinates in `R`. -/
theorem eval₂_nonneg_of_algebraMap_mem_extensionCone [IsFractionRing (MvPolynomial σ K) F]
    (hi : Monotone i) (hf : algebraMap (MvPolynomial σ K) F f ∈
      extensionCone ((algebraMap (MvPolynomial σ K) F).comp C)) (x : σ → R) :
    0 ≤ eval₂ i x f := by
  -- Pass to the rational functions over a real closure `S` of `R`, where the weights are squares.
  obtain ⟨S, _, _, _, _, g, hg, -⟩ := RealClosure.exists_realClosure R
  let k : K →+* S := g.comp i
  have hk : Monotone k := hg.monotone.comp hi
  let E := FractionRing (MvPolynomial σ S)
  let ψ : F →+* E := IsFractionRing.map (map_injective (σ := σ) k k.injective)
  have hψ (p : MvPolynomial σ K) :
      ψ (algebraMap _ F p) = algebraMap (MvPolynomial σ S) E (p.map k) :=
    IsLocalization.map_eq _ p
  have hcone : ψ.comp ((algebraMap (MvPolynomial σ K) F).comp C) =
      ((algebraMap (MvPolynomial σ S) E).comp C).comp k := by
    ext a
    simp only [RingHom.comp_apply, hψ, map_C]
  have hs := extensionCone.map_mem_comp _ ψ hf
  rw [hcone] at hs
  have hsum : IsSumSq (ψ (algebraMap _ F f)) := extensionCone.isSumSq _ (fun a ha ↦ by
    have hka : IsSquare (k a) := .of_nonneg (by simpa only [map_zero] using hk ha)
    exact hka.isSumSq.map ((algebraMap (MvPolynomial σ S) E).comp C)) hs
  rw [hψ] at hsum
  have h := hsum.eval_nonneg_of_algebraMap (g ∘ x)
  rw [eval_map, ← eval₂_comp_left, ← map_zero g] at h
  exact hg.le_iff_le.1 h

/-- **Artin's theorem with coefficients in a subfield** (Bochnak–Coste–Roy, Theorem 6.1.3): let `K`
be an ordered field with an order embedding `i` in an ordered real closed field `R`. A polynomial
over `K` is a finite sum of squares of rational functions over `K` with nonnegative weights from `K`
exactly when it is nonnegative at every point with coordinates in `R`. -/
theorem algebraMap_mem_extensionCone_iff_forall_eval₂_nonneg [IsRealClosed R]
    [IsFractionRing (MvPolynomial σ K) F] (hi : StrictMono i) :
    algebraMap (MvPolynomial σ K) F f ∈
        extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) ↔
      ∀ x : σ → R, 0 ≤ eval₂ i x f :=
  ⟨eval₂_nonneg_of_algebraMap_mem_extensionCone hi.monotone,
    algebraMap_mem_extensionCone_of_forall_eval₂_nonneg hi⟩

variable (F)

/-- **Artin's theorem with coefficients in a subfield**, with the sum written out: if a polynomial
`f` over an ordered field `K` is nonnegative at every point with coordinates in an ordered real
closed field `R` that contains `K` as an ordered subfield, then `f = ∑ cᵢ rᵢ²` with positive `cᵢ`
in `K` and `rᵢ` in the field `F` of rational functions over `K`. -/
theorem exists_sum_pos_mul_sq_of_nonneg [IsRealClosed R] (hi : StrictMono i)
    (hf : ∀ x : σ → R, 0 ≤ eval₂ i x f) :
    ∃ (n : ℕ) (c : Fin n → K) (r : Fin n → F), (∀ k, 0 < c k) ∧
      algebraMap (MvPolynomial σ K) F f =
        ∑ k, algebraMap (MvPolynomial σ K) F (C (c k)) * r k ^ 2 :=
  mem_extensionCone_iff_exists_sum.1 (algebraMap_mem_extensionCone_of_forall_eval₂_nonneg hi hf)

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
  refine algebraMap_mem_extensionCone_of_forall_eval₂_nonneg hj fun x ↦ ?_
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
theorem algebraMap_mem_extensionCone_iff_forall_eval_nonneg [IsFractionRing (MvPolynomial σ K) F] :
    algebraMap (MvPolynomial σ K) F f ∈
        extensionCone ((algebraMap (MvPolynomial σ K) F).comp C) ↔
      ∀ x : σ → K, 0 ≤ eval x f :=
  ⟨fun h x ↦ by simpa only [eval₂_id] using
    eval₂_nonneg_of_algebraMap_mem_extensionCone (i := RingHom.id K) monotone_id h x,
    algebraMap_mem_extensionCone_of_forall_eval_nonneg⟩

variable (F) in
/-- **Artin's theorem over an Archimedean ordered field**, with the sum written out: a polynomial
over `K` that is nonnegative at every point with coordinates in `K` is `∑ cᵢ rᵢ²` with positive `cᵢ`
in `K` and `rᵢ` in the field `F` of rational functions over `K`. -/
theorem exists_sum_pos_mul_sq_of_nonneg_of_archimedean (hf : ∀ x : σ → K, 0 ≤ eval x f) :
    ∃ (n : ℕ) (c : Fin n → K) (r : Fin n → F), (∀ k, 0 < c k) ∧
      algebraMap (MvPolynomial σ K) F f =
        ∑ k, algebraMap (MvPolynomial σ K) F (C (c k)) * r k ^ 2 :=
  mem_extensionCone_iff_exists_sum.1 (algebraMap_mem_extensionCone_of_forall_eval_nonneg hf)

end OrderedField

/-- **Artin's theorem over the rational numbers**: a polynomial over `ℚ` is a sum of squares of
rational functions over `ℚ` exactly when it is nonnegative at every rational point. -/
theorem isSumSq_algebraMap_rat_iff {σ F : Type*} [Field F] [Algebra (MvPolynomial σ ℚ) F]
    [IsFractionRing (MvPolynomial σ ℚ) F] {f : MvPolynomial σ ℚ} :
    IsSumSq (algebraMap (MvPolynomial σ ℚ) F f) ↔ ∀ x : σ → ℚ, 0 ≤ eval x f :=
  ⟨IsSumSq.eval_nonneg_of_algebraMap, fun hf ↦ extensionCone.isSumSq _
    (fun _ ha ↦ (Rat.isSumSq_iff_nonneg.2 ha).map _)
    (algebraMap_mem_extensionCone_of_forall_eval_nonneg hf)⟩

end TauCeti.MvPolynomial
