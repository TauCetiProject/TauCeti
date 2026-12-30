/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Unique
public import TauCeti.Geometry.Neuromanifold.MLP.Symmetry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt

/-!
# The scalar monomial network and its identifiability

The bias-free monomial MLP with widths `(1, 1, 1)` and hidden activation `t ↦ t ^ r`,
`MLPSpec.scalarMonomial r`, has a hidden weight `u` and an output weight `v`, read off its two
`1 × 1` weight matrices by `MLPSpec.scalarMonomialWeightsEquiv`. Over any semiring it realizes
`x ↦ v (u x) ^ r` (`MLPSpec.realizeWeights_scalarMonomial`). Over a commutative semiring, two
weight pairs therefore realize the same function exactly when `v' u' ^ r = v u ^ r`
(`MLPSpec.realizeWeights_scalarMonomial_eq_iff`).

The hidden layer has a single neuron, so its only permutation is the identity, and over a
commutative semiring its hidden-neuron symmetries are the rescalings `(u, v) ↦ (c u, c⁻ʳ v)` by
units `c` (`MLPSpec.scaleHidden_scalarMonomial`, `MLPSpec.hiddenSymmetrySetoid_scalarMonomial_iff`).
These always preserve the realized function (`MLPSpec.hiddenSymmetrySetoid_le_parameterSetoid`);
the results here say when the converse holds, that is, when a parameter is identifiable modulo
these symmetries in the sense of `IdentifiableAt`.

* Over a commutative semiring, the weights `(u, v)` are identifiable exactly when `u` is a unit
  and every `a` with `aʳ ∣ v` is a unit
  (`MLPSpec.identifiableAt_hiddenSymmetrySetoid_scalarMonomial_iff`). Rescaling cannot change
  whether `u` is a unit, but the fibre contains `(1, v uʳ)`
  (`MLPSpec.not_identifiableAt_hiddenSymmetrySetoid_scalarMonomial_of_not_isUnit`); and if
  `v = aʳ b`, the fibre contains `(a u, b)`.
* Over a semifield, for `r ≠ 0`, the weights `(u, v)` are identifiable exactly when `u ≠ 0` and
  `v ≠ 0` (`MLPSpec.identifiableAt_hiddenSymmetrySetoid_scalarMonomial_iff_ne_zero`).

Over a semifield, for `r ≠ 0`, the fibre through nonzero weights `(u, v)` is
`{(a, v (u / a)ʳ) | a ≠ 0}` (`MLPSpec.fiber_realizeWeights_scalarMonomial`). For the squaring
network, `r = 2`, over `ℝ`: the fibre through `(1, 1)` is `{(a, a⁻²) | a ≠ 0}`
(`MLPSpec.fiber_realizeWeights_scalarMonomial_one_one`), which is the symmetry class of `(1, 1)`.
The fibre of the zero function is `{u = 0} ∪ {v = 0}`
(`MLPSpec.fiber_realizeWeights_scalarMonomial_zero`, over any semiring without zero divisors),
while the symmetry class of `(0, 1)` is only `{(0, t) | t > 0}`
(`MLPSpec.setOf_hiddenSymmetrySetoid_scalarMonomial_two_zero_one`). So hidden-neuron symmetries
do not account for every fibre, even for this smallest network.

The networks are the monomial networks of Finkel–Rodriguez–Wu–Yahl, and the symmetries are those
of their Lemma 4 and equation (6).

## References

* Bella Finkel, Jose Israel Rodriguez, Chenxi Wu, and Thomas Yahl, *Activation degree
  thresholds and expressiveness of polynomial neural networks*,
  [arXiv:2408.04569v4](https://arxiv.org/abs/2408.04569v4), Definition 1, Lemma 4 and
  equation (6).
-/

public section

namespace TauCeti.Neuromanifold

namespace MLPSpec

variable {K : Type*}

section Network

variable [Monoid K]

/-- The bias-free scalar monomial network: the MLP specification with widths `(1, 1, 1)` whose
hidden layer applies `t ↦ t ^ r`. It is `MLPSpec.monomial ![1, 1, 1] ![r]`; the width field is
explicit so that dependent parameter and input types reduce. -/
abbrev scalarMonomial (r : ℕ) : MLPSpec K 2 :=
  let widths := ![1, 1, 1]
  { monomial widths ![r] with width := widths }

/-- The scalar monomial network is the monomial specification with widths `(1, 1, 1)` and
exponent `r`. -/
theorem scalarMonomial_eq_monomial (r : ℕ) :
    (scalarMonomial r : MLPSpec K 2) = monomial ![1, 1, 1] ![r] := by
  apply MLPSpec.ext
  · exact (monomial_width ![1, 1, 1] ![r]).symm
  · rfl

variable (K) in
/-- The weights of the scalar monomial network: two `1 × 1` matrices, read as the hidden weight
`u` and the output weight `v`. -/
def scalarMonomialWeightsEquiv (r : ℕ) : (scalarMonomial r : MLPSpec K 2).Weights ≃ K × K :=
  (piFinTwoEquiv _).trans <| Equiv.prodCongr (Matrix.uniqueEquiv (m := Fin 1) (n := Fin 1))
    (Matrix.uniqueEquiv (m := Fin 1) (n := Fin 1))

/-- The weight equivalence reads the hidden and output weights off the two matrices. -/
@[simp] theorem scalarMonomialWeightsEquiv_apply (r : ℕ)
    (w : (scalarMonomial r : MLPSpec K 2).Weights) :
    scalarMonomialWeightsEquiv K r w =
      (w 0 (0 : Fin 1) (0 : Fin 1), w 1 (0 : Fin 1) (0 : Fin 1)) :=
  (rfl)

/-- The inverse of the weight equivalence puts `u` in the hidden weight matrix. -/
@[simp] theorem scalarMonomialWeightsEquiv_symm_apply_zero (r : ℕ) (u v : K)
    (i : Fin ((scalarMonomial r : MLPSpec K 2).width 1))
    (j : Fin ((scalarMonomial r : MLPSpec K 2).width 0)) :
    (scalarMonomialWeightsEquiv K r).symm (u, v) 0 i j = u := (rfl)

/-- The inverse of the weight equivalence puts `v` in the output weight matrix. -/
@[simp] theorem scalarMonomialWeightsEquiv_symm_apply_one (r : ℕ) (u v : K)
    (i : Fin ((scalarMonomial r : MLPSpec K 2).width 2))
    (j : Fin ((scalarMonomial r : MLPSpec K 2).width 1)) :
    (scalarMonomialWeightsEquiv K r).symm (u, v) 1 i j = v := (rfl)

end Network

section Realization

variable [Semiring K]

/-- The scalar monomial network with hidden weight `u` and output weight `v` realizes
`x ↦ v (u x) ^ r`. -/
@[simp] theorem realizeWeights_scalarMonomial (r : ℕ) (u v : K) :
    (scalarMonomial r : MLPSpec K 2).realizeWeights
        ((scalarMonomialWeightsEquiv K r).symm (u, v)) =
      fun (x : Fin 1 → K) (_ : Fin 1) => v * (u * x 0) ^ r := by
  -- The widths `![1, 1, 1]` reduce to `1` only by unfolding `Matrix.vecCons`, which `simp` does
  -- not do, so the one-term sums over `Fin (width i)` are closed by `Fin.sum_univ_one` up to
  -- that unfolding.
  funext x i
  rw [realizeWeights_succ]
  have h : (scalarMonomial r : MLPSpec K 2).evalPrefix
      ((scalarMonomial r).zeroBias ((scalarMonomialWeightsEquiv K r).symm (u, v))) x
      (Fin.last 1).castSucc = fun (_ : Fin 1) => (u * x (0 : Fin 1)) ^ r := by
    refine (evalPrefix_succ _ _ x 0).trans (funext fun j => ?_)
    rw [layerActivation_of_lt _ _ (by decide)]
    simp only [Matrix.mulVec, dotProduct, Fin.castSucc_zero, Fin.succ_zero_eq_one, zeroBias_apply,
      evalPrefix_zero, Pi.zero_apply, add_zero, monomial_activation, Matrix.cons_val_fin_one,
      scalarMonomialWeightsEquiv_symm_apply_zero]
    exact congrArg (fun t : K => t ^ r) (Fin.sum_univ_one _)
  rw [h]
  simp only [Matrix.mulVec, dotProduct, Fin.reduceLast, scalarMonomialWeightsEquiv_symm_apply_one]
  exact Fin.sum_univ_one (fun _ : Fin 1 => v * (u * x (0 : Fin 1)) ^ r)

end Realization

section Commutative

variable [CommSemiring K]

/-- Over a commutative semiring, two weight pairs of the scalar monomial network realize the
same function exactly when `v' u' ^ r = v u ^ r`. -/
theorem realizeWeights_scalarMonomial_eq_iff (r : ℕ) (u v u' v' : K) :
    (scalarMonomial r : MLPSpec K 2).realizeWeights
        ((scalarMonomialWeightsEquiv K r).symm (u', v')) =
        (scalarMonomial r).realizeWeights ((scalarMonomialWeightsEquiv K r).symm (u, v)) ↔
      v' * u' ^ r = v * u ^ r := by
  rw [realizeWeights_scalarMonomial, realizeWeights_scalarMonomial]
  refine ⟨fun h => by simpa using congrFun (congrFun h fun _ => 1) 0, fun h => ?_⟩
  funext x i
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, h]

/-- Rescaling the hidden neuron of the scalar monomial network by the unit `c 0`, compensating
with exponent `e`, sends the weights `(u, v)` to `(c₀ u, v c₀⁻ᵉ)`. -/
@[simp] theorem scaleHidden_scalarMonomial (r e : ℕ) (c : Fin 1 → Kˣ) (u v : K) :
    (scalarMonomial r : MLPSpec K 2).scaleHidden 0 e c
        ((scalarMonomialWeightsEquiv K r).symm (u, v)) =
      (scalarMonomialWeightsEquiv K r).symm (c 0 * u, v * (((c 0)⁻¹ ^ e : Kˣ) : K)) := by
  apply (scalarMonomialWeightsEquiv K r).injective
  rw [Equiv.apply_symm_apply, scalarMonomialWeightsEquiv_apply]
  have h0 := scaleHidden_apply_castSucc (scalarMonomial r : MLPSpec K 2) 0 e c
    ((scalarMonomialWeightsEquiv K r).symm (u, v))
  have h1 := scaleHidden_apply_succ (scalarMonomial r : MLPSpec K 2) 0 e c
    ((scalarMonomialWeightsEquiv K r).symm (u, v))
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0 h1
  -- The widths `![1, 1, 1]` reduce to `1` only by unfolding `Matrix.vecCons`, so the matrix
  -- indices of `h0` and `h1` have type `Fin 1` only up to that unfolding. `rw` with
  -- `Matrix.diagonal_mul` or `Matrix.mul_diagonal` does not find its pattern at these indices, so
  -- these lemmas and the entry lemmas are applied as terms.
  refine Prod.ext ((congrFun (congrFun h0 (0 : Fin 1)) (0 : Fin 1)).trans ?_)
    ((congrFun (congrFun h1 (0 : Fin 1)) (0 : Fin 1)).trans ?_)
  · exact (Matrix.diagonal_mul _ _ _ _).trans
      (congrArg _ (scalarMonomialWeightsEquiv_symm_apply_zero r u v _ _))
  · exact (Matrix.mul_diagonal _ _ _ _).trans
      (congrArg (· * _) (scalarMonomialWeightsEquiv_symm_apply_one r u v _ _))

/-- Two weight pairs of the scalar monomial network are related by hidden-neuron symmetries with
exponent `e 0` exactly when one is the rescaling `(c u, v c⁻ᵉ⁽⁰⁾)` of the other by a unit `c`:
the only permutation of a single hidden neuron is the identity. -/
theorem hiddenSymmetrySetoid_scalarMonomial_iff (r : ℕ) (e : Fin 1 → ℕ) (u v u' v' : K) :
    (scalarMonomial r : MLPSpec K 2).hiddenSymmetrySetoid e
        ((scalarMonomialWeightsEquiv K r).symm (u', v'))
        ((scalarMonomialWeightsEquiv K r).symm (u, v)) ↔
      ∃ c : Kˣ, u' = c * u ∧ v' = v * ((c⁻¹ ^ e 0 : Kˣ) : K) := by
  -- The rescalings of the hidden neuron form an equivalence relation, by the group laws of
  -- `scaleHidden`.
  let s : Setoid (scalarMonomial r : MLPSpec K 2).Weights :=
    { r := fun w' w => ∃ c, w' = (scalarMonomial r).scaleHidden 0 (e 0) c w
      iseqv :=
        { refl := fun w => ⟨1, (scaleHidden_one _ _ _ w).symm⟩
          symm := fun {w' w} ⟨c, h⟩ => ⟨c⁻¹, by rw [h, scaleHidden_inv_scaleHidden]⟩
          trans := fun {w'' w' w} ⟨c, h₁⟩ ⟨d, h₂⟩ => ⟨c * d, by
            rw [h₁, h₂, scaleHidden_scaleHidden]⟩ } }
  constructor
  · intro h
    have hle : (scalarMonomial r : MLPSpec K 2).hiddenSymmetrySetoid e ≤ s := by
      refine (hiddenSymmetrySetoid_le_iff _ _).2 ⟨fun i σ w => ?_, fun i c w => ?_⟩ <;>
        obtain rfl : i = 0 := Subsingleton.elim _ _
      · -- A permutation of a single hidden neuron is the identity.
        obtain rfl : σ = 1 := Equiv.ext fun j => Subsingleton.elim (α := Fin 1) _ _
        rw [permuteHidden_one]
      · exact s.symm ⟨c, rfl⟩
    obtain ⟨c, hc⟩ := hle h
    obtain ⟨hu, hv⟩ := Prod.ext_iff.1 ((scalarMonomialWeightsEquiv K r).symm.injective
      (hc.trans (scaleHidden_scalarMonomial r (e 0) c u v)))
    exact ⟨_, hu, hv⟩
  · rintro ⟨c, rfl, rfl⟩
    rw [← scaleHidden_scalarMonomial r (e 0) (fun _ => c)]
    exact ((scalarMonomial r).hiddenSymmetrySetoid e).iseqv.symm
      (hiddenSymmetrySetoid_scaleHidden _ e 0 (fun _ => c) _)

/-! ### Identifiability modulo hidden-neuron symmetries -/

/-- If the hidden weight `u` is not a unit, the scalar monomial network is not identifiable
modulo hidden-neuron symmetries at `(u, v)`: the weights `(1, v uʳ)` realize the same function
but are not a rescaling of `(u, v)`. -/
theorem not_identifiableAt_hiddenSymmetrySetoid_scalarMonomial_of_not_isUnit (r : ℕ) {u : K}
    (hu : ¬IsUnit u) (v : K) :
    ¬IdentifiableAt (scalarMonomial r : MLPSpec K 2).realizeWeights
      ((scalarMonomial r).hiddenSymmetrySetoid ![r])
      ((scalarMonomialWeightsEquiv K r).symm (u, v)) := by
  intro h
  -- The weights `(1, v uʳ)` realize the same function, but no unit rescales `u` to `1`.
  obtain ⟨c, hc, -⟩ := (hiddenSymmetrySetoid_scalarMonomial_iff r ![r] u v 1 (v * u ^ r)).1
    ((identifiableAt_iff.1 h _).1 ((realizeWeights_scalarMonomial_eq_iff r u v 1 _).2 (by simp)))
  exact hu (IsUnit.of_mul_eq_one_right _ hc.symm)

/-- The scalar monomial network is identifiable modulo hidden-neuron symmetries at `(u, v)`
exactly when `u` is a unit and every `a` with `aʳ ∣ v` is a unit. -/
theorem identifiableAt_hiddenSymmetrySetoid_scalarMonomial_iff (r : ℕ) (u v : K) :
    IdentifiableAt (scalarMonomial r : MLPSpec K 2).realizeWeights
        ((scalarMonomial r).hiddenSymmetrySetoid ![r])
        ((scalarMonomialWeightsEquiv K r).symm (u, v)) ↔
      IsUnit u ∧ ∀ a : K, a ^ r ∣ v → IsUnit a := by
  refine ⟨fun h => ?_, ?_⟩
  · have hu : IsUnit u := not_not.1 fun hu =>
      not_identifiableAt_hiddenSymmetrySetoid_scalarMonomial_of_not_isUnit r hu v h
    refine ⟨hu, ?_⟩
    -- If `v = aʳ b`, the weights `(a u, b)` realize the same function, so `a u = c u` for a
    -- unit `c`, and `a = c` since `u` is a unit.
    rintro a ⟨b, rfl⟩
    obtain ⟨c, hc, -⟩ := (hiddenSymmetrySetoid_scalarMonomial_iff r ![r] u _ (a * u) b).1
      ((identifiableAt_iff.1 h _).1 ((realizeWeights_scalarMonomial_eq_iff r u _ (a * u) b).2
        (by rw [mul_pow]; ac_rfl)))
    exact (hu.mul_left_inj.1 hc).symm ▸ c.isUnit
  rintro ⟨hu, ha⟩
  refine (identifiableAt_iff_fiber_subset
    (hiddenSymmetrySetoid_le_parameterSetoid (scalarMonomial r : MLPSpec K 2)
      (monomial_activation ![1, 1, 1] ![r]))).2 fun w hw => ?_
  obtain ⟨⟨u', v'⟩, rfl⟩ := (scalarMonomialWeightsEquiv K r).symm.surjective w
  have h := (realizeWeights_scalarMonomial_eq_iff r u v u' v').1 ((mem_fiber _ _ _).1 hw)
  rw [Set.mem_ofPred_eq, hiddenSymmetrySetoid_scalarMonomial_iff]
  obtain ⟨a, rfl⟩ := hu
  -- Cancelling the unit `aʳ` gives `v = v' u'ʳ (aʳ)⁻¹`. So `u'ʳ` divides `v`, hence `u'` is a
  -- unit, and `c = u' a⁻¹` relates the two weights.
  have hv : v = v' * u' ^ r * ((a ^ r)⁻¹ : Kˣ) :=
    (Units.eq_mul_inv_iff_mul_eq _).2 (by rw [Units.val_pow_eq_pow_val, h])
  obtain ⟨b, rfl⟩ := ha u' ⟨v' * ((a ^ r)⁻¹ : Kˣ), hv.trans (by ac_rfl)⟩
  refine ⟨b * a⁻¹, by simp, ?_⟩
  rw [Matrix.cons_val_fin_one, inv_pow, Units.eq_mul_inv_iff_mul_eq, hv, mul_pow, inv_pow,
    Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc]

end Commutative

section Semifield

variable [Semifield K]

/-- Over a semifield, for `r ≠ 0`, the scalar monomial network is identifiable modulo
hidden-neuron symmetries at `(u, v)` exactly when both weights are nonzero. -/
theorem identifiableAt_hiddenSymmetrySetoid_scalarMonomial_iff_ne_zero {r : ℕ} (hr : r ≠ 0)
    (u v : K) :
    IdentifiableAt (scalarMonomial r : MLPSpec K 2).realizeWeights
        ((scalarMonomial r).hiddenSymmetrySetoid ![r])
        ((scalarMonomialWeightsEquiv K r).symm (u, v)) ↔
      u ≠ 0 ∧ v ≠ 0 := by
  rw [identifiableAt_hiddenSymmetrySetoid_scalarMonomial_iff, isUnit_iff_ne_zero]
  refine and_congr_right fun _ => ⟨fun h hv => ?_, fun hv a ⟨b, hb⟩ => ?_⟩
  · exact not_isUnit_zero (h 0 (by rw [hv]; exact dvd_zero _))
  · exact isUnit_iff_ne_zero.2 fun ha => hv (by rw [hb, ha, zero_pow hr, zero_mul])

/-- Over a semifield, for `r ≠ 0`, the fibre of the function `x ↦ v (u x) ^ r` realized by
nonzero weights `(u, v)` is `{(a, v (u / a)ʳ) | a ≠ 0}`. -/
theorem fiber_realizeWeights_scalarMonomial {r : ℕ} (hr : r ≠ 0) {u v : K} (hu : u ≠ 0)
    (hv : v ≠ 0) :
    fiber (scalarMonomial r : MLPSpec K 2).realizeWeights
        ((scalarMonomial r).realizeWeights ((scalarMonomialWeightsEquiv K r).symm (u, v))) =
      scalarMonomialWeightsEquiv K r ⁻¹' {p | p.1 ≠ 0 ∧ p.2 = v * (u / p.1) ^ r} := by
  ext w
  obtain ⟨⟨u', v'⟩, rfl⟩ := (scalarMonomialWeightsEquiv K r).symm.surjective w
  rw [mem_fiber, realizeWeights_scalarMonomial_eq_iff, Set.mem_preimage, Equiv.apply_symm_apply,
    Set.mem_ofPred_eq]
  dsimp only
  refine ⟨fun h => ?_, fun ⟨hu', hv'⟩ => by
    rw [hv', div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero r hu')]⟩
  have hu' : u' ≠ 0 := by
    rintro rfl
    rw [zero_pow hr, mul_zero] at h
    exact mul_ne_zero hv (pow_ne_zero r hu) h.symm
  exact ⟨hu', by rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero r hu'), h]⟩

/-- Over a semifield, for `r ≠ 0`, the fibre of the function `x ↦ x ^ r` realized by the
weights `(1, 1)` is `{(a, a⁻ʳ) | a ≠ 0}`. -/
theorem fiber_realizeWeights_scalarMonomial_one_one {r : ℕ} (hr : r ≠ 0) :
    fiber (scalarMonomial r : MLPSpec K 2).realizeWeights
        ((scalarMonomial r).realizeWeights ((scalarMonomialWeightsEquiv K r).symm (1, 1))) =
      scalarMonomialWeightsEquiv K r ⁻¹' {p | p.1 ≠ 0 ∧ p.2 = p.1⁻¹ ^ r} := by
  simp only [fiber_realizeWeights_scalarMonomial hr one_ne_zero one_ne_zero, one_mul, one_div]

end Semifield

section Zero

variable [Semiring K] [NoZeroDivisors K]

/-- Without zero divisors, for `r ≠ 0`, the fibre of the zero function consists of the weights
`(u, v)` with `u = 0` or `v = 0`. -/
theorem fiber_realizeWeights_scalarMonomial_zero {r : ℕ} (hr : r ≠ 0) :
    fiber (scalarMonomial r : MLPSpec K 2).realizeWeights 0 =
      scalarMonomialWeightsEquiv K r ⁻¹' {p | p.1 = 0 ∨ p.2 = 0} := by
  ext w
  obtain ⟨⟨u, v⟩, rfl⟩ := (scalarMonomialWeightsEquiv K r).symm.surjective w
  rw [mem_fiber, realizeWeights_scalarMonomial, Set.mem_preimage, Equiv.apply_symm_apply,
    Set.mem_ofPred_eq]
  -- The zero function `0 : (Fin (width 0) → K) → Fin (width 2) → K` has unreduced width types,
  -- so `Pi.zero_apply` does not rewrite its values; they are `0 : K` by unfolding `Pi.instZero`,
  -- which the type ascription of `h1` and the `change` below use.
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- Evaluating at `x = 1` gives `v uʳ = 0`.
    have h1 : v * (u * 1) ^ r = 0 := congrFun (congrFun h fun _ => 1) 0
    rw [mul_one, mul_eq_zero, pow_eq_zero_iff hr] at h1
    exact h1.symm
  · funext x i
    change _ = (0 : K)
    rcases h with rfl | rfl <;> simp [zero_pow hr]

end Zero

/-- Over `ℝ`, the hidden-neuron symmetry class of the weights `(0, 1)` of the squaring network
`x ↦ v (u x)²` is `{(0, t) | t > 0}`, although the fibre through `(0, 1)` is
`{u = 0} ∪ {v = 0}` (`fiber_realizeWeights_scalarMonomial_zero`). -/
theorem setOf_hiddenSymmetrySetoid_scalarMonomial_two_zero_one :
    {w | (scalarMonomial 2 : MLPSpec ℝ 2).hiddenSymmetrySetoid ![2] w
        ((scalarMonomialWeightsEquiv ℝ 2).symm (0, 1))} =
      scalarMonomialWeightsEquiv ℝ 2 ⁻¹' ({0} ×ˢ Set.Ioi 0) := by
  ext w
  obtain ⟨⟨u, v⟩, rfl⟩ := (scalarMonomialWeightsEquiv ℝ 2).symm.surjective w
  rw [Set.mem_ofPred_eq, hiddenSymmetrySetoid_scalarMonomial_iff, Set.mem_preimage,
    Equiv.apply_symm_apply, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
  simp only [mul_zero, one_mul, Matrix.cons_val_fin_one, Units.val_pow_eq_pow_val]
  refine ⟨fun ⟨c, hu, hv⟩ => ⟨hu, hv ▸ sq_pos_of_ne_zero c⁻¹.ne_zero⟩, fun ⟨hu, hv⟩ =>
    ⟨(Units.mk0 √v (Real.sqrt_ne_zero'.2 hv))⁻¹, hu, by simp [Real.sq_sqrt hv.le]⟩⟩

end MLPSpec

end TauCeti.Neuromanifold
