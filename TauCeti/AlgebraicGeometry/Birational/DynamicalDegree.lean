/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.AlgebraicGeometry.Birational.Iterate
public import TauCeti.AlgebraicGeometry.Birational.MixedDegree
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dynamical degrees of rational maps

Let `f : X ⤏ X` be a dominant rational self-map of an irreducible scheme `X` over a field `K`, and
`ω` a real class on `X`. For `X` of dimension `d` the `k`-th *dynamical degree* of `f` is

`λ_k(f) = lim_n deg_{k,ω}(f^n)^{1/n}`,

where `deg_{k,ω}(f^n) = (π_1^* ω^{d-k} · π_2^* ω^k)`, computed on the graph of the iterate `f^n`, is
the `k`-th degree of `f^n`, `RationalMap.mixedDegree K (f.iterate n) ω ω (d - k) k`.

`RationalMap.dynamicalDegree K d k f ω` is defined for every real class `ω` through
`Filter.limUnder`, so it is the limit when the sequence converges and has no meaning otherwise. For
`f` over `K`, `X` a projective variety and `ω` nef with `(ω^d) > 0` the sequence converges, and the
limit does not depend on `ω`; this rests on the submultiplicativity of the degrees and is not proved
here. Convergence is proved here for `k = 0` and `k = d`, where `λ_0(f) = 1` and `λ_d(f)` is the
topological degree of `f`, for the identity, and for dominant morphisms `g` with `g^* ω = t ω` in
`Pic(X) ⊗ ℝ`, `t ≥ 0`, where `λ_k(g) = t^k`.

## Main declarations

* `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree`: the definition.
* `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_eq_of_tendsto`: the dynamical degree is the
  limit, if there is one.
* `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_congr`: dependence on the class of `ω` in
  `Pic(X) ⊗ ℝ` only.
* `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_id`: `λ_k(id) = 1`.
* `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_zero` and
  `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_self`: `λ_0(f) = 1` and `λ_d(f) = e(f)`.
* `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_toRationalMap_of_baseChange_eq_smul`:
  `λ_k(g) = t^k` if `g^* ω = t ω`.

## References

* N.-B. Dang and C. Favre, *Spectral interpretations of dynamical degrees and applications*, Ann. of
  Math. 194 (2021), Section 1.3.
-/

public section

open CategoryTheory Filter Topology TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.LineBundleClass

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]

namespace RationalMap

section Definition

variable [IrreducibleSpace X]

/-- The `k`-th **dynamical degree** `λ_k(f) = lim_n deg_{k,ω}(f^n)^{1/n}` of a dominant rational
self-map `f` of a scheme `X` over `K`, with respect to a real class `ω`. The dimension `d` of `X` is
an explicit argument. If the sequence does not converge the value has no meaning. -/
def dynamicalDegree (d k : ℕ) (f : X ⤏ X) [f.IsDominant] (ω : LineBundleClass X →₀ ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ mixedDegree K (f.iterate n) ω ω (d - k) k ^ (1 / n : ℝ)

variable (d k : ℕ) (f : X ⤏ X) [f.IsDominant] (ω : LineBundleClass X →₀ ℝ)

theorem dynamicalDegree_def :
    dynamicalDegree K d k f ω =
      limUnder atTop fun n : ℕ ↦ mixedDegree K (f.iterate n) ω ω (d - k) k ^ (1 / n : ℝ) :=
  (rfl)

variable {K d k f ω} in
/-- If `deg_{k,ω}(f^n)^{1/n}` converges, its limit is the dynamical degree `λ_k(f)`. -/
theorem dynamicalDegree_eq_of_tendsto {l : ℝ}
    (h : Tendsto (fun n : ℕ ↦ mixedDegree K (f.iterate n) ω ω (d - k) k ^ (1 / n : ℝ)) atTop
      (𝓝 l)) : dynamicalDegree K d k f ω = l :=
  h.limUnder_eq

variable {ω} in
/-- **The dynamical degree depends only on the real class**, for a `K`-rational self-map of a proper
reduced scheme over `K` of dimension at most `d`. -/
theorem dynamicalDegree_congr [IsProper (X ↘ Spec (.of K))] [IsReduced X]
    [f.IsOver (X ↘ Spec (.of K)) (X ↘ Spec (.of K))] (hX : topologicalKrullDim X ≤ d)
    {ω' : LineBundleClass X →₀ ℝ} (h : X.formalToRealPicard ω = X.formalToRealPicard ω') :
    dynamicalDegree K d k f ω = dynamicalDegree K d k f ω' := by
  have hd : topologicalKrullDim X ≤ (d - k + k : ℕ) :=
    hX.trans (by exact_mod_cast le_tsub_add)
  rw [dynamicalDegree_def, dynamicalDegree_def]
  congr 1
  funext n
  rw [mixedDegree_congr K (f.iterate n) hd h h]

end Definition

end RationalMap

/-- The `n`-th roots of a nonzero real number converge to `1`. -/
private theorem tendsto_rpow_one_div {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / n : ℝ)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, one_div] using
    (Real.tendsto_const_rpow_inv_atTop hc).comp tendsto_natCast_atTop_atTop

/-- For `c ≥ 0` and `v ≠ 0`, the `n`-th roots of `c ^ n * v` converge to `c`. -/
private theorem tendsto_pow_mul_rpow_one_div {c v : ℝ} (hc : 0 ≤ c) (hv : v ≠ 0) :
    Tendsto (fun n : ℕ ↦ (c ^ n * v) ^ (1 / n : ℝ)) atTop (𝓝 c) := by
  have h := (tendsto_rpow_one_div hv).const_mul c
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  -- the power of a product with one nonnegative factor is the product of the powers
  have hmul : (c ^ n * v) ^ (1 / n : ℝ) = (c ^ n) ^ (1 / n : ℝ) * v ^ (1 / n : ℝ) := by
    obtain rfl | hc' := hc.eq_or_lt
    · rw [zero_pow hn, zero_mul, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn)),
        zero_mul]
    obtain hv' | hv' := hv.lt_or_gt
    · have hcn := pow_pos hc' n
      rw [Real.rpow_def_of_neg (mul_neg_of_pos_of_neg hcn hv'), Real.rpow_def_of_pos hcn,
        Real.rpow_def_of_neg hv', Real.log_mul hcn.ne' hv, add_mul, Real.exp_add, mul_assoc]
    · exact Real.mul_rpow (pow_nonneg hc n) hv'.le
  rw [hmul, one_div, Real.pow_rpow_inv_natCast hc hn]

section Identity

variable [IrreducibleSpace X] [IsReduced X] [X.IsSeparated] {d k : ℕ} (hk : k ≤ d)
  {ω : LineBundleClass X →₀ ℝ}

include hk

/-- For `k ≤ d` and `(ω^d) ≠ 0`, the roots `deg_{k,ω}(id^n)^{1/n}` converge to `1`. -/
theorem RationalMap.tendsto_mixedDegree_iterate_id
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0) :
    Tendsto (fun n : ℕ ↦
      mixedDegree K ((RationalMap.id X).iterate n) ω ω (d - k) k ^ (1 / n : ℝ)) atTop (𝓝 1) := by
  simp only [iterate_id, mixedDegree_id_self K (Nat.sub_add_cancel hk)]
  exact tendsto_rpow_one_div hω

/-- **The dynamical degrees of the identity are `1`**, for `k ≤ d` and `(ω^d) ≠ 0`. -/
theorem RationalMap.dynamicalDegree_id
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0) :
    dynamicalDegree K d k (RationalMap.id X) ω = 1 :=
  dynamicalDegree_eq_of_tendsto (tendsto_mixedDegree_iterate_id K hk hω)

/-- If `(ω^d) = 0` and `k ≤ d`, the dynamical degree of the identity computed with `ω` is `0`: the
condition on `ω` in `AlgebraicGeometry.Scheme.RationalMap.dynamicalDegree_id` is needed. -/
theorem RationalMap.dynamicalDegree_id_eq_zero
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) = 0) :
    dynamicalDegree K d k (RationalMap.id X) ω = 0 := by
  refine dynamicalDegree_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [iterate_id, mixedDegree_id_self K (Nat.sub_add_cancel hk), hω,
    Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn))]

end Identity

section Boundary

variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))] {d : ℕ} (hX : topologicalKrullDim X ≤ d)
  (f : X ⤏ X) [f.IsDominant] [f.IsOver (X ↘ Spec (.of K)) (X ↘ Spec (.of K))]
  {ω : LineBundleClass X →₀ ℝ}

include hX

/-- For `(ω^d) ≠ 0`, the roots `deg_{0,ω}(f^n)^{1/n}` converge to `1`. -/
theorem RationalMap.tendsto_mixedDegree_iterate_zero
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0) :
    Tendsto (fun n : ℕ ↦ mixedDegree K (f.iterate n) ω ω (d - 0) 0 ^ (1 / n : ℝ)) atTop
      (𝓝 1) := by
  simpa only [Nat.sub_zero, mixedDegree_zero_right K _ hX] using tendsto_rpow_one_div hω

/-- **The `0`-th dynamical degree is `1`**, for `(ω^d) ≠ 0`. -/
theorem RationalMap.dynamicalDegree_zero
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0) :
    dynamicalDegree K d 0 f ω = 1 :=
  dynamicalDegree_eq_of_tendsto (tendsto_mixedDegree_iterate_zero K hX f hω)

/-- For `(ω^d) ≠ 0`, the roots `deg_{d,ω}(f^n)^{1/n}` converge to the topological degree of `f`. -/
theorem RationalMap.tendsto_mixedDegree_iterate_self
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0) :
    Tendsto (fun n : ℕ ↦ mixedDegree K (f.iterate n) ω ω (d - d) d ^ (1 / n : ℝ)) atTop
      (𝓝 f.topologicalDegree) := by
  simpa only [Nat.sub_self, mixedDegree_zero_left K _ hX, topologicalDegree_iterate, Nat.cast_pow]
    using tendsto_pow_mul_rpow_one_div f.topologicalDegree.cast_nonneg hω

/-- **The `d`-th dynamical degree is the topological degree**, for `(ω^d) ≠ 0`. -/
theorem RationalMap.dynamicalDegree_self
    (hω : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0) :
    dynamicalDegree K d d f ω = f.topologicalDegree :=
  dynamicalDegree_eq_of_tendsto (tendsto_mixedDegree_iterate_self K hX f hω)

end Boundary

section Morphism

variable [IrreducibleSpace X] [IsReduced X] [IsProper (X ↘ Spec (.of K))] {d k : ℕ}
  (hX : topologicalKrullDim X ≤ d) (hk : k ≤ d) (g : X ⟶ X) [IsDominant g]
  {ω : LineBundleClass X →₀ ℝ} {t : ℝ}
  (hω : g.picardPullbackLinearMap.baseChange ℝ (X.formalToRealPicard ω) =
    t • X.formalToRealPicard ω)

include hX hk hω

/-- If `g^* ω = t ω` in `Pic(X) ⊗ ℝ`, then `deg_{k,ω}(g^n) = (t^n)^k (ω^d)`. -/
theorem RationalMap.mixedDegree_iterate_toRationalMap (n : ℕ) :
    mixedDegree K (g.toRationalMap.iterate n) ω ω (d - k) k =
      (t ^ n) ^ k * formalEulerIntersectionForm K fun _ : Fin d ↦ ω := by
  rw [Hom.iterate_toRationalMap]
  exact mixedDegree_toRationalMap_of_baseChange_eq_smul K hX (Nat.sub_add_cancel hk) _
    (Hom.baseChange_picardPullbackLinearMap_pow_eq_smul hω n)

variable (ht : 0 ≤ t) (hω₀ : (formalEulerIntersectionForm K fun _ : Fin d ↦ ω) ≠ 0)

include ht hω₀

/-- If `g^* ω = t ω` in `Pic(X) ⊗ ℝ` with `t ≥ 0`, and `(ω^d) ≠ 0`, the roots
`deg_{k,ω}(g^n)^{1/n}` converge to `t^k`. -/
theorem RationalMap.tendsto_mixedDegree_iterate_toRationalMap :
    Tendsto (fun n : ℕ ↦
      mixedDegree K (g.toRationalMap.iterate n) ω ω (d - k) k ^ (1 / n : ℝ)) atTop
        (𝓝 (t ^ k)) := by
  simpa only [mixedDegree_iterate_toRationalMap K hX hk g hω, pow_right_comm t _ k] using
    tendsto_pow_mul_rpow_one_div (pow_nonneg ht k) hω₀

/-- **The dynamical degrees of a morphism scaling a real class.** Let `X` be reduced and proper over
`K` of dimension at most `d`, `g : X ⟶ X` a dominant morphism and `ω` a real class with
`(ω^d) ≠ 0` and `g^* ω = t ω` in `Pic(X) ⊗ ℝ`, `t ≥ 0`. Then `λ_k(g) = t^k` for `k ≤ d`. -/
theorem RationalMap.dynamicalDegree_toRationalMap_of_baseChange_eq_smul :
    dynamicalDegree K d k g.toRationalMap ω = t ^ k :=
  dynamicalDegree_eq_of_tendsto
    (tendsto_mixedDegree_iterate_toRationalMap K hX hk g hω ht hω₀)

end Morphism

end AlgebraicGeometry.Scheme
