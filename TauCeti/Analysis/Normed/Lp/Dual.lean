/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# The continuous dual of `ℓᵖ`

Let `p` and `q` be Hölder conjugate exponents with `q < ∞`. Over real or complex scalars, the
pairing `∑' i, a i * x i` identifies `ℓᵖ` with the continuous dual of `ℓ^q`, isometrically. The
inverse records the values of a functional on the unit coordinate vectors. This covers both the
identification `(ℓ¹)* = ℓ∞` (for `q = 1`) and the reflexive range `(ℓ^q)* = ℓᵖ` for
`1 < q < ∞`. The index type is arbitrary, including empty and uncountable types; no enumeration
is chosen.

`lp.dualEquiv` uses Mathlib's `lp.dualPairing` for the pairing, whose norm bound is Hölder's
inequality, and the coordinate expansion `ContinuousLinearMap.hasSum_smul_lp_single` of
continuous linear maps on `ℓ^q`. The pairing is bilinear, including over complex scalars: the
coefficients of a functional are its values on coordinate vectors, without conjugation.

This identification describes the dual of the sequence spaces `ℓ^q` and makes its norm and the
action of its functionals accessible through coordinates. For `q = 1` the norm of a functional,
and more generally of any continuous linear map from ℓ¹ to a normed space, is the supremum of the
norms of its values on the unit coordinate vectors
(`ContinuousLinearMap.norm_eq_ciSup_norm_lp_single`, in `TauCeti.Analysis.Normed.Lp.Basic`).

## Main declarations

* `ContinuousLinearMap.sum_norm_lp_single_rpow_le`: for `p < ∞`, the coordinate values of a
  functional on `ℓ^q` have finite partial sums of `p`-th powers of norms bounded by the `p`-th
  power of its norm.
* `ContinuousLinearMap.memℓp_lp_single`: the coordinate values of a functional on `ℓ^q` form an
  `ℓᵖ` family.
* `ContinuousLinearMap.norm_le_opNorm_of_forall_eq_lp_single`: an `ℓᵖ` family of coordinate
  values of a functional on `ℓ^q` has norm at most the norm of the functional.
* `lp.sum_norm_rpow_le_of_forall_norm_sum_mul_le`: for `p < ∞`, finitely many coefficients
  `zᵢ` whose pairing `c ↦ ∑ cᵢ zᵢ` is bounded by `B ‖c‖_q` on `ℓ^q` have
  `∑ ‖zᵢ‖ ^ p ≤ B ^ p`.
* `lp.exists_memℓp_and_norm_le_of_forall_norm_sum_mul_le`: a real family dominated by such
  coefficients, `‖xᵢ‖ ≤ A ‖zᵢ‖`, lies in `ℓᵖ` with norm at most `A B`, also for `p = ∞`.
* `lp.dualEquiv`: the isometric equivalence `ℓᵖ ≃ₗᵢ (ℓ^q)*`.
* `ContinuousLinearMap.norm_rpow_eq_tsum_norm_lp_single_rpow`: for `1 < q < ∞`, the `p`-th
  power of the norm of a functional on `ℓ^q` is the sum of the `p`-th powers of the norms of its
  coordinate values.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapter 1.
-/

public section

noncomputable section

open scoped ENNReal ComplexConjugate ZeroAtInfty

namespace ContinuousLinearMap

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
  [p.HolderConjugate q]

/-- For `q = ∞` the coordinate values of a continuous linear functional `f` on `ℓ∞` at the unit
coordinate vectors `eᵢ` satisfy `∑ i ∈ s, ‖f eᵢ‖ ≤ ‖f‖` on every finite set `s`: restrict `f` to
`c₀(ι)`. -/
private theorem sum_norm_lp_single_top_le (f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) ∞))
    (s : Finset ι) : ∑ i ∈ s, ‖f (lp.single ∞ i 1)‖ ≤ ‖f‖ := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let J : C₀(ι, 𝕜) →L[𝕜] lp (fun _ : ι ↦ 𝕜) ∞ :=
    (ZeroAtInftyContinuousMap.toLpInfty 𝕜).toContinuousLinearMap
  have hJ (i : ι) : J (ZeroAtInftyContinuousMap.single i 1) = lp.single ∞ i 1 := by
    refine lp.ext (funext fun j ↦ ?_)
    simp only [J, LinearIsometry.coe_toContinuousLinearMap,
      ZeroAtInftyContinuousMap.toLpInfty_apply, ZeroAtInftyContinuousMap.single_apply,
      lp.single_apply, Pi.single_apply]
  have h := ZeroAtInftyContinuousMap.sum_norm_apply_single_one_le (f.comp J) s
  simp only [coe_comp, Function.comp_apply, hJ] at h
  have hJ1 : ‖J‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have h2 : ‖f.comp J‖ ≤ ‖f‖ :=
    (f.opNorm_comp_le J).trans (mul_le_of_le_one_right (norm_nonneg f) hJ1)
  exact h.trans h2

/-- For Hölder conjugate exponents `p` and `q` with `p < ∞`, the values of a continuous linear
functional `f` on `ℓ^q` at the unit coordinate vectors `eᵢ` satisfy
`∑ i ∈ s, ‖f eᵢ‖ ^ p ≤ ‖f‖ ^ p` on every finite set `s`. -/
theorem sum_norm_lp_single_rpow_le (hp : p ≠ ∞) (f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q))
    (s : Finset ι) :
    ∑ i ∈ s, ‖f (lp.single q i 1)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  rcases eq_or_ne q ∞ with rfl | hq
  · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
    simpa using sum_norm_lp_single_top_le f s
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := h.pos
  have hq₁ : 1 < q.toReal := h.symm.lt
  -- The real-power identities behind the extremal vector, for `t > 0`.
  have hsq {t : ℝ} (ht : 0 < t) : t ^ 2 * t ^ (p.toReal - 2) = t ^ p.toReal := by
    rw [← Real.rpow_two, ← Real.rpow_add ht, add_sub_cancel]
  have hpow {t : ℝ} (ht : 0 < t) : (t * t ^ (p.toReal - 2)) ^ q.toReal = t ^ p.toReal := by
    rw [← Real.rpow_one_add' ht.le (by linarith [h.lt]), ← Real.rpow_mul ht.le]
    convert congrArg (t ^ ·) h.sub_one_mul_conj using 2
    ring
  set c : ι → 𝕜 := fun i ↦ f (lp.single q i 1)
  -- Test `f` against the extremal vector with coordinates `conj (c i) * ‖c i‖ ^ (p - 2)` on `s`.
  set x : ι → 𝕜 := fun i ↦ conj (c i) * ((‖c i‖ ^ (p.toReal - 2) : ℝ) : 𝕜)
  have hcx (i : ι) : c i * x i = ((‖c i‖ ^ p.toReal : ℝ) : 𝕜) := by
    rcases eq_or_ne (c i) 0 with hc | hc
    · simp [x, hc, Real.zero_rpow hp₀.ne']
    · rw [← mul_assoc, RCLike.mul_conj]
      exact_mod_cast hsq (norm_pos_iff.2 hc)
  have hx (i : ι) : ‖x i‖ ^ q.toReal = ‖c i‖ ^ p.toReal := by
    rcases eq_or_ne (c i) 0 with hc | hc
    · simp [x, hc, Real.zero_rpow hp₀.ne', Real.zero_rpow (zero_lt_one.trans hq₁).ne']
    · have hc' := norm_pos_iff.2 hc
      simpa [x, abs_of_nonneg (Real.rpow_nonneg hc'.le _)] using hpow hc'
  set v : lp (fun _ : ι ↦ 𝕜) q := ∑ i ∈ s, lp.single q i (x i)
  set S := ∑ i ∈ s, ‖c i‖ ^ p.toReal
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hv : ‖v‖ ^ q.toReal = S := by
    rw [lp.norm_sum_single (zero_lt_one.trans hq₁)]
    exact Finset.sum_congr rfl fun i _ ↦ hx i
  have hfx (i : ι) : f (lp.single q i (x i)) = c i * x i := by
    rw [f.apply_lp_single, smul_eq_mul, mul_comm]
  have hfv : f v = (S : 𝕜) := by
    simp [v, S, map_sum, hfx, hcx]
  have hSv : ‖v‖ ^ q.toReal ≤ ‖f‖ * ‖v‖ := by
    rw [hv]
    simpa [hfv, abs_of_nonneg hS] using f.le_opNorm v
  -- From `‖v‖ ^ q ≤ ‖f‖ ‖v‖` deduce `‖v‖ ^ (q - 1) ≤ ‖f‖`, then raise to the power `p`.
  rcases (norm_nonneg v).eq_or_lt with hv₀ | hv₀
  · rw [← hv, ← hv₀, Real.zero_rpow (zero_lt_one.trans hq₁).ne']
    positivity
  have hle : ‖v‖ ^ (q.toReal - 1) ≤ ‖f‖ := by
    rw [Real.rpow_sub_one hv₀.ne', div_le_iff₀ hv₀]
    exact hSv
  calc S = (‖v‖ ^ (q.toReal - 1)) ^ p.toReal := by
        rw [← Real.rpow_mul hv₀.le, h.symm.sub_one_mul_conj, hv]
    _ ≤ ‖f‖ ^ p.toReal := Real.rpow_le_rpow (by positivity) hle hp₀.le

/-- For Hölder conjugate exponents `p` and `q`, the coordinate values `f eᵢ` of a continuous linear
functional `f` on `ℓ^q` form an `ℓᵖ` family. -/
theorem memℓp_lp_single (f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q)) :
    Memℓp (fun i ↦ f (lp.single q i 1)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact memℓp_infty f.bddAbove_range_norm_apply_lp_single
  · exact memℓp_gen' (f.sum_norm_lp_single_rpow_le hp)

/-- For Hölder conjugate exponents `p` and `q`, an `ℓᵖ` family `a` whose entries are the coordinate
values `f eᵢ` of a continuous linear functional `f` on `ℓ^q` has norm at most `‖f‖`. -/
theorem norm_le_opNorm_of_forall_eq_lp_single (f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q))
    (a : lp (fun _ : ι ↦ 𝕜) p) (ha : ∀ i, a i = f (lp.single q i 1)) : ‖a‖ ≤ ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact lp.norm_le_of_forall_le (norm_nonneg f) fun i ↦ ha i ▸ f.norm_apply_lp_single_le i
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
    refine lp.norm_le_of_forall_sum_le hp₀ (norm_nonneg f) fun s ↦ ?_
    simpa only [ha] using f.sum_norm_lp_single_rpow_le hp s

end ContinuousLinearMap

namespace lp

variable {𝕜 ι : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [p.HolderConjugate q]

omit [Fact (1 ≤ p)] in
/-- **Finite sums of coefficients bounded by duality.** For Hölder conjugate exponents `p` and
`q` with `p < ∞`, if the pairing `c ↦ ∑ i ∈ s, cᵢ zᵢ` with finitely many coefficients `zᵢ`
satisfies `‖∑ i ∈ s, cᵢ zᵢ‖ ≤ B ‖c‖_q` for every `c ∈ ℓ^q`, then `∑ i ∈ s, ‖zᵢ‖ ^ p ≤ B ^ p`. -/
theorem sum_norm_rpow_le_of_forall_norm_sum_mul_le (hp : p ≠ ∞) (s : Finset ι)
    (z : ι → 𝕜) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ c : lp (fun _ : ι ↦ 𝕜) q, ‖∑ i ∈ s, c i * z i‖ ≤ B * ‖c‖) :
    ∑ i ∈ s, ‖z i‖ ^ p.toReal ≤ B ^ p.toReal := by
  classical
  -- The pairing is a continuous linear functional on `ℓ^q` of norm at most `B`.
  let f : lp (fun _ : ι ↦ 𝕜) q →ₗ[𝕜] 𝕜 :=
    { toFun c := ∑ i ∈ s, c i * z i
      map_add' c d := by simp only [FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' a c := by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          mul_assoc] }
  have hf (i : ι) (hi : i ∈ s) : f.mkContinuous B h (lp.single q i 1) = z i := by
    simp [f, lp.single_apply, Pi.single_apply, hi]
  calc ∑ i ∈ s, ‖z i‖ ^ p.toReal
      = ∑ i ∈ s, ‖f.mkContinuous B h (lp.single q i 1)‖ ^ p.toReal :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hf i hi]
    _ ≤ ‖f.mkContinuous B h‖ ^ p.toReal := (f.mkContinuous B h).sum_norm_lp_single_rpow_le hp s
    _ ≤ B ^ p.toReal := by
        gcongr
        exact LinearMap.mkContinuous_norm_le _ hB _

omit [Fact (1 ≤ p)] in
/-- **Coordinates controlled by a bounded pairing.** For Hölder conjugate exponents `p` and `q`,
let `zᵢ` be coefficients whose finite pairings `c ↦ ∑ i ∈ s, cᵢ zᵢ` are bounded by `B ‖c‖_q` on
`ℓ^q`. Then every real family `x` with `‖xᵢ‖ ≤ A ‖zᵢ‖` lies in `ℓᵖ`, with norm at most `A B`. -/
theorem exists_memℓp_and_norm_le_of_forall_norm_sum_mul_le {x : ι → ℝ} (z : ι → 𝕜) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hxz : ∀ i, ‖x i‖ ≤ A * ‖z i‖)
    (h : ∀ (s : Finset ι) (c : lp (fun _ : ι ↦ 𝕜) q), ‖∑ i ∈ s, c i * z i‖ ≤ B * ‖c‖) :
    ∃ hx : Memℓp x p, ‖(⟨x, hx⟩ : lp (fun _ : ι ↦ ℝ) p)‖ ≤ A * B := by
  classical
  -- Each coefficient is bounded by `B`: pair with a unit coordinate vector.
  have hz (i : ι) : ‖z i‖ ≤ B := by
    simpa [lp.single_apply, lp.norm_single (zero_lt_one.trans_le Fact.out)] using
      h {i} (lp.single q i 1)
  have hle (i : ι) : ‖x i‖ ≤ A * B := (hxz i).trans (by gcongr; exact hz i)
  rcases eq_or_ne p ∞ with rfl | hp
  · exact ⟨memℓp_infty ⟨A * B, by rintro _ ⟨i, rfl⟩; exact hle i⟩,
      lp.norm_le_of_forall_le (by positivity) hle⟩
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
    have hsum (s : Finset ι) : ∑ i ∈ s, ‖x i‖ ^ p.toReal ≤ (A * B) ^ p.toReal := by
      calc ∑ i ∈ s, ‖x i‖ ^ p.toReal ≤ ∑ i ∈ s, (A * ‖z i‖) ^ p.toReal :=
            Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hxz i) hp0.le
        _ = A ^ p.toReal * ∑ i ∈ s, ‖z i‖ ^ p.toReal := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow hA (norm_nonneg _)
        _ ≤ A ^ p.toReal * B ^ p.toReal := by
            gcongr
            exact sum_norm_rpow_le_of_forall_norm_sum_mul_le hp s z hB (h s)
        _ = (A * B) ^ p.toReal := (Real.mul_rpow hA hB).symm
    exact ⟨memℓp_gen' hsum, lp.norm_le_of_forall_sum_le hp0 (by positivity) hsum⟩

variable (𝕜 ι p q)

/-- The isometric duality between `ℓᵖ` and the continuous dual of `ℓ^q`, for Hölder conjugate
exponents `p` and `q` with `q < ∞`. It sends `a` to the functional `x ↦ ∑' i, a i * x i`. -/
def dualEquiv (hq : q ≠ ∞) :
    lp (fun _ : ι ↦ 𝕜) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q) := by
  classical
  have hmul : ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : NNReal) : ℝ) := by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜
  let P : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q) :=
    dualPairing (𝕜 := 𝕜) p q (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (fun _ ↦ hmul)
  have hP (a : lp (fun _ : ι ↦ 𝕜) p) (i : ι) : P a (lp.single q i 1) = a i := by
    simp only [P, dualPairing_apply, ContinuousLinearMap.mul_apply', lp.single_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  have hnorm (a : lp (fun _ : ι ↦ 𝕜) p) : ‖P a‖ = ‖a‖ := by
    refine le_antisymm ((P.le_opNorm a).trans ?_)
      ((P a).norm_le_opNorm_of_forall_eq_lp_single a fun i ↦ (hP a i).symm)
    simpa using mul_le_mul_of_nonneg_right
      (norm_dualPairing (p := p) (q := q) (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜)
        (fun _ ↦ hmul)) (norm_nonneg a)
  refine LinearIsometryEquiv.ofSurjective { P.toLinearMap with norm_map' := hnorm } fun f ↦ ?_
  refine ⟨⟨fun i ↦ f (lp.single q i 1), f.memℓp_lp_single⟩, ContinuousLinearMap.ext fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, P, dualPairing_apply,
    ContinuousLinearMap.mul_apply']
  simpa only [lp.coe_mk, smul_eq_mul, mul_comm] using (f.hasSum_smul_lp_single hq x).tsum_eq

variable {𝕜 ι p q}

/-- The forward duality map is the scalar series pairing. -/
theorem dualEquiv_apply (hq : q ≠ ∞) (a : lp (fun _ : ι ↦ 𝕜) p) (x : lp (fun _ : ι ↦ 𝕜) q) :
    dualEquiv 𝕜 ι p q hq a x = ∑' i, a i * x i := by
  rfl

variable [DecidableEq ι]

/-- On a coordinate vector, the functional of an `ℓᵖ` family is multiplication by that
coordinate. -/
@[simp]
theorem dualEquiv_apply_single (hq : q ≠ ∞) (a : lp (fun _ : ι ↦ 𝕜) p) (i : ι) (z : 𝕜) :
    dualEquiv 𝕜 ι p q hq a (lp.single q i z) = a i * z := by
  simp [dualEquiv_apply, lp.single_apply, Pi.single_apply]

/-- The inverse duality map records a functional's values on the unit coordinate vectors. -/
@[simp]
theorem dualEquiv_symm_apply (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q))
    (i : ι) : (dualEquiv 𝕜 ι p q hq).symm f i = f (lp.single q i 1) := by
  have h := congrArg (fun g : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q) ↦
    g (lp.single q i 1)) ((dualEquiv 𝕜 ι p q hq).apply_symm_apply f)
  rwa [dualEquiv_apply_single, mul_one] at h

end lp

namespace ContinuousLinearMap

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
  [p.HolderConjugate q]

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the `p`-th power of the norm of a functional
on `ℓ^q` is the sum of the `p`-th powers of the norms of its coordinate values. -/
theorem norm_rpow_eq_tsum_norm_lp_single_rpow (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) q)) :
    ‖f‖ ^ p.toReal = ∑' i, ‖f (lp.single q i 1)‖ ^ p.toReal := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [← (lp.dualEquiv 𝕜 ι p q hq).symm.norm_map f,
    lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp)]
  simp only [lp.dualEquiv_symm_apply]

end ContinuousLinearMap
