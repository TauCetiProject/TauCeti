/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.InfiniteSum.NeumannSeries

/-!
# The image of a twisted difference `φ - c • ρ` between two spaces

Let `φ, ρ : V → W` be continuous additive maps from a complete normed group `V` to a Hausdorff
topological group `W`. Let `μ` be an automorphism of `V` which scales the norm by a factor `r` and
is compatible with a permutation of `W` through `φ` and through `ρ`. Two series give elements of
the image of `x ↦ φ x - ρ (μ x)`.

* If `φ (a (j + 1)) = ρ (a j)` for a sequence `a` in `V` with `‖a j‖ ≤ C * s ^ j` and `r * s < 1`,
  then `∑ μ ^ j (a j)` is a preimage of `φ (a 0)`.
* If `ρ (b (j + 1)) = φ (b j)` for a sequence `b` in `V` with `‖b j‖ ≤ C * t ^ j` and `t < r`,
  then `-∑ μ ^ (-j - 1) (b j)` is a preimage of `ρ (b 0)`.

If `V = W`, `ρ` is the identity and `φ` is invertible, then `a j = φ ^ (-j) (a 0)` and
`b j = φ ^ j (b 0)`. In general `V` and `W` may be different spaces, so `φ` need not be an
endomorphism. All estimates are in the norm of `V`.

## The example of the Fargues–Fontaine curve

Let `E` be a nonarchimedean local field with ring of integers `𝒪_E`, uniformizer `π` and residue
field `𝔽_q`. Let `S = Spa(R, R⁺)` be an affinoid perfectoid space over `𝔽_q` with a
pseudouniformizer `ϖ`, and let `B_I` be the Banach algebra of functions on the annulus `Y_{S,I}`
for a compact interval `I ⊆ (0, ∞)`. The Frobenius changes the radius, so it is no endomorphism of
`B_I`. The curve is glued from `Y_{S,[1,q]}` along `φ : Y_{S,[1,1]} ≅ Y_{S,[q,q]}`. So the spaces
are `V = B_{[1,q]}` and `W = B_{[1,1]}`, the map `ρ` is the restriction, `φ` is the Frobenius
`B_{[1,q]} → B_{[1,1]}`, and `μ` is multiplication by `π ^ n` with `n > 0`. The surjectivity of
`φ - π ^ n • ρ` gives `H¹(X_S, 𝒪(n)) = 0`. In the cited proof, an element of `W` is a sum of an
element of `B_{[0,1]}[1/π]`, which has a bounded sequence `a`, and an element of `[ϖ] B_{[1,∞]}`,
which has a decaying sequence `b`. Here `B_{[0,1]}` and `B_{[1,∞]}` are the functions on the
affinoid subsets `|π| ≤ |[ϖ]| ≠ 0` and `|[ϖ]| ≤ |π| ≠ 0` of `Spa W_{𝒪_E}(R⁺)`.

This file contains only the summation of the two series. It does not construct the rings `B_I`,
and it does not prove the decomposition of the elements of `W`.

## Main results

* `AddMonoidHom.apply_mem_range_sub_of_norm_le` and `AddMonoidHom.apply_mem_range_sub_of_le_norm`:
  the two series above, one for an element `φ (a 0)` and one for an element `ρ (b 0)`.
* `AddMonoidHom.add_mem_range_sub_of_norm_eq_mul`: for sequences `a` and `b` as above, the sum
  `φ (a 0) + ρ (b 0)` is in the image of `x ↦ φ x - ρ (μ x)`.
* `ContinuousLinearMap.add_mem_range_sub_smul_of_norm_le`: the same for `x ↦ φ x - c • ρ x`, where
  `φ` and `ρ` are continuous linear maps, `c` is a scalar, `‖c‖ * s < 1` and `t < ‖c‖`.
* `AddMonoidHom.sub_surjective_of_norm_eq_mul`: if `r < 1` and every `y : W` is such a sum
  `φ (a 0) + ρ (b 0)` with a bounded sequence `a`, then `x ↦ φ x - ρ (μ x)` is surjective.
* `ContinuousLinearMap.sub_smul_surjective_of_norm_lt_one`: if `‖c‖ < 1` and every `y : W` is such
  a sum `φ (a 0) + ρ (b 0)` with a bounded sequence `a`, then `x ↦ φ x - c • ρ x` is surjective.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Proposition II.2.5 (iii).
-/

public section

open scoped NNReal

namespace AddMonoidHom

variable {V W : Type*} [NormedAddCommGroup V] [CompleteSpace V] [AddCommGroup W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [T2Space W]

/-- The series for `φ`: let `μ` be an endomorphism of `V` with `‖μ x‖ ≤ r * ‖x‖`, compatible with a
map `ν` of `W` through `φ` and `ρ`. If `φ (a (j + 1)) = ρ (a j)` and `‖a j‖ ≤ C * s ^ j` with
`r * s < 1`, then `φ (a 0)` is in the image of `x ↦ φ x - ρ (μ x)`. A preimage is
`∑ μ ^ j (a j)`. -/
theorem apply_mem_range_sub_of_norm_le (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V →+ V) {ν : W → W} (hφμ : Function.Semiconj φ μ ν) (hρμ : Function.Semiconj ρ μ ν)
    {r s : ℝ≥0} (hrs : r * s < 1) (hμ : ∀ x, ‖μ x‖ ≤ r * ‖x‖) {a : ℕ → V} {C : ℝ}
    (ha : ∀ j, φ (a (j + 1)) = ρ (a j)) (haC : ∀ j, ‖a j‖ ≤ C * s ^ j) :
    φ (a 0) ∈ Set.range fun x => φ x - ρ (μ x) := by
  have hpow : ∀ (j : ℕ) (x : V), ‖μ^[j] x‖ ≤ r ^ j * ‖x‖ := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (hμ _).trans (by gcongr)
  let f : ℕ → V := fun j => μ^[j] (a j)
  have hf : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r * s).coe_nonneg hrs).mul_left C) fun j => ?_
    calc ‖f j‖ ≤ r ^ j * ‖a j‖ := hpow _ _
      _ ≤ r ^ j * (C * s ^ j) := by gcongr; exact haC j
      _ = C * ((r * s : ℝ≥0) : ℝ) ^ j := by rw [NNReal.coe_mul, mul_pow]; ring
  have hstep : ∀ j, φ (f (j + 1)) = ρ (μ (f j)) := fun j => by
    simp only [f]
    rw [(hφμ.iterate_right (j + 1)).eq, ha, ← (hρμ.iterate_right (j + 1)).eq,
      Function.iterate_succ_apply']
  have hsum : φ (∑' j, f j) = ρ (μ (∑' j, f j)) + φ (f 0) :=
    hf.hasSum.map_eq_map_add_map_zero (M := ρ.comp μ) hφ
      (hρ.comp (AddMonoidHomClass.continuous_of_bound μ r hμ)) hstep
  have hf0 : f 0 = a 0 := by simp only [f, Function.iterate_zero_apply]
  exact ⟨∑' j, f j, by simp only [hsum, hf0, add_sub_cancel_left]⟩

/-- The series for `ρ`: let `μ` be an automorphism of `V` with `r * ‖x‖ ≤ ‖μ x‖`, compatible with a
permutation `ν` of `W` through `φ` and `ρ`. If `ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ C * t ^ j`
with `t < r`, then `ρ (b 0)` is in the image of `x ↦ φ x - ρ (μ x)`. A preimage is
`-∑ μ ^ (-j - 1) (b j)`. -/
theorem apply_mem_range_sub_of_le_norm (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) {ν : W ≃ W} (hφμ : Function.Semiconj φ μ ν) (hρμ : Function.Semiconj ρ μ ν)
    {r t : ℝ≥0} (htr : t < r) (hμ : ∀ x, r * ‖x‖ ≤ ‖μ x‖) {b : ℕ → V} {C : ℝ}
    (hb : ∀ j, ρ (b (j + 1)) = φ (b j)) (hbC : ∀ j, ‖b j‖ ≤ C * t ^ j) :
    ρ (b 0) ∈ Set.range fun x => φ x - ρ (μ x) := by
  have hr : 0 < r := zero_le.trans_lt htr
  have hμ' : ∀ x, ‖μ.symm x‖ ≤ (r⁻¹ : ℝ≥0) * ‖x‖ := fun x => by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ (NNReal.coe_pos.2 hr)]
    simpa only [μ.apply_symm_apply] using hμ (μ.symm x)
  -- this is the series for `φ`, applied to `ρ`, `φ` and `μ.symm`
  obtain ⟨x, hx⟩ := ρ.apply_mem_range_sub_of_norm_le φ hρ hφ μ.symm.toAddMonoidHom
    (hρμ.inverses_right μ.apply_symm_apply ν.symm_apply_apply)
    (hφμ.inverses_right μ.apply_symm_apply ν.symm_apply_apply)
    ((inv_mul_lt_one₀ hr).2 htr) hμ' hb hbC
  refine ⟨-μ.symm x, ?_⟩
  simp only [← hx, map_neg, μ.apply_symm_apply, AddEquiv.coe_toAddMonoidHom]
  abel

/-- Let `μ` be an automorphism of `V` with `‖μ x‖ = r * ‖x‖`, compatible with a permutation `ν` of
`W` through `φ` and `ρ`. If `φ (a (j + 1)) = ρ (a j)` and `‖a j‖ ≤ C * s ^ j` with `r * s < 1`, and
if `ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ D * t ^ j` with `t < r`, then `φ (a 0) + ρ (b 0)` is in
the image of `x ↦ φ x - ρ (μ x)`. -/
theorem add_mem_range_sub_of_norm_eq_mul (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) {ν : W ≃ W} (hφμ : Function.Semiconj φ μ ν) (hρμ : Function.Semiconj ρ μ ν)
    {r s t : ℝ≥0} (hrs : r * s < 1) (htr : t < r) (hμ : ∀ x, ‖μ x‖ = r * ‖x‖)
    {a b : ℕ → V} {C D : ℝ}
    (ha : ∀ j, φ (a (j + 1)) = ρ (a j)) (haC : ∀ j, ‖a j‖ ≤ C * s ^ j)
    (hb : ∀ j, ρ (b (j + 1)) = φ (b j)) (hbD : ∀ j, ‖b j‖ ≤ D * t ^ j) :
    φ (a 0) + ρ (b 0) ∈ Set.range fun x => φ x - ρ (μ x) := by
  obtain ⟨x, hx⟩ := φ.apply_mem_range_sub_of_norm_le ρ hφ hρ μ.toAddMonoidHom hφμ hρμ hrs
    (fun x => (hμ x).le) ha haC
  obtain ⟨z, hz⟩ := φ.apply_mem_range_sub_of_le_norm ρ hφ hρ μ hφμ hρμ htr
    (fun x => (hμ x).ge) hb hbD
  refine ⟨x + z, ?_⟩
  simp only [← hx, ← hz, map_add, AddEquiv.coe_toAddMonoidHom]
  abel

/-- Let `μ` be an automorphism of `V` with `‖μ x‖ = r * ‖x‖` and `r < 1`, compatible with a
permutation `ν` of `W` through `φ` and `ρ`. If every `y : W` is a sum `φ (a 0) + ρ (b 0)` for a
bounded sequence `a` with `φ (a (j + 1)) = ρ (a j)` and a sequence `b` with
`ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ C * t ^ j` for some `t < r`, then `x ↦ φ x - ρ (μ x)` is
surjective. -/
theorem sub_surjective_of_norm_eq_mul (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) {ν : W ≃ W} (hφμ : Function.Semiconj φ μ ν) (hρμ : Function.Semiconj ρ μ ν)
    {r : ℝ≥0} (hr : r < 1) (hμ : ∀ x, ‖μ x‖ = r * ‖x‖)
    (h : ∀ y : W, ∃ (a b : ℕ → V) (C : ℝ) (t : ℝ≥0), y = φ (a 0) + ρ (b 0) ∧ t < r ∧
      (∀ j, φ (a (j + 1)) = ρ (a j)) ∧ (∀ j, ‖a j‖ ≤ C) ∧
      (∀ j, ρ (b (j + 1)) = φ (b j)) ∧ ∀ j, ‖b j‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - ρ (μ x) := by
  intro y
  obtain ⟨a, b, C, t, rfl, htr, ha, haC, hb, hbC⟩ := h y
  exact φ.add_mem_range_sub_of_norm_eq_mul ρ hφ hρ μ hφμ hρμ (s := 1) (by rwa [mul_one]) htr hμ
    ha (by simpa using haC) hb hbC

end AddMonoidHom

namespace ContinuousLinearMap

variable {E V W : Type*} [NormedField E] [NormedAddCommGroup V] [NormedSpace E V] [CompleteSpace V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [T2Space W] [Module E W]

/-- Let `φ, ρ : V → W` be continuous linear maps and `c` a scalar. If `φ (a (j + 1)) = ρ (a j)` and
`‖a j‖ ≤ C * s ^ j` with `‖c‖ * s < 1`, and if `ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ D * t ^ j`
with `t < ‖c‖`, then `φ (a 0) + ρ (b 0)` is in the image of `x ↦ φ x - c • ρ x`. The condition
`t < ‖c‖` implies `c ≠ 0`. -/
theorem add_mem_range_sub_smul_of_norm_le (φ ρ : V →L[E] W) {c : E} {s t : ℝ≥0}
    (hcs : ‖c‖₊ * s < 1) (htc : t < ‖c‖₊) {a b : ℕ → V} {C D : ℝ}
    (ha : ∀ j, φ (a (j + 1)) = ρ (a j)) (haC : ∀ j, ‖a j‖ ≤ C * s ^ j)
    (hb : ∀ j, ρ (b (j + 1)) = φ (b j)) (hbD : ∀ j, ‖b j‖ ≤ D * t ^ j) :
    φ (a 0) + ρ (b 0) ∈ Set.range fun x => φ x - c • ρ x := by
  have hc0 : c ≠ 0 := nnNorm_pos.1 (zero_le.trans_lt htc)
  let μ : V ≃+ V := DistribMulAction.toAddEquiv V (Units.mk0 c hc0)
  let ν : W ≃+ W := DistribMulAction.toAddEquiv W (Units.mk0 c hc0)
  have hμ : ∀ x, μ x = c • x := fun x => by
    rw [DistribMulAction.toAddEquiv_apply, Units.smul_mk0]
  have hν : ∀ y, ν y = c • y := fun y => by
    rw [DistribMulAction.toAddEquiv_apply, Units.smul_mk0]
  have key := (φ : V →+ W).add_mem_range_sub_of_norm_eq_mul (ρ : V →+ W) φ.continuous ρ.continuous
    μ (ν := ν.toEquiv) (fun x => by simp [hμ, hν]) (fun x => by simp [hμ, hν]) hcs htc
    (fun x => by rw [hμ, norm_smul, coe_nnNorm]) ha haC hb hbD
  simpa [hμ] using key

/-- Let `φ, ρ : V → W` be continuous linear maps and `c` a scalar with `‖c‖ < 1`. If every `y : W`
is a sum `φ (a 0) + ρ (b 0)` for a bounded sequence `a` with `φ (a (j + 1)) = ρ (a j)` and a
sequence `b` with `ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ C * t ^ j` for some `t < ‖c‖`, then
`x ↦ φ x - c • ρ x` is surjective. -/
theorem sub_smul_surjective_of_norm_lt_one (φ ρ : V →L[E] W) {c : E} (hc : ‖c‖₊ < 1)
    (h : ∀ y : W, ∃ (a b : ℕ → V) (C : ℝ) (t : ℝ≥0), y = φ (a 0) + ρ (b 0) ∧ t < ‖c‖₊ ∧
      (∀ j, φ (a (j + 1)) = ρ (a j)) ∧ (∀ j, ‖a j‖ ≤ C) ∧
      (∀ j, ρ (b (j + 1)) = φ (b j)) ∧ ∀ j, ‖b j‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - c • ρ x := by
  intro y
  obtain ⟨a, b, C, t, rfl, htc, ha, haC, hb, hbC⟩ := h y
  exact φ.add_mem_range_sub_smul_of_norm_le ρ (s := 1) (by rwa [mul_one]) htc
    ha (by simpa using haC) hb hbC

end ContinuousLinearMap
