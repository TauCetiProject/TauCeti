/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.Algebra.InfiniteSum.NeumannSeries

/-!
# The image of a twisted difference `φ - c • ρ` between two spaces

Let `φ, ρ : V → W` be continuous additive maps from a complete seminormed group `V` to a Hausdorff
topological group `W`. Let `μ` be an automorphism of `V` which scales the norm by a factor `r` and
is compatible with an injective map of `W` through `φ` and through `ρ`. Two series give elements of
the image of `x ↦ φ x - ρ (μ x)`.

* If `φ (a (j + 1)) = ρ (a j)` for a sequence `a` in `V` with `‖a j‖ ≤ C * s ^ j` and `r * s < 1`,
  then `∑ μ ^ j (a j)` is a preimage of `φ (a 0)`.
* If `ρ (b (j + 1)) = φ (b j)` for a sequence `b` in `V` with `‖b j‖ ≤ C * t ^ j` and `t < r`,
  then `-∑ μ ^ (-j - 1) (b j)` is a preimage of `ρ (b 0)`.

If `V = W`, `ρ` is the identity and `φ` is invertible, then `a j = φ ^ (-j) (a 0)` and
`b j = φ ^ j (b 0)`. In general `V` and `W` may be different spaces, so `φ` need not be an
endomorphism. All estimates are in the seminorm of `V`.

The last section is about cyclic systems of such differences, that is, about maps `T` on
`Fin (n + 1) → V` with components `T x 0 = ν (φ (x n)) - ρ (x 0)` and
`T x (i + 1) = φ (x i) - ρ (x (i + 1))`. There the surjectivity is proved by successive
approximation, and no sequences `a` and `b` are needed: it suffices to split the elements of `W`
approximately, with bounds for `ρ` on the first part and for `φ` on the second part.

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

In the same way, a cyclic system with `ν` and `μ` the multiplications by `π ^ (-d)` and `π ^ d` is
the complex of the bundle `𝒪(d / (n + 1))` for `d > 0`.

This file does not construct the rings `B_I`, and it does not prove a decomposition of the elements
of `W`. For the interval rings of ramified Witt vectors, the splitting and the resulting
surjectivity are in `TauCeti.RingTheory.WittVector.Ramified.IntervalRing.StandardCohomology`.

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
* `AddMonoidHom.exists_forall_apply_eq_norm_le_of_cyclic`: surjectivity of a cyclic system, with a
  bound for the preimages, if the elements of `W` can be split approximately.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Proposition II.2.5 (iii).
-/

public section

open IsUltrametricDist
open scoped NNReal

namespace AddMonoidHom

variable {V W : Type*} [SeminormedAddCommGroup V] [CompleteSpace V] [AddCommGroup W]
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
  have hpow : ∀ (j : ℕ) (x : V), ‖μ^[j] x‖ ≤ r ^ j * ‖x‖ := fun j x =>
    le_geom (u := fun k => ‖μ^[k] x‖) r.coe_nonneg j fun k _ => by
      simpa only [Function.iterate_succ_apply'] using hμ (μ^[k] x)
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

/-- The series for `ρ`: let `μ` be an automorphism of `V` with `r * ‖x‖ ≤ ‖μ x‖`, compatible with
an injective map `ν` of `W` through `φ` and `ρ`. If `ρ (b (j + 1)) = φ (b j)` and
`‖b j‖ ≤ C * t ^ j` with `t < r`, then `ρ (b 0)` is in the image of `x ↦ φ x - ρ (μ x)`. A preimage
is `-∑ μ ^ (-j - 1) (b j)`. -/
theorem apply_mem_range_sub_of_le_norm (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) {ν : W → W} (hν : Function.Injective ν) (hφμ : Function.Semiconj φ μ ν)
    (hρμ : Function.Semiconj ρ μ ν)
    {r t : ℝ≥0} (htr : t < r) (hμ : ∀ x, r * ‖x‖ ≤ ‖μ x‖) {b : ℕ → V} {C : ℝ}
    (hb : ∀ j, ρ (b (j + 1)) = φ (b j)) (hbC : ∀ j, ‖b j‖ ≤ C * t ^ j) :
    ρ (b 0) ∈ Set.range fun x => φ x - ρ (μ x) := by
  have hr : 0 < r := zero_le.trans_lt htr
  have hμ' : ∀ x, ‖μ.symm x‖ ≤ (r⁻¹ : ℝ≥0) * ‖x‖ := fun x => by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ (NNReal.coe_pos.2 hr)]
    simpa only [μ.apply_symm_apply] using hμ (μ.symm x)
  -- this is the series for `φ`, applied to `ρ`, `φ` and `μ.symm`
  obtain ⟨x, hx⟩ := ρ.apply_mem_range_sub_of_norm_le φ hρ hφ μ.symm.toAddMonoidHom
    (hρμ.inverses_right μ.apply_symm_apply (Function.leftInverse_invFun hν))
    (hφμ.inverses_right μ.apply_symm_apply (Function.leftInverse_invFun hν))
    ((inv_mul_lt_one₀ hr).2 htr) hμ' hb hbC
  refine ⟨-μ.symm x, ?_⟩
  simp only [← hx, map_neg, μ.apply_symm_apply, AddEquiv.coe_toAddMonoidHom]
  abel

/-- Let `μ` be an automorphism of `V` with `‖μ x‖ = r * ‖x‖`, compatible with an injective map
`ν` of `W` through `φ` and `ρ`. If `φ (a (j + 1)) = ρ (a j)` and `‖a j‖ ≤ C * s ^ j` with
`r * s < 1`, and if `ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ D * t ^ j` with `t < r`, then
`φ (a 0) + ρ (b 0)` is in the image of `x ↦ φ x - ρ (μ x)`. -/
theorem add_mem_range_sub_of_norm_eq_mul (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) {ν : W → W} (hν : Function.Injective ν) (hφμ : Function.Semiconj φ μ ν)
    (hρμ : Function.Semiconj ρ μ ν)
    {r s t : ℝ≥0} (hrs : r * s < 1) (htr : t < r) (hμ : ∀ x, ‖μ x‖ = r * ‖x‖)
    {a b : ℕ → V} {C D : ℝ}
    (ha : ∀ j, φ (a (j + 1)) = ρ (a j)) (haC : ∀ j, ‖a j‖ ≤ C * s ^ j)
    (hb : ∀ j, ρ (b (j + 1)) = φ (b j)) (hbD : ∀ j, ‖b j‖ ≤ D * t ^ j) :
    φ (a 0) + ρ (b 0) ∈ Set.range fun x => φ x - ρ (μ x) := by
  have h1 := φ.apply_mem_range_sub_of_norm_le ρ hφ hρ μ.toAddMonoidHom hφμ hρμ hrs
    (fun x => (hμ x).le) ha haC
  have h2 := φ.apply_mem_range_sub_of_le_norm ρ hφ hρ μ hν hφμ hρμ htr
    (fun x => (hμ x).ge) hb hbD
  exact (φ - ρ.comp μ.toAddMonoidHom).range.add_mem h1 h2

/-- Let `μ` be an automorphism of `V` with `‖μ x‖ = r * ‖x‖` and `r < 1`, compatible with
an injective map `ν` of `W` through `φ` and `ρ`. If every `y : W` is a sum `φ (a 0) + ρ (b 0)` for a
bounded sequence `a` with `φ (a (j + 1)) = ρ (a j)` and a sequence `b` with
`ρ (b (j + 1)) = φ (b j)` and `‖b j‖ ≤ C * t ^ j` for some `t < r`, then `x ↦ φ x - ρ (μ x)` is
surjective. -/
theorem sub_surjective_of_norm_eq_mul (φ ρ : V →+ W) (hφ : Continuous φ) (hρ : Continuous ρ)
    (μ : V ≃+ V) {ν : W → W} (hν : Function.Injective ν) (hφμ : Function.Semiconj φ μ ν)
    (hρμ : Function.Semiconj ρ μ ν)
    {r : ℝ≥0} (hr : r < 1) (hμ : ∀ x, ‖μ x‖ = r * ‖x‖)
    (h : ∀ y : W, ∃ (a b : ℕ → V) (C : ℝ) (t : ℝ≥0), y = φ (a 0) + ρ (b 0) ∧ t < r ∧
      (∀ j, φ (a (j + 1)) = ρ (a j)) ∧ (∀ j, ‖a j‖ ≤ C) ∧
      (∀ j, ρ (b (j + 1)) = φ (b j)) ∧ ∀ j, ‖b j‖ ≤ C * t ^ j) :
    Function.Surjective fun x => φ x - ρ (μ x) := by
  intro y
  obtain ⟨a, b, C, t, rfl, htr, ha, haC, hb, hbC⟩ := h y
  exact φ.add_mem_range_sub_of_norm_eq_mul ρ hφ hρ μ hν hφμ hρμ (s := 1) (by rwa [mul_one]) htr hμ
    ha (by simpa using haC) hb hbC

end AddMonoidHom

namespace ContinuousLinearMap

variable {E V W : Type*} [NormedField E] [SeminormedAddCommGroup V] [NormedSpace E V]
  [CompleteSpace V] [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [T2Space W]
  [Module E W]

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
  let μ : V ≃+ V := DistribMulAction.toAddEquiv₀ V c hc0
  have hμ : ∀ x, μ x = c • x := fun _ => rfl
  simpa only [AddMonoidHom.coe_ofClass, hμ, map_smul] using
    (φ : V →+ W).add_mem_range_sub_of_norm_eq_mul (ρ : V →+ W) φ.continuous ρ.continuous μ
      (ν := (c • ·)) (MulAction.injective₀ hc0) (fun x => by simp [hμ]) (fun x => by simp [hμ])
      hcs htc (fun x => by rw [hμ, norm_smul, coe_nnNorm]) ha haC hb hbD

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

/-! ### Cyclic systems of twisted differences -/

namespace AddMonoidHom

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedAddCommGroup W] [IsUltrametricDist W]

/-- The error in one approximation step for a cyclic system. If every component `y i` is
approximately `φ (a i) + ρ (b i)`, then `y` is approximately the image of the vector which has
`a (i + 1) - b i` at the index `i`, where `μ (a 0)` replaces `a (n + 1)`. -/
private theorem norm_sub_cyclic_apply_le {n : ℕ} {φ ρ : V →+ W} {μ : V → V} {ν : W →+ W}
    {T : (Fin (n + 1) → V) →+ (Fin (n + 1) → W)}
    (hT0 : ∀ x, T x 0 = ν (φ (x (Fin.last n))) - ρ (x 0))
    (hTs : ∀ x (i : Fin n), T x i.succ = φ (x i.castSucc) - ρ (x i.succ))
    {w ε : ℝ≥0} (hw : 0 < w) (hφμ : ∀ x, ν (φ (μ x)) = φ x)
    (hν : ∀ y, w ^ (n + 1) * ‖ν y‖ ≤ ‖y‖) (hρμ : ∀ x, ‖ρ (μ x)‖ ≤ w ^ (n + 1) * ‖ρ x‖)
    {y : Fin (n + 1) → W} {a b : Fin (n + 1) → V}
    (hab : ∀ i, ‖y i - φ (a i) - ρ (b i)‖ ≤ ε * w ^ (i : ℕ))
    (ha : ∀ i, w * ‖ρ (a i)‖ ≤ ε * w ^ (i : ℕ)) (hb : ∀ i, ‖φ (b i)‖ ≤ ε * w ^ ((i : ℕ) + 1))
    (i : Fin (n + 1)) :
    ‖(y - T fun i ↦ Fin.lastCases (μ (a 0)) (fun j ↦ a j.succ) i - b i) i‖ ≤
      ε * w ^ (i : ℕ) := by
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.2 hw
  have hfirst : ‖ρ (Fin.lastCases (motive := fun _ ↦ V) (μ (a 0)) (fun j ↦ a j.succ) i)‖ ≤
      ε * w ^ (i : ℕ) := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, Fin.val_last]
      calc ‖ρ (μ (a 0))‖ ≤ w ^ n * (w * ‖ρ (a 0)‖) := (hρμ _).trans_eq (by ring)
        _ ≤ w ^ n * ε := by gcongr; simpa using ha 0
        _ = ε * w ^ n := mul_comm _ _
    | cast j =>
      rw [Fin.lastCases_castSucc, Fin.val_castSucc]
      refine le_of_mul_le_mul_left ((ha j.succ).trans_eq ?_) hw'
      rw [Fin.val_succ, pow_succ]
      ring
  -- It remains to split off the error in index `i` and the second part of `y (i - 1)`.
  suffices H : ∃ z, ‖z‖ ≤ ε * w ^ (i : ℕ) ∧
      (y - T fun i ↦ Fin.lastCases (μ (a 0)) (fun j ↦ a j.succ) i - b i) i =
        y i - φ (a i) - ρ (b i) + z +
          ρ (Fin.lastCases (motive := fun _ ↦ V) (μ (a 0)) (fun j ↦ a j.succ) i) by
    obtain ⟨z, hz, h⟩ := H
    rw [h]
    exact (norm_add_le_max _ _).trans
      (max_le ((norm_add_le_max _ _).trans (max_le (hab i) hz)) hfirst)
  induction i using Fin.cases with
  | zero =>
    refine ⟨ν (φ (b (Fin.last n))), ?_, ?_⟩
    · refine le_of_mul_le_mul_left ((hν _).trans ((hb _).trans_eq ?_)) (pow_pos hw' (n + 1))
      simp [mul_comm]
    · rw [Pi.sub_apply, hT0]
      simp only [Fin.lastCases_last, map_sub, hφμ]
      abel
  | succ i =>
    refine ⟨φ (b i.castSucc), by simpa using hb i.castSucc, ?_⟩
    rw [Pi.sub_apply, hTs]
    simp only [Fin.lastCases_castSucc, map_sub]
    abel

/-- One approximation step for a cyclic system: if the components of `y` are at most `M * w ^ i`,
then `y` is the image of some `x` up to an error whose components are at most `θ * M * w ^ i`. -/
private theorem exists_forall_norm_sub_cyclic_le {n : ℕ} {φ ρ : V →+ W} {μ : V → V} {ν : W →+ W}
    {T : (Fin (n + 1) → V) →+ (Fin (n + 1) → W)}
    (hT0 : ∀ x, T x 0 = ν (φ (x (Fin.last n))) - ρ (x 0))
    (hTs : ∀ x (i : Fin n), T x i.succ = φ (x i.castSucc) - ρ (x i.succ))
    {w θ D K : ℝ≥0} (hw : 0 < w) (hφμ : ∀ x, ν (φ (μ x)) = φ x)
    (hν : ∀ y, w ^ (n + 1) * ‖ν y‖ ≤ ‖y‖) (hρμ : ∀ x, ‖ρ (μ x)‖ ≤ w ^ (n + 1) * ‖ρ x‖)
    (hμ : ∀ x, ‖μ x‖ ≤ K * ‖x‖)
    (h : ∀ y, ∃ a b, ‖y - φ a - ρ b‖ ≤ θ * ‖y‖ ∧ w * ‖ρ a‖ ≤ θ * ‖y‖ ∧
      ‖φ b‖ ≤ θ * w * ‖y‖ ∧ ‖a‖ ≤ D * ‖y‖ ∧ ‖b‖ ≤ D * ‖y‖) :
    ∃ C : ℝ≥0, ∀ (y : Fin (n + 1) → W) (M : ℝ≥0), (∀ i, ‖y i‖ ≤ M * w ^ (i : ℕ)) →
      ∃ x, ‖x‖ ≤ C * M ∧ ∀ i, ‖(y - T x) i‖ ≤ θ * M * w ^ (i : ℕ) := by
  -- `B` bounds the weights `w ^ i`.
  obtain ⟨B, hB⟩ := Finite.exists_le fun i : Fin (n + 1) ↦ w ^ (i : ℕ)
  replace hB (i : Fin (n + 1)) : (w : ℝ) ^ (i : ℕ) ≤ B := by exact_mod_cast hB i
  refine ⟨(K + 2) * (D * B), fun y M hy ↦ ?_⟩
  choose a b hab ha hb haD hbD using fun i ↦ h (y i)
  have hDB {z : V} (i) (hz : ‖z‖ ≤ D * ‖y i‖) : ‖z‖ ≤ D * B * M := by
    calc ‖z‖ ≤ D * (M * w ^ (i : ℕ)) := hz.trans (by gcongr; exact hy i)
      _ ≤ D * (M * B) := by gcongr; exact hB i
      _ = D * B * M := by ring
  have hθ (i) : θ * ‖y i‖ ≤ (θ * M : ℝ≥0) * w ^ (i : ℕ) := by
    rw [NNReal.coe_mul, mul_assoc]
    gcongr
    exact hy i
  refine ⟨fun i ↦ Fin.lastCases (μ (a 0)) (fun j ↦ a j.succ) i - b i,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (norm_sub_le _ _).trans ?_, fun i ↦ ?_⟩
  · have hD : (0 : ℝ) ≤ D * B * M := by positivity
    have hK : (0 : ℝ) ≤ K * (D * B * M) := by positivity
    have hbi := hDB i (hbD i)
    push_cast
    induction i using Fin.lastCases with
    | last =>
      have h0 := (hμ (a 0)).trans (mul_le_mul_of_nonneg_left (hDB 0 (haD 0)) K.coe_nonneg)
      simp only [Fin.lastCases_last]
      linarith
    | cast j =>
      have h1 := hDB _ (haD j.succ)
      simp only [Fin.lastCases_castSucc]
      linarith
  · rw [← NNReal.coe_mul]
    refine norm_sub_cyclic_apply_le hT0 hTs hw hφμ hν hρμ (fun i ↦ (hab i).trans (hθ i))
      (fun i ↦ (ha i).trans (hθ i)) (fun i ↦ (hb i).trans ?_) i
    calc θ * w * ‖y i‖ = w * (θ * ‖y i‖) := by ring
      _ ≤ w * ((θ * M : ℝ≥0) * w ^ (i : ℕ)) := 
        mul_le_mul_of_nonneg_left (hθ i) w.coe_nonneg
      _ = _ := by ring

omit [IsUltrametricDist W] in
/-- Iterating `k` approximation steps as in `exists_forall_norm_sub_cyclic_le`. -/
private theorem exists_norm_le_norm_sub_apply_le_pow {ι : Type*} [Fintype ι]
    {T : (ι → V) →+ (ι → W)} {e : ι → ℕ} {w θ C : ℝ≥0} (hθ : θ < 1)
    (hC : ∀ (y : ι → W) (M : ℝ≥0), (∀ i, ‖y i‖ ≤ M * w ^ e i) →
      ∃ x, ‖x‖ ≤ C * M ∧ ∀ i, ‖(y - T x) i‖ ≤ θ * M * w ^ e i)
    {y : ι → W} {M : ℝ≥0} (hy : ∀ i, ‖y i‖ ≤ M * w ^ e i) (k : ℕ) :
    ∃ x, ‖x‖ ≤ k * (C * M) ∧ ∀ i, ‖(y - T x) i‖ ≤ θ ^ k * M * w ^ e i := by
  induction k with
  | zero => exact ⟨0, by simp, by simpa using hy⟩
  | succ k ih =>
    obtain ⟨x, hx, hxy⟩ := ih
    obtain ⟨x', hx', hxy'⟩ := hC (y - T x) (θ ^ k * M) (by simpa using hxy)
    refine ⟨x + x', (norm_add_le _ _).trans ?_, fun i ↦ ?_⟩
    · have : (θ ^ k * M : ℝ) ≤ M :=
        mul_le_of_le_one_left M.coe_nonneg (pow_le_one₀ θ.coe_nonneg (by exact_mod_cast hθ.le))
      calc ‖x‖ + ‖x'‖ ≤ k * (C * M) + C * M := by
            refine add_le_add hx (hx'.trans ?_)
            push_cast
            gcongr
        _ = _ := by push_cast; ring
    · rw [map_add, ← sub_sub, pow_succ', mul_assoc (θ : ℝ)]
      simpa using hxy' i

/-- **Surjectivity of a cyclic system of twisted differences.** Let `φ, ρ : V → W` be continuous
additive maps from a complete seminormed group to an ultrametric normed group, and let `T` be the
map on `Fin (n + 1) → V` with components

`T x 0 = ν (φ (x n)) - ρ (x 0)` and `T x (i + 1) = φ (x i) - ρ (x (i + 1))`,

where `ν` scales the norm of `W` by at most `w ^ (-(n + 1))` and is undone by a map `μ` of `V` that
scales the seminorm of `ρ` by at most `w ^ (n + 1)`. Suppose that every `y : W` is `φ a + ρ b` up to
an error of norm at most `θ * ‖y‖`, where `θ < 1`, `‖ρ a‖ ≤ θ * w⁻¹ * ‖y‖` and
`‖φ b‖ ≤ θ * w * ‖y‖`, and the norms of `a` and `b` are at most a multiple of that of `y`. Then `T`
is surjective, with preimages of norm at most a fixed multiple of the norm.

The proof is by successive approximation, with the norm of the component of index `i` divided by
`w ^ i`. So for `n > 0` the bounds on `a` and `b` involve the root `w` of the scaling factor
`w ^ (n + 1)`, not the factor itself. -/
theorem exists_forall_apply_eq_norm_le_of_cyclic [CompleteSpace V] {n : ℕ} {φ ρ : V →+ W}
    (hφ : Continuous φ) (hρ : Continuous ρ) {μ : V → V} {ν : W →+ W}
    {T : (Fin (n + 1) → V) →+ (Fin (n + 1) → W)}
    (hT0 : ∀ x, T x 0 = ν (φ (x (Fin.last n))) - ρ (x 0))
    (hTs : ∀ x (i : Fin n), T x i.succ = φ (x i.castSucc) - ρ (x i.succ))
    {w θ D K : ℝ≥0} (hθ : θ < 1) (hφμ : ∀ x, ν (φ (μ x)) = φ x)
    (hν : ∀ y, ‖ν y‖ ≤ (w ^ (n + 1))⁻¹ * ‖y‖) (hρμ : ∀ x, ‖ρ (μ x)‖ ≤ w ^ (n + 1) * ‖ρ x‖)
    (hμ : ∀ x, ‖μ x‖ ≤ K * ‖x‖)
    (h : ∀ y, ∃ a b, ‖y - φ a - ρ b‖ ≤ θ * ‖y‖ ∧ ‖ρ a‖ ≤ θ * w⁻¹ * ‖y‖ ∧
      ‖φ b‖ ≤ θ * w * ‖y‖ ∧ ‖a‖ ≤ D * ‖y‖ ∧ ‖b‖ ≤ D * ‖y‖) :
    ∃ C : ℝ, ∀ y, ∃ x, T x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  -- For `w = 0` the hypotheses say that `ν`, `ρ ∘ μ`, `ρ a` and `φ b` vanish, so they hold for `1`.
  wlog hw : 0 < w generalizing w
  · obtain rfl : w = 0 := by simpa using hw
    refine this (w := 1) (fun y ↦ (hν y).trans (by simp))
      (fun x ↦ (hρμ x).trans (by simp)) (fun y ↦ ?_) one_pos
    obtain ⟨a, b, hab, ha, hb, hD⟩ := h y
    exact ⟨a, b, hab, ha.trans (by rw [inv_zero]; gcongr; simp), hb.trans (by gcongr; simp), hD⟩
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.2 hw
  obtain ⟨C, hC⟩ := exists_forall_norm_sub_cyclic_le hT0 hTs hw hφμ
    (fun y ↦ (le_inv_mul_iff₀ (pow_pos hw' _)).1 (hν y)) hρμ hμ fun y ↦ by
      obtain ⟨a, b, hab, ha, hbD⟩ := h y
      exact ⟨a, b, hab, (mul_le_mul_of_nonneg_left ha w.coe_nonneg).trans_eq
        (by push_cast; field_simp), hbD⟩
  -- `B` and `L` compare the weights `w ^ i` with `1`.
  obtain ⟨B, hB⟩ := Finite.exists_le fun i : Fin (n + 1) ↦ w ^ (i : ℕ)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i : Fin (n + 1) ↦ (w ^ (i : ℕ))⁻¹
  replace hB (i : Fin (n + 1)) : (w : ℝ) ^ (i : ℕ) ≤ B := by exact_mod_cast hB i
  replace hL (i : Fin (n + 1)) : 1 ≤ (L : ℝ) * w ^ (i : ℕ) := by
    exact_mod_cast (inv_le_iff_one_le_mul₀ (pow_pos hw _)).1 (hL i)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < (2 * (L * B + 1))⁻¹ by positivity) hθ
  -- So `k` steps halve the norm, and Banach's lemma applies.
  have hνc : Continuous ν := AddMonoidHomClass.continuous_of_bound ν ((w ^ (n + 1))⁻¹ : ℝ≥0)
    fun y ↦ by simpa using hν y
  have hTc : Continuous T := by
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.cases with
    | zero => simp only [hT0]; fun_prop
    | succ i => simp only [hTs]; fun_prop
  refine ⟨_, ContinuousLinearMap.exists_preimage_norm_le_of_approx (r := 1 / 2)
    (C := k * (C * L)) (⟨T.toIntLinearMap, hTc⟩ : _ →L[ℤ] _) (by norm_num) fun y ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := exists_norm_le_norm_sub_apply_le_pow (M := L * ‖y‖₊) hθ hC (fun i ↦ by
    calc ‖y i‖ ≤ 1 * ‖y‖ := by rw [one_mul]; exact norm_le_pi_norm y i
      _ ≤ L * w ^ (i : ℕ) * ‖y‖ := by gcongr; exact hL i
      _ = _ := by push_cast; ring) k
  refine ⟨x, ?_, hx.trans_eq (by push_cast; ring)⟩
  rw [dist_comm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hxy i).trans ?_
  have hk' : (θ : ℝ) ^ k * (2 * (L * B + 1)) ≤ 1 := by
    rw [← le_inv_mul_iff₀' (by positivity)]
    exact_mod_cast (by simpa using hk.le)
  calc (θ : ℝ) ^ k * ((L * ‖y‖₊ : ℝ≥0) : ℝ) * w ^ (i : ℕ)
      ≤ θ ^ k * (L * ‖y‖) * B := by push_cast; gcongr; exact hB i
    _ = 1 / 2 * (θ ^ k * (2 * (L * B))) * ‖y‖ := by ring
    _ ≤ 1 / 2 * 1 * ‖y‖ := by
      gcongr
      refine le_trans ?_ hk'
      gcongr
      linarith
    _ = _ := by ring

end AddMonoidHom
