/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Analysis.Calculus.ContDiff.Removable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Multipliers of flat functions

A smooth function `f` on an open set `U` of a real normed space is *flat* on a set `A` if all its
derivatives vanish at the points of `A`. Such an `f` decays, with all its derivatives, faster than
every power of the distance to `A`, so it can absorb a factor that is singular along `A`, as long as
the derivatives of that factor grow at most like powers of the inverse distance. This file defines
these factors, the **multipliers of flat functions** (`TauCeti.IsFlatMultiplierOn`), and proves that
they deserve the name: if `a` is a multiplier along `A` and `f` is flat on `A`, then `a • f`,
extended by zero on `A`, is smooth on `U` (`TauCeti.IsFlatMultiplierOn.contDiffOn_indicator_smul`)
and again flat on `A` (`TauCeti.IsFlatMultiplierOn.iteratedFDeriv_indicator_smul_eq_zero`).

Multipliers form an algebra containing the smooth functions. They can be restricted to smaller open
sets and enlarged to bigger singular sets (`TauCeti.IsFlatMultiplierOn.mono`), so that factors
singular along different sets can be multiplied together along the union, and they pull back along
continuous linear maps with a continuous linear right inverse, such as the coordinate projections
(`TauCeti.IsFlatMultiplierOn.comp_continuousLinearMap`). The basic examples, negative powers of a
coordinate and powers of its logarithm, are in
`TauCeti.Analysis.Calculus.FlatMultiplier.CoordinateMonomial`.

The set `A` is not required to be closed. The derivatives of a flat function vanish on the closure
of `A` too, and the growth condition only concerns points off the closure, where the distance to `A`
is positive. There, near any point, larger powers of the inverse distance to a nonempty set dominate
smaller ones (`TauCeti.isBigO_inv_infDist_pow`), and if the distance to `A` is at most a constant
times `d`, the inverse powers of `d` are bounded by those of the distance to `A`
(`TauCeti.isBigO_inv_pow_of_infDist_le`).

## References

* B. Malgrange, *Ideals of differentiable functions*, Oxford University Press, 1966, for multipliers
  of the ideal of flat functions.
-/

public section

open Asymptotics Filter Metric Set
open scoped ContDiff Topology

namespace TauCeti

/-! ### Inverse powers of the distance to a set -/

section InfDist

variable {X : Type*} [PseudoMetricSpace X] {A : Set X} {x : X}

/-- Near any point, off the closure of a nonempty set `A`, larger powers of the inverse distance to
`A` dominate smaller ones. -/
theorem isBigO_inv_infDist_pow (hA : A.Nonempty) {M N : ℕ} (h : M ≤ N) :
    (fun y ↦ (infDist y A)⁻¹ ^ M) =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  -- The quotient `infDist y A ^ k` is continuous, hence bounded near `x`.
  have hk : (fun y ↦ infDist y A ^ k) =O[𝓝[(closure A)ᶜ] x] fun _ ↦ (1 : ℝ) :=
    (((continuous_infDist_pt A).pow k).continuousAt.tendsto.isBigO_one ℝ).mono nhdsWithin_le_nhds
  refine (hk.mul (isBigO_refl (fun y ↦ (infDist y A)⁻¹ ^ (M + k)) _)).congr' ?_
    (.of_forall fun _ ↦ one_mul _)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [pow_add, mul_left_comm, ← mul_pow,
    mul_inv_cancel₀ ((infDist_pos_iff_notMem_closure hA).1 hy).ne', one_pow, mul_one]

/-- If the distance to a nonempty set `A` is at most a constant times `d` near `x`, off the closure
of `A`, then the powers of the inverse of `d` are bounded there by those of the inverse distance to
`A`. -/
theorem isBigO_inv_pow_of_infDist_le {d : X → ℝ} {c : ℝ} (hA : A.Nonempty)
    (h : ∀ᶠ y in 𝓝[(closure A)ᶜ] x, infDist y A ≤ c * d y) (N : ℕ) :
    (fun y ↦ (d y)⁻¹ ^ N) =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  have hd : (fun y ↦ infDist y A) =O[𝓝[(closure A)ᶜ] x] d := .of_bound |c| <| h.mono fun y hy ↦ by
    rw [Real.norm_of_nonneg infDist_nonneg, Real.norm_eq_abs, ← abs_mul]
    exact hy.trans (le_abs_self _)
  refine (hd.inv_rev ?_).pow N
  filter_upwards [self_mem_nhdsWithin] with y hy h0
  exact absurd h0 ((infDist_pos_iff_notMem_closure hA).1 hy).ne'

end InfDist

/-! ### Definition -/

variable {E G H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- A map `g` is a **multiplier of flat functions** along `A` in `U` if it is smooth at the points
of `U` off `A`, and near every point of `A` in `U` each of its derivatives is bounded, at the points
off the closure of `A`, by a constant times some power of the inverse of the distance to `A`. The
power may depend on the point and on the order of the derivative. The growth bound asks nothing at
the points of the closure of `A`, where the distance to `A` is zero. -/
structure IsFlatMultiplierOn (g : E → G) (A U : Set E) : Prop where
  /-- A multiplier is smooth off the singular set. -/
  contDiffAt : ∀ x ∈ U \ A, ContDiffAt ℝ ∞ g x
  /-- Off the closure of the singular set, the derivatives of a multiplier grow at most like powers
  of the inverse distance to the singular set. -/
  exists_isBigO : ∀ x ∈ U ∩ A, ∀ n : ℕ, ∃ N : ℕ,
    iteratedFDeriv ℝ n g =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N

variable {A B U W : Set E} {g g₁ : E → G}

/-! ### Examples and closure properties -/

/-- A smooth map is a multiplier along every set. -/
theorem _root_.ContDiffOn.isFlatMultiplierOn (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U) :
    IsFlatMultiplierOn g A U where
  contDiffAt x hx := hg.contDiffAt (hU.mem_nhds hx.1)
  exists_isBigO x hx n := ⟨0, by
    simpa using (contDiffAt_infty.1 (hg.contDiffAt (hU.mem_nhds hx.1))
      n).isBigO_iteratedFDeriv_one.mono nhdsWithin_le_nhds⟩

namespace IsFlatMultiplierOn

/-! ### Basic properties -/

/-- Near a point of the singular set in `U`, off the closure of the singular set, finitely many
derivatives of a multiplier are bounded by a common power of the inverse distance. -/
theorem exists_isBigO_forall_le (hg : IsFlatMultiplierOn g A U) {x : E} (hx : x ∈ U ∩ A) (n : ℕ) :
    ∃ N : ℕ, ∀ i ≤ n,
      iteratedFDeriv ℝ i g =O[𝓝[(closure A)ᶜ] x] fun y ↦ (infDist y A)⁻¹ ^ N := by
  choose N hN using hg.exists_isBigO x hx
  exact ⟨(Finset.range (n + 1)).sup N, fun i hi ↦ (hN i).trans
    (isBigO_inv_infDist_pow ⟨x, hx.2⟩
      (Finset.le_sup (Finset.mem_range_succ_iff.2 hi)))⟩

/-- A multiplier is smooth at the points off the closure of the singular set near a point of the
open set `U`. -/
theorem eventually_contDiffAt (hg : IsFlatMultiplierOn g A U) (hU : IsOpen U) {x : E}
    (hx : x ∈ U) : ∀ᶠ y in 𝓝[(closure A)ᶜ] x, ContDiffAt ℝ ∞ g y := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hx)] with y hyA hyU
  exact hg.contDiffAt y ⟨hyU, fun h ↦ hyA (subset_closure h)⟩

/-- A multiplier along `A` in `U` is one along every bigger set in every smaller set. -/
theorem mono (hg : IsFlatMultiplierOn g A U) (hAB : A ⊆ B) (hWU : W ⊆ U) :
    IsFlatMultiplierOn g B W where
  contDiffAt x hx := hg.contDiffAt x ⟨hWU hx.1, fun h ↦ hx.2 (hAB h)⟩
  exists_isBigO x hx n := by
    by_cases hxA : x ∈ A
    · obtain ⟨N, hN⟩ := hg.exists_isBigO x ⟨hWU hx.1, hxA⟩ n
      exact ⟨N, (hN.mono (nhdsWithin_mono x (compl_subset_compl.2 (closure_mono hAB)))).trans
        (isBigO_inv_pow_of_infDist_le (c := 1) ⟨x, hx.2⟩ (.of_forall fun y ↦ by
          simpa using infDist_le_infDist_of_subset hAB ⟨x, hxA⟩) N)⟩
    · exact ⟨0, by simpa using (contDiffAt_infty.1 (hg.contDiffAt x ⟨hWU hx.1, hxA⟩)
        n).isBigO_iteratedFDeriv_one.mono nhdsWithin_le_nhds⟩

/-- A map which agrees with a multiplier near every point of `U` off `A` is a multiplier. If `A` is
closed, this only asks that the two maps agree on `U \ A`, so the values on `A` do not matter. -/
theorem congr (hg : IsFlatMultiplierOn g A U) (hU : IsOpen U)
    (h : ∀ x ∈ U \ A, g₁ =ᶠ[𝓝 x] g) : IsFlatMultiplierOn g₁ A U where
  contDiffAt x hx := (hg.contDiffAt x hx).congr_of_eventuallyEq (h x hx)
  exists_isBigO x hx n := (hg.exists_isBigO x hx n).imp fun _ hN ↦ hN.congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hx.1)] with y hyA hyU
    exact ((h y ⟨hyU, fun hy ↦ hyA (subset_closure hy)⟩).iteratedFDeriv ℝ n).eq_of_nhds.symm)
    EventuallyEq.rfl

/-- The sum of two multipliers is a multiplier. -/
theorem add (hg : IsFlatMultiplierOn g A U) (hg₁ : IsFlatMultiplierOn g₁ A U) (hU : IsOpen U) :
    IsFlatMultiplierOn (fun x ↦ g x + g₁ x) A U where
  contDiffAt x hx := (hg.contDiffAt x hx).add (hg₁.contDiffAt x hx)
  exists_isBigO x hx n := by
    obtain ⟨N, hN⟩ := hg.exists_isBigO x hx n
    obtain ⟨M, hM⟩ := hg₁.exists_isBigO x hx n
    have hxA : A.Nonempty := ⟨x, hx.2⟩
    refine ⟨max N M, ((hN.trans (isBigO_inv_infDist_pow hxA (le_max_left N M))).add
      (hM.trans (isBigO_inv_infDist_pow hxA (le_max_right N M)))).congr' ?_ EventuallyEq.rfl⟩
    filter_upwards [hg.eventually_contDiffAt hU hx.1, hg₁.eventually_contDiffAt hU hx.1]
      with y hy hy₁
    exact (iteratedFDeriv_add_apply (hy.of_le (by exact_mod_cast le_top))
      (hy₁.of_le (by exact_mod_cast le_top))).symm

/-- A finite sum of multipliers is a multiplier. -/
theorem sum {ι : Type*} {s : Finset ι} {g : ι → E → G}
    (hg : ∀ i ∈ s, IsFlatMultiplierOn (g i) A U) (hU : IsOpen U) :
    IsFlatMultiplierOn (fun x ↦ ∑ i ∈ s, g i x) A U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ContDiffOn.isFlatMultiplierOn (contDiffOn_const (c := (0 : G))) hU
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) hU

/-- The image of a multiplier under a continuous linear map is a multiplier. -/
theorem continuousLinearMap_comp (hg : IsFlatMultiplierOn g A U) (L : G →L[ℝ] H)
    (hU : IsOpen U) : IsFlatMultiplierOn (fun x ↦ L (g x)) A U where
  contDiffAt x hx := L.contDiff.contDiffAt.comp x (hg.contDiffAt x hx)
  exists_isBigO x hx n := by
    obtain ⟨N, hN⟩ := hg.exists_isBigO x hx n
    refine ⟨N, (IsBigO.of_bound ‖L‖ ?_).trans hN⟩
    filter_upwards [hg.eventually_contDiffAt hU hx.1] with y hy
    exact L.norm_iteratedFDeriv_comp_left hy (by exact_mod_cast le_top)

/-- The negative of a multiplier is a multiplier. -/
theorem neg (hg : IsFlatMultiplierOn g A U) : IsFlatMultiplierOn (fun x ↦ -g x) A U where
  contDiffAt x hx := (hg.contDiffAt x hx).neg
  exists_isBigO x hx n := (hg.exists_isBigO x hx n).imp fun _ hN ↦
    hN.neg_left.congr_left fun _ ↦ iteratedFDeriv_neg_apply.symm

/-- The difference of two multipliers is a multiplier. -/
theorem sub (hg : IsFlatMultiplierOn g A U) (hg₁ : IsFlatMultiplierOn g₁ A U) (hU : IsOpen U) :
    IsFlatMultiplierOn (fun x ↦ g x - g₁ x) A U := by
  simpa only [sub_eq_add_neg] using hg.add hg₁.neg hU

/-! ### Products -/

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The product of a scalar-valued and a vector-valued multiplier is a multiplier. -/
theorem smul [Module 𝔸 G] [IsBoundedSMul 𝔸 G] {a : E → 𝔸}
    (ha : IsFlatMultiplierOn a A U) (hg : IsFlatMultiplierOn g A U) (hU : IsOpen U) :
    IsFlatMultiplierOn (fun x ↦ a x • g x) A U where
  contDiffAt x hx := (ha.contDiffAt x hx).smul (hg.contDiffAt x hx)
  exists_isBigO x hx n := by
    obtain ⟨N, hN⟩ := ha.exists_isBigO_forall_le hx n
    obtain ⟨M, hM⟩ := hg.exists_isBigO_forall_le hx n
    refine ⟨N + M, ?_⟩
    simp only [pow_add]
    exact (ContinuousLinearMap.lsmul ℝ 𝔸).isBigO_iteratedFDeriv_of_bilinear_of_contDiffAt
      (ρ₁ := fun _ y ↦ (infDist y A)⁻¹ ^ N) (ρ₂ := fun _ y ↦ (infDist y A)⁻¹ ^ M)
      (ha.eventually_contDiffAt hU hx.1) (hg.eventually_contDiffAt hU hx.1)
      (by exact_mod_cast le_top) hN hM fun _ _ ↦ isBigO_refl _ _

/-- The product of two multipliers with values in a normed algebra is a multiplier. -/
theorem mul {a b : E → 𝔸} (ha : IsFlatMultiplierOn a A U) (hb : IsFlatMultiplierOn b A U)
    (hU : IsOpen U) : IsFlatMultiplierOn (fun x ↦ a x * b x) A U :=
  ha.smul hb hU

/-- The powers of a multiplier are multipliers. -/
theorem pow {a : E → 𝔸} (ha : IsFlatMultiplierOn a A U) (hU : IsOpen U) (k : ℕ) :
    IsFlatMultiplierOn (fun x ↦ a x ^ k) A U := by
  induction k with
  | zero => simpa using ContDiffOn.isFlatMultiplierOn (contDiffOn_const (c := (1 : 𝔸))) hU
  | succ k ih => simpa only [pow_succ] using ih.mul ha hU

/-- A finite product of multipliers is a multiplier. -/
theorem prod {ι R : Type*} [NormedCommRing R] [NormedAlgebra ℝ R] {s : Finset ι}
    {a : ι → E → R} (ha : ∀ i ∈ s, IsFlatMultiplierOn (a i) A U) (hU : IsOpen U) :
    IsFlatMultiplierOn (fun x ↦ ∏ i ∈ s, a i x) A U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ContDiffOn.isFlatMultiplierOn (contDiffOn_const (c := (1 : R))) hU
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ha i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)) hU

end Algebra

/-- **Pullback along a split surjection.** If `φ` is a multiplier along `B` in `W`, and `ℓ` is a
continuous linear map with a continuous linear right inverse, then `φ ∘ ℓ` is a multiplier along
`ℓ ⁻¹' B` in `ℓ ⁻¹' W`. -/
theorem comp_continuousLinearMap {φ : V → G} {B W : Set V} (hφ : IsFlatMultiplierOn φ B W)
    (ℓ : E →L[ℝ] V) (s : V →L[ℝ] E) (hs : Function.RightInverse s ℓ) :
    IsFlatMultiplierOn (fun y ↦ φ (ℓ y)) (ℓ ⁻¹' B) (ℓ ⁻¹' W) where
  contDiffAt x hx := (hφ.contDiffAt (ℓ x) hx).comp x ℓ.contDiff.contDiffAt
  exists_isBigO x hx n := by
    obtain ⟨N, hN⟩ := hφ.exists_isBigO (ℓ x) hx n
    -- moving `y` by `s (b - ℓ y)` reaches the fibre over `b`
    have hdist (y : E) : infDist y (ℓ ⁻¹' B) ≤ ‖s‖ * infDist (ℓ y) B := by
      refine le_mul_infDist ⟨ℓ x, hx.2⟩ fun b hb ↦ ?_
      have hmem : y + s (b - ℓ y) ∈ ℓ ⁻¹' B := by simpa [hs _] using hb
      calc infDist y (ℓ ⁻¹' B)
          ≤ ‖s (b - ℓ y)‖ := by simpa using infDist_le_dist_of_mem (x := y) hmem
        _ ≤ ‖s‖ * dist (ℓ y) b := by rw [dist_comm, dist_eq_norm]; exact s.le_opNorm _
    have hcl : ℓ ⁻¹' closure B ⊆ closure (ℓ ⁻¹' B) := fun y hy ↦
      (mem_closure_iff_infDist_zero ⟨x, hx.2⟩).2 <| infDist_nonneg.antisymm' <| by
        simpa [infDist_zero_of_mem_closure hy] using hdist y
    have hlim : Tendsto ℓ (𝓝[(closure (ℓ ⁻¹' B))ᶜ] x) (𝓝[(closure B)ᶜ] (ℓ x)) :=
      ℓ.continuous.continuousWithinAt.tendsto_nhdsWithin fun y hy h ↦ hy (hcl h)
    have h1 : iteratedFDeriv ℝ n (fun y ↦ φ (ℓ y)) =O[𝓝[(closure (ℓ ⁻¹' B))ᶜ] x]
        fun y ↦ iteratedFDeriv ℝ n φ (ℓ y) :=
      IsBigO.of_bound (‖ℓ‖ ^ n) <| Eventually.of_forall fun y ↦ by
        rw [mul_comm]
        exact ℓ.norm_iteratedFDeriv_comp_right_le_of_rightInverse s hs φ y n
    exact ⟨N, h1.trans ((hN.comp_tendsto hlim).trans
      (isBigO_inv_pow_of_infDist_le ⟨x, hx.2⟩ (.of_forall hdist) N))⟩

end IsFlatMultiplierOn

/-! ### Multiplying flat functions -/

section Flat

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [Module 𝔸 G] [IsBoundedSMul 𝔸 G]
  {a : E → 𝔸} {f : E → G}

/-- The derivatives of a multiplier times a flat function are `o(y - x)` at the points `x` of the
singular set: in the Leibniz rule each power of the inverse distance is absorbed by a higher power
of the distance. -/
private theorem isLittleO_iteratedFDeriv_smul (ha : IsFlatMultiplierOn a A U) (hU : IsOpen U)
    (hA : IsClosed A) (hf : ContDiffOn ℝ ∞ f U)
    (hflat : ∀ x ∈ U ∩ A, ∀ n, iteratedFDeriv ℝ n f x = 0) {x : E} (hx : x ∈ U ∩ A) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y ↦ a y • f y) =o[𝓝[Aᶜ] x] fun y ↦ y - x := by
  obtain ⟨N, hN⟩ := ha.exists_isBigO_forall_le hx n
  have hC := ha.eventually_contDiffAt hU hx.1
  rw [hA.closure_eq] at hN hC
  have hUx := hU.mem_nhds hx.1
  have hfN (i : ℕ) : iteratedFDeriv ℝ i f =O[𝓝[Aᶜ] x] fun y ↦ infDist y A ^ (N + 2) :=
    ((contDiffAt_infty.1 (hf.contDiffAt hUx) _).isBigO_iteratedFDeriv_infDist_pow ⟨x, hx.2⟩
      (by filter_upwards [hUx] with y hyU hyA j _ _ using hflat y ⟨hyU, hyA⟩ j)).mono
      nhdsWithin_le_nhds
  have hO : iteratedFDeriv ℝ n (fun y ↦ a y • f y) =O[𝓝[Aᶜ] x] fun y ↦ infDist y A ^ 2 := by
    refine (ContinuousLinearMap.lsmul ℝ 𝔸).isBigO_iteratedFDeriv_of_bilinear_of_contDiffAt
      (ρ₁ := fun _ y ↦ (infDist y A)⁻¹ ^ N) (ρ₂ := fun _ y ↦ infDist y A ^ (N + 2)) hC
      (nhdsWithin_le_nhds <| by
        filter_upwards [hUx] with y hy using hf.contDiffAt (hU.mem_nhds hy))
      (by exact_mod_cast le_top) hN (fun i _ ↦ hfN i) fun _ _ ↦ EventuallyEq.isBigO ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos := (hA.notMem_iff_infDist_pos ⟨x, hx.2⟩).1 hy
    rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow, one_mul]
  have hle : (fun y ↦ infDist y A ^ 2) =O[𝓝[Aᶜ] x] fun y ↦ ‖y - x‖ ^ 2 :=
    IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        ← dist_eq_norm]
      exact pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hx.2) 2)
  exact (hO.trans hle).trans_isLittleO
    ((isLittleO_pow_sub_sub x one_lt_two).mono nhdsWithin_le_nhds)

/-- The case of a closed singular set of `IsFlatMultiplierOn.contDiffOn_indicator_smul` and
`IsFlatMultiplierOn.iteratedFDeriv_indicator_smul_eq_zero`. -/
private theorem contDiffOn_indicator_smul_of_isClosed (ha : IsFlatMultiplierOn a A U)
    (hU : IsOpen U) (hA : IsClosed A) (hf : ContDiffOn ℝ ∞ f U)
    (hflat : ∀ x ∈ U ∩ A, ∀ n, iteratedFDeriv ℝ n f x = 0) :
    ContDiffOn ℝ ∞ (Aᶜ.indicator fun y ↦ a y • f y) U ∧
      ∀ x ∈ U ∩ A, ∀ n, iteratedFDeriv ℝ n (Aᶜ.indicator fun y ↦ a y • f y) x = 0 := by
  have h0 : ∀ x ∈ U ∩ A, (Aᶜ.indicator fun y ↦ a y • f y) x = 0 := fun x hx ↦
    indicator_of_notMem (notMem_compl_iff.2 hx.2) _
  have hlim : ∀ x ∈ U ∩ A, ∀ n : ℕ,
      iteratedFDeriv ℝ n (Aᶜ.indicator fun y ↦ a y • f y) =o[𝓝[Aᶜ] x] fun y ↦ y - x :=
    fun x hx n ↦ (isLittleO_iteratedFDeriv_smul ha hU hA hf hflat hx n).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦
        (iteratedFDeriv_indicator_of_mem_nhds (hA.isOpen_compl.mem_nhds hy) n).symm)
      EventuallyEq.rfl
  exact ⟨contDiffOn_of_isLittleO_iteratedFDeriv hU (fun x hx ↦ ((ha.contDiffAt x hx).smul
      (hf.contDiffAt (hU.mem_nhds hx.1))).congr_of_eventuallyEq
        (eqOn_indicator.eventuallyEq_of_mem (hA.isOpen_compl.mem_nhds hx.2))) h0 hlim,
    fun x hx n ↦ iteratedFDeriv_eq_zero_of_isLittleO hU h0 (fun x hx k _ ↦ hlim x hx k) hx⟩

omit [NormedAlgebra ℝ 𝔸] [IsBoundedSMul 𝔸 G] in
/-- A function flat on the closure of `A` has the same extension by zero from the complement of `A`
as from the complement of its closure. -/
private theorem eqOn_indicator_closure
    (hflat : ∀ x ∈ U ∩ closure A, ∀ n, iteratedFDeriv ℝ n f x = 0) :
    EqOn (Aᶜ.indicator fun y ↦ a y • f y) ((closure A)ᶜ.indicator fun y ↦ a y • f y) U := by
  intro y hy
  by_cases hyA : y ∈ closure A
  · have hfy : f y = 0 := by
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_zero (𝕜 := ℝ), hflat y ⟨hy, hyA⟩ 0, norm_zero]
    simp [indicator, hfy]
  · rw [indicator_of_mem (s := (closure A)ᶜ) hyA,
      indicator_of_mem (s := Aᶜ) fun h ↦ hyA (subset_closure h)]

/-- **Multipliers preserve flat functions: smoothness.** If `a` is a multiplier along `A` in the
open set `U`, and `f` is smooth on `U` with all derivatives zero on `A`, then `a • f`, extended by
zero on `A`, is smooth on `U`. -/
theorem IsFlatMultiplierOn.contDiffOn_indicator_smul (ha : IsFlatMultiplierOn a A U)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hflat : ∀ x ∈ U ∩ A, ∀ n, iteratedFDeriv ℝ n f x = 0) :
    ContDiffOn ℝ ∞ (Aᶜ.indicator fun y ↦ a y • f y) U := by
  have hflat' : ∀ x ∈ U ∩ closure A, ∀ n, iteratedFDeriv ℝ n f x = 0 := fun _ hx n ↦
    (contDiffOn_infty.1 hf n).iteratedFDeriv_eq_zero_of_mem_inter_closure hU (hflat · · n) hx
  exact (contDiffOn_indicator_smul_of_isClosed (ha.mono subset_closure subset_rfl) hU
    isClosed_closure hf hflat').1.congr (eqOn_indicator_closure hflat')

/-- **Multipliers preserve flat functions: flatness.** If `a` is a multiplier along `A` in the open
set `U`, and `f` is smooth on `U` with all derivatives zero on `A`, then all derivatives of `a • f`,
extended by zero on `A`, are zero on `A`. -/
theorem IsFlatMultiplierOn.iteratedFDeriv_indicator_smul_eq_zero (ha : IsFlatMultiplierOn a A U)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hflat : ∀ x ∈ U ∩ A, ∀ n, iteratedFDeriv ℝ n f x = 0) {x : E} (hx : x ∈ U ∩ A) (n : ℕ) :
    iteratedFDeriv ℝ n (Aᶜ.indicator fun y ↦ a y • f y) x = 0 := by
  have hflat' : ∀ x ∈ U ∩ closure A, ∀ n, iteratedFDeriv ℝ n f x = 0 := fun _ hx n ↦
    (contDiffOn_infty.1 hf n).iteratedFDeriv_eq_zero_of_mem_inter_closure hU (hflat · · n) hx
  rw [(((eqOn_indicator_closure (a := a) hflat').eventuallyEq_of_mem
    (hU.mem_nhds hx.1)).iteratedFDeriv ℝ n).eq_of_nhds]
  exact (contDiffOn_indicator_smul_of_isClosed (ha.mono subset_closure subset_rfl) hU
    isClosed_closure hf hflat').2 x ⟨hx.1, subset_closure hx.2⟩ n

end Flat

end TauCeti
