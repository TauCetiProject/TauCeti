/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Algebra.Module.ZLattice.RiemannSum
import TauCeti.MeasureTheory.Integral.Tent
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.Topology.Algebra.Module.Submodule
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Idelic theta sums as Riemann sums

Let `K` be a number field, `d` a finite idele and `r` real. The **adelic tent** at an idele `x` is
`tent_{d,r}(x) = max (r - dist (x_∞, 1)) 0` if `d (x_f - 1) ∈ Ô_K` and `0` otherwise, with `x_∞`
read in the mixed space `ℝ^{r₁} × ℂ^{r₂}` with its sup norm. The **idelic theta sum** of an idele
`b` is `Θ_r(b) = ∑_{γ ∈ Kˣ} tent_{d,r}(γ b)`, the sum of the tent over the coset of `b` modulo the
principal ideles. It has finitely many nonzero terms and is invariant under the principal ideles.
The main theorem says that for `r ≤ 1` the theta sum depends, up to an error, only on the module
`|b|` of `b`: there are `δ > 0` and `C > 0` such that for every `l ≥ 0` some real `i` satisfies

```text
|i - Θ_{r/3}(b)| ≤ C · l ^ δ · Θ_r(b)      for every idele b with |b| = l.
```

The estimate controls the error term in the argument continuing Tate's integral of a Hecke
character against a tent to a neighbourhood of `s = 1` without Poisson summation. The integral is
analytic at `s = 1` only when the character cancels the main term, which depends only on the
module; for the trivial character it can have a pole there.

The `γ ∈ K` with `d (γ b_f - 1) ∈ Ô_K` form a coset of the fractional ideal `𝔞` of `(d b_f)⁻¹`,
nonempty by strong approximation, so the points `b_∞ σ(γ)` with `tent_{d,r}(γ b) ≠ 0` lie in a
translate of the lattice `Λ = b_∞ 𝔞`, of covolume `|b| · [d]⁻¹ · 2^{-r₂} √|d_K|`, where `|b|` is
the module of `b` and `[d] = FiniteAdeleRing.genIndex K d` is the generalized index of `d`. Hence
these `γ` are finitely many, and by Minkowski's theorem for the unit ball
(`ZLattice.exists_ne_zero_mem_norm_le`) `Λ` has a nonzero vector of norm `O(|b| ^ (1/n))`, where
`n = finrank ℝ (mixedSpace K) = [K : ℚ]`.

Multiplying this short vector by an integral basis gives `n` independent vectors of `Λ` of the
same size, so `Λ` has a fundamental domain of radius `h = O(|b| ^ (1/n))`, whatever the shape of
`b_∞`. The theta sum of radius `r/3` is then a Riemann sum
(`ZLattice.abs_tsum_sub_integral_div_covolume_le`) for the integral of the tent divided by the
covolume of `Λ`, which depends only on `|b|`; the absolute error is at most `h` times the number
of points of the lattice coset within `h` of the ball of radius `r/3`. Once `h ≤ r/3` these points
lie in the closed ball of radius `2r/3`, where the tent of radius `r` is at least `r/3`
(`AddSubgroup.mul_ncard_cthickening_ball_le_tsum`), so the error is at most `3h/r · Θ_r(b)`; the
point `γ = 0` plays no role since the tent vanishes at `0` for `r ≤ 1`. For larger `h` the bound
holds with `i = 0`, as `Θ_{r/3} ≤ Θ_r`.

## Main definitions

* `TauCeti.GlobalNumberFields.adelicTent`: the adelic tent `tent_{d,r}`.
* `TauCeti.GlobalNumberFields.thetaSum`: the idelic theta sum `Θ_r`.

## Main results

* `TauCeti.GlobalNumberFields.adelicTent_pos_iff`: where the tent is positive.
* `TauCeti.GlobalNumberFields.hasFiniteSupport_adelicTent_unitEmbedding_mul`: finiteness.
* `TauCeti.GlobalNumberFields.exists_ne_zero_norm_mul_mixedEmbedding_le`: Minkowski's theorem for
  `b_∞ 𝔞`: some nonzero `α ∈ 𝔞` has `‖b_∞ σ(α)‖ ≤ c · |b| ^ (1/n)`, with `c` independent of `b`.
* `TauCeti.GlobalNumberFields.thetaSum_pos_iff`: where the theta sum is positive.
* `TauCeti.GlobalNumberFields.thetaSum_unitEmbedding_mul`: invariance under the principal ideles.
* `TauCeti.GlobalNumberFields.exists_abs_sub_thetaSum_le_mul_rpow`: idelic theta sums are Riemann
  sums; the theta sum of radius `r/3` depends only on the module, up to `C · |b| ^ δ` times the
  theta sum of radius `r`.
* `TauCeti.GlobalNumberFields.exists_abs_thetaSum_sub_thetaSum_le_mul_rpow`: so the theta sums of
  radius `r/3` of two ideles of the same module `l` differ by at most `C · l ^ δ` times the sum of
  their theta sums of radius `r`.
* `TauCeti.GlobalNumberFields.adelicTent_eq_indicator`,
  `TauCeti.GlobalNumberFields.measurable_adelicTent`,
  `TauCeti.GlobalNumberFields.measurable_thetaSum`,
  `TauCeti.GlobalNumberFields.tsum_principalSubgroup_adelicTent`, and
  `TauCeti.GlobalNumberFields.thetaSum_principal_mul`: indicator form and measurability of
  `adelicTent` and `thetaSum`, rewriting `thetaSum` as a sum over `IdeleGroup.principalSubgroup`,
  and invariance under `IdeleGroup.principalSubgroup`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions* (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory*, Chapter XV, §4.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/ClassField/HeckeL/IdelicThetaSum.lean`, declarations `adelicTent`,
`dist_le_and_mem_of_adelicTent_ne_zero`, `thetaSum`, `exists_abs_sub_thetaSum_le_mul_rpow` and
`exists_abs_sub_thetaSum_le`: the route of the Riemann-sum estimate, whose boundary terms at radius
`r/3` are bounded by the sum at radius `r`, is theirs. The theta sum, its invariance and the
Riemann-sum estimate are based on https://github.com/TauCetiProject/TauCeti/pull/47174 by
Dharmavati213.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.mixedEmbedding MeasureTheory Metric Module Set
  Function
open scoped NNReal nonZeroDivisors NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

local notation "𝕀" => IdeleGroup (𝓞 K) K

/-! ### The adelic tent -/

open scoped Classical in
/-- **The adelic tent** of a finite idele `d` and a radius `r`: at an idele `x` it is
`max (r - dist (x_∞, 1)) 0` if `d (x_f - 1)` is integral, and `0` otherwise; here `x_∞` is read
in the mixed space `ℝ^{r₁} × ℂ^{r₂}`, with its sup norm. -/
def adelicTent (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (x : 𝕀) : ℝ :=
  if (d : 𝔸ᶠ[K]) * ((x : 𝔸[K]).2 - 1) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K then
    max (r - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K (x : 𝔸[K]).1) 1) 0
  else 0

/-- The adelic tent is nonnegative. -/
theorem adelicTent_nonneg (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (x : 𝕀) : 0 ≤ adelicTent d r x := by
  rw [adelicTent]
  split_ifs
  exacts [le_max_right _ _, le_rfl]

open scoped Classical in
/-- Where `d (x_f - 1)` is integral, the adelic tent is `max (r - dist (x_∞, 1)) 0`. -/
theorem adelicTent_of_mem {d : 𝔸ᶠ[K]ˣ} {r : ℝ} {x : 𝕀}
    (h : (d : 𝔸ᶠ[K]) * ((x : 𝔸[K]).2 - 1) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    adelicTent d r x =
      max (r - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K (x : 𝔸[K]).1) 1) 0 := by
  simp [adelicTent, h]

/-- Where `d (x_f - 1)` is not integral, the adelic tent is `0`. -/
theorem adelicTent_of_notMem {d : 𝔸ᶠ[K]ˣ} {r : ℝ} {x : 𝕀}
    (h : (d : 𝔸ᶠ[K]) * ((x : 𝔸[K]).2 - 1) ∉ FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    adelicTent d r x = 0 := by
  simp [adelicTent, h]

/-- The adelic tent increases with the radius. -/
theorem adelicTent_mono (d : 𝔸ᶠ[K]ˣ) {r r' : ℝ} (h : r ≤ r') (x : 𝕀) :
    adelicTent d r x ≤ adelicTent d r' x := by
  simp only [adelicTent]
  split_ifs
  exacts [max_le_max (by linarith) le_rfl, le_rfl]

open scoped Classical in
/-- **Where the adelic tent is positive**: exactly at the ideles `x` with `d (x_f - 1)` integral
and `x_∞` at distance less than `r` from `1`. -/
theorem adelicTent_pos_iff {d : 𝔸ᶠ[K]ˣ} {r : ℝ} {x : 𝕀} :
    0 < adelicTent d r x ↔
      (d : 𝔸ᶠ[K]) * ((x : 𝔸[K]).2 - 1) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
        dist (InfiniteAdeleRing.ringEquiv_mixedSpace K (x : 𝔸[K]).1) 1 < r := by
  rw [adelicTent]
  split_ifs with h <;> simp [h]

open scoped Classical in
/-- The adelic tent of a nonpositive radius vanishes. -/
@[simp]
theorem adelicTent_of_nonpos (d : 𝔸ᶠ[K]ˣ) {r : ℝ} (hr : r ≤ 0) (x : 𝕀) : adelicTent d r x = 0 :=
  (adelicTent_nonneg d r x).antisymm' <| not_lt.1 fun h ↦
    (adelicTent_pos_iff.1 h).2.not_ge (hr.trans dist_nonneg)

/-! ### The theta lattice -/

/-- The fractional ideal `𝔞` of `(d b_f)⁻¹`: the elements `α ∈ K` with `d b_f α` integral. -/
private def thetaIdeal (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  FiniteAdeleRing.toFractionalIdeal (d * IdeleGroup.toFiniteIdele (𝓞 K) K b)⁻¹

private theorem mem_thetaIdeal {d : 𝔸ᶠ[K]ˣ} {b : 𝕀} {α : K} :
    α ∈ (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K) ↔
      ((d * IdeleGroup.toFiniteIdele (𝓞 K) K b : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * algebraMap K _ α ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [thetaIdeal, ← FiniteAdeleRing.algebraMap_mem_finiteAdelicIdeal_iff,
    FiniteAdeleRing.mem_finiteAdelicIdeal_iff _ rfl, inv_inv]

/-- The finite condition of the tent at `γ b` reads `d b_f γ - d ∈ Ô`. -/
private theorem mul_sub_one_unitEmbedding_mul (d : 𝔸ᶠ[K]ˣ) (γ : Kˣ) (b : 𝕀) :
    (d : 𝔸ᶠ[K]) * (((IdeleGroup.unitEmbedding (𝓞 K) K γ * b : 𝕀) : 𝔸[K]).2 - 1) =
      ((d * IdeleGroup.toFiniteIdele (𝓞 K) K b : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * algebraMap K _ γ - d := by
  rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply, Prod.snd_mul,
    AdeleRing.algebraMap_snd_def, Units.val_mul, IdeleGroup.coe_toFiniteIdele]
  ring

/-- The infinite component of `γ b` is `b_∞ σ(γ)`. -/
private theorem ringEquiv_mixedSpace_unitEmbedding_mul (γ : Kˣ) (b : 𝕀) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((IdeleGroup.unitEmbedding (𝓞 K) K γ * b : 𝕀) : 𝔸[K]).1 =
      (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K) * mixedEmbedding K γ := by
  rw [Units.val_mul, IdeleGroup.val_unitEmbedding_apply, Prod.fst_mul, map_mul,
    AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
    IdeleGroup.coe_toMixedUnits, mul_comm]

/-- The `γ ∈ K` for which the idele `γ b` satisfies the finite condition of the tent,
`d (γ b_f - 1) = d b_f γ - d ∈ Ô`: a coset of `𝔞`. -/
private def thetaCoset (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) : Set K :=
  {γ | ((d * IdeleGroup.toFiniteIdele (𝓞 K) K b : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * algebraMap K _ γ - d ∈
    FiniteAdeleRing.integralAdeles (𝓞 K) K}

private theorem mem_thetaCoset {d : 𝔸ᶠ[K]ˣ} {b : 𝕀} {γ : K} :
    γ ∈ thetaCoset d b ↔
      ((d * IdeleGroup.toFiniteIdele (𝓞 K) K b : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * algebraMap K _ γ - d ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K :=
  Iff.rfl

/-- Where the tent at `γ b` is positive, `γ` lies in the coset. -/
private theorem mem_thetaCoset_of_adelicTent_pos {d : 𝔸ᶠ[K]ˣ} {r : ℝ} {b : 𝕀} {γ : Kˣ}
    (h : 0 < adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b)) :
    (γ : K) ∈ thetaCoset d b := by
  rw [mem_thetaCoset, ← mul_sub_one_unitEmbedding_mul]
  exact (adelicTent_pos_iff.1 h).1

/-- Differences of elements of the coset lie in `𝔞`. -/
private theorem sub_mem_thetaIdeal {d : 𝔸ᶠ[K]ˣ} {b : 𝕀} {γ γ₀ : K}
    (hγ : γ ∈ thetaCoset d b) (hγ₀ : γ₀ ∈ thetaCoset d b) :
    γ - γ₀ ∈ (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [mem_thetaIdeal, map_sub, mul_sub, ← sub_sub_sub_cancel_right _ _ (d : 𝔸ᶠ[K])]
  exact sub_mem (mem_thetaCoset.1 hγ) (mem_thetaCoset.1 hγ₀)

/-- The coset is stable under translation by `𝔞`. -/
private theorem add_mem_thetaCoset {d : 𝔸ᶠ[K]ˣ} {b : 𝕀} {γ₀ α : K}
    (hγ₀ : γ₀ ∈ thetaCoset d b) (hα : α ∈ (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K)) :
    γ₀ + α ∈ thetaCoset d b := by
  have h := add_mem (mem_thetaCoset.1 hγ₀) (mem_thetaIdeal.1 hα)
  rw [sub_add_eq_add_sub, ← mul_add, ← map_add] at h
  exact mem_thetaCoset.2 h

/-- By strong approximation the coset is nonempty: some `γ ∈ K` has `d b_f γ - d ∈ Ô`. -/
private theorem nonempty_thetaCoset (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) : (thetaCoset d b).Nonempty := by
  set e := d * IdeleGroup.toFiniteIdele (𝓞 K) K b
  obtain ⟨γ, hγ⟩ := FiniteAdeleRing.exists_sub_algebraMap_mem_finiteAdelicIdeal
    (FiniteAdeleRing.toFractionalIdeal e⁻¹) (((e⁻¹ : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * d)
  rw [FiniteAdeleRing.mem_finiteAdelicIdeal_iff _ rfl, inv_inv, mul_sub,
    Units.mul_inv_cancel_left] at hγ
  refine ⟨γ, mem_thetaCoset.2 ?_⟩
  rw [← neg_sub]
  exact neg_mem hγ

open scoped Classical in
/-- The lattice `Λ = b_∞ 𝔞` of the mixed space, whose translates carry the tents at `γ b`. -/
private def thetaLattice (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) : Submodule ℤ (mixedSpace K) :=
  ZLattice.comap ℝ (idealLattice K (thetaIdeal d b))
    (mixedSpaceMulIdele K b⁻¹).toLinearMap

open scoped Classical in
private instance (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) : DiscreteTopology (thetaLattice d b) := by
  unfold thetaLattice
  infer_instance

open scoped Classical in
private instance (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) : IsZLattice ℝ (thetaLattice d b) := by
  unfold thetaLattice
  infer_instance

private theorem mem_thetaLattice {d : 𝔸ᶠ[K]ˣ} {b : 𝕀} {y : mixedSpace K} :
    y ∈ thetaLattice d b ↔ ∃ α ∈ (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K),
      (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K) * mixedEmbedding K α = y := by
  classical
  rw [thetaLattice, ← SetLike.mem_coe, ZLattice.coe_comap, mem_preimage, SetLike.mem_coe,
    mem_idealLattice]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    mixedSpaceMulIdele_apply, map_inv]
  rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, eq_comm]

/-- The constant `[d]⁻¹ · 2^{-r₂} √|d_K|`, with `[d] = FiniteAdeleRing.genIndex K d`: the covolume
of `Λ = b_∞ 𝔞` is `|b|` times it. -/
private def thetaCovolumeConst (d : 𝔸ᶠ[K]ˣ) : ℝ :=
  (FiniteAdeleRing.genIndex K d : ℝ)⁻¹ *
    ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)|)

private theorem thetaCovolumeConst_pos (d : 𝔸ᶠ[K]ˣ) : 0 < thetaCovolumeConst d := by
  have h₁ : (0 : ℝ) < FiniteAdeleRing.genIndex K d := by
    exact_mod_cast FiniteAdeleRing.genIndex_units_pos d
  have h₂ : 0 < |(discr K : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero K)
  unfold thetaCovolumeConst
  positivity

/-- The norm of `𝔞` is `N(𝔞) = [d]⁻¹ |b_f|`, with `[d] = FiniteAdeleRing.genIndex K d`. -/
private theorem absNorm_thetaIdeal (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) :
    (FractionalIdeal.absNorm (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      (FiniteAdeleRing.genIndex K d : ℝ)⁻¹ *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(v.ideleFiniteCoord b : v.adicCompletion K)‖ := by
  rw [thetaIdeal, ← FiniteAdeleRing.genIndex_units, mul_inv, Units.val_mul, map_mul,
    map_units_inv, map_units_inv, Rat.cast_mul, Rat.cast_inv, Rat.cast_inv,
    FiniteAdeleRing.genIndex_units_eq_inv_norm (IdeleGroup.toFiniteIdele (𝓞 K) K b), inv_inv,
    FiniteAdeleRing.norm_eq_finprod_of_unit]
  simp [HeightOneSpectrum.coe_ideleFiniteCoord]

open scoped Classical in
/-- The covolume of `Λ = b_∞ 𝔞` is `|N(b_∞)| · N(𝔞) · 2^{-r₂} √|d_K|`, with `N(𝔞) = [d]⁻¹ |b_f|`
and `[d] = FiniteAdeleRing.genIndex K d`. -/
private theorem covolume_thetaLattice (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) :
    ZLattice.covolume (thetaLattice d b) = ((ideleNorm b : ℝ≥0) : ℝ) * thetaCovolumeConst d := by
  have hdet : |(mixedSpaceMulIdele K b⁻¹).toLinearMap.det| =
      (mixedEmbedding.norm (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K))⁻¹ := by
    have : (mixedSpaceMulIdele K b⁻¹).toLinearMap =
        Algebra.lmul ℝ (mixedSpace K) ((IdeleGroup.toMixedUnits (𝓞 K) K b)⁻¹ : (mixedSpace K)ˣ) :=
      LinearMap.ext fun y ↦ by simp [Algebra.coe_lmul_eq_mul, map_inv]
    rw [this, ← Algebra.norm_apply, abs_algebraNorm, map_units_inv]
  refine (ZLattice.covolume_comap_continuousLinearEquiv (idealLattice K (thetaIdeal d b))
    (mixedSpaceMulIdele K b⁻¹) volume).trans ?_
  rw [covolume_idealLattice, hdet, inv_inv, absNorm_thetaIdeal,
    coe_ideleNorm_eq_mixedEmbedding_norm_mul, ← IdeleGroup.coe_toMixedUnits, thetaCovolumeConst]
  ring

open scoped Classical in
/-- **Minkowski's theorem for the theta lattice.** There is `c > 0` such that every idele `b`
admits a nonzero `α` in the fractional ideal `𝔞` of `(d b_f)⁻¹`, that is with `d b_f α` integral,
such that `‖b_∞ σ(α)‖ ≤ c · |b| ^ (1/n)`, where `n = finrank ℝ (mixedSpace K)`, which equals
`[K : ℚ]`. -/
theorem exists_ne_zero_norm_mul_mixedEmbedding_le (d : 𝔸ᶠ[K]ˣ) :
    ∃ c > 0, ∀ b : 𝕀, ∃ α : K, α ≠ 0 ∧
      ((d * IdeleGroup.toFiniteIdele (𝓞 K) K b : 𝔸ᶠ[K]ˣ) : 𝔸ᶠ[K]) * algebraMap K _ α ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K ∧
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace K (b : 𝔸[K]).1 * mixedEmbedding K α‖ ≤
        c * ((ideleNorm b : ℝ≥0) : ℝ) ^ (finrank ℝ (mixedSpace K) : ℝ)⁻¹ := by
  set n := finrank ℝ (mixedSpace K)
  have hn : 0 < n := finrank_pos
  have hvB : 0 < volume.real (closedBall (0 : mixedSpace K) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume 0 one_pos).ne' measure_closedBall_lt_top.ne
  set A := 2 ^ n * thetaCovolumeConst d / volume.real (closedBall (0 : mixedSpace K) 1)
  have hA : 0 < A := by have := thetaCovolumeConst_pos d; positivity
  refine ⟨A ^ (n : ℝ)⁻¹, by positivity, fun b ↦ ?_⟩
  set l := ((ideleNorm b : ℝ≥0) : ℝ)
  have hl : 0 < l := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (ideleNorm b).ne_zero)
  obtain ⟨x, hxL, hx0, hxρ⟩ := ZLattice.exists_ne_zero_mem_norm_le (thetaLattice d b) volume hn
    (ρ := (A * l) ^ (n : ℝ)⁻¹) (by positivity) (by
      rw [covolume_thetaLattice, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
      have := hvB.ne'
      exact le_of_eq (by simp only [A, n, l]; field_simp))
  obtain ⟨α, hα, rfl⟩ := mem_thetaLattice.1 hxL
  refine ⟨α, fun h ↦ hx0 (by simp [h]), mem_thetaIdeal.1 hα, ?_⟩
  rwa [← IdeleGroup.coe_toMixedUnits, ← Real.mul_rpow hA.le hl.le]

/-- **The tents at the `γ b` have finite support**: the points `b_∞ σ(γ)` of the `γ ∈ Kˣ` with
`tent_{d,r}(γ b) ≠ 0` lie in a translate of the discrete lattice `b_∞ 𝔞` and in the ball of
radius `r` about `1`. -/
theorem hasFiniteSupport_adelicTent_unitEmbedding_mul (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (b : 𝕀) :
    HasFiniteSupport fun γ : Kˣ ↦ adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b) := by
  classical
  set f := fun γ : Kˣ ↦ adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b)
  have hpos {γ : Kˣ} (h : γ ∈ support f) : 0 < f γ := (adelicTent_nonneg _ _ _).lt_of_ne' h
  rcases (support f).eq_empty_or_nonempty with h | ⟨γ₀, hγ₀⟩
  · simp [HasFiniteSupport, h]
  set u : mixedSpace K := (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K)
  set t : mixedSpace K := u * mixedEmbedding K γ₀
  have hφ : Injective fun γ : Kˣ ↦ u * mixedEmbedding K γ - t := fun γ γ' h ↦ Units.ext <|
    mixedEmbedding_injective K
      ((IdeleGroup.toMixedUnits (𝓞 K) K b).isUnit.mul_right_injective (sub_left_injective h))
  -- The points `b_∞ σ(γ) - t` of the support lie in `Λ`, with `t + (b_∞ σ(γ) - t)` in the ball.
  refine ((((thetaLattice d b).toAddSubgroup.finite_setOf_add_mem
    (isBounded_ball (x := 1) (r := r)) t).image Subtype.val).preimage hφ.injOn).subset
    fun γ hγ ↦ ⟨⟨_, mem_thetaLattice.2 ⟨_, sub_mem_thetaIdeal
      (mem_thetaCoset_of_adelicTent_pos (hpos hγ)) (mem_thetaCoset_of_adelicTent_pos (hpos hγ₀)),
      by simp only [t, u, map_sub, mul_sub]⟩⟩, ?_, rfl⟩
  rw [mem_ofPred_eq, add_sub_cancel, mem_ball, ← ringEquiv_mixedSpace_unitEmbedding_mul]
  exact (adelicTent_pos_iff.1 (hpos hγ)).2

/-- The tents at the `γ b` form a summable family, having finite support. -/
theorem summable_adelicTent_unitEmbedding_mul (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (b : 𝕀) :
    Summable fun γ : Kˣ ↦ adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b) :=
  summable_of_hasFiniteSupport (hasFiniteSupport_adelicTent_unitEmbedding_mul d r b)

/-! ### The theta sum -/

/-- **The idelic theta sum** `Θ_r(b) = ∑_{γ ∈ Kˣ} tent_{d,r}(γ b)`: the sum of the adelic tent over
the coset of `b` modulo the principal ideles. Only finitely many terms are nonzero
(`TauCeti.GlobalNumberFields.hasFiniteSupport_adelicTent_unitEmbedding_mul`). -/
def thetaSum (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (b : 𝕀) : ℝ :=
  ∑' γ : Kˣ, adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b)

theorem thetaSum_def (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (b : 𝕀) :
    thetaSum d r b = ∑' γ : Kˣ, adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b) :=
  (rfl)

/-- The theta sum is nonnegative. -/
theorem thetaSum_nonneg (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (b : 𝕀) : 0 ≤ thetaSum d r b :=
  tsum_nonneg fun _ ↦ adelicTent_nonneg _ _ _

/-- **Where the theta sum is positive**: exactly where the tent at some `γ b` is positive. With
`TauCeti.GlobalNumberFields.thetaSum_nonneg`, the theta sum vanishes exactly where every tent at
the `γ b` does. -/
theorem thetaSum_pos_iff {d : 𝔸ᶠ[K]ˣ} {r : ℝ} {b : 𝕀} :
    0 < thetaSum d r b ↔ ∃ γ : Kˣ, 0 < adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b) := by
  refine ⟨fun h ↦ ?_, fun ⟨γ, hγ⟩ ↦ (summable_adelicTent_unitEmbedding_mul d r b).tsum_pos
    (fun _ ↦ adelicTent_nonneg _ _ _) γ hγ⟩
  by_contra! h'
  rw [thetaSum_def, tsum_congr fun γ ↦ (h' γ).antisymm (adelicTent_nonneg d r _), tsum_zero] at h
  exact h.false

/-- The theta sum of a nonpositive radius vanishes. -/
@[simp]
theorem thetaSum_of_nonpos (d : 𝔸ᶠ[K]ˣ) {r : ℝ} (hr : r ≤ 0) (b : 𝕀) : thetaSum d r b = 0 := by
  simp [thetaSum_def, adelicTent_of_nonpos d hr]

/-- The theta sum increases with the radius. -/
theorem thetaSum_mono (d : 𝔸ᶠ[K]ˣ) {r r' : ℝ} (h : r ≤ r') (b : 𝕀) :
    thetaSum d r b ≤ thetaSum d r' b :=
  (summable_adelicTent_unitEmbedding_mul d r b).tsum_le_tsum (fun _ ↦ adelicTent_mono d h _)
    (summable_adelicTent_unitEmbedding_mul d r' b)

/-- **The theta sum is invariant under the principal ideles**, so it is a function on the idele
class group. -/
@[simp]
theorem thetaSum_unitEmbedding_mul (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (a : Kˣ) (b : 𝕀) :
    thetaSum d r (IdeleGroup.unitEmbedding (𝓞 K) K a * b) = thetaSum d r b := by
  simp only [thetaSum_def, ← mul_assoc, ← map_mul]
  exact (Equiv.mulRight a).tsum_eq fun γ ↦ adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b)

/-! ### Theta sums as Riemann sums -/

open scoped Classical in
/-- The tent at `γ b` is read off from `γ`: the finite condition is `γ ∈ thetaCoset d b`, and the
infinite component is `b_∞ σ(γ)`. -/
private theorem adelicTent_unitEmbedding_mul (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (γ : Kˣ) (b : 𝕀) :
    adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b) =
      (thetaCoset d b).indicator (fun γ ↦ max (r -
        dist ((IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K) * mixedEmbedding K γ) 1) 0) γ := by
  classical
  rw [adelicTent, mul_sub_one_unitEmbedding_mul, ringEquiv_mixedSpace_unitEmbedding_mul,
    Set.indicator_apply]
  simp [mem_thetaCoset]

/-- The bijection `α ↦ b_∞ σ(α)` from `𝔞` onto its range `Λ = b_∞ 𝔞`. -/
private def thetaIdealEquivLattice (d : 𝔸ᶠ[K]ˣ) (b : 𝕀) :
    (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K) ≃ thetaLattice d b :=
  (Equiv.ofInjective _ (((IdeleGroup.toMixedUnits (𝓞 K) K b).isUnit.mul_right_injective.comp
    (mixedEmbedding_injective K)).comp Subtype.val_injective)).trans <|
    Equiv.subtypeEquivRight fun _ ↦ by
      simp only [mem_range, Subtype.exists, exists_prop, comp_apply, mem_thetaLattice]
      exact Iff.rfl

open scoped Classical in
/-- **The theta sum as a lattice sum.** For `r ≤ 1` and `γ₀` in the coset, `Θ_r(b)` is the sum of
the tent of radius `r` over the translate `b_∞ σ(γ₀) + Λ` of `Λ = b_∞ 𝔞`; the point `0`, which
comes from `γ = 0 ∉ Kˣ`, does not contribute since `r ≤ 1`. -/
private theorem thetaSum_eq_tsum_tent (d : 𝔸ᶠ[K]ˣ) {r : ℝ} (hr : r ≤ 1) (b : 𝕀) {γ₀ : K}
    (hγ₀ : γ₀ ∈ thetaCoset d b) :
    thetaSum d r b = ∑' ℓ : thetaLattice d b, max (r -
      dist ((IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K) * mixedEmbedding K γ₀ +
        (ℓ : mixedSpace K)) 1) 0 := by
  set u : mixedSpace K := (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K)
  set G := (thetaCoset d b).indicator fun γ ↦ max (r - dist (u * mixedEmbedding K γ) 1) 0
  -- Pass from `Kˣ` to `K`, where the term at `γ = 0` vanishes since `0` lies at distance `1`
  -- from `1` and `r ≤ 1`.
  have h₁ : thetaSum d r b = ∑' γ : K, G γ := by
    rw [thetaSum_def, tsum_congr fun γ ↦ adelicTent_unitEmbedding_mul d r γ b]
    refine (unitsEquivNeZero.tsum_eq fun γ : {γ : K // γ ≠ 0} ↦ G γ).trans
      (tsum_subtype_eq_of_support_subset (s := {γ : K | γ ≠ 0}) fun γ hγ h0 ↦ hγ ?_)
    rw [h0]
    simp [G, hr]
  -- Then to the coset `γ₀ + 𝔞`, which contains the support of `G`.
  have h₂ : ∑' γ : K, G γ = ∑' α : (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K),
      max (r - dist (u * mixedEmbedding K γ₀ + u * mixedEmbedding K α) 1) 0 := by
    rw [← ((add_right_injective γ₀).comp Subtype.val_injective).tsum_eq (f := G)]
    · refine tsum_congr fun α ↦ ?_
      simp only [G, comp_apply, Set.indicator_of_mem (add_mem_thetaCoset hγ₀ α.property), map_add,
        mul_add]
    · intro γ hγ
      exact ⟨⟨γ - γ₀, sub_mem_thetaIdeal (Set.mem_of_indicator_ne_zero hγ) hγ₀⟩,
        add_sub_cancel _ _⟩
  -- Finally to the lattice `Λ`, through the bijection `𝔞 → Λ`.
  rw [h₁, h₂]
  exact (thetaIdealEquivLattice d b).tsum_eq fun ℓ : thetaLattice d b ↦
    max (r - dist (u * mixedEmbedding K γ₀ + (ℓ : mixedSpace K)) 1) 0

open scoped Classical in
/-- **A fundamental domain of `Λ = b_∞ 𝔞` of radius `O(|b| ^ (1/n))`**, `n = [K : ℚ]`. By
Minkowski's theorem `Λ` has a nonzero vector `x = b_∞ σ(α)` of norm `O(|b| ^ (1/n))`; since
`α 𝓞_K ⊆ 𝔞`, its products with an integral basis are `n` independent vectors of `Λ` of the same
size, whatever the shape of `b_∞`. -/
private theorem exists_isAddFundamentalDomain_thetaLattice (d : 𝔸ᶠ[K]ˣ) :
    ∃ c₀ > 0, ∀ b : 𝕀, ∃ F : Set (mixedSpace K),
      IsAddFundamentalDomain (thetaLattice d b) F volume ∧
        F ⊆ closedBall 0 (c₀ * ((ideleNorm b : ℝ≥0) : ℝ) ^ (finrank ℝ (mixedSpace K) : ℝ)⁻¹) := by
  set n := finrank ℝ (mixedSpace K)
  have hn : 0 < n := finrank_pos
  -- An integral basis `(σ(ω_j))` of the mixed space, indexed by `Fin n`.
  set B := (latticeBasis K).reindex ((latticeBasis K).indexEquiv (Module.finBasis ℝ (mixedSpace K)))
  have hB (j : Fin n) : ∃ ω : 𝓞 K, B j = mixedEmbedding K (ω : K) :=
    ⟨_, by rw [Basis.reindex_apply, latticeBasis_apply, integralBasis_apply]⟩
  set W := ∑ j, ‖B j‖
  have hW : 0 < W := Finset.sum_pos (fun j _ ↦ norm_pos_iff.2 (B.ne_zero j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨c, hc, hmin⟩ := exists_ne_zero_norm_mul_mixedEmbedding_le d
  refine ⟨n ^ 2 * W * c, by positivity, fun b ↦ ?_⟩
  obtain ⟨α, hα0, hα, hαc⟩ := hmin b
  rw [← IdeleGroup.coe_toMixedUnits] at hαc
  set x := (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K) * mixedEmbedding K α
  have hx : IsUnit x :=
    (IdeleGroup.toMixedUnits (𝓞 K) K b).isUnit.mul ((Ne.isUnit hα0).map (mixedEmbedding K))
  -- The vectors `x σ(ω_j)` for an integral basis `(ω_j)`.
  have hvL (j : Fin n) : x * B j ∈ thetaLattice d b := by
    obtain ⟨ω, hω⟩ := hB j
    refine mem_thetaLattice.2 ⟨α * ω, ?_, by simp only [x, hω, map_mul, mul_assoc]⟩
    simpa [Algebra.smul_def, mul_comm] using
      (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.smul_mem ω (mem_thetaIdeal.2 hα)
  have hv : LinearIndependent ℝ fun j ↦ x * B j :=
    B.linearIndependent.map' (LinearMap.mulLeft ℝ x)
      (LinearMap.ker_eq_bot.2 hx.mul_right_injective)
  obtain ⟨F, hF, hFs⟩ := ZLattice.exists_isAddFundamentalDomain_subset_closedBall _ volume hvL hv
    (s := ‖x‖ * W) fun j ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ ↦ norm_nonneg (B i)) (Finset.mem_univ j))
      (norm_nonneg _))
  refine ⟨F, hF, hFs.trans (closedBall_subset_closedBall ?_)⟩
  calc (n : ℝ) ^ 2 * (‖x‖ * W)
      ≤ n ^ 2 * ((c * ((ideleNorm b : ℝ≥0) : ℝ) ^ (n : ℝ)⁻¹) * W) := by gcongr
    _ = _ := by ring

/-- **Idelic theta sums are Riemann sums.** Let `d` be a finite idele and `r ≤ 1`. There are
`δ > 0` and `C > 0` such that for every `l ≥ 0` some real `i` satisfies
`|i - Θ_{r/3}(b)| ≤ C · l ^ δ · Θ_r(b)` for every idele `b` of module `|b| = l`: up to this error,
the theta sum of radius `r/3` depends only on the module of `b`. -/
theorem exists_abs_sub_thetaSum_le_mul_rpow (d : 𝔸ᶠ[K]ˣ) {r : ℝ} (hr : r ≤ 1) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ l : ℝ≥0, ∃ i : ℝ, ∀ b : 𝕀, ideleNorm b = l →
      |i - thetaSum d (r / 3) b| ≤ C * (l : ℝ) ^ δ * thetaSum d r b := by
  classical
  rcases le_or_gt r 0 with hr0 | hr0
  · -- Nonpositive radii give vanishing theta sums.
    refine ⟨1, one_pos, 1, one_pos, fun l ↦ ⟨0, fun b _ ↦ ?_⟩⟩
    rw [thetaSum_of_nonpos d (by linarith) b, thetaSum_of_nonpos d hr0 b]
    simp
  obtain ⟨c₀, hc₀, hF⟩ := exists_isAddFundamentalDomain_thetaLattice d
  set n := finrank ℝ (mixedSpace K)
  refine ⟨(n : ℝ)⁻¹, by have : 0 < n := finrank_pos; positivity, 3 * c₀ / r, by positivity,
    fun l ↦ ?_⟩
  set h := c₀ * (l : ℝ) ^ (n : ℝ)⁻¹
  have hh0 : 0 ≤ h := by positivity
  -- The main term: the integral of the tent of radius `r/3` divided by the covolume of `Λ`,
  -- which is `l` times a constant; it is used only when the fundamental domain is small.
  refine ⟨if h ≤ r / 3 then
    (∫ y : mixedSpace K, max (r / 3 - dist y 1) 0) / (l * thetaCovolumeConst d) else 0,
    fun b hb ↦ ?_⟩
  split_ifs with hh
  · -- The Riemann-sum estimate over the lattice coset carrying both theta sums.
    obtain ⟨F, hFd, hFs⟩ := hF b
    rw [hb] at hFs
    obtain ⟨γ₀, hγ₀⟩ := nonempty_thetaCoset d b
    have hcov : ZLattice.covolume (thetaLattice d b) = l * thetaCovolumeConst d := by
      rw [covolume_thetaLattice, hb]
    set t := (IdeleGroup.toMixedUnits (𝓞 K) K b : mixedSpace K) * mixedEmbedding K γ₀
    rw [thetaSum_eq_tsum_tent d (by linarith) b hγ₀, thetaSum_eq_tsum_tent d hr b hγ₀, ← hcov,
      abs_sub_comm]
    refine (ZLattice.abs_tsum_sub_integral_div_covolume_le volume (thetaLattice d b) hFd hFs
      (lipschitzWith_max_sub_dist 1 (r / 3)) (hasCompactSupport_max_sub_dist 1 (r / 3)) t).trans ?_
    -- The boundary points number at most `3/r · Θ_r(b)`, as `r - (h + r/3) ≥ r/3`.
    have hcount : (r - (h + r / 3)) *
        {ℓ : thetaLattice d b | t + (ℓ : mixedSpace K) ∈ cthickening h (ball 1 (r / 3))}.ncard ≤
          ∑' ℓ : thetaLattice d b, max (r - dist (t + ℓ) 1) 0 :=
      (thetaLattice d b).toAddSubgroup.mul_ncard_cthickening_ball_le_tsum 1 hh0 (r / 3) r t
    rw [support_max_sub_dist, NNReal.coe_one, one_mul]
    calc h * _ ≤ h * (3 / r * ∑' ℓ : thetaLattice d b, max (r - dist (t + ℓ) 1) 0) := by
          refine mul_le_mul_of_nonneg_left ?_ hh0
          rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
          nlinarith [Nat.cast_nonneg (α := ℝ)
            {ℓ : thetaLattice d b | t + (ℓ : mixedSpace K) ∈ cthickening h (ball 1 (r / 3))}.ncard]
      _ = 3 * c₀ / r * (l : ℝ) ^ (n : ℝ)⁻¹ * _ := by ring
  · -- For large modules the bound holds with `i = 0`, since `Θ_{r/3} ≤ Θ_r`.
    have h₁ : 1 ≤ 3 * c₀ / r * (l : ℝ) ^ (n : ℝ)⁻¹ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
      linarith [not_le.1 hh]
    rw [zero_sub, abs_neg, abs_of_nonneg (thetaSum_nonneg d _ b)]
    calc thetaSum d (r / 3) b ≤ thetaSum d r b := thetaSum_mono d (by linarith) b
      _ ≤ 3 * c₀ / r * (l : ℝ) ^ (n : ℝ)⁻¹ * thetaSum d r b :=
          le_mul_of_one_le_left (thetaSum_nonneg d r b) h₁

/-- **Theta sums of ideles of the same module are close.** Let `d` be a finite idele and `r ≤ 1`.
There are `δ > 0` and `C > 0` such that any two ideles `b`, `b'` of the same module `|b| = |b'|`
satisfy `|Θ_{r/3}(b) - Θ_{r/3}(b')| ≤ C · |b| ^ δ · (Θ_r(b) + Θ_r(b'))`: both theta sums of radius
`r/3` are close to the same main term of
`TauCeti.GlobalNumberFields.exists_abs_sub_thetaSum_le_mul_rpow`. -/
theorem exists_abs_thetaSum_sub_thetaSum_le_mul_rpow (d : 𝔸ᶠ[K]ˣ) {r : ℝ} (hr : r ≤ 1) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ b b' : 𝕀, ideleNorm b = ideleNorm b' →
      |thetaSum d (r / 3) b - thetaSum d (r / 3) b'| ≤
        C * ((ideleNorm b : ℝ≥0) : ℝ) ^ δ * (thetaSum d r b + thetaSum d r b') := by
  obtain ⟨δ, hδ, C, hC, H⟩ := exists_abs_sub_thetaSum_le_mul_rpow d hr
  refine ⟨δ, hδ, C, hC, fun b b' hb ↦ ?_⟩
  obtain ⟨i, hi⟩ := H (ideleNorm b)
  calc |thetaSum d (r / 3) b - thetaSum d (r / 3) b'|
      ≤ |i - thetaSum d (r / 3) b| + |i - thetaSum d (r / 3) b'| := by
        rw [abs_sub_comm i]
        exact abs_sub_le _ i _
    _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hi b rfl) (hi b' (by rw [hb]))

open scoped Classical in
/-- The adelic tent `adelicTent d r` is the indicator of `{x | d * (x_f - 1) ∈ Ô_K}` times the
archimedean tent function. -/
theorem adelicTent_eq_indicator (d : 𝔸ᶠ[K]ˣ) (r : ℝ) :
    adelicTent d r =
      Set.indicator
        {x : 𝕀 | (d : 𝔸ᶠ[K]) * ((x : 𝔸[K]).2 - 1) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
        (fun x : 𝕀 ↦
          max (r - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K (x : 𝔸[K]).1) 1) 0) := by
  funext x
  simp [adelicTent, Set.indicator_apply]

open scoped Classical in
/-- The adelic tent function `adelicTent d r` is measurable on `𝔸_K^×`. -/
theorem measurable_adelicTent (d : 𝔸ᶠ[K]ˣ) (r : ℝ) : Measurable (adelicTent d r) := by
  rw [adelicTent_eq_indicator]
  have hopen :
      IsOpen {x : 𝕀 | (d : 𝔸ᶠ[K]) * ((x : 𝔸[K]).2 - 1) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} :=
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage
      (continuous_const.mul ((continuous_snd.comp Units.continuous_val).sub continuous_const))
  have hcont : Continuous (fun x : 𝕀 ↦
      max (r - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K (x : 𝔸[K]).1) 1) 0) :=
    (continuous_const.sub
      (((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
        (continuous_fst.comp Units.continuous_val)).dist continuous_const)).max continuous_const
  exact hcont.measurable.indicator hopen.measurableSet

/-- The idelic theta sum `thetaSum d r` is measurable on `𝔸_K^×`. -/
theorem measurable_thetaSum (d : 𝔸ᶠ[K]ˣ) (r : ℝ) : Measurable (thetaSum d r) := by
  have : Countable Kˣ := Units.val_injective.countable
  have hdef : thetaSum d r = fun b ↦
      ∑' γ : Kˣ, adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b) :=
    funext (thetaSum_def d r)
  rw [hdef]
  exact Measurable.tsum fun γ ↦
    (measurable_adelicTent d r).comp (continuous_const.mul continuous_id).measurable

/-- Summing `adelicTent d r (γ * b)` over `γ ∈ IdeleGroup.principalSubgroup (𝓞 K) K` gives
`thetaSum d r b`. -/
theorem tsum_principalSubgroup_adelicTent (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (b : 𝕀) :
    (∑' γ : IdeleGroup.principalSubgroup (𝓞 K) K, adelicTent d r ((γ : 𝕀) * b)) =
      thetaSum d r b := by
  rw [thetaSum_def, ← (IdeleGroup.principalSubgroupEquiv (𝓞 K) K).toEquiv.tsum_eq
    (fun γ : IdeleGroup.principalSubgroup (𝓞 K) K ↦ adelicTent d r ((γ : 𝕀) * b))]
  exact tsum_congr fun γ ↦
    congrArg (fun x ↦ adelicTent d r (x * b))
      (IdeleGroup.coe_principalSubgroupEquiv_apply (𝓞 K) K γ)

/-- Left multiplication by an element of `IdeleGroup.principalSubgroup (𝓞 K) K` leaves `thetaSum`
unchanged. -/
@[simp]
theorem thetaSum_principal_mul (d : 𝔸ᶠ[K]ˣ) (r : ℝ) (γ : IdeleGroup.principalSubgroup (𝓞 K) K)
    (b : 𝕀) : thetaSum d r ((γ : 𝕀) * b) = thetaSum d r b := by
  obtain ⟨γ₀, hγ₀⟩ := γ.property
  rw [← hγ₀, thetaSum_unitEmbedding_mul]

end TauCeti.GlobalNumberFields
