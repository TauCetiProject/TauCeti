/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FractionalIdeal
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Adelic tents and the theta lattice

Let `K` be a number field, `d` a finite idele and `r` real. The **adelic tent** at an idele `x` is
`tent_{d,r}(x) = max (r - dist (x_∞, 1)) 0` if `d (x_f - 1) ∈ Ô_K` and `0` otherwise, with `x_∞`
read in the mixed space `ℝ^{r₁} × ℂ^{r₂}` with its sup norm. This file proves that the idelic theta
sum `Θ_r(b) = ∑_{γ ∈ Kˣ} tent_{d,r}(γ b)` of an idele `b` has finitely many nonzero terms.

The `γ ∈ K` with `d (γ b_f - 1) ∈ Ô_K` are empty or form a coset of the fractional ideal `𝔞` of
`(d b_f)⁻¹`, so the points `b_∞ σ(γ)` with `tent_{d,r}(γ b) ≠ 0` lie in a translate of the lattice
`Λ = b_∞ 𝔞`, of covolume `|b| · [d]⁻¹ · 2^{-r₂} √|d_K|`, where `|b|` is the module of `b` and
`[d] = FiniteAdeleRing.genIndex K d` is the generalized index of `d`. Hence these `γ` are finitely
many, and by Minkowski's theorem for the unit ball (`ZLattice.exists_ne_zero_mem_norm_le`) `Λ` has a
nonzero vector of norm `O(|b| ^ (1/n))`, where `n = finrank ℝ (mixedSpace K) = [K : ℚ]`.

The short vector of `Λ` gives fundamental domains of `Λ` of small diameter, which serve to compare
the theta sums `Θ_{r/3}(b)` and `Θ_r(b)` by a Riemann-sum estimate.

## Main definitions

* `TauCeti.GlobalNumberFields.adelicTent`: the adelic tent `tent_{d,r}`.

## Main results

* `TauCeti.GlobalNumberFields.adelicTent_pos_iff`: where the tent is positive.
* `TauCeti.GlobalNumberFields.hasFiniteSupport_adelicTent_unitEmbedding_mul`: finiteness.
* `TauCeti.GlobalNumberFields.exists_ne_zero_norm_mul_mixedEmbedding_le`: Minkowski's theorem for
  `b_∞ 𝔞`: some nonzero `α ∈ 𝔞` has `‖b_∞ σ(α)‖ ≤ c · |b| ^ (1/n)`, with `c` independent of `b`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions* (1950), in
  Cassels–Fröhlich, *Algebraic Number Theory*, Chapter XV, §4.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/ClassField/HeckeL/IdelicThetaSum.lean`, declarations `adelicTent` and
`dist_le_and_mem_of_adelicTent_ne_zero`.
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

/-- If the tents at `γ b` and `γ₀ b` are positive, then `γ - γ₀ ∈ 𝔞`. -/
private theorem sub_mem_thetaIdeal {d : 𝔸ᶠ[K]ˣ} {r : ℝ} {b : 𝕀} {γ γ₀ : Kˣ}
    (hγ : 0 < adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ * b))
    (hγ₀ : 0 < adelicTent d r (IdeleGroup.unitEmbedding (𝓞 K) K γ₀ * b)) :
    (γ : K) - γ₀ ∈ (thetaIdeal d b : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [adelicTent_pos_iff, mul_sub_one_unitEmbedding_mul] at hγ hγ₀
  rw [mem_thetaIdeal, map_sub, mul_sub, ← sub_sub_sub_cancel_right _ _ (d : 𝔸ᶠ[K])]
  exact sub_mem hγ.1 hγ₀.1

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
  have : DiscreteTopology (thetaLattice d b).toAddSubgroup :=
    inferInstanceAs (DiscreteTopology (thetaLattice d b))
  refine (((thetaLattice d b).toAddSubgroup.finite_inter
    (isBounded_ball (x := 1 - t) (r := r))).preimage hφ.injOn).subset fun γ hγ ↦ ?_
  refine ⟨?_, mem_thetaLattice.2 ⟨_, sub_mem_thetaIdeal (hpos hγ) (hpos hγ₀), ?_⟩⟩
  · rw [mem_ball, dist_sub_right, ← ringEquiv_mixedSpace_unitEmbedding_mul]
    exact (adelicTent_pos_iff.1 (hpos hγ)).2
  · simp only [t, u, map_sub, mul_sub]

end TauCeti.GlobalNumberFields
