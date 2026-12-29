/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.MeasureTheory.Measure.Lebesgue.Cone.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Join

/-!
# The volume of a cone in unimodular coordinates

Let `F` be a measurable subset of `ℝⁿ⁺¹ = Fin (n + 1) → ℝ` lying in the hyperplane
`⟨ν, ·⟩ = c` of an integer vector `ν`, and let `A` be `n` integer rows completing `ν` to an
integer matrix `(ν; A)` of determinant `±1`. The rows of `A` are coordinates on the hyperplane,
and in them `F` becomes the set `realLatticeMap A '' F` of `ℝⁿ`. For every point `p`, the cone
`convexJoin ℝ {p} F` with apex `p` over `F` has volume

`vol (convexJoin ℝ {p} F) = |c - ⟨ν, p⟩| vol (realLatticeMap A '' F) / (n + 1)`

(`MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_isUnit_det`): the lattice distance of
the apex from the hyperplane times the volume of the base read in the coordinates `A`, divided by
`n + 1`. For a lattice polytope cut into the cones from one point over its facets, this reduces
its volume to the lattice volumes of its facets.

The formula follows from the cone formula in a product
(`MeasureTheory.Measure.volume_prod_convexJoin_singleton_singleton_prod`) in three steps. Splitting
off the first coordinate identifies `ℝⁿ⁺¹` with `ℝ × ℝⁿ` and preserves volume, which gives the
formula for a base in a coordinate hyperplane `y₀ = c`
(`MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_forall_apply_zero_eq`). A linear
automorphism `L` of `ℝⁿ⁺¹` scales volumes by `|det L|` and carries cones to cones, so if the first
coordinate of `L` is constant, equal to `c`, on `F`, then `|det L| vol (convexJoin ℝ {p} F)` is
`|c - (L p)₀| / (n + 1)` times the volume of the image of `F` under the last `n` coordinates of
`L` (`MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_det_ne_zero`). For the integer
matrix `(ν; A)`, of determinant `±1`, this is the formula above.

A base of dimension less than `n` has volume zero in these coordinates: an affine map sends a set
whose vector span has dimension less than that of the target into a proper affine subspace, which
is null for every additive Haar measure
(`MeasureTheory.Measure.addHaar_image_eq_zero_of_finrank_vectorSpan_lt`). So in the cone
decomposition of a polytope only the cones over faces of dimension `n` contribute.

## Main definitions

* `TauCeti.realLatticeMap A`: the linear map `ℝ^ι → ℝ^κ` of an integer matrix with rows `A k`.

## Main results

* `TauCeti.det_realLatticeMap`: the determinant of `realLatticeMap A` is that of `A`.
* `MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_forall_apply_zero_eq`: the volume of a
  cone over a base in the coordinate hyperplane `y₀ = c`.
* `MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_det_ne_zero`: the volume of a cone
  over a base in a coordinate hyperplane of a linear automorphism.
* `MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_isUnit_det`: the volume of a cone over
  a base in the hyperplane `⟨ν, ·⟩ = c`, in the coordinates of a unimodular completion of `ν`.
* `MeasureTheory.Measure.addHaar_image_eq_zero_of_finrank_vectorSpan_lt`: a set of dimension less
  than that of the target has null image under an affine map.

## References

* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Appendix E, for the volumes of lattice polytopes through their facets.
-/

public section

noncomputable section

open Module Set

namespace TauCeti

variable {ι κ : Type*} [Fintype ι]

/-- The linear map `ℝ^ι → ℝ^κ` of the integer matrix with rows `A k`, sending `y` to the vector
of the weights `∑ i, A k i * y i`. It is the real extension of the homomorphism `ℤ^ι → ℤ^κ` of the
same matrix. -/
def realLatticeMap (A : κ → ι → ℤ) : (ι → ℝ) →ₗ[ℝ] κ → ℝ :=
  ((Matrix.of A).map ((↑) : ℤ → ℝ)).mulVecLin

@[simp]
theorem realLatticeMap_apply (A : κ → ι → ℤ) (y : ι → ℝ) (k : κ) :
    realLatticeMap A y k = ∑ i, (A k i : ℝ) * y i := by
  simp [realLatticeMap, Matrix.mulVec, dotProduct]

/-- The determinant of the linear map of a square integer matrix is the determinant of the
matrix. -/
theorem det_realLatticeMap [DecidableEq ι] (A : ι → ι → ℤ) :
    LinearMap.det (realLatticeMap A) = (Matrix.of A).det := by
  rw [realLatticeMap, Matrix.det_mulVecLin, Int.cast_det]

end TauCeti

namespace MeasureTheory.Measure

/-- Under an affine map `f : E → W` of finite-dimensional real vector spaces, a set whose vector
span has dimension less than that of `W` has an image of measure zero for every additive Haar
measure on `W`: the image lies in a proper affine subspace. -/
theorem addHaar_image_eq_zero_of_finrank_vectorSpan_lt {E W : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] (μ : Measure W)
    [μ.IsAddHaarMeasure] (f : E →ᵃ[ℝ] W) {S : Set E}
    (hS : finrank ℝ (vectorSpan ℝ S) < finrank ℝ W) : μ (f '' S) = 0 := by
  refine measure_mono_null (subset_affineSpan ℝ _) (addHaar_affineSubspace μ _ fun htop ↦ ?_)
  have hle : finrank ℝ (vectorSpan ℝ (f '' S)) ≤ finrank ℝ (vectorSpan ℝ S) := by
    rw [← AffineMap.map_vectorSpan]
    exact Submodule.finrank_map_le _ _
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ W W htop, finrank_top] at hle
  exact (hle.trans_lt hS).false

variable {n : ℕ}

/-- **The volume of a cone over a base in a coordinate hyperplane.** If the measurable set `F` of
`ℝⁿ⁺¹` lies in the hyperplane `y₀ = c`, then for every apex `p` the cone `convexJoin ℝ {p} F` has
volume `|c - p₀| / (n + 1)` times the volume of `F` read in the last `n` coordinates. -/
theorem volume_convexJoin_singleton_eq_of_forall_apply_zero_eq (p : Fin (n + 1) → ℝ) {c : ℝ}
    {F : Set (Fin (n + 1) → ℝ)} (hF : MeasurableSet F) (hFc : ∀ y ∈ F, y 0 = c) :
    volume (convexJoin ℝ {p} F) =
      ENNReal.ofReal (|c - p 0| / (n + 1)) * volume ((fun y (k : Fin n) ↦ y k.succ) '' F) := by
  set G : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun y k ↦ y k.succ
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  -- Splitting off the first coordinate is a linear map `K`, carrying `F` to `{c} × G(F)`.
  set K : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ × (Fin n → ℝ) :=
    (LinearMap.proj 0).prod (LinearMap.pi fun k : Fin n ↦ LinearMap.proj k.succ)
  have hK (y : Fin (n + 1) → ℝ) : K y = (y 0, G y) := by ext <;> simp [K, G]
  have hKe : ⇑K = e := by
    ext y : 1
    simp [e, hK, G, Fin.tail_def]
  have hKF : K '' F = {c} ×ˢ (G '' F) := by
    ext ⟨r, z⟩
    simp only [mem_image, hK, Prod.mk.injEq, mem_prod, mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl, rfl⟩
      exact ⟨hFc y hy, y, hy, rfl⟩
    · rintro ⟨rfl, y, hy, rfl⟩
      exact ⟨y, hy, hFc y hy, rfl⟩
  have hKP : K '' convexJoin ℝ {p} F = convexJoin ℝ {K p} (K '' F) := by
    rw [← LinearMap.coe_toAffineMap, AffineMap.image_convexJoin, image_singleton]
  -- The base read in the last coordinates is the preimage of `F` under `z ↦ (c, z)`.
  have hGF : MeasurableSet (G '' F) := by
    have hpre : G '' F = (fun z : Fin n → ℝ ↦ (Fin.cons c z : Fin (n + 1) → ℝ)) ⁻¹' F := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨_, hz, rfl⟩⟩
      rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, ← hFc y hy]
      convert hy using 1
      exact Fin.cons_self_tail y
    rw [hpre]
    exact hF.preimage (continuous_const.finCons continuous_id).measurable
  calc volume (convexJoin ℝ {p} F)
      -- Splitting off the first coordinate preserves Lebesgue measure.
      _ = (volume.prod volume) (K '' convexJoin ℝ {p} F) := by
        rw [← volume_eq_prod,
          ← (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 0).measure_preimage_equiv, hKe,
          preimage_image_eq _ e.injective]
      -- In these coordinates the cone has apex `K p` and base `{c} × G(F)`.
      _ = ENNReal.ofReal (|c - (K p).1| / (finrank ℝ (Fin n → ℝ) + 1)) * volume (G '' F) := by
        rw [hKP, hKF]
        exact volume_prod_convexJoin_singleton_singleton_prod _ _ _ hGF
      _ = ENNReal.ofReal (|c - p 0| / (n + 1)) * volume (G '' F) := by
        rw [hK, finrank_fin_fun]

/-- **The volume of a cone in linear coordinates.** Let `L` be a linear automorphism of `ℝⁿ⁺¹`,
and `F` a measurable set on which the first coordinate of `L` is constant, equal to `c`. For every
apex `p`, the cone `convexJoin ℝ {p} F` has volume `|c - (L p)₀| / (n + 1)` times the volume of
the image of `F` under the last `n` coordinates of `L`, up to the factor `|det L|` by which `L`
scales volumes. -/
theorem volume_convexJoin_singleton_eq_of_det_ne_zero
    {L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ} (hL : LinearMap.det L ≠ 0)
    (p : Fin (n + 1) → ℝ) {c : ℝ} {F : Set (Fin (n + 1) → ℝ)} (hF : MeasurableSet F)
    (hFc : ∀ y ∈ F, L y 0 = c) :
    ENNReal.ofReal |LinearMap.det L| * volume (convexJoin ℝ {p} F) =
      ENNReal.ofReal (|c - L p 0| / (n + 1)) *
        volume ((fun y (k : Fin n) ↦ L y k.succ) '' F) := by
  -- `L` is a homeomorphism, so it carries the measurable set `F` to a measurable set.
  have hLF : MeasurableSet (L '' F) := by
    have he := (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    simpa using he.measurableSet_image.2 hF
  rw [← addHaar_image_linearMap, ← LinearMap.coe_toAffineMap, AffineMap.image_convexJoin,
    image_singleton, LinearMap.coe_toAffineMap,
    volume_convexJoin_singleton_eq_of_forall_apply_zero_eq _ hLF
      (forall_mem_image.2 fun y hy ↦ hFc y hy), image_image]

/-- **The volume of a cone in unimodular coordinates.** Let `ν` be an integer vector and `A` a
family of `n` integer rows completing it to an integer matrix `(ν; A)` of determinant `±1`. If the
measurable set `F` lies in the hyperplane `⟨ν, ·⟩ = c`, then for every apex `p` the cone
`convexJoin ℝ {p} F` has volume `|c - ⟨ν, p⟩| vol (realLatticeMap A '' F) / (n + 1)`: the lattice
distance of `p` from the hyperplane times the volume of `F` in the coordinates `A`, divided by
`n + 1`. -/
theorem volume_convexJoin_singleton_eq_of_isUnit_det {ν : Fin (n + 1) → ℤ}
    {A : Fin n → Fin (n + 1) → ℤ} (hA : IsUnit (Matrix.of (Fin.cons ν A)).det)
    (p : Fin (n + 1) → ℝ) {c : ℝ} {F : Set (Fin (n + 1) → ℝ)} (hF : MeasurableSet F)
    (hFc : ∀ y ∈ F, ∑ i, (ν i : ℝ) * y i = c) :
    volume (convexJoin ℝ {p} F) =
      ENNReal.ofReal (|c - ∑ i, (ν i : ℝ) * p i| / (n + 1)) *
        volume (TauCeti.realLatticeMap A '' F) := by
  set L := TauCeti.realLatticeMap (Fin.cons ν A : Fin (n + 1) → Fin (n + 1) → ℤ)
  -- The determinant of `L` is `±1`.
  have hdet : |LinearMap.det L| = 1 := by
    rw [TauCeti.det_realLatticeMap]
    rcases Int.isUnit_iff.1 hA with h | h <;> simp [h]
  have hL0 (y : Fin (n + 1) → ℝ) : L y 0 = ∑ i, (ν i : ℝ) * y i := by
    simp [L]
  have hLA : (fun y (k : Fin n) ↦ L y k.succ) = TauCeti.realLatticeMap A := by
    ext y k
    simp [L]
  have h := volume_convexJoin_singleton_eq_of_det_ne_zero
    (abs_ne_zero.1 (hdet.trans_ne one_ne_zero)) p hF (fun y hy ↦ (hL0 y).trans (hFc y hy))
  rwa [hdet, ENNReal.ofReal_one, one_mul, hL0, hLA] at h

end MeasureTheory.Measure
