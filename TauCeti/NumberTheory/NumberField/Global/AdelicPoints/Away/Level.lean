/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology

/-!
# The adelic level of an integral model away from a set of places

Let `R` be a Dedekind domain with fraction field `K`, let `G = Spec H` be an affine group over `K`,
and let `M` be an integral model of `G` away from a set `S` of height one primes of `R`, with
coordinate algebra `𝓗`. For a set `T ⊇ S` of primes, the integral points of `M` away from `T` are
the points of `G(𝔸_{K,f}^T)` with values in the integral adeles `∏_{v ∉ T} 𝒪_v` on the image of
`𝓗`. They form an open subgroup `TauCeti.IntegralModel.SIntegerModel.awayLevel`, which is compact
when the local integers `𝒪_v` are, for instance for a number field. The rational points in it are
the global integral points: `G(K) ∩ M.awayLevel T = M.globalPoints T`.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.awayLevel`: the integral points of a model away from `T`.
* `TauCeti.IntegralModel.SIntegerModel.isOpen_awayLevel`,
  `TauCeti.IntegralModel.SIntegerModel.isCompact_awayLevel`: it is open, and compact when the local
  integers are.
* `TauCeti.IntegralModel.SIntegerModel.comap_finiteAwayDiagonal_awayLevel`: the rational points of
  the level are the global integral points.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorems 3.4 and 3.6, pp. 5–8.
-/

public section

open IsDedekindDomain TensorProduct

namespace TauCeti.IntegralModel.SIntegerModel

universe u

open AdelicPoints

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S T : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The integral points of a model `M` away from `T ⊇ S`: the subgroup of `G(𝔸_{K,f}^T)` of points
with integral values on the image of the coordinate algebra of `M`. -/
noncomputable def awayLevel (T : Set (HeightOneSpectrum R)) (h : S ⊆ T) :
    Subgroup (FiniteAwayPoints R K H T) :=
  (pointsMap M.genericFiberEquiv (FiniteAdeleRing.Away.integersSubalgebra h)).range

/-- A point away from `T` is integral for the model exactly when its values on the image of the
coordinate algebra are integral at every place outside `T`. -/
theorem mem_awayLevel_iff (h : S ⊆ T) {x : FiniteAwayPoints R K H T} :
    x ∈ M.awayLevel T h ↔ ∀ a : M.coord,
      x (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ FiniteAdeleRing.Away.integers := by
  simp only [awayLevel, MonoidHom.mem_range, ← MonoidHom.mem_mrange, mem_mrange_pointsMap_iff,
    FiniteAdeleRing.Away.mem_integersSubalgebra]

/-- The integral points of a model away from `T` form an open subgroup of `G(𝔸_{K,f}^T)`. -/
theorem isOpen_awayLevel (h : S ⊆ T) :
    IsOpen (M.awayLevel T h : Set (FiniteAwayPoints R K H T)) :=
  isOpen_range_pointsMap _ _ <| by
    rw [FiniteAdeleRing.Away.coe_integersSubalgebra]
    exact FiniteAdeleRing.Away.isOpen_integers

/-- The integral points of a model away from `T` form a compact subgroup of `G(𝔸_{K,f}^T)` when
the local integers are compact, for instance for a number field. -/
theorem isCompact_awayLevel [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (h : S ⊆ T) : IsCompact (M.awayLevel T h : Set (FiniteAwayPoints R K H T)) :=
  isCompact_range_pointsMap _ _ <| by
    rw [FiniteAdeleRing.Away.coe_integersSubalgebra]
    exact FiniteAdeleRing.Away.isCompact_integers

/-- **The rational points of the level are the global integral points**:
`G(K) ∩ M.awayLevel T = M.globalPoints T` inside `G(𝔸_{K,f}^T)`. -/
theorem comap_finiteAwayDiagonal_awayLevel (h : S ⊆ T) :
    (M.awayLevel T h).comap (finiteAwayDiagonal R K H T) = M.globalPoints T h := by
  ext g
  rw [Subgroup.mem_comap, mem_awayLevel_iff, mem_globalPoints_iff]
  refine forall_congr' fun a ↦ ?_
  rw [finiteAwayDiagonal_apply_apply, FiniteAdeleRing.Away.mem_integers, Set.mem_integer_iff,
    SetCoe.forall]
  exact forall₂_congr fun v _ ↦ by
    rw [FiniteAdeleRing.Away.algebraMap_apply]
    exact HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff v _

end TauCeti.IntegralModel.SIntegerModel
