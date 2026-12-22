/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Away
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GlobalPoints
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Existence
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

Every finite type affine group has an integral model away from every set `S` of places
(`TauCeti.IntegralModel.SIntegerModel.nonempty`), including `S = ∅`, by taking the schematic
closure of a closed embedding into a general linear group. No enlargement of `S` is needed, in
contrast with `TauCeti.IntegralModel.SIntegerModel.exists_finset_nonempty`.

## Main declarations

* `TauCeti.IntegralModel.SIntegerModel.nonempty`: existence of integral models away from any set
  of places.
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

/-- **Integral models exist away from every set of places.** An affine group of finite type over
the fraction field `K` of a Dedekind domain has an integral model away from any set `S` of places,
in particular over the Dedekind domain itself (`S = ∅`). -/
theorem nonempty [Algebra.FiniteType K H] (S : Set (HeightOneSpectrum R)) :
    Nonempty (SIntegerModel R K H S) := by
  obtain ⟨𝓗, -, h𝓗, ⟨e⟩⟩ := CommHopfAlgCat.exists_flat_bialgEquiv_baseChange (S.integer K) K H
  exact ⟨⟨𝓗, h𝓗, e⟩⟩

variable {S T : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

include M in
/-- The generic fibre of an integral model is of finite type. -/
theorem finiteType : Algebra.FiniteType K H :=
  .of_surjective (M.genericFiberEquiv : K ⊗[S.integer K] M.coord →ₐ[K] H)
    M.genericFiberEquiv.surjective

/-- For `S ⊆ T`, the integers of the finite adele ring away from `T` as a subalgebra over the
`S`-integers. -/
private noncomputable def awayIntegersSubalgebra (h : S ⊆ T) :
    Subalgebra (S.integer K) (FiniteAdeleRing.Away R K T) where
  toSubsemiring := (FiniteAdeleRing.Away.integers (R := R) (K := K) (S := T)).toSubsemiring
  algebraMap_mem' x := FiniteAdeleRing.Away.mem_integers.2 fun v ↦ by
    rw [IsScalarTower.algebraMap_apply (S.integer K) K (FiniteAdeleRing.Away R K T),
      FiniteAdeleRing.Away.algebraMap_apply]
    exact (HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff _ _).2
      (x.property v.val fun hv ↦ v.property (h hv))

/-- The integral points of a model `M` away from `T ⊇ S`: the subgroup of `G(𝔸_{K,f}^T)` of points
with integral values on the image of the coordinate algebra of `M`. -/
noncomputable def awayLevel (T : Set (HeightOneSpectrum R)) (h : S ⊆ T) :
    Subgroup (FiniteAwayPoints R K H T) :=
  (pointsMap M.genericFiberEquiv (awayIntegersSubalgebra h)).range

/-- A point away from `T` is integral for the model exactly when its values on the image of the
coordinate algebra are integral at every place outside `T`. -/
theorem mem_awayLevel_iff (h : S ⊆ T) {x : FiniteAwayPoints R K H T} :
    x ∈ M.awayLevel T h ↔ ∀ a : M.coord,
      x (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ FiniteAdeleRing.Away.integers := by
  rw [awayLevel, MonoidHom.mem_range, ← MonoidHom.mem_mrange, mem_mrange_pointsMap_iff]
  rfl

/-- The integral points of a model away from `T` form an open subgroup of `G(𝔸_{K,f}^T)`. -/
theorem isOpen_awayLevel (h : S ⊆ T) :
    IsOpen (M.awayLevel T h : Set (FiniteAwayPoints R K H T)) :=
  isOpen_range_pointsMap _ _ FiniteAdeleRing.Away.isOpen_integers

/-- The integral points of a model away from `T` form a compact subgroup of `G(𝔸_{K,f}^T)` when
the local integers are compact, for instance for a number field. -/
theorem isCompact_awayLevel [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (h : S ⊆ T) : IsCompact (M.awayLevel T h : Set (FiniteAwayPoints R K H T)) :=
  isCompact_range_pointsMap _ _ FiniteAdeleRing.Away.isCompact_integers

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
