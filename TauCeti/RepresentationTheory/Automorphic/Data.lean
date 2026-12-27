/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
public import TauCeti.Analysis.Asymptotics.ModerateGrowth
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Height
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.IntegralModel

/-!
# Auxiliary choices for automorphic forms

For the affine algebraic group with coordinate Hopf algebra `H` over a
number field `K`, fix an embedding into a general linear group, an integral
model and maximal compact subgroups at infinity.

The height is evaluated on the adelic group after reassembling its coordinates.
Changing the embedding changes the height by at most a polynomial in either
direction and hence gives the same moderate growth condition.

See AdelicAlgebraicGroups §§1.1–1.3, 1.7 and 3.5, and
AutomorphicFormsOnReductiveGroups §§0.4 and 3.2.
-/

public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField

namespace TauCeti.AdelicPoints

open PointTopology

universe u
variable (K H : Type u) [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]

/-- Auxiliary choices for automorphic forms on the points of `Spec H`. -/
structure AutomorphicData where
  /-- One closed immersion over the ground field for the height and the real atlases. -/
  embedding : GeneralLinear.ClosedImmersion K H
  /-- An integral model, also defining the restricting subgroups at finite places. -/
  integral : IntegralModel.SIntegerModel (𝓞 K) K H ∅
  /-- The compact subgroups at infinity. -/
  compact : ∀ w, Subgroup (InfiniteLocalPoints K H w)
  /-- Use full maximal compact subgroups, including their components. -/
  maximal : ∀ w, Maximal (fun U : Subgroup (InfiniteLocalPoints K H w) ↦
    IsCompact (U : Set (InfiniteLocalPoints K H w))) (compact w)

variable {K H}

namespace AutomorphicData

/-- A closed matrix embedding and an integral model exist for every finite type group.
It remains to choose maximal compact subgroups at the infinite places. -/
theorem nonempty_iff :
    Nonempty (AutomorphicData K H) ↔ Algebra.FiniteType K H ∧
      ∀ w, ∃ L : Subgroup (InfiniteLocalPoints K H w),
        Maximal (fun U : Subgroup (InfiniteLocalPoints K H w) ↦
          IsCompact (U : Set (InfiniteLocalPoints K H w))) L := by
  constructor
  · rintro ⟨d⟩
    exact ⟨Algebra.FiniteType.of_surjective d.embedding.coord.toAlgHom d.embedding.surjective,
      fun w ↦ ⟨d.compact w, d.maximal w⟩⟩
  · rintro ⟨h, hs⟩
    obtain ⟨e⟩ := (inferInstance : Nonempty (GeneralLinear.ClosedImmersion K H))
    obtain ⟨M⟩ := IntegralModel.SIntegerModel.nonempty (R := 𝓞 K) (K := K) (H := H) ∅
    choose L hL using hs
    exact ⟨e, M, L, hL⟩

variable (d : AutomorphicData K H)

theorem isCompact (w : InfinitePlace K) :
    IsCompact (d.compact w : Set (InfiniteLocalPoints K H w)) :=
  (d.maximal w).1

/-- Evaluate the global height after reassembling the adelic point. -/
def height (g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H) : ℝ :=
  AdelicPoints.height d.embedding.coord ((infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).symm g)

@[simp]
theorem height_infinitePlacesFiniteContinuousMulEquiv (x : AdelicPoints (𝓞 K) K H) :
    d.height (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H x) =
      AdelicPoints.height d.embedding.coord x := by
  rw [height, ContinuousMulEquiv.symm_apply_apply]

variable (g h : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H)

theorem one_le_height : 1 ≤ d.height g :=
  AdelicPoints.one_le_height d.embedding.coord _

theorem height_mul_le : d.height (g * h) ≤ d.height g * d.height h := by
  rw [height, map_mul]
  exact AdelicPoints.height_mul_le d.embedding.coord _ _

/-- The height from any other matrix embedding is bounded by a polynomial in the first. -/
theorem hasModerateGrowth_height (d' : AutomorphicData K H) :
    HasModerateGrowth d.height d'.height := by
  obtain ⟨C, _, n, _, h⟩ := exists_height_le d.embedding.surjective d'.embedding.coord
  refine (HasModerateGrowth.iff_nat d.one_le_height).mpr ⟨C, n, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (zero_le_one.trans (d'.one_le_height x))]
  obtain ⟨y, rfl⟩ := (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).surjective x
  rw [height_infinitePlacesFiniteContinuousMulEquiv, height_infinitePlacesFiniteContinuousMulEquiv]
  exact h y

/-- Moderate growth is independent of the choices made for the adelic group. -/
theorem hasModerateGrowth_iff (d' : AutomorphicData K H) {V : Type*} [Norm V]
    (f : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints (𝓞 K) K H → V) :
    HasModerateGrowth d.height f ↔ HasModerateGrowth d'.height f :=
  HasModerateGrowth.height_change (fun x ↦ zero_le_one.trans (d.one_le_height x))
    (fun x ↦ zero_le_one.trans (d'.one_le_height x))
    (d'.hasModerateGrowth_height d) (d.hasModerateGrowth_height d')

end AutomorphicData

end TauCeti.AdelicPoints
