/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Discrete

/-!
# Rational points in the coordinates for automorphic forms

To differentiate an automorphic form in each infinite variable it is convenient to
write an adelic point as a family of points over the infinite completions together
with one finite adelic point. The rational subgroup in these coordinates uses the
_same_ rational point in all components. Invariance under this subgroup is equivalent
to invariance of the pullback under left translation by the rational diagonal.

We use the convention of `TauCeti.AdelicPoints` for general Dedekind domains.
The closedness and discreteness statements concern the full adeles of a number field.
-/

public noncomputable section

open IsDedekindDomain NumberField WithConv
open scoped NumberField

namespace TauCeti.AdelicPoints

open PointTopology

variable (R K H : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

section HopfAlgebra

variable [Semiring H] [HopfAlgebra K H]

/-- The rational diagonal as a subgroup of the product acting by left translation. -/
def rationalSubgroupOfInfinitePlacesFinite :
    Subgroup ((∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H) :=
  (diagonal R K H).range.map (infinitePlacesFiniteContinuousMulEquiv R K H : _ →* _)

theorem rationalSubgroupOfInfinitePlacesFinite_def :
    rationalSubgroupOfInfinitePlacesFinite R K H =
      (diagonal R K H).range.map (infinitePlacesFiniteContinuousMulEquiv R K H : _ →* _) :=
  (rfl)

theorem coe_rationalSubgroupOfInfinitePlacesFinite :
    (rationalSubgroupOfInfinitePlacesFinite R K H : Set _) =
      (infinitePlacesFiniteContinuousMulEquiv R K H) '' Set.range (diagonal R K H) := by
  rw [rationalSubgroupOfInfinitePlacesFinite, Subgroup.coe_map, MonoidHom.coe_range,
    MonoidHom.coe_ofClass]

variable {R K H}

/-- Every diagonal image lies in the rational subgroup. -/
theorem infinitePlacesFiniteContinuousMulEquiv_diagonal_mem (x : WithConv (H →ₐ[K] K)) :
    infinitePlacesFiniteContinuousMulEquiv R K H (diagonal R K H x) ∈
      rationalSubgroupOfInfinitePlacesFinite R K H := by
  rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite]
  exact Set.mem_image_of_mem _ (Set.mem_range_self x)

/-- The archimedean and finite components come from one rational point. -/
theorem mem_rationalSubgroupOfInfinitePlacesFinite_iff
    {g : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H} :
    g ∈ rationalSubgroupOfInfinitePlacesFinite R K H ↔ ∃ x : WithConv (H →ₐ[K] K),
      (∀ w, AlgHom.mapValue (Algebra.ofId K w.Completion) x = g.1 w) ∧
      finiteDiagonal R K H x = g.2 := by
  rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite, ← Set.range_comp]
  simp only [Set.mem_range, Function.comp_apply, infinitePlacesFiniteContinuousMulEquiv_diagonal,
    Prod.ext_iff, funext_iff]

/-- **Homomorphisms of affine groups in coordinates**: the map on adelic points given by a
homomorphism `φ` of Hopf algebras acts on the components at the infinite places and on the finite
component by the maps given by `φ`. -/
theorem infinitePlacesFiniteContinuousMulEquiv_mapDomain {H' : Type*} [Semiring H']
    [HopfAlgebra K H'] (φ : H →ₐc[K] H') (x : AdelicPoints R K H') :
    infinitePlacesFiniteContinuousMulEquiv R K H (BialgHom.mapDomain φ x) =
      (fun w ↦ BialgHom.mapDomain φ ((infinitePlacesFiniteContinuousMulEquiv R K H' x).1 w),
        BialgHom.mapDomain φ (infinitePlacesFiniteContinuousMulEquiv R K H' x).2) := by
  refine Prod.ext (funext fun w ↦ ?_) ?_
  · simp only [infinitePlacesFiniteContinuousMulEquiv_apply_fst]
    exact WithConv.ext (AlgHom.ext fun h ↦ by simp)
  · simp only [infinitePlacesFiniteContinuousMulEquiv_apply_snd]
    exact WithConv.ext (AlgHom.ext fun h ↦ by simp)

/-- Left invariance in product coordinates agrees with rational left invariance on
the adelic group. -/
theorem forall_mem_rationalSubgroupOfInfinitePlacesFinite_mul_eq_iff {X : Type*}
    (f : (∀ w, InfiniteLocalPoints K H w) × FiniteAdelicPoints R K H → X) :
    (∀ γ ∈ rationalSubgroupOfInfinitePlacesFinite R K H, ∀ g, f (γ * g) = f g) ↔
      ∀ x : WithConv (H →ₐ[K] K), ∀ y : AdelicPoints R K H,
        f (infinitePlacesFiniteContinuousMulEquiv R K H (diagonal R K H x * y)) =
          f (infinitePlacesFiniteContinuousMulEquiv R K H y) := by
  constructor
  · intro h x y
    rw [map_mul]
    exact h _ (infinitePlacesFiniteContinuousMulEquiv_diagonal_mem x) _
  · intro h γ hγ g
    rw [← SetLike.mem_coe, coe_rationalSubgroupOfInfinitePlacesFinite] at hγ
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hγ
    obtain ⟨y, rfl⟩ := (infinitePlacesFiniteContinuousMulEquiv R K H).surjective g
    simpa only [map_mul] using h x y

end HopfAlgebra

variable [NumberField K]

/-- The rational subgroup in product coordinates is closed. -/
theorem isClosed_rationalSubgroupOfInfinitePlacesFinite [Semiring H] [HopfAlgebra K H] :
    IsClosed (SetLike.coe (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H)) := by
  rw [coe_rationalSubgroupOfInfinitePlacesFinite]
  exact (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).toHomeomorph.isClosedMap _
    (isClosed_range_diagonal K H)

/-- For a group of finite type the rational subgroup is discrete. -/
instance discreteTopology_rationalSubgroupOfInfinitePlacesFinite
    [CommSemiring H] [HopfAlgebra K H] [Algebra.FiniteType K H] :
    DiscreteTopology (rationalSubgroupOfInfinitePlacesFinite (𝓞 K) K H) := by
  rw [← SetLike.isDiscrete_iff_discreteTopology, coe_rationalSubgroupOfInfinitePlacesFinite]
  exact (isDiscrete_range_diagonal K H).image
    (infinitePlacesFiniteContinuousMulEquiv (𝓞 K) K H).toHomeomorph.isInducing

end TauCeti.AdelicPoints
