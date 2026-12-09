/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.PositiveDegrees.Scale.Grading

/-!
# Changing the positive degree function of a completed BCH group

Two cutoff functions on the same allowed monoid give canonically isomorphic completed
Baker–Campbell–Hausdorff groups. The equivalence is induced by the identity Lie homomorphism
with the finite-maximum cutoff modulus in each direction. It preserves exponentials and ordered
products and commutes with completed maps. For a grading over a commutative rational algebra, use
the rational scalar restriction of its homogeneous pieces in the BCH tower.

Scaling a cutoff function by a positive integer `c` identifies the new order-`k` truncation
with the old order-`⌊k / c⌋` truncation.

Adapted from `Mei/Algebra/Lie/BCH/ChangeDegree.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex, Claude.
-/

public section

open TauCeti.CompletedGroup (projection)

universe u

namespace TauCeti

namespace PositiveDegrees

section Truncation

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [LieRing L]
  [LieAlgebra R L] (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] (c : ℕ) [NeZero c]

/-- The order-`k` degree ideal for the scaled degree function is the order-`⌊k / c⌋`
degree ideal for the original one. -/
theorem degreeIdeal_scale (k : ℕ) :
    (d.scale c).degreeIdeal ℒ k = d.degreeIdeal ℒ (k / c) :=
  LieSubmodule.toSubmodule_injective (by simp only [degreeIdeal_toSubmodule, degreeSubmodule_scale])

/-- The identity on representatives identifies an original truncation with the corresponding
scaled truncation. -/
def truncatedScaleEquiv (k : ℕ) : d.truncatedLie ℒ (k / c) ≃ₗ⁅R⁆
    (d.scale c).truncatedLie ℒ k :=
  (d.degreeIdeal ℒ (k / c)).quotEquivOfEq _ (d.degreeIdeal_scale ℒ c k).symm

/-- The truncation equivalence sends a class to the class of the same Lie element. -/
@[simp]
theorem truncatedScaleEquiv_mk (k : ℕ) (x : L) :
    d.truncatedScaleEquiv ℒ c k (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk x :=
  LieIdeal.quotEquivOfEq_mk _ _ _ _

/-- The inverse truncation equivalence also preserves representatives. -/
@[simp]
theorem truncatedScaleEquiv_symm_mk (k : ℕ) (x : L) :
    (d.truncatedScaleEquiv ℒ c k).symm (LieSubmodule.Quotient.mk x) =
      LieSubmodule.Quotient.mk x :=
  LieIdeal.quotEquivOfEq_symm_mk _ _ _ _

/-- At the matching orders, the truncated change-of-degree map is the Lie equivalence
of the original and scaled truncations. -/
theorem truncatedMap_changeDegree_scale (k : ℕ) :
    (GradedLieHom.changeDegree d (d.scale c) (d.scale_monoid c).symm ℒ).truncatedMap k
      (PositiveDegreeMap.changeDegree_self_scale_modulus_le d c k) =
      (d.truncatedScaleEquiv ℒ c k).toLieHom := by
  apply (d.degreeIdeal ℒ (k / c)).lieHom_qext
  intro x
  simp [LieIdeal.mkQ_apply]

end Truncation

variable {N : Type*} {L : Type u} [AddCommMonoid N] [DecidableEq N]
  [LieRing L] [LieAlgebra ℚ L] (d e p : PositiveDegrees N) (ℒ : N → Submodule ℚ L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [IsPositiveGrading e ℒ]
  [IsPositiveGrading p ℒ]

private theorem completedMap_changeDegree_comp (h : d.monoid = e.monoid) :
    (GradedLieHom.changeDegree e d h.symm ℒ).completedMap.comp
      (GradedLieHom.changeDegree d e h ℒ).completedMap = MonoidHom.id (d.completedBCHGroup ℒ) := by
  rw [← GradedLieHom.completedMap_comp, ← GradedLieHom.completedMap_id]
  exact GradedLieHom.completedMap_congr _ _ (by simp)

/-- Changing the positive degree function on the same allowed monoid gives a canonical
group equivalence induced by the identity Lie homomorphism. -/
noncomputable def changeDegreeEquiv (h : d.monoid = e.monoid) :
    d.completedBCHGroup ℒ ≃* e.completedBCHGroup ℒ :=
  (GradedLieHom.changeDegree d e h ℒ).completedMap.toMulEquiv
    (GradedLieHom.changeDegree e d h.symm ℒ).completedMap
    (completedMap_changeDegree_comp d e ℒ h) (completedMap_changeDegree_comp e d ℒ h.symm)

/-- The forward equivalence applies the completed map of the identity Lie homomorphism. -/
theorem changeDegreeEquiv_apply (h : d.monoid = e.monoid) (x : d.completedBCHGroup ℒ) :
    d.changeDegreeEquiv e ℒ h x = (GradedLieHom.changeDegree d e h ℒ).completedMap x := (rfl)

/-- The inverse equivalence changes the degree function in the opposite direction. -/
@[simp]
theorem changeDegreeEquiv_symm (h : d.monoid = e.monoid) :
    (d.changeDegreeEquiv e ℒ h).symm = e.changeDegreeEquiv d ℒ h.symm := by
  apply MulEquiv.ext
  intro x
  rfl

/-- Changing to the original degree function gives the identity equivalence. -/
@[simp]
theorem changeDegreeEquiv_refl :
    d.changeDegreeEquiv d ℒ rfl = MulEquiv.refl (d.completedBCHGroup ℒ) := by
  apply MulEquiv.ext
  intro x
  rw [changeDegreeEquiv_apply,
    GradedLieHom.completedMap_congr _ (GradedLieHom.id ℒ) (by simp)]
  simp

/-- Successive changes of degree agree with the direct comparison. -/
@[simp]
theorem changeDegreeEquiv_trans (hde : d.monoid = e.monoid) (hep : e.monoid = p.monoid) :
    (d.changeDegreeEquiv e ℒ hde).trans (e.changeDegreeEquiv p ℒ hep) =
      d.changeDegreeEquiv p ℒ (hde.trans hep) := by
  apply MulEquiv.ext
  intro x
  rw [MulEquiv.trans_apply, changeDegreeEquiv_apply, changeDegreeEquiv_apply,
    changeDegreeEquiv_apply, ← MonoidHom.comp_apply, ← GradedLieHom.completedMap_comp]
  exact DFunLike.congr_fun (GradedLieHom.completedMap_congr _ _ (by simp)) x

/-- At order `k`, the comparison uses the truncated identity map from the source order
given by the canonical cutoff modulus. -/
@[simp]
theorem projection_changeDegreeEquiv (h : d.monoid = e.monoid) (k : ℕ)
    (x : d.completedBCHGroup ℒ) :
    projection k (d.changeDegreeEquiv e ℒ h x) =
      BCHGroup.map ((GradedLieHom.changeDegree d e h ℒ).truncatedMap k le_rfl)
        (projection ((PositiveDegreeMap.changeDegree d e h).modulus k) x) := by
  rw [changeDegreeEquiv_apply, GradedLieHom.projection_completedMap]

/-- Changing the cutoff function preserves exponentials of elements of the original
Lie algebra. -/
@[simp]
theorem changeDegreeEquiv_expToCompletion (h : d.monoid = e.monoid) (x : L) :
    d.changeDegreeEquiv e ℒ h (d.expToCompletion ℒ x) = e.expToCompletion ℒ x := by
  simp [changeDegreeEquiv_apply]

/-- In each direction the cutoff modulus controls the change in filtration. Applying this
to both comparisons gives cofinality of the two degree filtrations. -/
theorem changeDegreeEquiv_mem_degreeFiltration (h : d.monoid = e.monoid) (k : ℕ)
    {x : d.completedBCHGroup ℒ}
    (hx : x ∈ CompletedGroup.degreeFiltration (d.bchTower ℒ)
      ((PositiveDegreeMap.changeDegree d e h).modulus k + 1)) :
    d.changeDegreeEquiv e ℒ h x ∈ CompletedGroup.degreeFiltration (e.bchTower ℒ) (k + 1) := by
  rw [changeDegreeEquiv_apply]
  exact (GradedLieHom.changeDegree d e h ℒ).completedMap_mem_degreeFiltration k hx

/-- Finiteness of the support at every order is independent of the cutoff function. -/
@[simp]
theorem hasFiniteSupport_changeDegreeEquiv_iff {ι : Type*} (h : d.monoid = e.monoid)
    (x : ι → d.completedBCHGroup ℒ) :
    CompletedGroup.HasFiniteSupport (fun i => d.changeDegreeEquiv e ℒ h (x i)) ↔
      CompletedGroup.HasFiniteSupport x := by
  constructor
  · intro hx
    have hback := (GradedLieHom.changeDegree e d h.symm ℒ).hasFiniteSupport_completedMap hx
    simpa only [← changeDegreeEquiv_apply, ← changeDegreeEquiv_symm d e ℒ h,
      MulEquiv.symm_apply_apply] using hback
  · intro hx
    simpa only [changeDegreeEquiv_apply] using
      (GradedLieHom.changeDegree d e h ℒ).hasFiniteSupport_completedMap hx

/-- Changing the cutoff function preserves ordered products of orderwise finite families. -/
@[simp]
theorem changeDegreeEquiv_orderedProd {ι : Type*} [LinearOrder ι] (h : d.monoid = e.monoid)
    (x : ι → d.completedBCHGroup ℒ) (hx : CompletedGroup.HasFiniteSupport x) :
    d.changeDegreeEquiv e ℒ h (CompletedGroup.orderedProd x hx) =
      CompletedGroup.orderedProd (fun i => d.changeDegreeEquiv e ℒ h (x i))
        ((d.hasFiniteSupport_changeDegreeEquiv_iff e ℒ h x).mpr hx) := by
  simpa only [changeDegreeEquiv_apply] using
    (GradedLieHom.changeDegree d e h ℒ).completedMap_orderedProd x hx

section Scale

variable (c : ℕ) [NeZero c]

/-- Projection after scaling uses the original order-`⌊k / c⌋` class, identified with
the order-`k` class by the scaled truncation equivalence. -/
theorem projection_changeDegreeEquiv_scale (k : ℕ) (x : d.completedBCHGroup ℒ) :
    projection k (d.changeDegreeEquiv (d.scale c) ℒ (d.scale_monoid c).symm x) =
      BCHGroup.mapEquiv (d.truncatedScaleEquiv ℒ c k) (projection (k / c) x) := by
  rw [changeDegreeEquiv_apply,
    GradedLieHom.projection_completedMap_of_le (GradedLieHom.changeDegree d (d.scale c) _ ℒ)
      (PositiveDegreeMap.changeDegree_self_scale_modulus_le d c k),
    truncatedMap_changeDegree_scale]
  exact (BCHGroup.mapEquiv_apply _ _).symm

/-- Projection of the reverse scaling comparison to order `k` uses the scaled
order-`c * k` class. -/
theorem projection_changeDegreeEquiv_scale_symm (k : ℕ)
    (x : (d.scale c).completedBCHGroup ℒ) :
    projection k ((d.scale c).changeDegreeEquiv d ℒ (d.scale_monoid c) x) =
      BCHGroup.map ((GradedLieHom.changeDegree (d.scale c) d (d.scale_monoid c) ℒ).truncatedMap k
        (PositiveDegreeMap.changeDegree_scale_self_modulus_le d c k)) (projection (c * k) x) := by
  rw [changeDegreeEquiv_apply, GradedLieHom.projection_completedMap_of_le]

end Scale

end PositiveDegrees

namespace GradedLieHom

variable {N M : Type*} {L L' : Type u} [AddCommMonoid N] [AddCommMonoid M]
  [DecidableEq N] [DecidableEq M] [LieRing L] [LieRing L'] [LieAlgebra ℚ L] [LieAlgebra ℚ L']
  {d e : PositiveDegrees N} {d' e' : PositiveDegrees M}
  {ℒ : N → Submodule ℚ L} {ℳ : M → Submodule ℚ L'}
  [GradedLieAlgebra ℒ] [GradedLieAlgebra ℳ]
  [IsPositiveGrading d ℒ] [IsPositiveGrading e ℒ]
  [IsPositiveGrading d' ℳ] [IsPositiveGrading e' ℳ]
  {T : PositiveDegreeMap d d'} {U : PositiveDegreeMap e e'}

/-- The change-of-degree equivalences commute with completed maps of the same underlying
Lie homomorphism. -/
theorem changeDegreeEquiv_naturality (f : GradedLieHom T ℒ ℳ) (g : GradedLieHom U ℒ ℳ)
    (h : d.monoid = e.monoid) (h' : d'.monoid = e'.monoid) (hfg : ∀ x, f x = g x)
    (x : d.completedBCHGroup ℒ) :
    d'.changeDegreeEquiv e' ℳ h' (f.completedMap x) =
      g.completedMap (d.changeDegreeEquiv e ℒ h x) := by
  have heq := completedMap_congr
    ((changeDegree d' e' h' ℳ).comp f) (g.comp (changeDegree d e h ℒ))
    (by simpa only [comp_apply, changeDegree_apply] using hfg)
  simpa only [completedMap_comp, MonoidHom.comp_apply, PositiveDegrees.changeDegreeEquiv_apply]
    using DFunLike.congr_fun heq x

end GradedLieHom

end TauCeti
