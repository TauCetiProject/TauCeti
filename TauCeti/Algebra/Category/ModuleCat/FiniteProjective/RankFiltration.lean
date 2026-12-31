/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.FullSubcategory
public import TauCeti.CategoryTheory.Exact.QConstruction.RankFiltration
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Picard
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Module.Projective.Regular
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.RingTheory.DedekindDomain.Steinitz.Determinant
import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# The rank filtration for finitely generated projective modules

Let `R` be a domain satisfying the rank-nullity theorem, for instance a commutative domain, where
`finrank R P` is the dimension of `K ⊗ P` over the fraction field `K`. The rank `P ↦ finrank R P` is
a rank function on the exact category `P(R)` of finitely generated projective `R`-modules, so it
filters Quillen's category `Q(P(R))` by the rank. The `m`-th stratum is equivalent to the groupoid
of finitely generated projective modules of rank `m` and linear isomorphisms, and so to the disjoint
union of the groups `P ≃ₗ[R] P` over the isomorphism classes of such modules.

Over a Dedekind domain, Steinitz's theorem classifies the finitely generated projective modules of a
given positive rank by their determinants. So for `m > 0` the modules `Rᵐ⁻¹ × L`, for `L` in the
Picard group, represent the isomorphism classes of rank `m`, each exactly once. In particular there
are as many classes as elements of the Picard group. If the Picard group is finite, as for the ring
of integers of a number field, then every stratum has finitely many isomorphism classes.

## Main definitions

* `TauCeti.FiniteProjectiveModules.rankFunction R`: the rank, as a rank function on `P(R)`.
* `TauCeti.FiniteProjectiveModules.prodPic m L`: the module `Rᵐ × L` of rank `m + 1`, for `L` in the
  Picard group.
* `TauCeti.FiniteProjectiveModules.sigmaPicRankStratumEquivalence`: over a Dedekind domain, the
  stratum of rank `m + 1` is the disjoint union of the groups of linear automorphisms of the modules
  `Rᵐ × L`.
* `TauCeti.FiniteProjectiveModules.picEquivSkeletonRankStratum`: over a Dedekind domain, the
  isomorphism classes in the stratum of rank `m + 1` are the elements of the Picard group.

## Main results

* `TauCeti.FiniteProjectiveModules.nonempty_prodPic_iso_iff`: over a Dedekind domain, a finitely
  generated projective module of rank `m + 1` is isomorphic to `Rᵐ × L` exactly when `L` is the
  class of its determinant.
* `TauCeti.FiniteProjectiveModules.existsUnique_nonempty_prodPic_iso`: over a Dedekind domain, every
  finitely generated projective module of rank `m + 1` is isomorphic to `Rᵐ × L` for a unique `L`.
* `TauCeti.FiniteProjectiveModules.natCard_skeleton_rankStratum`: over a Dedekind domain, every
  stratum of positive rank has as many isomorphism classes as the Picard group has elements.
* `TauCeti.FiniteProjectiveModules.finite_skeleton_rankStratum`: over a Dedekind domain with finite
  Picard group, every stratum has finitely many isomorphism classes.

## References

* Daniel Quillen, *Finite generation of the groups `K_i` of rings of algebraic integers*, in
  *Algebraic K-theory I*, Lecture Notes in Mathematics **341** (1973), 179--198.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter I, §3 for the
  classification by rank and determinant, and Chapter IV, §6 for the rank filtration.
-/

public section

noncomputable section

open CategoryTheory Limits Module CommRing
open TauCeti.ExactStructure TauCeti.ExactStructure.QConstruction

universe u

namespace TauCeti.FiniteProjectiveModules

/-! ### The rank -/

section Ring

variable (R : Type u) [Ring R] [IsDomain R] [StrongRankCondition R] [HasRankNullity.{u} R]

/-- **The rank of finitely generated projective modules**, as a rank function on their exact
category. -/
def rankFunction : (finiteProjectiveModulesExactStructure R).RankFunction where
  toFun P := finrank R P.obj
  map_conflation' {S} hS :=
    -- The middle term of `S.map (finiteProjectiveModules R).ι` is `S.X₂.obj` by definition.
    have : Module.Finite R (S.map (finiteProjectiveModules R).ι).X₂ :=
      inferInstanceAs (Module.Finite R S.X₂.obj)
    ((finiteProjectiveModulesExactStructure_conflation_iff R S).1 hS).moduleCat_finrank_eq_add
  isZero_of_map_eq_zero' {P} hP := by
    have : IsTorsionFree R P.obj := ⟨fun _ h ↦ h.left.isSMulRegular_of_projective⟩
    have : Subsingleton P.obj := finrank_zero_iff.1 hP
    exact .of_full_of_faithful_of_isZero (finiteProjectiveModules R).ι P
      (ModuleCat.isZero_of_subsingleton P.obj)

@[simp]
theorem rankFunction_apply (P : (finiteProjectiveModules R).FullSubcategory) :
    rankFunction R P = finrank R P.obj :=
  (rfl)

end Ring

/-! ### Dedekind domains -/

section Dedekind

variable (R : Type u) [CommRing R]

/-- The finitely generated projective module `Rᵐ × L`, for `L` in the Picard group of `R`. -/
abbrev prodPic (m : ℕ) (L : Pic R) : (finiteProjectiveModules R).FullSubcategory :=
  of R ((Fin m → R) × L)

/-- The module `Rᵐ × L` has rank `m + 1`. -/
theorem rankFunction_prodPic [IsDomain R] (m : ℕ) (L : Pic R) :
    rankFunction R (prodPic R m L) = m + 1 := by
  rw [rankFunction_apply, finrank_prod_of_hasRankNullity (rank_lt_aleph0 ..) (rank_lt_aleph0 ..),
    finrank_fin_fun, Invertible.finrank_eq_one_of_isDomain]

variable [IsDedekindDomain R]

section

variable {R} {m : ℕ} {P : (finiteProjectiveModules R).FullSubcategory}

/-- Over a Dedekind domain, a finitely generated projective module of rank `m + 1` is isomorphic to
`Rᵐ × L` exactly when `L` is the class of its determinant. -/
theorem nonempty_prodPic_iso_iff (hP : rankFunction R P = m + 1) {L : Pic R} :
    Nonempty (prodPic R m L ≅ P) ↔ L = Pic.mk R (projectiveDeterminant R P.obj) := by
  rw [ModuleCat.nonempty_iso_fullSubcategory_iff,
    nonempty_linearEquiv_iff_finrank_eq_and_mk_projectiveDeterminant_eq,
    ← rankFunction_apply R P, hP, ← rankFunction_apply R (prodPic R m L), rankFunction_prodPic]
  simp [Pic.mk_eq_self]

/-- **Steinitz's theorem**: over a Dedekind domain, every finitely generated projective module of
rank `m + 1` is isomorphic to `Rᵐ × L` for exactly one `L` in the Picard group. By
`nonempty_prodPic_iso_iff`, this `L` is the class of its determinant. -/
theorem existsUnique_nonempty_prodPic_iso (hP : rankFunction R P = m + 1) :
    ∃! L : Pic R, Nonempty (prodPic R m L ≅ P) := by
  simp [nonempty_prodPic_iso_iff hP]

end

/-- **The strata of the rank filtration over a Dedekind domain**: the stratum of rank `m + 1` is the
disjoint union, over the Picard group, of the groups of linear automorphisms of the modules
`Rᵐ × L`. -/
def sigmaPicRankStratumEquivalence (m : ℕ) :
    (Σ L : Pic R, SingleObj (((Fin m → R) × L) ≃ₗ[R] ((Fin m → R) × L))) ≌
      (rankStratum (rankFunction R) (m + 1)).FullSubcategory :=
  sigmaRankStratumEquivalence (prodPic R m)
    (fun L ↦ (ModuleCat.autMulEquivFullSubcategory (prodPic R m L)).symm)
    (rankFunction_prodPic R m) fun _ ↦ existsUnique_nonempty_prodPic_iso

@[simp]
theorem sigmaPicRankStratumEquivalence_functor_obj (m : ℕ) (L : Pic R)
    (a : SingleObj (((Fin m → R) × L) ≃ₗ[R] ((Fin m → R) × L))) :
    ((sigmaPicRankStratumEquivalence R m).functor.obj ⟨L, a⟩).obj =
      mk (finiteProjectiveModulesExactStructure R) (prodPic R m L) :=
  sigmaRankStratumEquivalence_functor_obj ..

/-- The equivalence `sigmaPicRankStratumEquivalence` sends a linear automorphism `g` of `Rᵐ × L` to
itself, as an automorphism in the Q-construction. -/
theorem sigmaPicRankStratumEquivalence_functor_map (m : ℕ) (L : Pic R)
    (g : ((Fin m → R) × L) ≃ₗ[R] ((Fin m → R) × L)) :
    ((sigmaPicRankStratumEquivalence R m).functor.map
        (.mk (C := fun L : Pic R ↦ SingleObj (((Fin m → R) × L) ≃ₗ[R] ((Fin m → R) × L)))
          (SingleObj.toEnd _ g).asHom)).hom =
      eqToHom (sigmaPicRankStratumEquivalence_functor_obj R m L _) ≫
        (ofIso ((ModuleCat.autMulEquivFullSubcategory (prodPic R m L)).symm g).asIso).hom ≫
          eqToHom (sigmaPicRankStratumEquivalence_functor_obj R m L _).symm :=
  sigmaRankStratumEquivalence_functor_map ..

/-- Over a Dedekind domain, the isomorphism classes of the stratum of rank `m + 1` are the elements
of the Picard group. -/
def picEquivSkeletonRankStratum (m : ℕ) :
    Pic R ≃ Skeleton (rankStratum (rankFunction R) (m + 1)).FullSubcategory :=
  equivSkeletonRankStratum (prodPic R m) (rankFunction_prodPic R m) fun _ ↦
    existsUnique_nonempty_prodPic_iso

@[simp]
theorem picEquivSkeletonRankStratum_apply (m : ℕ) (L : Pic R) :
    picEquivSkeletonRankStratum R m L = toSkeleton
      ⟨mk (finiteProjectiveModulesExactStructure R) (prodPic R m L),
        rankStratum_iff.2 (rankFunction_prodPic R m L)⟩ :=
  equivSkeletonRankStratum_apply ..

/-- The isomorphism class of a finitely generated projective module `P` of rank `m + 1` corresponds
to the class of the determinant of `P` in the Picard group. -/
@[simp]
theorem picEquivSkeletonRankStratum_symm_toSkeleton (m : ℕ)
    (P : (rankStratum (rankFunction R) (m + 1)).FullSubcategory) :
    (picEquivSkeletonRankStratum R m).symm (toSkeleton P) =
      Pic.mk R (projectiveDeterminant R P.obj.obj.obj) :=
  (equivSkeletonRankStratum_symm_toSkeleton_eq_iff ..).2
    ((nonempty_prodPic_iso_iff (rankStratum_iff.1 P.property)).2 rfl)

/-- **Over a Dedekind domain, every stratum of positive rank has as many isomorphism classes as the
Picard group has elements.** -/
theorem natCard_skeleton_rankStratum {m : ℕ} (hm : m ≠ 0) :
    Nat.card (Skeleton (rankStratum (rankFunction R) m).FullSubcategory) = Nat.card (Pic R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact (Nat.card_congr (picEquivSkeletonRankStratum R m)).symm

/-- **Over a Dedekind domain with finite Picard group, every stratum has finitely many isomorphism
classes.** -/
instance finite_skeleton_rankStratum [Finite (Pic R)] (m : ℕ) :
    Finite (Skeleton (rankStratum (rankFunction R) m).FullSubcategory) := by
  cases m with
  | zero => infer_instance
  | succ m => exact .of_equiv _ (picEquivSkeletonRankStratum R m)

end Dedekind

end TauCeti.FiniteProjectiveModules
