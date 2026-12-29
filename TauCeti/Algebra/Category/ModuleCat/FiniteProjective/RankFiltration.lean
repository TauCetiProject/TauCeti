/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Exact.QConstruction.RankFiltration
public import TauCeti.LinearAlgebra.ExteriorPower.ProjectiveDeterminant.Picard
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Module.Projective.Regular
import TauCeti.RingTheory.DedekindDomain.Steinitz.Determinant

/-!
# The rank filtration for finitely generated projective modules

Let `R` be a domain satisfying the rank-nullity theorem, for instance a commutative domain, where
`finrank R P` is the dimension of `K ⊗ P` over the fraction field `K`. The rank `P ↦ finrank R P` is
a rank function on the exact category `P(R)` of finitely generated projective `R`-modules, so it
filters Quillen's category `Q(P(R))` by the rank. The `m`-th stratum is the groupoid of finitely
generated projective modules of rank `m` and linear automorphisms, that is, the disjoint union of
the groups `P ≃ₗ[R] P` over the isomorphism classes of such modules.

Over a Dedekind domain, Steinitz's theorem classifies the finitely generated projective modules of a
given positive rank by their determinants. So for `m > 0` the modules `Rᵐ⁻¹ × L`, for `L` in the
Picard group, represent the isomorphism classes of rank `m`, each exactly once. In particular there
are as many classes as elements of the Picard group. If the Picard group is finite, as for the ring
of integers of a number field, then every stratum has finitely many isomorphism classes.

## Main definitions

* `TauCeti.FiniteProjectiveModules.rankFunction R`: the rank, as a rank function on `P(R)`.
* `TauCeti.FiniteProjectiveModules.autMulEquiv P`: the automorphism group of an object `P` of `P(R)`
  is `P ≃ₗ[R] P`.
* `TauCeti.FiniteProjectiveModules.prodPic m L`: the module `Rᵐ × L` of rank `m + 1`, for `L` in the
  Picard group.
* `TauCeti.FiniteProjectiveModules.sigmaPicRankStratumEquivalence`: over a Dedekind domain, the
  stratum of rank `m + 1` is the disjoint union of the groups of linear automorphisms of the modules
  `Rᵐ × L`.
* `TauCeti.FiniteProjectiveModules.picEquivSkeletonRankStratum`: over a Dedekind domain, the
  isomorphism classes in the stratum of rank `m + 1` are the elements of the Picard group.

## Main results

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

open CategoryTheory Limits Module CommRing ZeroObject
open TauCeti.ExactStructure TauCeti.ExactStructure.QConstruction

universe u

namespace TauCeti.FiniteProjectiveModules

/-! ### The rank -/

section Ring

variable {R : Type u} [Ring R]

/-- Two finitely generated projective modules are isomorphic in `P(R)` exactly when they are
linearly equivalent. -/
theorem nonempty_iso_iff {P Q : (finiteProjectiveModules R).FullSubcategory} :
    Nonempty (P ≅ Q) ↔ Nonempty (P.obj ≃ₗ[R] Q.obj) :=
  ⟨fun ⟨e⟩ ↦ ⟨((finiteProjectiveModules R).ι.mapIso e).toLinearEquiv⟩,
    fun ⟨e⟩ ↦ ⟨(finiteProjectiveModules R).fullyFaithfulι.preimageIso e.toModuleIso⟩⟩

/-- The automorphism group in `P(R)` of a finitely generated projective module is its group of
linear automorphisms. -/
def autMulEquiv (P : (finiteProjectiveModules R).FullSubcategory) :
    Aut P ≃* (P.obj ≃ₗ[R] P.obj) where
  toFun e := ((finiteProjectiveModules R).ι.mapIso e.asIso).toLinearEquiv
  invFun e := .of ((finiteProjectiveModules R).fullyFaithfulι.preimageIso e.toModuleIso)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem autMulEquiv_apply {P : (finiteProjectiveModules R).FullSubcategory} (e : Aut P)
    (x : P.obj) : autMulEquiv P e x = e.asIso.hom.hom.hom x :=
  (rfl)

@[simp]
theorem autMulEquiv_symm_apply_hom {P : (finiteProjectiveModules R).FullSubcategory}
    (e : P.obj ≃ₗ[R] P.obj) (x : P.obj) :
    ((autMulEquiv P).symm e).asIso.hom.hom.hom x = e x :=
  (rfl)

variable (R) [IsDomain R] [StrongRankCondition R] [HasRankNullity.{u} R]

/-- **The rank of finitely generated projective modules**, as a rank function on their exact
category. -/
def rankFunction : (finiteProjectiveModulesExactStructure R).RankFunction where
  toFun P := finrank R P.obj
  map_X₂' {S} hS :=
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
@[simp]
theorem finrank_prodPic [IsDomain R] (m : ℕ) (L : Pic R) :
    finrank R ((Fin m → R) × L) = m + 1 := by
  rw [← rankAtStalk_eq_finrank_of_isDomain _ ⊥, rankAtStalk_prod]
  have h := Invertible.rankAtStalk_eq_one (R := R) (M := L) ⊥
  rw [rankAtStalk_eq_finrank_of_isDomain] at h
  simp [h]

variable [IsDedekindDomain R]

variable {R} in
/-- **Steinitz's theorem**: over a Dedekind domain, every finitely generated projective module of
rank `m + 1` is isomorphic to `Rᵐ × L` for exactly one `L` in the Picard group, namely the class of
its determinant. -/
theorem existsUnique_nonempty_prodPic_iso {m : ℕ}
    {P : (finiteProjectiveModules R).FullSubcategory} (hP : rankFunction R P = m + 1) :
    ∃! L : Pic R, Nonempty (prodPic R m L ≅ P) := by
  have key (L : Pic R) : Nonempty (prodPic R m L ≅ P) ↔
      L = Pic.mk R (projectiveDeterminant R P.obj) := by
    rw [nonempty_iso_iff, nonempty_linearEquiv_iff_finrank_eq_and_mk_projectiveDeterminant_eq,
      ← rankFunction_apply R P, hP]
    simp [Pic.mk_eq_self]
  simp [key]

/-- **The strata of the rank filtration over a Dedekind domain**: the stratum of rank `m + 1` is the
disjoint union, over the Picard group, of the groups of linear automorphisms of the modules
`Rᵐ × L`. -/
def sigmaPicRankStratumEquivalence (m : ℕ) :
    (Σ L : Pic R, SingleObj (((Fin m → R) × L) ≃ₗ[R] ((Fin m → R) × L))) ≌
      (rankStratum (rankFunction R) (m + 1)).FullSubcategory :=
  sigmaRankStratumEquivalence (prodPic R m) (fun L ↦ (autMulEquiv (prodPic R m L)).symm)
    (by simp) fun _ ↦ existsUnique_nonempty_prodPic_iso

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
        (ofIso ((autMulEquiv (prodPic R m L)).symm g).asIso).hom ≫
          eqToHom (sigmaPicRankStratumEquivalence_functor_obj R m L _).symm :=
  sigmaRankStratumEquivalence_functor_map ..

/-- Over a Dedekind domain, the isomorphism classes of the stratum of rank `m + 1` are the elements
of the Picard group. -/
def picEquivSkeletonRankStratum (m : ℕ) :
    Pic R ≃ Skeleton (rankStratum (rankFunction R) (m + 1)).FullSubcategory :=
  equivSkeletonRankStratum (prodPic R m) (by simp) fun _ ↦ existsUnique_nonempty_prodPic_iso

@[simp]
theorem picEquivSkeletonRankStratum_apply (m : ℕ) (L : Pic R) :
    picEquivSkeletonRankStratum R m L = toSkeleton
      ⟨mk (finiteProjectiveModulesExactStructure R) (prodPic R m L), rankStratum_iff.2 (by simp)⟩ :=
  equivSkeletonRankStratum_apply ..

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
  | zero =>
    exact .of_equiv Unit <| equivSkeletonRankStratum (fun _ ↦ 0)
      (fun _ ↦ (rankFunction R).map_eq_zero_iff.2 (isZero_zero _)) fun P hP ↦
        ⟨(), ⟨((rankFunction R).map_eq_zero_iff.1 hP).isoZero.symm⟩, fun _ _ ↦ rfl⟩
  | succ m => exact .of_equiv _ (picEquivSkeletonRankStratum R m)

end Dedekind

end TauCeti.FiniteProjectiveModules
