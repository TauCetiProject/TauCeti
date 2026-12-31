/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.Bialgebra.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.ScalarConjugation

/-!
# Pinned automorphisms are defined over the base

Let `P` be a pinning of a split reductive group `G` over `R`, and let `S` be an `R`-algebra which is
a domain of characteristic zero. This file proves that the automorphisms of `G_S` which preserve the
pinning `P_S` are fixed by the automorphisms `σ` of `S` over `R`. In terms of root data: the action
of `σ` on the automorphisms of `G_S` is trivial on the automorphisms of the based root datum.

A pinned automorphism `a` permutes the characters of the torus, which are defined over `R`, and the
simple root vectors, which are also defined over `R`. So `a` and its conjugate by `σ` have the same
restriction to the torus and the same differential on the simple root vectors, and homomorphisms are
determined by these (`TauCeti.Pinning.hom_ext`).

## Main results

* `TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_smul`: the coordinate map of a split torus
  defined over `R` commutes with the scalar automorphisms.
* `TauCeti.Pinning.scalarConj_hom_of_mem_pinnedAut`: a pinned automorphism of `G_S` is fixed by the
  scalar automorphisms.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 7.1.9.
* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), §3.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}

/-- The restriction of functions to a split torus defined over `R` commutes with the automorphisms
of `S` over `R`, which act on `S[X]` through the coefficients. -/
theorem SplitMaximalTorus.baseChange_coordinateMap_hom_smul (T : SplitMaximalTorus R H r)
    (σ : S ≃ₐ[R] S) (z : S ⊗[R] H) :
    (T.baseChange S).coordinateMap.hom (σ • z) =
      MonoidAlgebra.mapAlgHom _ (σ : S →ₐ[R] S) ((T.baseChange S).coordinateMap.hom z) := by
  rw [hom_baseChange_coordinateMap]
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => simp only [ScalarAut.smul_add_tensor, map_add, hy, hz]
  | tmul c a =>
    rw [ScalarAut.smul_tmul]
    ext
    simp

namespace Pinning

variable [ConnectedSpace (PrimeSpectrum R)] [IsDomain S] [CharZero S] [Algebra.Smooth R H]

/-- **Pinned automorphisms are fixed by the scalar automorphisms.** Let `P` be a pinning over `R`,
and `S` an `R`-algebra which is a domain of characteristic zero. Every automorphism of `G_S` that
preserves the pinning `P_S` is equal to its conjugate by each automorphism of `S` over `R`. -/
theorem scalarConj_hom_of_mem_pinnedAut (P : Pinning R H r) (τ : S ≃ₐ[R] S)
    {a : Aut (CommHopfAlgCat.baseChange (K := S) H)} (ha : a ∈ (P.baseChange S).pinnedAut) :
    a.asIso.hom.hom.scalarConj τ = a.asIso.hom.hom := by
  lift a to (P.baseChange S).pinnedAut using ha
  refine congrArg CommHopfAlgCat.Hom.hom
    (a₁ := CommHopfAlgCat.ofHom (a.val.asIso.hom.hom.scalarConj τ)) (a₂ := a.val.asIso.hom) ?_
  refine (P.baseChange S).hom_ext ?_ fun α ↦ ?_
  · have h := (P.baseChange S).hom_comp_torus_coordinateMap a
    -- The action of `a` on the characters commutes with the action of `τ` on the coefficients.
    have hφ (y : MonoidAlgebra S (SplitTorus.characterGroup (ULift.{u} (Fin r)))) :
        (SplitTorus.characterCoordinateRingIso S ((P.baseChange S).characterAction a).toAdd).hom.hom
            (MonoidAlgebra.mapAlgHom _ (τ : S →ₐ[R] S) y) =
          MonoidAlgebra.mapAlgHom _ (τ : S →ₐ[R] S) ((SplitTorus.characterCoordinateRingIso S
            ((P.baseChange S).characterAction a).toAdd).hom.hom y) := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single χ c =>
        rw [MonoidAlgebra.mapAlgHom_single, SplitTorus.characterCoordinateRingIso_hom_single,
          SplitTorus.characterCoordinateRingIso_hom_single, MonoidAlgebra.mapAlgHom_single]
    refine CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ ?_)
    have hx (y : S ⊗[R] H) := congr($(h).hom y)
    simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.hom_ofHom,
      BialgHom.scalarConj_apply, baseChange_torus] at hx hφ ⊢
    rw [SplitMaximalTorus.baseChange_coordinateMap_hom_smul, hx, ← hφ,
      ← SplitMaximalTorus.baseChange_coordinateMap_hom_smul, ScalarAut.smul_inv_smul_tensor, hx]
  · have h := (P.baseChange S).dualCotangentMap_rootVector a α
    rw [baseChange_rootVector, baseChange_rootVector] at h
    rw [baseChange_rootVector, CommHopfAlgCat.hom_ofHom, h]
    exact Derivation.dualCotangentMap_scalarConj_eq_of_eq τ h

end Pinning

end TauCeti
