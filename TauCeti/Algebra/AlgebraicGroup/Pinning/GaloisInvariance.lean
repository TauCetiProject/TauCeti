/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.OuterAutomorphism
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.ScalarConjugation
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Pinned automorphisms are invariant under scalar automorphisms

Let `P` be a pinning of a split reductive group `G` over `R`, and let `S` be an `R`-algebra which is
a domain of characteristic zero. This file proves that the automorphisms of `G_S` which preserve the
pinning `P_S` are fixed by the automorphisms `σ` of `S` over `R`. In terms of root data: the action
of `σ` on the automorphisms of `G_S` is trivial on the automorphisms of the based root datum.

A pinned automorphism `a` permutes the characters of the torus, which are defined over `R`, and the
simple root vectors, which are also defined over `R`. So `a` and its conjugate by `σ` have the same
restriction to the torus and the same differential on the simple root vectors, and homomorphisms are
determined by these (`TauCeti.Pinning.hom_ext`).

If `S` is an algebraically closed field of characteristic zero, every automorphism of `G_S` has a
pinned part (`TauCeti.Pinning.toPinnedAut`). The scalar automorphisms preserve the inner
automorphisms, so an automorphism and its conjugate by `σ` have the same pinned part.

## Main results

* `TauCeti.Pinning.scalarConj_hom_of_mem_pinnedAut` and
  `TauCeti.Pinning.smul_eq_self_of_mem_pinnedAut`: a pinned automorphism of `G_S` is fixed by the
  scalar automorphisms.
* `TauCeti.Pinning.toPinnedAut_smul`: the scalar conjugates of an automorphism have the same pinned
  part.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 7.1.9.
* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), §3.
-/

public section

open CategoryTheory
open scoped TensorProduct TauCeti.CommHopfAlgCat

namespace TauCeti

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}

namespace Pinning

variable [ConnectedSpace (PrimeSpectrum R)] [Algebra.Smooth R H]

section IsDomain

variable [IsDomain S] [CharZero S]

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
      rw [SplitTorus.hom_characterCoordinateRingIso_hom]
      -- `domCongrBialgEquiv` and `mapAlgHom` have the underlying functions `domCongr` and
      -- `mapRingHom` by definition.
      exact (MonoidAlgebra.mapRingHom_domCongr τ.toRingHom _ y).symm
    refine CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ ?_)
    have hx (y : S ⊗[R] H) := congr($(h).hom y)
    simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.hom_ofHom,
      BialgHom.scalarConj_apply, baseChange_torus] at hx hφ ⊢
    rw [SplitMaximalTorus.baseChange_coordinateMap_hom_smul, hx, ← hφ,
      ← SplitMaximalTorus.baseChange_coordinateMap_hom_smul, ScalarAut.smul_inv_smul_tensor, hx]
  · have h := (P.baseChange S).dualCotangentMap_rootVector a α
    rw [baseChange_rootVector, baseChange_rootVector] at h
    rw [baseChange_rootVector, CommHopfAlgCat.hom_ofHom, h]
    exact τ.dualCotangentMap_scalarConj_eq_of_eq h

/-- The scalar automorphisms act trivially on the pinned automorphisms. -/
theorem smul_eq_self_of_mem_pinnedAut {P : Pinning R H r}
    {a : Aut (CommHopfAlgCat.baseChange (K := S) H)} (ha : a ∈ (P.baseChange S).pinnedAut)
    (σ : S ≃ₐ[R] S) : σ • a = a :=
  Aut.ext_asIso_hom <| by
    rw [AlgEquiv.smul_aut_asIso_hom, P.scalarConj_hom_of_mem_pinnedAut σ ha,
      CommHopfAlgCat.ofHom_hom]

end IsDomain

/-- **The pinned part of an automorphism is invariant under the scalar automorphisms**: `σ • a` and
`a` differ by an inner automorphism. -/
@[simp]
theorem toPinnedAut_smul {L : Type u} [Field L] [Algebra R L] [IsAlgClosed L] [CharZero L]
    (P : Pinning R H r) (σ : L ≃ₐ[R] L) (a : Aut (CommHopfAlgCat.baseChange (K := L) H)) :
    (P.baseChange L).toPinnedAut (σ • a) = (P.baseChange L).toPinnedAut a := by
  let b := (P.baseChange L).toPinnedAut a
  have h : a * (b : Aut _)⁻¹ ∈ (CommHopfAlgCat.baseChange (K := L) H).innerAut.range := by
    rw [mul_inv_mem_range_innerAut_iff (P.baseChange L), toPinnedAut_coe]
  have h' := GaloisPoints.smul_mem_range_innerAut h σ
  rwa [smul_mul', smul_inv', smul_eq_self_of_mem_pinnedAut b.property,
    mul_inv_mem_range_innerAut_iff (P.baseChange L), toPinnedAut_coe] at h'

end Pinning

end TauCeti
