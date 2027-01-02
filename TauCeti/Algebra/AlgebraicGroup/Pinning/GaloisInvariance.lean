/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.OuterAutomorphism
public import TauCeti.Algebra.AlgebraicGroup.Pinning.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Conjugation

/-!
# Pinned automorphisms are invariant under scalar automorphisms

Let `P` be a pinning of a split reductive group `G` over `R`, and let `S` be an `R`-algebra which is
a domain of characteristic zero. This file proves that the automorphisms of `G_S` which preserve the
pinning `P_S` are fixed by the automorphisms `σ` of `S` over `R`. In terms of root data: the action
of `σ` on the automorphisms of `G_S` is trivial on the automorphisms of the based root datum.

The pinning `P_S` is defined over `R`, so it is its own conjugate by `σ`. The proof uses only this:
if a pinning of `G_S` is its own conjugate by `σ`, then an automorphism `a` which preserves it and
the conjugate of `a` by `σ` both preserve it and act in the same way on the characters of the torus,
and isomorphisms which match pinnings are determined by this action. So if `S` is a field with fixed
field `R`, and the pinning is fixed by every `σ`, then its pinned automorphisms are defined over
`R`.

If `S` is an algebraically closed field of characteristic zero, every automorphism of `G_S` has a
pinned part (`TauCeti.Pinning.toPinnedAut`). The scalar automorphisms preserve the inner
automorphisms, so an automorphism and its conjugate by `σ` have the same pinned part.

## Main results

* `TauCeti.Pinning.scalarConjIso_asIso_eq_self_of_mem_pinnedAut`: the automorphisms which preserve a
  fixed pinning are fixed by conjugation.
* `TauCeti.Pinning.pinnedAut_le_range_mapAut`: over a field of characteristic zero, the pinned
  automorphisms of a pinning which is fixed by the Galois group are defined over the ground field.
* `TauCeti.Pinning.scalarConj_hom_eq_self_of_mem_pinnedAut` and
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

/-- **Pinned automorphisms of a fixed pinning are fixed by conjugation.** Over a domain of
characteristic zero, if a pinning is its own conjugate by `σ`, then so is every automorphism which
preserves it. -/
theorem scalarConjIso_asIso_eq_self_of_mem_pinnedAut [Algebra.Smooth R H] [IsDomain S] [CharZero S]
    {σ : S ≃ₐ[R] S} {Q : Pinning S (CommHopfAlgCat.baseChange (K := S) H) r}
    (hQ : Q.scalarConj σ = Q) {a : Aut (CommHopfAlgCat.baseChange (K := S) H)}
    (ha : a ∈ Q.pinnedAut) :
    CommHopfAlgCat.scalarConjIso σ a.asIso = a.asIso := by
  obtain ⟨φ, hφ⟩ := Q.mem_pinnedAut_iff.mp ha
  have h := hQ.trans Q.reindex_refl.symm
  exact (scalarConjIso_eq_self_iff hφ h h).mpr (AddEquiv.ext fun _ ↦ by simp)

/-- **The pinned automorphisms of a pinning fixed by the Galois group are defined over the ground
field.** Here `L` is a field of characteristic zero with fixed field `k`. The hypothesis holds for
the base change of a pinning over `k`, by `TauCeti.Pinning.scalarConj_baseChange`. -/
theorem pinnedAut_le_range_mapAut {k L : Type u} [Field k] [Field L] [CharZero L] [Algebra k L]
    [Algebra.IsInvariant k L (L ≃ₐ[k] L)] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    [Algebra.Smooth k H] {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
    (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q) :
    Q.pinnedAut ≤ ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut H).range := by
  intro a ha
  obtain ⟨f, hf, -⟩ := CommHopfAlgCat.existsUnique_mapIso_eq_iff.mpr fun σ ↦
    scalarConjIso_asIso_eq_self_of_mem_pinnedAut (hQ σ) ha
  exact ⟨.of f, Aut.ext ((Functor.mapAut_apply_asIso ..).trans hf)⟩

variable [ConnectedSpace (PrimeSpectrum R)] [Algebra.Smooth R H]

section IsDomain

variable [IsDomain S] [CharZero S]

/-- **Pinned automorphisms are fixed by the scalar automorphisms.** Let `P` be a pinning over `R`,
and `S` an `R`-algebra which is a domain of characteristic zero. Every automorphism of `G_S` that
preserves the pinning `P_S` is equal to its conjugate by each automorphism of `S` over `R`. -/
theorem scalarConj_hom_eq_self_of_mem_pinnedAut (P : Pinning R H r) (τ : S ≃ₐ[R] S)
    {a : Aut (CommHopfAlgCat.baseChange (K := S) H)} (ha : a ∈ (P.baseChange S).pinnedAut) :
    a.asIso.hom.hom.scalarConj τ = a.asIso.hom.hom := by
  have h := scalarConjIso_asIso_eq_self_of_mem_pinnedAut (P.scalarConj_baseChange τ) ha
  simpa only [CommHopfAlgCat.scalarConjIso_hom, CommHopfAlgCat.hom_ofHom] using
    congrArg (·.hom.hom) h

/-- The scalar automorphisms act trivially on the pinned automorphisms. -/
theorem smul_eq_self_of_mem_pinnedAut {P : Pinning R H r}
    {a : Aut (CommHopfAlgCat.baseChange (K := S) H)} (ha : a ∈ (P.baseChange S).pinnedAut)
    (σ : S ≃ₐ[R] S) : σ • a = a :=
  Aut.ext_asIso_hom <| by
    rw [AlgEquiv.smul_aut_asIso_hom, P.scalarConj_hom_eq_self_of_mem_pinnedAut σ ha,
      CommHopfAlgCat.ofHom_hom]

end IsDomain

/-- **The pinned part of an automorphism is invariant under the scalar automorphisms**: `σ • a` and
`a` differ by an inner automorphism. -/
@[simp]
theorem toPinnedAut_smul {L : Type u} [Field L] [Algebra R L] [IsAlgClosed L] [CharZero L]
    (P : Pinning R H r) (σ : L ≃ₐ[R] L) (a : Aut (CommHopfAlgCat.baseChange (K := L) H)) :
    (P.baseChange L).toPinnedAut (σ • a) = (P.baseChange L).toPinnedAut a := by
  have h := GaloisPoints.smul_mem_range_innerAut
    ((P.baseChange L).mul_inv_toPinnedAut_mem_range_innerAut a) σ
  rwa [smul_mul', smul_inv', smul_eq_self_of_mem_pinnedAut (Subtype.property _),
    ← toPinnedAut_eq_iff] at h

end Pinning

end TauCeti
