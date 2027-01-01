/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# The adjoint group acts simply transitively on pinnings

Let `G = Spec H` be a reductive group over a field `k` of characteristic zero. The rational points
of the adjoint group `G/Z(G)` act on `G` by automorphisms
(`CommHopfAlgCat.centerQuotientAut`), so they act on the pinnings of `G`. This file
proves that the action is simply transitive up to reindexing: for pinnings `P` and `Q` of `G` there
is exactly one rational point of `G/Z(G)` which transports `P` to `Q`, up to an automorphism
of the character lattice, and this lattice automorphism is unique too.

The field need not be algebraically closed. Then the rational points of `G` itself do not suffice:
the pinnings of `SL₂` over `ℚ` with the diagonal torus, the upper triangular Borel subgroup and the
root vectors `X` and `2X` are transported to each other by `diag(2, 1) ∈ PGL₂(ℚ)`, which has no lift
to `SL₂(ℚ)`.

## Outline of the proof

Over an algebraic closure `K` of `k` the two pinnings are conjugate by a point `g ∈ G(K)`
(`TauCeti.Pinning.exists_comapOfIso_innerConjugationIso_eq_reindex`). The pinnings are defined over
`k`, so each Galois conjugate of `g` carries the first one to the second one with the same lattice
automorphism. An automorphism is determined by its effect on a pinning, so `g` and its conjugates
have the same image in `(G/Z(G))(K)`. This image is invariant under the Galois group, hence
rational.

## Main results

* `TauCeti.Pinning.existsUnique_comapOfIso_centerQuotientAut_eq_reindex`: the action is simply
  transitive up to reindexing. The two halves are
  `TauCeti.Pinning.exists_comapOfIso_centerQuotientAut_eq_reindex` and
  `TauCeti.Pinning.comapOfIso_centerQuotientAut_eq_reindex_iff`.
* `TauCeti.Pinning.baseChange_comapOfIso_centralQuotientAut`: over an extension where a point of a
  central quotient lifts, its action on pinnings is transport by an inner automorphism.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.1, in particular Proposition 7.1.6.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Pinning

universe u

/-- **The action of a central quotient on pinnings becomes inner where the point lifts.** Let
`G → Q` be a faithfully flat homomorphism with central kernel, given by `f : H ⟶ K`, and let `a` be
a lift of the point `x` of `Q` over an extension `S` of the base ring. Then the transport of `P` by
`x` becomes over `S` the transport by the inner automorphism of `a`. The inverse of `a` appears
because `TauCeti.Pinning.comapOfIso` is contravariant on coordinate algebras, while
`centralQuotientAut` is a homomorphism. -/
theorem baseChange_comapOfIso_centralQuotientAut {R : Type u} [CommRing R]
    [ConnectedSpace (PrimeSpectrum R)] {H K : CommHopfAlgCat.{u} R} [Algebra.FiniteType R K]
    [Algebra.Smooth R K] {r : ℕ} {f : H ⟶ K} (hf : f.hom.toAlgHom.toRingHom.FaithfullyFlat)
    (hker : (CommHopfAlgCat.kernelHopfIdeal f).IsCentral) {S : Type u} [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] (P : Pinning R K r) {x : WithConv (H →ₐ[R] R)}
    {a : WithConv (K →ₐ[R] S)}
    (ha : BialgHom.mapDomain f.hom a = AlgHom.mapValue (Algebra.ofId R S) x) :
    (P.comapOfIso (CommHopfAlgCat.centralQuotientAut hf hker x).asIso).baseChange S =
      (P.baseChange S).comapOfIso ((CommHopfAlgCat.baseChange (K := S) K).innerConjugationIso
        (AlgHom.baseChangePointsMulEquiv a)⁻¹) := by
  have h : (CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso
        (CommHopfAlgCat.centralQuotientAut hf hker x).asIso =
      (CommHopfAlgCat.baseChangeAction S (CommHopfAlgCat.centralQuotientAut hf hker) x).asIso :=
    Iso.ext <| by rw [CommHopfAlgCat.baseChangeAction_asIso_hom, Functor.mapIso_hom,
      CommHopfAlgCat.baseChangeFunctor_map]
  rw [baseChange_comapOfIso, h, CommHopfAlgCat.baseChangeAction_centralQuotientAut hf hker ha,
    CommHopfAlgCat.innerAut_asIso]

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ}

/-- **The adjoint group acts transitively on pinnings up to reindexing.** For pinnings `P` and `Q`
of a reductive group over a field of characteristic zero, a rational point of the adjoint group
transports `P` to the pinning obtained from `Q` by an automorphism `φ` of the character lattice.
Over an algebraically closed field this is
`TauCeti.Pinning.exists_comapOfIso_innerConjugationIso_eq_reindex`. -/
theorem exists_comapOfIso_centerQuotientAut_eq_reindex (P Q : Pinning k H r) :
    ∃ (x : WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k))
      (φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)),
      P.comapOfIso (H.centerQuotientAut x).asIso =
        Q.reindex φ := by
  let K := AlgebraicClosure k
  obtain ⟨g, φ, hg⟩ :=
    exists_comapOfIso_innerConjugationIso_eq_reindex (P.baseChange K) (Q.baseChange K)
  obtain ⟨g, rfl⟩ := (AlgHom.baseChangePointsMulEquiv (k := k) (K := K)).surjective g
  -- For `γ` in the Galois group, `g` and `γ g` carry `P` to the same pinning over `K`. So they have
  -- the same image in the adjoint group, and this image is a rational point.
  obtain ⟨x, hx⟩ : BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι.hom g ∈
      MonoidHom.mrange (AlgHom.mapValue (IsScalarTower.toAlgHom k k K)) := by
    refine (AlgHom.mem_mrange_mapValue_toAlgHom_iff k).mpr fun γ ↦ ?_
    rw [← BialgHom.mapDomain_mapValue_apply]
    exact (FiniteTypeCommHopfAlgCat.innerConjugationIso_eq_iff_mapDomain_eq _).mp <|
      (P.baseChange K).comapOfIso_injective <|
        (comapOfIso_innerConjugationIso_mapValue_eq_reindex ((γ : K →ₐ[k] K).restrictScalars k)
          hg).trans hg.symm
  rw [Subsingleton.elim (IsScalarTower.toAlgHom k k K) (Algebra.ofId k K)] at hx
  refine ⟨x⁻¹, φ, baseChange_injective K ?_⟩
  rw [baseChange_comapOfIso_centralQuotientAut _ _ P (a := g⁻¹) (by rw [map_inv, map_inv, hx]),
    baseChange_reindex, map_inv, inv_inv, hg]

/-- **The adjoint group acts freely on pinnings up to reindexing.** A rational point `x` of the
adjoint group transports a pinning to its reindexing by `φ` exactly when `x` and `φ` are trivial. -/
theorem comapOfIso_centerQuotientAut_eq_reindex_iff (P : Pinning k H r)
    {x : WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k)}
    {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    P.comapOfIso (H.centerQuotientAut x).asIso = P.reindex φ ↔
      x = 1 ∧ φ = AddEquiv.refl _ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hφ⟩ ↦ by
    rw [hx, hφ, map_one, Aut.one_asIso, comapOfIso_refl, reindex_refl]⟩
  let K := AlgebraicClosure k
  let G := FiniteTypeCommHopfAlgCat.of k H
  obtain ⟨a, ha⟩ := CommHopfAlgCat.mapDomain_surjective_of_injective K G.centerQuotientι
    G.faithfullyFlat_centerQuotientι.injective
    (AlgHom.mapValue (Algebra.ofId k K) x)
  have h' := congrArg (baseChange K) h
  rw [baseChange_comapOfIso_centralQuotientAut _ _ P ha, baseChange_reindex, ← map_inv,
    comapOfIso_innerConjugationIso_eq_reindex_iff,
    ← HopfAlgebra.isCentralPoint_baseChangePointsMulEquiv_symm_iff,
    MulEquiv.symm_apply_apply] at h'
  refine ⟨AlgHom.mapValue_injective (φ := Algebra.ofId k K) (algebraMap k K).injective ?_, h'.2⟩
  rw [← ha, map_one, ← inv_eq_one, ← map_inv]
  exact (FiniteTypeCommHopfAlgCat.mapDomain_centerQuotientι_eq_one_iff _).mpr h'.1

/-- **The adjoint group acts simply transitively on pinnings up to reindexing.** For pinnings
`P` and `Q` of a reductive group over a field of characteristic zero, there are exactly one rational
point `x` of the adjoint group and one automorphism `φ` of the character lattice such that `x`
transports `P` to the reindexing of `Q` by `φ`. -/
theorem existsUnique_comapOfIso_centerQuotientAut_eq_reindex (P Q : Pinning k H r) :
    ∃! p : WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k) ×
        AddAut (ULift.{u} (Fin r) →₀ ℤ),
      P.comapOfIso (H.centerQuotientAut p.1).asIso =
        Q.reindex p.2 := by
  obtain ⟨x, φ, h⟩ := exists_comapOfIso_centerQuotientAut_eq_reindex P Q
  refine ⟨(x, φ), h, fun ⟨y, ψ⟩ hy ↦ ?_⟩
  have hxy := comapOfIso_trans_eq_reindex hy (comapOfIso_symm_eq_reindex h)
  rw [← Aut.inv_asIso, ← Aut.mul_asIso, ← map_inv, ← map_mul,
    comapOfIso_centerQuotientAut_eq_reindex_iff, mul_inv_eq_one] at hxy
  refine Prod.ext hxy.1 (AddEquiv.ext fun z ↦ ?_)
  simpa using DFunLike.congr_fun hxy.2 (φ z)

end TauCeti.Pinning
