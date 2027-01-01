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
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
import TauCeti.Algebra.AlgebraicGroup.Pinning.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# The adjoint group acts simply transitively on pinnings

Let `G = Spec H` be a reductive group over a field `k` of characteristic zero. The rational points
of the adjoint group `G/Z(G)` act on `G` by automorphisms
(`TauCeti.CommHopfAlgCat.centerQuotientAut`), so they act on the pinnings of `G`. This file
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
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_mapValue`: transport of pinnings by inner
  automorphisms is compatible with change of the value algebra.
* `TauCeti.Pinning.baseChange_comapOfIso_centerQuotientAut`: over an extension where a point of the
  adjoint group lifts, its action on pinnings is transport by an inner automorphism.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.1, in particular Proposition 7.1.6.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Pinning

universe u

section BaseChange

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}

/-- **Transport by inner automorphisms is compatible with change of the value algebra.** Let the
inner automorphism of a point `g` of `G` over `S` transport `P` to the reindexing of `Q` by `φ`,
after base change to `S`. Then the image of `g` under a homomorphism `S → S'` does the same over
`S'`. The pinnings `P` and `Q` are defined over the base ring `R`. For `S' = S` this applies to the
automorphisms of `S` over `R`. -/
theorem comapOfIso_innerConjugationIso_mapValue {S S' : Type u} [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] [ConnectedSpace (PrimeSpectrum S)]
    [ConnectedSpace (PrimeSpectrum S')] (ψ : S →ₐ[R] S') {P Q : Pinning R H r}
    {g : WithConv (H →ₐ[R] S)} {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)}
    (h : (P.baseChange S).comapOfIso ((CommHopfAlgCat.baseChange (K := S) H).innerConjugationIso
      (AlgHom.baseChangePointsMulEquiv g)) = (Q.baseChange S).reindex φ) :
    (P.baseChange S').comapOfIso ((CommHopfAlgCat.baseChange (K := S') H).innerConjugationIso
      (AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue ψ g))) = (Q.baseChange S').reindex φ := by
  let _ : Algebra S S' := ψ.toRingHom.toAlgebra
  have : IsScalarTower R S S' := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  let t := CommHopfAlgCat.baseChangeTowerIso (E := S) R S' H
  let g' := AlgHom.baseChangePointsMulEquiv (k := R) (K := S') (AlgHom.mapValue ψ g)
  -- The tower comparison matches the two base changes of the inner automorphism.
  have hg : t.hom.mapPointsFunctor.app (CommAlgCat.of S' S') g' =
      AlgHom.pointsBaseChange S' (AlgHom.baseChangePointsMulEquiv g) := by
    have h := CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeTowerIso (E := S)
      (𝟙 H) g'
    rw [CommHopfAlgCat.baseChangeMap_id, MulEquiv.symm_apply_eq,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, CommHopfAlgCat.hom_id_eq_bialgHom_id,
      BialgHom.mapDomain_id, BialgHom.mapDomain_id, MonoidHom.id_apply, MonoidHom.id_apply,
      MulEquiv.symm_apply_apply] at h
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply]
    refine h.trans ?_
    rw [AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, AlgHom.mapValue_baseChangePointsMulEquiv]
    -- The structure map of `S'` over `S` is `ψ` by the choice of the algebra structure.
    rfl
  have ht : t.symm ≪≫ (CommHopfAlgCat.baseChange (K := S') (CommHopfAlgCat.baseChange (K := S)
      H)).innerConjugationIso (AlgHom.pointsBaseChange S' (AlgHom.baseChangePointsMulEquiv g)) ≪≫
        t = (CommHopfAlgCat.baseChange (K := S') H).innerConjugationIso g' := by
    ext1
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, ← hg]
    exact CommHopfAlgCat.Hom.innerConjugationIso_hom_comp t.hom g'
  have h' := congrArg (fun T ↦ (T.baseChange S').comapOfIso t.symm) h
  dsimp only at h'
  rw [baseChange_comapOfIso, baseChange_reindex, baseChange_baseChange, baseChange_baseChange,
    CommHopfAlgCat.baseChangeFunctor_mapIso_innerConjugationIso, comapOfIso_comapOfIso,
    comapOfIso_comapOfIso, Iso.trans_assoc, ht, ← comapOfIso_reindex, comapOfIso_comapOfIso,
    Iso.symm_self_id, comapOfIso_refl] at h'
  exact h'

end BaseChange

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  [Algebra.Smooth k H] {r : ℕ}

/-- **The action of the adjoint group on pinnings becomes inner where the point lifts.** Let `a` be
a lift of the rational point `x` of the adjoint group over an extension `S` of `k`. Then the
transport of `P` by `x` becomes over `S` the transport by the inner automorphism of `a`. The inverse
of `a` appears because `TauCeti.Pinning.comapOfIso` is contravariant on coordinate algebras, while
`centerQuotientAut` is a homomorphism. -/
theorem baseChange_comapOfIso_centerQuotientAut {S : Type u} [CommRing S] [Algebra k S]
    [ConnectedSpace (PrimeSpectrum S)] (P : Pinning k H r)
    {x : WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k)}
    {a : WithConv (H →ₐ[k] S)}
    (ha : BialgHom.mapDomain (FiniteTypeCommHopfAlgCat.of k H).centerQuotientι.hom a =
      AlgHom.mapValue (Algebra.ofId k S) x) :
    (P.comapOfIso (CommHopfAlgCat.centerQuotientAut H x).asIso).baseChange S =
      (P.baseChange S).comapOfIso ((CommHopfAlgCat.baseChange (K := S) H).innerConjugationIso
        (AlgHom.baseChangePointsMulEquiv a)⁻¹) := by
  have h := congrArg Aut.asIso (CommHopfAlgCat.baseChangeAction_centralQuotientAut
    (FiniteTypeCommHopfAlgCat.of k H).faithfullyFlat_centerQuotientι
    (FiniteTypeCommHopfAlgCat.of k H).isCentral_kernelHopfIdeal_centerQuotientι ha)
  rw [CommHopfAlgCat.innerAut_asIso] at h
  rw [baseChange_comapOfIso]
  exact congrArg (P.baseChange S).comapOfIso h

/-- Pinnings over `k` which agree over an extension field are equal. -/
private theorem eq_of_baseChange_eq {K : Type u} [Field K] [Algebra k K] {P Q : Pinning k H r}
    (h : P.baseChange K = Q.baseChange K) : P = Q := by
  refine ext_rootVector (SplitMaximalTorus.ext (CommHopfAlgCat.hom_ext
    (BialgHom.monoidAlgebraBaseChange_injective (algebraMap k K).injective ?_)))
    (CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) ?_) fun α hP hQ ↦ ?_
  · simpa only [baseChange_torus, SplitMaximalTorus.hom_baseChange_coordinateMap] using
      congrArg (·.torus.coordinateMap.hom) h
  · simpa only [baseChange_borel] using congrArg borel h
  · have hα := rootVector_congr h α ((P.isSimpleRoot_baseChange_iff K α).mpr hP)
      ((Q.isSimpleRoot_baseChange_iff K α).mpr hQ)
    rw [baseChange_rootVector, baseChange_rootVector, EmbeddingLike.apply_eq_iff_eq] at hα
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) _ hα

variable [CharZero k]

/-- **The adjoint group acts transitively on pinnings up to reindexing.** For pinnings `P` and `Q`
of a reductive group over a field of characteristic zero, a rational point of the adjoint group
transports `P` to the pinning obtained from `Q` by an automorphism `φ` of the character lattice.
Over an algebraically closed field this is
`TauCeti.Pinning.exists_comapOfIso_innerConjugationIso_eq_reindex`. -/
theorem exists_comapOfIso_centerQuotientAut_eq_reindex (P Q : Pinning k H r) :
    ∃ (x : WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k))
      (φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)),
      P.comapOfIso (CommHopfAlgCat.centerQuotientAut H x).asIso =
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
        (comapOfIso_innerConjugationIso_mapValue ((γ : K →ₐ[k] K).restrictScalars k) hg).trans
          hg.symm
  rw [Subsingleton.elim (IsScalarTower.toAlgHom k k K) (Algebra.ofId k K)] at hx
  refine ⟨x⁻¹, φ, eq_of_baseChange_eq (K := K) ?_⟩
  rw [P.baseChange_comapOfIso_centerQuotientAut (a := g⁻¹) (by rw [map_inv, map_inv, hx]),
    baseChange_reindex, map_inv, inv_inv, hg]

/-- **The adjoint group acts freely on pinnings up to reindexing.** A rational point `x` of the
adjoint group transports a pinning to its reindexing by `φ` exactly when `x` and `φ` are trivial. -/
theorem comapOfIso_centerQuotientAut_eq_reindex_iff (P : Pinning k H r)
    {x : WithConv ((FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj →ₐ[k] k)}
    {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    P.comapOfIso (CommHopfAlgCat.centerQuotientAut H x).asIso = P.reindex φ ↔
      x = 1 ∧ φ = AddEquiv.refl _ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hφ⟩ ↦ by
    rw [hx, hφ, map_one, Aut.one_asIso, comapOfIso_refl, reindex_refl]⟩
  let K := AlgebraicClosure k
  obtain ⟨a, ha⟩ := (FiniteTypeCommHopfAlgCat.of k H).mapDomain_centerQuotientι_surjective K
    (AlgHom.mapValue (Algebra.ofId k K) x)
  have h' := congrArg (baseChange K) h
  rw [P.baseChange_comapOfIso_centerQuotientAut ha, baseChange_reindex, ← map_inv,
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
      P.comapOfIso (CommHopfAlgCat.centerQuotientAut H p.1).asIso =
        Q.reindex p.2 := by
  obtain ⟨x, φ, h⟩ := exists_comapOfIso_centerQuotientAut_eq_reindex P Q
  refine ⟨(x, φ), h, fun ⟨y, ψ⟩ hy ↦ ?_⟩
  have hxy := comapOfIso_trans_eq_reindex hy (comapOfIso_symm_eq_reindex h)
  rw [← Aut.inv_asIso, ← Aut.mul_asIso, ← map_inv, ← map_mul,
    comapOfIso_centerQuotientAut_eq_reindex_iff, mul_inv_eq_one] at hxy
  refine Prod.ext hxy.1 (AddEquiv.ext fun z ↦ ?_)
  simpa using DFunLike.congr_fun hxy.2 (φ z)

end Field

end TauCeti.Pinning
