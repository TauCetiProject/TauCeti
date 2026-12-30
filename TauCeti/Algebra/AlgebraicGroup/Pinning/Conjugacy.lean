/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.TorusConjugacy
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.Pinning.SimpleRoot
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.FieldTheory.IsAlgClosed.Units

/-!
# Conjugacy of pinnings

Let `G = Spec H` be a reductive group over an algebraically closed field of characteristic zero.
This file proves that the group of rational points `G(k)` acts transitively, through inner
automorphisms, on the pinnings (`TauCeti.Pinning`) of `G`, and that the stabilizer of every pinning
is the centre.

A pinning in this library contains a parametrization of its torus, that is, a basis of the character
lattice, which the usual notion does not record. So the statements are about pinnings up to
`TauCeti.Pinning.reindex`: some inner automorphism carries `P` to a reindexing of `Q`, and an inner
automorphism that carries `P` to a reindexing of `P` is trivial, and so is the reindexing. In other
words, the group of inner automorphisms acts simply transitively on the pinnings up to reindexing.

Transitivity combines the conjugacy of Borel subgroups, the conjugacy of the maximal tori of a Borel
subgroup, and the conjugacy by points of the torus of the pinnings with a given torus and a given
Borel subgroup (`TauCeti.Pinning.forall_exists_comapOfIso_innerConjugationIso_eq_iff`). The last one
applies because the simple roots are linearly independent and the unit group of an algebraically
closed field is divisible. Over `ℚ` it fails: the pinning of `SL₂` with the root vector `2 E₁₂` is
not conjugate to the standard one.

The statement on the stabilizer holds over every domain of characteristic zero. A point that
normalizes the torus and the Borel subgroup lies in the torus, so its inner automorphism acts
trivially on the characters.

## Main declarations

* `TauCeti.Pinning.exists_comapOfIso_innerConjugationIso_eq_reindex`: any two pinnings over an
  algebraically closed field of characteristic zero are conjugate, up to reindexing.
* `TauCeti.Pinning.comapOfIso_innerConjugationIso_eq_reindex_iff`: the inner automorphism of a point
  carries a pinning to a reindexing of itself exactly when the point is central and the reindexing
  is trivial.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and Proposition 7.1.6.
* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), Proposition 2.13.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.Pinning

universe u

section IsAlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}

/-- **Any two pinnings are conjugate up to reindexing.** For pinnings `P` and `Q` of a reductive
group over an algebraically closed field of characteristic zero, there is a rational point whose
inner automorphism transports `P` to the pinning obtained from `Q` by an automorphism `φ` of the
character lattice. -/
theorem exists_comapOfIso_innerConjugationIso_eq_reindex (P Q : Pinning k H r) :
    ∃ (g : WithConv (H →ₐ[k] k)) (φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)),
      P.comapOfIso (H.innerConjugationIso g) = Q.reindex φ := by
  have hP := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp P.isBorel
  have hQ := (HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp Q.isBorel
  obtain ⟨a, ha⟩ := hP.exists_conjugate_eq hQ
  obtain ⟨b, hb, hbT⟩ := (HopfIdeal.IsMaximalTorus.conjugate (H := FiniteTypeCommHopfAlgCat.of k H)
    P.torus.isMaximalTorus_definingIdeal a).exists_mem_quotientPointsSubgroup_conjugate_eq
      Q.torus.isMaximalTorus_definingIdeal
      (ha.ge.trans (HopfIdeal.conjugate_mono a P.borel_le_torus)) Q.borel_le_torus
  have hborel : (P.comapOfIso (H.innerConjugationIso (b * a))).borel = Q.borel := by
    rw [borel_comapOfIso_innerConjugationIso, HopfIdeal.conjugate_mul, ha,
      HopfIdeal.conjugate_eq_self_of_mem_quotientPointsSubgroup _ hb]
  obtain ⟨φ, hφ⟩ := SplitMaximalTorus.definingIdeal_eq_iff_exists_reindex_eq.mp
    (show Q.torus.definingIdeal =
        (P.comapOfIso (H.innerConjugationIso (b * a))).torus.definingIdeal by
      rw [comapOfIso_torus, SplitMaximalTorus.definingIdeal_comapOfIso_innerConjugationIso,
        HopfIdeal.conjugate_mul, hbT])
  -- `P` conjugated by `b * a` and `Q.reindex φ` have the same Borel subgroup and the same torus, so
  -- they differ by a rescaling, which a point `t` of the torus achieves.
  obtain ⟨t, ht⟩ := ((Q.reindex φ).forall_exists_comapOfIso_innerConjugationIso_eq_iff.mpr
    (SplitMaximalTorus.simpleRootValues_surjective <| (Q.reindex φ).torus.linearIndepOn_isSimpleRoot
      (Q.reindex φ).reductive (Q.reindex φ).isBorel (Q.reindex φ).borel_le_torus))
    (P.comapOfIso (H.innerConjugationIso (b * a))) (by rw [reindex_torus, hφ])
    (by rw [reindex_borel, hborel])
  refine ⟨(BialgHom.mapDomain (Q.reindex φ).torus.coordinateMap.hom t)⁻¹ * (b * a), φ, ?_⟩
  rw [CommHopfAlgCat.innerConjugationIso_mul, ← comapOfIso_comapOfIso, ← ht, comapOfIso_comapOfIso,
    ← CommHopfAlgCat.innerConjugationIso_mul, inv_mul_cancel,
    CommHopfAlgCat.innerConjugationIso_one, comapOfIso_refl]

private theorem eq_refl_of_comapOfIso_innerConjugationIso_eq_reindex_of_isAlgClosed
    (P : Pinning k H r) {g : WithConv (H →ₐ[k] k)} {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)}
    (h : P.comapOfIso (H.innerConjugationIso g) = P.reindex φ) : φ = AddEquiv.refl _ := by
  have hH := reductiveCommHopfAlgPropertyOver_iff_reductiveCommHopfAlgProperty.mp P.reductive
  have hg := P.torus.mem_quotientPointsSubgroup_definingIdeal_of_conjugate_eq_self (n := g) hH
    ((HopfIdeal.isBorelOver_iff_isBorelOverAlgClosed ..).mp P.isBorel) P.borel_le_torus
    (by rw [← SplitMaximalTorus.definingIdeal_comapOfIso_innerConjugationIso, ← comapOfIso_torus, h,
      reindex_torus, SplitMaximalTorus.definingIdeal_reindex])
    (by rw [← borel_comapOfIso_innerConjugationIso, h, reindex_borel])
  obtain ⟨t, rfl⟩ : ∃ t, BialgHom.mapDomain P.torus.coordinateMap.hom t = g := by
    rwa [SplitMaximalTorus.definingIdeal_eq_kerOfSurjective,
      HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range] at hg
  refine P.torus.reindex_injective ?_
  rw [SplitMaximalTorus.reindex_refl, ← reindex_torus, ← h, comapOfIso_torus,
    SplitMaximalTorus.comapOfIso_innerConjugationIso]

end IsAlgClosed

/-- **The stabilizer of a pinning under inner automorphisms is the centre.** Over a domain of
characteristic zero, the inner automorphism of a rational point `g` transports a pinning to its
reindexing by `φ` exactly when `g` is central and `φ` is the identity. -/
theorem comapOfIso_innerConjugationIso_eq_reindex_iff {R : Type u} [CommRing R] [IsDomain R]
    [CharZero R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ}
    (P : Pinning R H r) {g : WithConv (H →ₐ[R] R)} {φ : AddAut (ULift.{u} (Fin r) →₀ ℤ)} :
    P.comapOfIso (H.innerConjugationIso g) = P.reindex φ ↔
      HopfAlgebra.IsCentralPoint g ∧ φ = AddEquiv.refl _ := by
  rw [← CommHopfAlgCat.innerConjugationIso_eq_refl_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h, hφ⟩ ↦ by rw [h, hφ, comapOfIso_refl, reindex_refl]⟩
  -- The lattice automorphism can be computed over an algebraic closure of the fraction field.
  let K := AlgebraicClosure (FractionRing R)
  have : FaithfulSMul R K := FaithfulSMul.trans R (FractionRing R) K
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R K)
  have hK : (CommHopfAlgCat.baseChangeFunctor (K := K)).mapIso (H.innerConjugationIso g) =
      (CommHopfAlgCat.baseChange (K := K) H).innerConjugationIso (AlgHom.pointsBaseChange K g) := by
    ext1
    rw [Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map,
      CommHopfAlgCat.baseChangeMap_innerConjugationIso_hom]
  obtain rfl : φ = AddEquiv.refl _ := by
    refine (P.baseChange K).eq_refl_of_comapOfIso_innerConjugationIso_eq_reindex_of_isAlgClosed
      (g := AlgHom.pointsBaseChange K g) ?_
    rw [← hK, ← baseChange_comapOfIso, h, baseChange_reindex]
  rw [reindex_refl, comapOfIso_eq_self_iff] at h
  exact ⟨h, rfl⟩

end TauCeti.Pinning
