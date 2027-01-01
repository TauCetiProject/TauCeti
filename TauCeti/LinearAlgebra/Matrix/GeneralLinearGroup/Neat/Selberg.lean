/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.FiniteType
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Neat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Neat.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Neat.TwoPrimes
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.RingTheory.Jacobson.Int

/-!
# Selberg's lemma

A finitely generated group of invertible matrices over a field `F` has a normal subgroup of finite
index all of whose elements are neat: the eigenvalues of such an element generate a subgroup of the
multiplicative group of an algebraic closure of `F` with no nontrivial root of unity. In
characteristic zero this subgroup is torsion free. In characteristic `p` it may contain elements of
order `p`, which are unipotent.

The subgroup is a principal congruence subgroup. The entries of the generators and of their inverses
lie in a finitely generated subring `A`. The residue fields of `A` at its maximal ideals are finite,
so for an ideal `I` that is an intersection of finitely many maximal ideals, the kernel of the
reduction `GLₙ(A) → GLₙ(A ⧸ I)` is normal of finite index. If `A` has prime characteristic, take a
single maximal ideal. Otherwise take two whose residue characteristics are distinct: if the first
has residue characteristic `q`, then `q` is not nilpotent in `A`, so it avoids some maximal ideal.
Every element of the kernel is then neat by the congruence criteria of
`TauCeti.isNeat_toLin_map_of_pow_eq_one_of_charP` and `TauCeti.isNeat_toLin_map_of_pow_eq_one`.

## Main results

* `TauCeti.exists_ideal_finite_quotient_isNeat_toLin_map`: a finitely generated commutative ring
  `A` with a homomorphism to a field has an ideal of finite index whose principal congruence
  subgroup in `GLₙ(A)` consists of neat elements.
* `TauCeti.exists_normal_finiteIndex_isNeat_toLin_map`: a finitely generated subgroup of `GLₙ(R)`,
  for a commutative ring `R` with a homomorphism to a field, has a normal subgroup of finite index
  consisting of neat elements.
* `MonoidHom.exists_normal_finiteIndex_forall_isNeat`: the same for a finitely generated subgroup of
  any group acting linearly on a finite-dimensional vector space.
* `TauCeti.exists_normal_finiteIndex_isMulTorsionFree`: **Selberg's lemma**, for a domain `R` of
  characteristic zero: a finitely generated subgroup of `GLₙ(R)` has a torsion-free normal subgroup
  of finite index.
* `TauCeti.selberg_lemma`: **Selberg's lemma in eigenvalue form** for a finitely generated subgroup
  of `GLₙ(F)`, through the roots of the characteristic polynomials in `AlgebraicClosure F`.

## References

* R. C. Alperin, *An elementary account of Selberg's lemma*, Enseign. Math. 33 (1987), 269–273.
* A. Borel, *Introduction aux groupes arithmétiques*, Hermann (1969), §17.
* D. Witte Morris, *Introduction to Arithmetic Groups* (2015), Theorems 4.8.2 and 4.8.4 and
  Remark 4.8.5.
-/

public section

namespace TauCeti

open LinearMap.GeneralLinearGroup Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

section Ring

universe u

variable {A : Type u} {R K : Type*} [CommRing A] [CommRing R] [Field K] [Algebra A K] [Algebra R K]

variable (n A K) in
/-- A subring `A` of a field `K`, finitely generated as a ring, has a homomorphism to a finite ring
such that every element of `GLₙ(A)` that reduces to the identity is neat in `GLₙ(K)`. -/
private theorem exists_ringHom_finite_isNeat_toLin_map [FaithfulSMul A K]
    [Algebra.FiniteType ℤ A] :
    ∃ (B : Type u) (_ : CommRing B) (f : A →+* B), Finite B ∧
      ∀ g : GL n A, map f g = 1 → IsNeat (toLin (map (algebraMap A K) g)) := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A K).isDomain _
  obtain ⟨P, hP⟩ := Ideal.exists_maximal A
  have := P.finite_quotient_of_isMaximal_of_finiteType_int
  obtain ⟨q, hq, _⟩ := P.exists_prime_charP_quotient_of_isMaximal_of_finiteType_int
  have : Fact q.Prime := ⟨hq⟩
  by_cases hq0 : (q : A) = 0
  · -- `A` has characteristic `q`, and one maximal ideal suffices.
    have : CharP K q :=
      (CharP.charP_iff_prime_eq_zero hq).mpr (by simpa using congrArg (algebraMap A K) hq0)
    exact ⟨A ⧸ P, inferInstance, Ideal.Quotient.mk P, inferInstance, fun g hg ↦
      isNeat_toLin_map_of_pow_eq_one_of_charP (q := q) (a := 0) (by rw [hg, one_pow])⟩
  · obtain ⟨P', q', _, hq', _, hne⟩ :=
      Ideal.exists_isMaximal_charP_quotient_ne_of_finiteType_int (A := A) (n := q)
        (by rwa [isNilpotent_iff_eq_zero])
    have := P'.finite_quotient_of_isMaximal_of_finiteType_int
    have : Fact q'.Prime := ⟨hq'⟩
    refine ⟨(A ⧸ P) × (A ⧸ P'), inferInstance,
      (Ideal.Quotient.mk P).prod (Ideal.Quotient.mk P'), inferInstance, fun g hg ↦ ?_⟩
    have h1 := congrArg (map (RingHom.fst _ _)) hg
    have h2 := congrArg (map (RingHom.snd _ _)) hg
    rw [← MonoidHom.comp_apply, ← map_comp, map_one] at h1 h2
    rw [RingHom.fst_comp_prod] at h1
    rw [RingHom.snd_comp_prod] at h2
    exact isNeat_toLin_map_of_pow_eq_one hne.symm (a := 0) (a' := 0)
      (f := Ideal.Quotient.mk P) (f' := Ideal.Quotient.mk P')
      (by rw [h1, one_pow]) (by rw [h2, one_pow])

variable (n A K) in
/-- **A neat principal congruence subgroup of finite index.** Let `A` be a commutative ring,
finitely generated as a ring, with a homomorphism to a field `K`. Then `A` has an ideal `I` with
finite quotient such that every element of `GLₙ(A)` congruent to the identity modulo `I` is neat in
`GLₙ(K)`. -/
theorem exists_ideal_finite_quotient_isNeat_toLin_map [Algebra.FiniteType ℤ A] :
    ∃ I : Ideal A, Finite (A ⧸ I) ∧
      ∀ g ∈ (map (n := n) (Ideal.Quotient.mk I)).ker, IsNeat (toLin (map (algebraMap A K) g)) := by
  -- Pass to the image of `A` in `K`, a finitely generated subring.
  let r := (algebraMap A K).rangeRestrict
  have : Algebra.FiniteType ℤ (algebraMap A K).range :=
    .of_surjective r.toIntAlgHom (algebraMap A K).rangeRestrict_surjective
  obtain ⟨B, _, f, _, hf⟩ := exists_ringHom_finite_isNeat_toLin_map n (algebraMap A K).range K
  refine ⟨RingHom.ker (f.comp r), .of_injective _ (f.comp r).kerLift_injective, fun g hg ↦ ?_⟩
  have hg' : g ∈ (map (f.comp r)).ker := by
    simpa only [mem_ker_map_iff, Ideal.mk_ker] using hg
  have h := hf (map r g) (by rwa [MonoidHom.mem_ker, map_comp] at hg')
  rwa [← MonoidHom.comp_apply, ← map_comp] at h

variable (K) in
/-- **Finitely generated linear groups are virtually neat.** Let `R` be a commutative ring with a
homomorphism to a field `K`, for instance a subring. A finitely generated subgroup `Λ` of `GLₙ(R)`
has a normal subgroup of finite index whose elements are all neat in `GLₙ(K)`. -/
theorem exists_normal_finiteIndex_isNeat_toLin_map {Λ : Subgroup (GL n R)} (hΛ : Λ.FG) :
    ∃ Λ' ≤ Λ, (Λ'.subgroupOf Λ).Normal ∧ (Λ'.subgroupOf Λ).FiniteIndex ∧
      ∀ g ∈ Λ', IsNeat (toLin (map (algebraMap R K) g)) := by
  obtain ⟨A, hA, hΛA⟩ := exists_fg_le_range_map_val (R := ℤ) hΛ
  have : Algebra.FiniteType ℤ A := A.fg_iff_finiteType.mp hA
  obtain ⟨I, _, hI⟩ := exists_ideal_finite_quotient_isNeat_toLin_map n A K
  set φ := map (n := n) (A.val : A →+* R)
  set Γ := (map (n := n) (Ideal.Quotient.mk I)).ker
  refine ⟨Γ.map φ ⊓ Λ, inf_le_right, ?_, ?_, ?_⟩
  · rw [Subgroup.inf_subgroupOf_right]
    refine ⟨fun g hg h ↦ ?_⟩
    obtain ⟨a, ha⟩ := hΛA h.property
    rw [Subgroup.mem_subgroupOf] at hg ⊢
    obtain ⟨b, hb, hbg⟩ := hg
    exact ⟨a * b * a⁻¹, (MonoidHom.normal_ker _).conj_mem b hb a, by simp [ha, hbg]⟩
  · rw [Subgroup.inf_subgroupOf_right, ← Subgroup.isFiniteRelIndex_iff_finiteIndex]
    have : (Γ.map φ).IsFiniteRelIndex φ.range :=
      φ.range_eq_map ▸ (Subgroup.isFiniteRelIndex_top_iff.mpr inferInstance).map φ
    exact Subgroup.isFiniteRelIndex_of_le_right _ hΛA
  · rintro _ ⟨⟨g, hg, rfl⟩, -⟩
    have h := hI g hg
    rwa [IsScalarTower.algebraMap_eq A R K, map_comp] at h

/-- **Selberg's lemma.** Let `R` be a domain of characteristic zero. A finitely generated subgroup
of `GLₙ(R)` has a torsion-free normal subgroup of finite index. -/
theorem exists_normal_finiteIndex_isMulTorsionFree [IsDomain R] [CharZero R]
    {Λ : Subgroup (GL n R)} (hΛ : Λ.FG) :
    ∃ Λ' ≤ Λ, (Λ'.subgroupOf Λ).Normal ∧ (Λ'.subgroupOf Λ).FiniteIndex ∧ IsMulTorsionFree Λ' := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R (AlgebraicClosure K)) := by
    rw [IsScalarTower.algebraMap_eq R K (AlgebraicClosure K)]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective R K)
  obtain ⟨Λ', hle, hnormal, hindex, hneat⟩ :=
    exists_normal_finiteIndex_isNeat_toLin_map (AlgebraicClosure K) hΛ
  exact ⟨Λ', hle, hnormal, hindex, isMulTorsionFree_of_forall_isNeat_toLin_map hinj hneat⟩

end Ring

/-- **Finitely generated groups of automorphisms are virtually neat.** Let `ρ` be a representation
of a group `G` on a finite-dimensional vector space over a field `K`. A finitely generated subgroup
`Λ` of `G` has a normal subgroup of finite index whose elements all act by neat automorphisms. -/
theorem _root_.MonoidHom.exists_normal_finiteIndex_forall_isNeat {G K V : Type*} [Group G]
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : G →* LinearMap.GeneralLinearGroup K V) {Λ : Subgroup G} (hΛ : Λ.FG) :
    ∃ Λ' ≤ Λ, (Λ'.subgroupOf Λ).Normal ∧ (Λ'.subgroupOf Λ).FiniteIndex ∧
      ∀ g ∈ Λ', IsNeat (ρ g) := by
  -- The matrices of the representation in a basis form a finitely generated group.
  let e := congrLinearEquiv (Module.finBasis K V).equivFun
  let σ : G →* GL (Fin (Module.finrank K V)) K :=
    (toLin.symm.toMonoidHom.comp e.toMonoidHom).comp ρ
  have hσ (g : G) : toLin (σ g) = e (ρ g) := toLin.apply_symm_apply _
  have : Group.FG Λ := (Group.fg_iff_subgroup_fg Λ).mpr hΛ
  have hfg : (Λ.map σ).FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (σ.subgroupMap_surjective Λ))
  obtain ⟨Δ, -, hnormal, hindex, hneat⟩ := exists_normal_finiteIndex_isNeat_toLin_map K hfg
  refine ⟨Δ.comap σ ⊓ Λ, inf_le_right, ?_, ?_, fun g hg ↦ ?_⟩
  · have hcomap : (Δ.comap σ).subgroupOf Λ = (Δ.subgroupOf (Λ.map σ)).comap (σ.subgroupMap Λ) := by
      ext
      simp [Subgroup.mem_subgroupOf]
    rw [Subgroup.inf_subgroupOf_right, hcomap]
    exact hnormal.comap _
  · rwa [Subgroup.inf_subgroupOf_right, ← Subgroup.isFiniteRelIndex_iff_finiteIndex,
      Subgroup.isFiniteRelIndex_comap_iff, Subgroup.isFiniteRelIndex_iff_finiteIndex]
  · have h := hneat (σ g) hg.1
    rwa [Algebra.algebraMap_self, map_id, MonoidHom.id_apply, hσ,
      isNeat_congrLinearEquiv_iff] at h

/-- **Selberg's lemma in eigenvalue form.** A finitely generated subgroup `Λ` of `GLₙ(F)`, for a
field `F`, has a normal subgroup `Λ'` of finite index such that for every `g ∈ Λ'` the subgroup of
`(AlgebraicClosure F)ˣ` generated by the eigenvalues of `g`, the roots of its characteristic
polynomial, contains no nontrivial root of unity. If `F` has characteristic zero then `Λ'` is
torsion free. -/
theorem selberg_lemma {F : Type*} [Field F] (Λ : Subgroup (GL n F)) (hΛ : Group.FG Λ) :
    ∃ Λ' ≤ Λ, (Λ'.subgroupOf Λ).Normal ∧ (Λ'.subgroupOf Λ).FiniteIndex ∧
      (∀ g ∈ Λ', ∀ ζ ∈ Subgroup.closure {u : (AlgebraicClosure F)ˣ |
          (g.val.charpoly.map (algebraMap F (AlgebraicClosure F))).IsRoot (u : AlgebraicClosure F)},
        IsOfFinOrder ζ → ζ = 1) ∧
      (CharZero F → IsMulTorsionFree Λ') := by
  obtain ⟨Λ', hle, hnormal, hindex, hneat⟩ := exists_normal_finiteIndex_isNeat_toLin_map
    (AlgebraicClosure F) ((Group.fg_iff_subgroup_fg Λ).mp hΛ)
  exact ⟨Λ', hle, hnormal, hindex, fun g hg ↦ (isNeat_toLin_map_iff _ g).mp (hneat g hg),
    fun _ ↦ isMulTorsionFree_of_forall_isNeat_toLin_map (algebraMap F _).injective hneat⟩

end TauCeti
