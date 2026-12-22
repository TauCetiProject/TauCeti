/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.CocharacterImage
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Descent

/-!
# Descent of cocharacter classes along extensions of algebraically closed fields

Let `G` be an affine group of finite type over an algebraically closed field `k` of characteristic
zero, and let `K` be an algebraically closed extension of `k`. This file proves that every conjugacy
class of cocharacters of `G_K` contains the base change of a cocharacter of `G`: classes of
cocharacters have no moduli.

Choose a Borel subgroup `B` of `G` and a maximal torus `T` of `B`. Both remain so over `K`. The
image of a cocharacter of `G_K` is a torus, so it is conjugate into `B_K`, and there, `B_K` being
connected and solvable, into `T_K`. Finally, every cocharacter of the base change of the split torus
`T` is defined over `k`, because the characters of `T_K` are.

Now let `k` be any field of characteristic zero, for instance `ℚ` in `ℂ`. Applied over the algebraic
closure of `k` in `K`, the result gives each class over `K` a representative with algebraic
coefficients. Hence the stabilizer of the class in the automorphism group of `K` over `k` is open,
although `K` may be transcendental over `k`. This is the openness needed for the field of definition
of a class over `ℂ`, such as the reflex field of a Shimura datum, to be a number field.

## Main definitions

* `TauCeti.CocharacterClass.baseChangeCocharacter`: the base change of a cocharacter.

## Main results

* `TauCeti.CocharacterClass.exists_ofHom_baseChangeCocharacter_eq`: over an algebraically closed
  field, every cocharacter class of a base change is represented by the base change of a
  cocharacter.
* `TauCeti.CocharacterClass.exists_ofHom_eq_forall_isIntegral_coeff`: over a general field, every
  class over an algebraically closed extension has a representative with algebraic coefficients.
* `TauCeti.CocharacterClass.isOpen_stabilizer_of_isAlgClosed`: the stabilizer of a class over an
  algebraically closed extension is open.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §12.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33 and Chapter 17.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

section BaseChange

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K] {H G : CommHopfAlgCat.{u} k}

variable (K) in
/-- The base change to `K` of a cocharacter over `k`, with the base change of the multiplicative
group identified with the multiplicative group over `K`. -/
noncomputable def baseChangeCocharacter
    (μ : H ⟶ CommHopfAlgCat.of k (LaurentPolynomial k)) :
    baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K) :=
  baseChangeMap (K := K) μ ≫
    CommHopfAlgCat.ofHom (AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := ℤ)).toBialgHom

/-- On the original coordinate algebra, the coefficients of the base change of a cocharacter are the
images of the coefficients of the cocharacter. -/
@[simp]
theorem coeff_baseChangeCocharacter_hom_one_tmul
    (μ : H ⟶ CommHopfAlgCat.of k (LaurentPolynomial k)) (h : H) (n : ℤ) :
    ((baseChangeCocharacter K μ).hom (1 ⊗ₜ h)).coeff n = algebraMap k K ((μ.hom h).coeff n) := by
  rw [baseChangeCocharacter, CommHopfAlgCat.comp_apply, baseChangeMap_apply_tmul]
  simp

/-- The base change of a composite with a group homomorphism is the composite of the base
changes. -/
theorem baseChangeCocharacter_comp (f : G ⟶ H)
    (μ : H ⟶ CommHopfAlgCat.of k (LaurentPolynomial k)) :
    baseChangeCocharacter K (f ≫ μ) = baseChangeMap (K := K) f ≫ baseChangeCocharacter K μ := by
  rw [baseChangeCocharacter, baseChangeCocharacter, ← Category.assoc, ← baseChangeFunctor_map,
    Functor.map_comp, baseChangeFunctor_map, baseChangeFunctor_map]

end BaseChange

section IsAlgClosed

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A cocharacter of `G_K` with a conjugate landing in the base change of the closed subgroup cut
out by `J` represents a class coming from that subgroup. -/
private theorem exists_map_mkQuotient_eq {H : CommHopfAlgCat.{u} k} (J : HopfIdeal k H)
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K))
    (g : HopfAlgebra.points (H := baseChange (K := K) H) (CommAlgCat.of K K))
    (hg : baseChangeHopfIdeal (K := K) J ≤ (HopfIdeal.ker μ.hom).conjugate g) :
    ∃ ν, map (baseChangeMap (K := K) (CommHopfAlgCat.mkQuotient H J)) (ofHom ν) = ofHom μ := by
  have hle : (baseChangeHopfIdeal (K := K) J).toIdeal ≤
      RingHom.ker (((baseChange (K := K) H).innerConjugationIso g).hom ≫
        μ).hom.toAlgHom.toRingHom := fun x hx ↦ by
    have hx' := (HopfIdeal.mem_ker _).mp (HopfIdeal.mem_conjugate.mp (hg hx))
    rwa [← CommHopfAlgCat.innerConjugationIso_hom_toAlgHom] at hx'
  refine ⟨baseChangeLiftQuotient J _ hle, ?_⟩
  rw [map_ofHom, baseChangeMap_mkQuotient_comp_baseChangeLiftQuotient, ofHom_innerConjugation]

/-- Every cocharacter of the base change of a split torus is the base change of a cocharacter. -/
private theorem exists_baseChangeCocharacter_eq {T : CommHopfAlgCat.{u} k}
    (hT : Submodule.span k (Set.range (GroupLike.val (R := k) (A := T))) = ⊤)
    (ν : baseChange (K := K) T ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) :
    ∃ ν₀, baseChangeCocharacter K ν₀ = ν := by
  let e := AddMonoidAlgebra.scalarTensorBialgEquiv k K (G := ℤ)
  obtain ⟨g, hg⟩ := exists_tensorProductMap_eq_of_span_groupLike_eq_top hT
    ((Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
        ((splitTorusCommHopfAlgProperty_laurentPolynomial k).groupLikeSpanned k _))))
    (e.symm.toBialgHom.comp ν.hom)
  refine ⟨CommHopfAlgCat.ofHom g, CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ ?_)⟩
  have hx := congrArg e (DFunLike.congr_fun hg x)
  simpa [baseChangeCocharacter, e] using hx

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed K]

/-- **Cocharacter classes descend along extensions of algebraically closed fields** of
characteristic zero: every conjugacy class of cocharacters of `G_K` contains the base change of a
cocharacter of `G`. -/
theorem exists_ofHom_baseChangeCocharacter_eq {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    ∃ μ₀, ofHom (baseChangeCocharacter K μ₀) = X := by
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let H' : FiniteTypeCommHopfAlgCat.{u, u} k := ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 ‹_›⟩
  -- Choose a Borel subgroup `B` over `k`, and a maximal torus `T` of `B`.
  obtain ⟨B, hBmin⟩ := HopfIdeal.exists_minimal_isBorelCandidate H'
  have hB := (HopfIdeal.isBorelOverAlgClosed_iff k H' B).mpr ⟨inferInstance, hBmin⟩
  let S : FiniteTypeCommHopfAlgCat.{u, u} k := FiniteTypeCommHopfAlgCat.quotient H' B
  obtain ⟨T, hT⟩ := HopfIdeal.exists_isMaximalTorus S
  -- The image of `μ` is a torus, so `μ` is conjugate into `B`.
  obtain ⟨g, hg⟩ := (hB.baseChange (K := K)).exists_le_conjugate_of_isBorelCandidate
    (HopfIdeal.torusCommHopfAlgProperty.isBorelCandidate
      (HopfIdeal.torusCommHopfAlgProperty_quotient_ker
        (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H') μ))
  obtain ⟨ν, hν⟩ := exists_map_mkQuotient_eq B μ g hg
  -- The base change of `B` is connected and solvable, so its torus conjugates into `T`.
  let S' : FiniteTypeCommHopfAlgCat.{u, u} K := FiniteTypeCommHopfAlgCat.baseChange (K := K) S
  have : ConnectedSpace (PrimeSpectrum S') :=
    (hBmin.prop.geometricallyConnected.baseChange k K S.obj).connectedSpace
  have : Group.IsSolvable (WithConv (S' →ₐ[K] K)) :=
    (hBmin.prop.geometricallySolvable.baseChange (K := K) S.obj).isSolvable
  obtain ⟨y, -, hy⟩ := (hT.baseChange K).exists_conjugate_le (G := S')
    ((torusCommHopfAlgProperty.split K _ (HopfIdeal.torusCommHopfAlgProperty_quotient_ker
      (H := S') ν)).groupLikeSpanned K _)
  obtain ⟨ρ, hρ⟩ := exists_map_mkQuotient_eq T ν y⁻¹
    (by simpa using HopfIdeal.conjugate_mono y⁻¹ hy)
  -- The torus `T` is split over `k`, so its cocharacters over `K` are defined over `k`.
  have hTspan := (DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
    ((torusCommHopfAlgProperty.split k _
      ((HopfIdeal.isMaximalTorus_iff _ _ _).mp hT).1).groupLikeSpanned k _)
  rw [Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top] at hTspan
  obtain ⟨ρ₀, rfl⟩ := exists_baseChangeCocharacter_eq hTspan ρ
  refine ⟨CommHopfAlgCat.mkQuotient H B ≫ CommHopfAlgCat.mkQuotient S.obj T ≫ ρ₀, ?_⟩
  rw [baseChangeCocharacter_comp, baseChangeCocharacter_comp, ← map_ofHom, ← map_ofHom, hρ, hν]

end IsAlgClosed

section Stabilizer

variable {k K : Type u} [Field k] [CharZero k] [Field K] [IsAlgClosed K] [Algebra k K]
  {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]

/-- Over an algebraically closed extension of a field of characteristic zero, every cocharacter
class of a finite-type group is represented by a cocharacter whose coefficients are algebraic over
the base field. -/
theorem exists_ofHom_eq_forall_isIntegral_coeff (X : CocharacterClass (baseChange (K := K) H)) :
    ∃ μ, ofHom μ = X ∧ ∀ (h : H) n, IsIntegral k ((μ.hom (1 ⊗ₜ h)).coeff n) := by
  let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) K := φ.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) K := .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  let e := baseChangeTowerIso (E := AlgebraicClosure k) k K H
  -- Read the class over the algebraic closure of `k`, where the descent theorem applies.
  obtain ⟨μ, hμ⟩ := exists_ofHom_baseChangeCocharacter_eq (map e.hom X)
  refine ⟨e.inv ≫ baseChangeCocharacter K μ, ?_, fun h n ↦ ?_⟩
  · rw [← map_ofHom, hμ, ← map_comp, e.inv_hom_id, map_id]
  · rw [CommHopfAlgCat.comp_apply, baseChangeTowerIso_inv_apply,
      coeff_baseChangeCocharacter_hom_one_tmul]
    exact (Algebra.IsIntegral.isIntegral _).algebraMap

/-- **The stabilizer of a cocharacter class is open** in the automorphism group of an
algebraically closed extension of a field of characteristic zero, for a group of finite type. The
extension may be transcendental, unlike in `TauCeti.CocharacterClass.isOpen_stabilizer`. -/
theorem isOpen_stabilizer_of_isAlgClosed (X : CocharacterClass (baseChange (K := K) H)) :
    IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k)) := by
  obtain ⟨μ, rfl, hμ⟩ := exists_ofHom_eq_forall_isIntegral_coeff X
  obtain ⟨F, s, _, hs, hF⟩ := exists_finiteDimensional_forall_coeff_mem hμ
  exact Subgroup.isOpen_mono (fixingSubgroup_le_stabilizer_ofHom hs hF) F.fixingSubgroup_isOpen

end Stabilizer

end TauCeti.CocharacterClass
