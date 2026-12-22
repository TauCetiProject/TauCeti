/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Solvable.MaximalTorus
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Descent
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.BaseChange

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

## Main results

* `TauCeti.CocharacterClass.exists_ofHom_baseChangeCocharacter_eq`: for a group of
  finite type over an algebraically closed field of characteristic zero, every cocharacter class
  over an algebraically closed extension is represented by the base change of a cocharacter.
* `TauCeti.CocharacterClass.exists_ofHom_eq_forall_isIntegral_coeff`: for a group of
  finite type over a field of characteristic zero, every class over an algebraically closed
  extension has a representative with algebraic coefficients.
* `TauCeti.CocharacterClass.isOpen_stabilizer_of_isAlgClosed`: for a group of finite type
  over a field of characteristic zero, the stabilizer of a class over an algebraically closed
  extension is open.
* `TauCeti.CocharacterClass.smul_eq_self_of_span_groupLike`: automorphisms fix every cocharacter
  class of a split group of multiplicative type.

## References

* J. S. Milne, *Introduction to Shimura varieties*, §12.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33 and Chapter 17.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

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

variable [CharZero k] [IsAlgClosed k] [IsAlgClosed K]

/-- **Cocharacter classes descend along extensions of algebraically closed fields** of
characteristic zero: every conjugacy class of cocharacters of `G_K` contains the base change of a
cocharacter of `G`. -/
theorem exists_ofHom_baseChangeCocharacter_eq {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    ∃ μ₀ : H →ₐc[k] LaurentPolynomial k,
      ofHom (CommHopfAlgCat.ofHom (μ₀.baseChangeCocharacter K)) = X := by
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
  obtain ⟨ρ₀, hρ₀⟩ := BialgHom.exists_baseChangeCocharacter_eq hTspan ρ.hom
  refine ⟨(ρ₀.comp (CommHopfAlgCat.mkQuotient S.obj T).hom).comp
    (CommHopfAlgCat.mkQuotient H B).hom, ?_⟩
  rw [BialgHom.baseChangeCocharacter_comp, BialgHom.baseChangeCocharacter_comp,
    CommHopfAlgCat.ofHom_comp, CommHopfAlgCat.ofHom_comp, ← map_ofHom, ← map_ofHom, hρ₀,
    CommHopfAlgCat.ofHom_hom, hρ, hν]

end IsAlgClosed

/-- **Automorphisms fix the cocharacter classes of a split group of multiplicative type**, such as
a split torus: every cocharacter over an extension `K` of the domain `k` with connected spectrum is
the base change of a cocharacter over `k`. -/
theorem smul_eq_self_of_span_groupLike {k K : Type u} [CommRing k] [IsDomain k] [CommRing K]
    [ConnectedSpace (PrimeSpectrum K)] [Algebra k K] {H : CommHopfAlgCat.{u} k}
    [Module.IsTorsionFree k H]
    (hH : Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤)
    (σ : K ≃ₐ[k] K) (X : CocharacterClass (baseChange (K := K) H)) : σ • X = X := by
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  obtain ⟨μ₀, hμ⟩ := BialgHom.exists_baseChangeCocharacter_eq hH μ.hom
  rw [smul_ofHom]
  refine congrArg ofHom (CommHopfAlgCat.hom_ext (BialgHom.coe_toAlgHom_injective
    ((AlgHom.liftEquiv k K H _).symm.injective (AlgHom.ext fun x ↦ ?_))))
  simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom]
  rw [scalarConjCocharacter_hom_one_tmul, ← hμ, BialgHom.baseChangeCocharacter_tmul]
  ext n
  simp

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
  refine ⟨e.inv ≫ CommHopfAlgCat.ofHom (μ.baseChangeCocharacter K), ?_, fun h n ↦ ?_⟩
  · rw [← map_ofHom, hμ, ← map_comp, e.inv_hom_id, map_id]
  · rw [CommHopfAlgCat.comp_apply, baseChangeTowerIso_inv_apply]
    simpa using (Algebra.IsIntegral.isIntegral (R := k) ((μ (1 ⊗ₜ h)).coeff n)).algebraMap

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
