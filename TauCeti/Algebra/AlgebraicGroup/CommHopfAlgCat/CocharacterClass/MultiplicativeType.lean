/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Galois
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange

/-!
# Cocharacters of groups of multiplicative type over an algebraically closed field

Let `H` be the coordinate algebra of a group of multiplicative type over `k`, for instance a torus,
and let `K` be an extension of `k`. If the characters over an intermediate extension `E` span
`E ⊗[k] H`, then every cocharacter over `K` is already defined over `E`: it sends characters to
monomials, so its Laurent polynomials on `H` have coefficients in `E`.

Every group of multiplicative type is split by a finite extension. Over an algebraically closed
`K`, which may be transcendental over `k` as for `ℂ / ℚ`, the stabilizer of a cocharacter in
`Gal(K/k)` is therefore open for the Krull topology.

See J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

/-- If the characters over `E` span the coordinate algebra `E ⊗[k] H`, the values on `H` of every
cocharacter over an extension `K` of `E` have coefficients in `E`. -/
theorem coeff_hom_one_tmul_mem_range_of_span_groupLike {k E K : Type u} [CommRing k] [CommRing E]
    [CommRing K] [IsDomain K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]
    {H : CommHopfAlgCat.{u} k}
    (hE : Submodule.span E (Set.range (_root_.GroupLike.val (R := E) (A := E ⊗[k] H))) = ⊤)
    (μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)) (h : H) (n : ℤ) :
    (μ.hom (1 ⊗ₜ h)).coeff n ∈ Set.range (algebraMap E K) := by
  let e := Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k E H K
  suffices hx : ∀ x : E ⊗[k] H, (μ.hom (e (1 ⊗ₜ[E] x))).coeff n ∈ Set.range (algebraMap E K) by
    simpa [e] using hx (1 ⊗ₜ h)
  intro x
  have hxE : x ∈ Submodule.span E
      (Set.range (_root_.GroupLike.val (R := E) (A := E ⊗[k] H))) := hE ▸ Submodule.mem_top
  induction hxE using Submodule.span_induction with
  | mem _ hg =>
    obtain ⟨g, rfl⟩ := hg
    have hg' := ((groupLikeBaseChange (K := K) g).isGroupLikeElem_val.map e).map μ.hom
    rw [val_groupLikeBaseChange, AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_of] at hg'
    obtain ⟨m, hm⟩ := hg'
    rw [← hm]
    by_cases hmn : m.toAdd = n
    · exact ⟨1, by simp [hmn]⟩
    · exact ⟨0, by simp [Ne.symm hmn]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [TensorProduct.tmul_add, ha, hb]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨c * a, ?_⟩
    rw [TensorProduct.tmul_smul, ← algebraMap_smul K c ((1 : K) ⊗ₜ[E] x), map_smul, map_smul]
    simp only [map_mul, ha, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]

section FiniteType

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- Every automorphism over `k` fixes the class of every cocharacter of a group whose characters
over `k` span its coordinate algebra, for instance of a split torus. -/
theorem smul_eq_self_of_groupLikeSpanned {K : Type u} [CommRing K] [IsDomain K] [Algebra k K]
    (hH : DiagonalizableGroup.groupLikeSpannedProperty k H)
    (σ : K ≃ₐ[k] K) (X : CocharacterClass (baseChange (K := K) H.obj)) : σ • X = X := by
  -- Read the splitting hypothesis over `k ⊗[k] H`, where the coefficient criterion applies.
  have hk : Submodule.span k
      (Set.range (_root_.GroupLike.val (R := k) (A := k ⊗[k] H.obj))) = ⊤ := by
    rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
    exact (Subcoalgebra.groupLikeSetSpan_eq_top_iff_of_coalgEquiv
      (Bialgebra.TensorProduct.lid k H.obj).toCoalgEquiv).mpr
        ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hH)
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  rw [smul_ofHom]
  refine congrArg ofHom (scalarConjCocharacter_eq_self_iff.mpr fun h n ↦ ?_)
  obtain ⟨a, ha⟩ := coeff_hom_one_tmul_mem_range_of_span_groupLike hk μ h n
  rw [← ha, σ.commutes]

variable {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

/-- For a group of multiplicative type over `k`, the automorphisms of an algebraically closed
extension `K` fixing some finite extension of `k` preserve every cocharacter class over `K`. -/
theorem exists_finiteDimensional_fixingSubgroup_le_stabilizer
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ X : CocharacterClass (baseChange (K := K) H.obj),
        E.fixingSubgroup ≤ MulAction.stabilizer Gal(K/k) X := by
  obtain ⟨L, hL⟩ := hH.exists_finiteGalois_groupLikeSpanned_baseChange
  let i : L →ₐ[k] K := IsAlgClosed.lift
  let _ : Algebra L K := i.toRingHom.toAlgebra
  have : IsScalarTower k L K := IsScalarTower.of_algHom i
  have hspan := Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp hL)
  refine ⟨i.fieldRange, (AlgEquiv.ofInjectiveField i).toLinearEquiv.finiteDimensional,
    fun X σ hσ ↦ ?_⟩
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  rw [MulAction.mem_stabilizer_iff, smul_ofHom]
  refine congrArg ofHom (scalarConjCocharacter_eq_self_iff.mpr fun h n ↦ ?_)
  obtain ⟨a, ha⟩ := coeff_hom_one_tmul_mem_range_of_span_groupLike hspan μ h n
  rw [← ha]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ ⟨a, rfl⟩

/-- Over an algebraically closed extension, possibly transcendental, the stabilizer of a
cocharacter class of a group of multiplicative type is open for the Krull topology. -/
theorem isOpen_stabilizer_of_multiplicativeType
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (X : CocharacterClass (baseChange (K := K) H.obj)) :
    IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k)) := by
  obtain ⟨E, _, hE⟩ := exists_finiteDimensional_fixingSubgroup_le_stabilizer (K := K) hH
  exact Subgroup.isOpen_mono (hE X) E.fixingSubgroup_isOpen

end FiniteType

end TauCeti.CocharacterClass
