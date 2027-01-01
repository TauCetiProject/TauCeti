/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.FieldCount.Basic
public import TauCeti.FieldTheory.GaloisGroups.Label
public import TauCeti.FieldTheory.Normal.Embeddings
public import TauCeti.RingTheory.TensorProduct.BaseChange.Equiv
public import TauCeti.Algebra.GroupAction.PermutationRepresentation

/-!
# Galois and local restrictions on field counts

The restrictions on the number fields counted by `NumberFieldFamily.countDiscr` are sets
of isomorphism classes, as in M. M. Wood, *Asymptotics for number fields and class groups*,
§1.1, and M. Bhargava, A. Shankar and X. Wang, *Geometry-of-numbers methods over global
fields I*, Theorem 1.

* `withGaloisGroup` prescribes the image of `Equiv.permutationRepresentation` on embeddings
  in any degree. Non-conjugate subgroups give disjoint restrictions.
  For a reference subgroup the test reduces to `HasGaloisLabel` on the minimal polynomial
  of any primitive element.
* `localSpecification` prescribes the allowed isomorphism types after extension of scalars
  at each place. This includes products of fields at split places.
-/

public section

namespace TauCeti.NumberFieldFamily

open Equiv Polynomial IntermediateField MulAction
open scoped TensorProduct

section Galois

variable {n : ℕ} (Γ : Subgroup (Perm (Fin n)))

private theorem galoisImage_congr {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (e : K ≃ₐ[ℚ] L) :
    (∃ i : (K →ₐ[ℚ] AlgebraicClosure ℚ) ≃ Fin n,
      (permutationRepresentation (G := Gal(AlgebraicClosure ℚ/ℚ)) i).range = Γ) ↔
    ∃ i : (L →ₐ[ℚ] AlgebraicClosure ℚ) ≃ Fin n,
      (permutationRepresentation (G := Gal(AlgebraicClosure ℚ/ℚ)) i).range = Γ := by
  let f := e.arrowCongr (AlgEquiv.refl : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
  refine (f.equivCongr (Equiv.refl (Fin n))).exists_congr' fun i ↦ ?_
  rw [permutationRepresentation_eq_of_map_smul _ (ρ := i.permutationRepresentation
    (G := Gal(AlgebraicClosure ℚ/ℚ)))]
  intro σ φ
  simp only [permutationRepresentation_apply, equivCongr_symm, equivCongr_apply_apply,
    symm_symm, refl_symm, refl_apply, symm_apply_apply]
  apply congrArg i
  ext x
  simp [f, AlgEquiv.arrowCongr]

/-- The classes for which some numbering of the embeddings identifies the absolute
Galois image with `Γ`. The numbering is existential, so conjugate subgroups give the
same restriction, even in degrees without a table of labels. -/
def withGaloisGroup : Set (FiniteExtensionClass ℚ) :=
  {c | c.lift (fun K _ _ _ ↦
    ∃ i : (K →ₐ[ℚ] AlgebraicClosure ℚ) ≃ Fin n,
      (permutationRepresentation (G := Gal(AlgebraicClosure ℚ/ℚ)) i).range = Γ)
    fun _ _ _ _ _ _ _ _ e ↦ propext (galoisImage_congr Γ e)}

/-- Test the Galois restriction on the embeddings of any representative. -/
@[simp]
theorem mk_mem_withGaloisGroup_iff (K : Type*) [Field K] [NumberField K] :
    FiniteExtensionClass.mk ℚ K ∈ withGaloisGroup Γ ↔
      ∃ i : (K →ₐ[ℚ] AlgebraicClosure ℚ) ≃ Fin n,
        (permutationRepresentation (G := Gal(AlgebraicClosure ℚ/ℚ)) i).range = Γ := by
  obtain ⟨L, _, _, _, hL⟩ := FiniteExtensionClass.exists_mk (FiniteExtensionClass.mk ℚ K)
  obtain ⟨e⟩ := (FiniteExtensionClass.mk_eq_mk_iff K L).mp hL
  rw [hL, withGaloisGroup, Set.mem_ofPred_eq, FiniteExtensionClass.lift_mk]
  exact galoisImage_congr Γ e.symm

/-- Renumbering the embeddings absorbs conjugation in the symmetric group. -/
@[simp]
theorem withGaloisGroup_map_conj (τ : Perm (Fin n)) :
    withGaloisGroup (Γ.map (MulAut.conj τ : Perm (Fin n) →* Perm (Fin n))) = withGaloisGroup Γ := by
  ext c
  induction c using FiniteExtensionClass.induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [mk_mem_withGaloisGroup_iff, mk_mem_withGaloisGroup_iff]
    symm
    refine ((Equiv.refl _).equivCongr τ).exists_congr fun i ↦ ?_
    have hτ : i.symm.trans (i.trans τ) = τ := by ext; simp
    rw [equivCongr_refl_left, ← map_permutationRepresentation_range_conj i (i.trans τ), hτ]
    exact (Subgroup.map_injective (MulAut.conj τ).injective).eq_iff.symm

/-- Two permutation images of the same field differ by conjugation. -/
theorem exists_map_conj_eq_of_mem_withGaloisGroup {Γ Γ' : Subgroup (Perm (Fin n))}
    {c : FiniteExtensionClass ℚ} (h : c ∈ withGaloisGroup Γ) (h' : c ∈ withGaloisGroup Γ') :
    ∃ τ : Perm (Fin n), Γ.map (MulAut.conj τ) = Γ' := by
  induction c using FiniteExtensionClass.induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    obtain ⟨i, rfl⟩ := (mk_mem_withGaloisGroup_iff Γ K).mp h
    obtain ⟨j, rfl⟩ := (mk_mem_withGaloisGroup_iff Γ' K).mp h'
    exact ⟨i.symm.trans j, map_permutationRepresentation_range_conj i j⟩

/-- Non-conjugate permutation groups select disjoint sets of fields. -/
theorem disjoint_withGaloisGroup {Γ Γ' : Subgroup (Perm (Fin n))}
    (h : ¬ ∃ τ : Perm (Fin n), Γ.map (MulAut.conj τ) = Γ') :
    Disjoint (withGaloisGroup Γ) (withGaloisGroup Γ') :=
  Set.disjoint_left.mpr fun _ hc hc' ↦ h (exists_map_conj_eq_of_mem_withGaloisGroup hc hc')

/-- The size of the permutation domain fixes the degree of every selected class. -/
theorem finrank_eq_of_mem_withGaloisGroup {c : FiniteExtensionClass ℚ}
    (h : c ∈ withGaloisGroup Γ) : c.finrank = n := by
  induction c using FiniteExtensionClass.induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    obtain ⟨i, _⟩ := (mk_mem_withGaloisGroup_iff Γ K).mp h
    rw [FiniteExtensionClass.finrank_mk, ← AlgHom.card ℚ K (AlgebraicClosure ℚ),
      Fintype.card_congr i, Fintype.card_fin]

/-- A permutation group occurring as a Galois image of a field is transitive. -/
theorem isPretransitive_of_mem_withGaloisGroup {c : FiniteExtensionClass ℚ}
    (h : c ∈ withGaloisGroup Γ) : IsPretransitive Γ (Fin n) := by
  induction c using FiniteExtensionClass.induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    obtain ⟨i, rfl⟩ := (mk_mem_withGaloisGroup_iff Γ K).mp h
    rw [isPretransitive_range_permutationRepresentation_iff]
    infer_instance

variable {K : Type*} [Field K] [NumberField K]

/-- The Galois restriction can equally be tested on the roots of the minimal polynomial
of a power basis generator in its splitting field, in every degree. -/
theorem mk_mem_withGaloisGroup_iff_roots (pb : PowerBasis ℚ K) :
    letI : Fact (((minpoly ℚ pb.gen).map
      (algebraMap ℚ (minpoly ℚ pb.gen).SplittingField)).Splits) := ⟨SplittingField.splits _⟩
    FiniteExtensionClass.mk ℚ K ∈ withGaloisGroup Γ ↔
      ∃ i : (minpoly ℚ pb.gen).rootSet (minpoly ℚ pb.gen).SplittingField ≃ Fin n,
        (Gal.galActionHom (minpoly ℚ pb.gen) _).range.map i.permCongrHom.toMonoidHom = Γ := by
  let p := minpoly ℚ pb.gen
  let E := AlgebraicClosure ℚ
  have : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have : Fact ((p.map (algebraMap ℚ E)).Splits) := ⟨IsAlgClosed.splits _⟩
  simp only [mk_mem_withGaloisGroup_iff, range_permutationRepresentation]
  rw [← Gal.map_range_galActionHom p E p.SplittingField,
    ← Equiv.exists_map_permCongrHom_eq_iff, ← pb.map_range_toPermHom_liftEquiv E,
    ← Equiv.exists_map_permCongrHom_eq_iff]

/-- A reference subgroup selects precisely the fields whose primitive polynomial
has its transitive-group label. This works for every available label. -/
theorem mk_mem_withGaloisGroup_referenceSubgroup_iff (j : TransitiveGroupIndex n)
    {α : K} (hα : ℚ⟮α⟯ = ⊤) :
    FiniteExtensionClass.mk ℚ K ∈ withGaloisGroup (referenceSubgroup n j) ↔
      HasGaloisLabel (minpoly ℚ α) j := by
  let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hα
  rw [← PowerBasis.ofAdjoinSimpleEqTop_gen (IsIntegral.of_finite ℚ α) hα,
    mk_mem_withGaloisGroup_iff_roots _ pb]
  constructor
  · rintro ⟨i, hi⟩
    exact HasGaloisLabel.mk (Irreducible.separable (minpoly.irreducible pb.isIntegral_gen))
      i (hi.symm ▸ transitiveGroupLabel_referenceSubgroup n j)
  · intro h
    let i := Fintype.equivFinOfCardEq
      ((card_rootSet_eq_natDegree h.separable (SplittingField.splits _)).trans h.natDegree_eq)
    obtain ⟨τ, hτ⟩ := (h.transitiveGroupLabel i).exists_map_permCongrHom_eq
    refine ⟨i.trans τ, ?_⟩
    simpa only [Subgroup.map_map, MulEquiv.toMonoidHom_eq_coe, ← MulEquiv.toMonoidHom_trans,
      Equiv.permCongrHom_trans] using hτ

end Galois

section Local

variable {V : Type*} (F : V → Type*) [∀ v, CommSemiring (F v)] [∀ v, Algebra ℚ (F v)]
  {I : V → Type*} (B : (v : V) → I v → Type*) [∀ v i, Semiring (B v i)]
  [∀ v i, Algebra (F v) (B v i)]

private theorem localSpecification_congr {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra ℚ L] (e : K ≃ₐ[ℚ] L) :
    (∀ v, ∃ i, Nonempty (F v ⊗[ℚ] K ≃ₐ[F v] B v i)) ↔
      ∀ v, ∃ i, Nonempty (F v ⊗[ℚ] L ≃ₐ[F v] B v i) := by
  refine forall_congr' fun v ↦ exists_congr fun i ↦ ?_
  exact e.nonempty_baseChange_algEquiv_iff

/-- Classes satisfying every local specification. At place `v`, take `F v` to be the
completion of the rationals and let `B v i` run over representatives of the allowed étale
algebras. Repetitions do not affect the condition. -/
def localSpecification : Set (FiniteExtensionClass ℚ) :=
  {c | c.lift (fun K _ _ _ ↦ ∀ v, ∃ i, Nonempty (F v ⊗[ℚ] K ≃ₐ[F v] B v i))
    fun _ _ _ _ _ _ _ _ e ↦ propext (localSpecification_congr F B e)}

/-- Test a local specification by scalar extension of any representative. -/
@[simp]
theorem mk_mem_localSpecification_iff (K : Type*) [Field K] [NumberField K] :
    FiniteExtensionClass.mk ℚ K ∈ localSpecification F B ↔
      ∀ v, ∃ i, Nonempty (F v ⊗[ℚ] K ≃ₐ[F v] B v i) := by
  obtain ⟨L, _, _, _, hL⟩ := FiniteExtensionClass.exists_mk (FiniteExtensionClass.mk ℚ K)
  obtain ⟨e⟩ := (FiniteExtensionClass.mk_eq_mk_iff K L).mp hL
  rw [hL, localSpecification, Set.mem_ofPred_eq, FiniteExtensionClass.lift_mk]
  exact localSpecification_congr F B e.symm

variable {B} {J : V → Type*} {B' : (v : V) → J v → Type*} [∀ v j, Semiring (B' v j)]
  [∀ v j, Algebra (F v) (B' v j)]

/-- Enlarging the allowed isomorphism classes at each place weakens the specification. -/
theorem localSpecification_mono
    (h : ∀ v i, ∃ j, Nonempty (B v i ≃ₐ[F v] B' v j)) :
    localSpecification F B ⊆ localSpecification F B' := by
  intro c hc
  induction c using FiniteExtensionClass.induction_on_intermediateField with
  | h K =>
    have := NumberField.of_module_finite ℚ K
    rw [mk_mem_localSpecification_iff] at hc ⊢
    intro v
    obtain ⟨i, ⟨e⟩⟩ := hc v
    obtain ⟨j, ⟨e'⟩⟩ := h v i
    exact ⟨j, ⟨e.trans e'⟩⟩

/-- Two families of representatives giving the same isomorphism classes at every place
define the same local specification. -/
theorem localSpecification_eq_of_isomorphic
    (h : ∀ v i, ∃ j, Nonempty (B v i ≃ₐ[F v] B' v j))
    (h' : ∀ v j, ∃ i, Nonempty (B' v j ≃ₐ[F v] B v i)) :
    localSpecification F B = localSpecification F B' :=
  Set.Subset.antisymm (localSpecification_mono F h) (localSpecification_mono F h')

end Local

end TauCeti.NumberFieldFamily
