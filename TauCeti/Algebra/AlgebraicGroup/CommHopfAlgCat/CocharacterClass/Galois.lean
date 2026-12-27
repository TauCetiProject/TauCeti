/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocharacterClass.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.AlgEquiv
public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
import TauCeti.FieldTheory.Galois.OpenSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Galois action and fields of definition of cocharacter conjugacy classes

Automorphisms of the scalar ring act on cocharacters of a base-changed affine group and
preserve conjugacy. Over the algebraic closure this gives an action of the absolute Galois group on
cocharacter classes. For a group over `ℚ`, the action of `Gal(ℂ/ℚ)` on classes over `ℂ` gives the
stabilizer defining the reflex field `TauCeti.Shimura.PureDatum.reflexField` of a Shimura datum. An
automorphism fixing the coefficients of a cocharacter fixes the cocharacter; in particular,
automorphisms fix every cocharacter of a split group of multiplicative type.

The field of definition is the fixed field of the class stabilizer. For a finite-type group over
an integral extension, the stabilizer is open in the Krull topology. Over any extension, a class
with open stabilizer has that stabilizer as the fixing subgroup of its field of definition. The
field of definition of a class with open stabilizer has finite degree over the base when the base
is the fixed field of the automorphism group. This covers finite-type groups over a Galois
extension, and algebraically closed, possibly transcendental extensions of a perfect field, such as
`ℂ / ℚ`. A group homomorphism over the base can only shrink the field of definition.

See J. S. Milne, *Introduction to Shimura varieties*, §12.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.CocharacterClass

universe u

section Scalar

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {H G : CommHopfAlgCat.{u} k}

local notation "L" => CommHopfAlgCat.of K (LaurentPolynomial K)

/-- Transport a cocharacter of a base-changed group by a base-ring automorphism of the
scalar ring. The coordinate of the multiplicative group is fixed under this transport. -/
noncomputable def scalarConjCocharacter (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    baseChange (K := K) H ⟶ L :=
  CommHopfAlgCat.ofHom (μ.hom.scalarConjCocharacter σ)

/-- The bialgebra homomorphism underlying the transported cocharacter is the transport of the
underlying bialgebra homomorphism, so the lemmas on `BialgHom.scalarConjCocharacter` apply to it. -/
@[simp]
theorem scalarConjCocharacter_hom (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    (scalarConjCocharacter σ μ).hom = μ.hom.scalarConjCocharacter σ := by
  rw [scalarConjCocharacter, CommHopfAlgCat.hom_ofHom]

/-- The identity automorphism fixes a cocharacter. -/
@[simp]
theorem scalarConjCocharacter_one (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter 1 μ = μ :=
  CommHopfAlgCat.hom_ext <| by
    rw [scalarConjCocharacter_hom, BialgHom.scalarConjCocharacter_one]

/-- Transport by a product of automorphisms is successive transport. -/
theorem scalarConjCocharacter_mul (σ τ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter (σ * τ) μ = scalarConjCocharacter σ (scalarConjCocharacter τ μ) :=
  CommHopfAlgCat.hom_ext <| by
    simp only [scalarConjCocharacter_hom, BialgHom.scalarConjCocharacter_mul]

/-- The transport of the cocharacter `Ad(g) ∘ μ` is `Ad(σ g) ∘ σ(μ)`. -/
theorem scalarConjCocharacter_innerConjugation (σ : K ≃ₐ[k] K)
    (g : HopfAlgebra.points (H := baseChange (K := K) H) (CommAlgCat.of K K))
    (μ : baseChange (K := K) H ⟶ L) :
    scalarConjCocharacter σ (((baseChange (K := K) H).innerConjugationIso g).hom ≫ μ) =
      ((baseChange (K := K) H).innerConjugationIso
          ((SemilinearAut.standard H σ).toPointsAut g)).hom ≫
        scalarConjCocharacter σ μ := by
  have h := scalarConj_innerConjugation (H := H) (G := H) σ g
    (CommHopfAlgCat.ofHom (BialgHom.id K _))
  simp only [CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom,
    AlgEquiv.scalarConj_bialgHom_id, BialgHom.id_comp] at h
  apply CommHopfAlgCat.hom_ext
  simp only [scalarConjCocharacter_hom, CommHopfAlgCat.hom_comp,
    BialgHom.scalarConjCocharacter_comp, h]

private noncomputable def scalarConjClass (σ : K ≃ₐ[k] K) :
    CocharacterClass (baseChange (K := K) H) → CocharacterClass (baseChange (K := K) H) :=
  Quotient.lift (fun μ ↦ ofHom (scalarConjCocharacter σ μ)) (by
    intro μ ν h
    have hμν : ofHom μ = ofHom ν := by simpa only [ofHom_eq_mk] using Quotient.sound h
    obtain ⟨g, hg⟩ := ofHom_eq_ofHom_iff.mp hμν
    rw [← hg, CommHopfAlgCat.smul_hom_def, scalarConjCocharacter_innerConjugation,
      ofHom_innerConjugation])

private theorem scalarConjClass_ofHom (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    scalarConjClass σ (ofHom μ) = ofHom (scalarConjCocharacter σ μ) := by
  rw [ofHom_eq_mk μ, scalarConjClass, Quotient.lift_mk]

private theorem scalarConjClass_one (X : CocharacterClass (baseChange (K := K) H)) :
    scalarConjClass 1 X = X :=
  CocharacterClass.induction_on X fun μ ↦ by
    rw [scalarConjClass_ofHom, scalarConjCocharacter_one]

private theorem scalarConjClass_mul (σ τ : K ≃ₐ[k] K)
    (X : CocharacterClass (baseChange (K := K) H)) :
    scalarConjClass (σ * τ) X = scalarConjClass σ (scalarConjClass τ X) :=
  CocharacterClass.induction_on X fun μ ↦ by
    simp only [scalarConjClass_ofHom, scalarConjCocharacter_mul]

/-- Scalar-ring automorphisms act on classes by transporting their cocharacters. -/
@[no_expose] noncomputable instance instMulActionScalarAut : MulAction (K ≃ₐ[k] K)
    (CocharacterClass (baseChange (K := K) H)) where
  smul := scalarConjClass
  one_smul := scalarConjClass_one
  mul_smul := scalarConjClass_mul

/-- The action on a class represented by a cocharacter is represented by its scalar conjugate. -/
@[simp]
theorem smul_ofHom (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) :
    σ • ofHom μ = ofHom (scalarConjCocharacter σ μ) :=
  scalarConjClass_ofHom σ μ

/-- An automorphism fixes a cocharacter `μ` if it fixes the coefficients of the Laurent polynomials
`μ (1 ⊗ h)`, for `h` in a generating set of the coordinate algebra. -/
theorem scalarConjCocharacter_eq_self_of_forall_coeff_eq {σ : K ≃ₐ[k] K} {s : Set H}
    (hs : Algebra.adjoin k s = ⊤) {μ : baseChange (K := K) H ⟶ L}
    (hμ : ∀ h ∈ s, ∀ n, σ ((μ.hom (1 ⊗ₜ h)).coeff n) = (μ.hom (1 ⊗ₜ h)).coeff n) :
    scalarConjCocharacter σ μ = μ := by
  apply CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply (AlgHom.liftEquiv k K H _).symm.injective
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro h hh
  simp only [AlgHom.liftEquiv_symm_apply, BialgHom.coe_toAlgHom]
  rw [scalarConjCocharacter_hom, BialgHom.scalarConjCocharacter_one_tmul]
  ext n
  rw [AddMonoidAlgebra.coeff_mapRingEquiv]
  exact hμ h hh n

/-- Automorphisms fix the trivial cocharacter. -/
-- Match the trivial homomorphism before `ofHom_comp` expands it into two arrows.
@[simp↓]
theorem scalarConjCocharacter_unit_comp_counit (σ : K ≃ₐ[k] K) :
    scalarConjCocharacter σ (CommHopfAlgCat.ofHom ((_root_.Bialgebra.unitBialgHom K _).comp
        (_root_.Bialgebra.counitBialgHom K (baseChange (K := K) H))) : baseChange (K := K) H ⟶ L) =
      CommHopfAlgCat.ofHom ((_root_.Bialgebra.unitBialgHom K _).comp
        (_root_.Bialgebra.counitBialgHom K (baseChange (K := K) H))) := by
  refine scalarConjCocharacter_eq_self_of_forall_coeff_eq (Algebra.adjoin_univ k H) fun h _ n ↦ ?_
  have hC : (_root_.Bialgebra.unitBialgHom K (LaurentPolynomial K))
      (_root_.Bialgebra.counitBialgHom K (baseChange (K := K) H) (1 ⊗ₜ h)) =
        LaurentPolynomial.C (algebraMap k K (Coalgebra.counit h)) := by
    rw [_root_.Bialgebra.counitBialgHom_apply, TensorProduct.counit_tmul,
      CommSemiring.counit_apply, ← Algebra.algebraMap_eq_smul_one]
    exact LaurentPolynomial.algebraMap_apply _
  rw [CommHopfAlgCat.hom_ofHom, BialgHom.comp_apply, hC, LaurentPolynomial.C_apply]
  split_ifs <;> simp

/-- **Automorphisms fix the cocharacters of a split group of multiplicative type**, such as a split
torus: a cocharacter over an extension `K` with connected spectrum sends each character defined over
`k` to a power of the coordinate, whose coefficients are `0` and `1`. -/
theorem scalarConjCocharacter_eq_self_of_span_groupLike [ConnectedSpace (PrimeSpectrum K)]
    (hH : Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤)
    (σ : K ≃ₐ[k] K) (μ : baseChange (K := K) H ⟶ L) : scalarConjCocharacter σ μ = μ := by
  refine scalarConjCocharacter_eq_self_of_forall_coeff_eq
    (TauCeti.Algebra.adjoin_eq_top_of_span_eq_top hH) ?_
  rintro _ ⟨g, rfl⟩ n
  obtain ⟨m, hm, -⟩ := (AddMonoidAlgebra.isGroupLikeElem_iff_eq_single _).mp
    ((groupLikeBaseChange (K := K) g).isGroupLikeElem_val.map μ.hom)
  rw [val_groupLikeBaseChange] at hm
  rw [hm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

/-- Automorphisms fix the cocharacter classes of a split group of multiplicative type. -/
theorem smul_eq_self_of_span_groupLike [ConnectedSpace (PrimeSpectrum K)]
    (hH : Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤)
    (σ : K ≃ₐ[k] K) (X : CocharacterClass (baseChange (K := K) H)) : σ • X = X :=
  CocharacterClass.induction_on X fun μ ↦ by
    rw [smul_ofHom, scalarConjCocharacter_eq_self_of_span_groupLike hH]

/-- The class map induced by a group homomorphism over the base ring commutes with
transport by scalar automorphisms. -/
theorem map_baseChangeMap_smul (σ : K ≃ₐ[k] K) (f : G ⟶ H)
    (X : CocharacterClass (baseChange (K := K) H)) :
    map (baseChangeMap (K := K) f) (σ • X) = σ • map (baseChangeMap (K := K) f) X := by
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  simp only [smul_ofHom, map_ofHom]
  congr 1
  apply CommHopfAlgCat.hom_ext
  simp only [scalarConjCocharacter_hom, CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_comp,
    BialgHom.scalarConjCocharacter_comp]
  rw [BialgHom.scalarConj_baseChange]

end Scalar

/-- The absolute Galois group acts on cocharacter classes of the group over the algebraic
closure. -/
noncomputable instance instMulActionAbsoluteGaloisGroup {k : Type u} [Field k]
    {H : CommHopfAlgCat.{u} k} :
    MulAction (Field.absoluteGaloisGroup k) (CocharacterClass
      (baseChange (K := AlgebraicClosure k) H)) :=
  MulAction.compHom _ (Field.absoluteGaloisGroup.toAlgEquiv.toMonoidHom)

/-- The absolute Galois action is scalar conjugation by the corresponding automorphism. -/
theorem absoluteGaloisGroup_smul_def {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    (σ : Field.absoluteGaloisGroup k) (X : CocharacterClass
      (baseChange (K := AlgebraicClosure k) H)) :
    σ • X = Field.absoluteGaloisGroup.toAlgEquiv σ • X :=
  (rfl)


section FieldOfDefinition

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {H G : CommHopfAlgCat.{u} k}

/-- **A cocharacter defined over an intermediate field represents a class preserved by the
automorphisms fixing that field.** The cocharacter `μ` is defined over `F` when the Laurent
polynomials `μ (1 ⊗ h)` have coefficients in `F`, which only has to be checked for `h` in a
generating set of the coordinate algebra. -/
theorem fixingSubgroup_le_stabilizer_ofHom {F : IntermediateField k K} {s : Set H}
    (hs : Algebra.adjoin k s = ⊤)
    {μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)}
    (hμ : ∀ h ∈ s, ∀ n, (μ.hom (1 ⊗ₜ h)).coeff n ∈ F) :
    F.fixingSubgroup ≤ MulAction.stabilizer Gal(K/k) (ofHom μ) := by
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff, smul_ofHom,
    scalarConjCocharacter_eq_self_of_forall_coeff_eq hs fun h hh n ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ (hμ h hh n)]

/-- **A cocharacter with integral coefficients is defined over a finite extension**, for a group of
finite type: on some generating set of the coordinate algebra, the Laurent polynomials `μ (1 ⊗ h)`
have coefficients in one finite subextension. The extension `K` may be transcendental over `k`, as
`ℂ` over `ℚ` is. -/
theorem exists_finiteDimensional_forall_coeff_mem [Algebra.FiniteType k H]
    {μ : baseChange (K := K) H ⟶ CommHopfAlgCat.of K (LaurentPolynomial K)}
    (hμ : ∀ (h : H) n, IsIntegral k ((μ.hom (1 ⊗ₜ h)).coeff n)) :
    ∃ (F : IntermediateField k K) (s : Set H), FiniteDimensional k F ∧ Algebra.adjoin k s = ⊤ ∧
      ∀ h ∈ s, ∀ n, (μ.hom (1 ⊗ₜ h)).coeff n ∈ F := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let S : Finset K := s.biUnion fun h ↦ (μ.hom (1 ⊗ₜ h)).coeff.frange
  have hS : ∀ x ∈ S, IsIntegral k x := fun x hx ↦ by
    obtain ⟨h, -, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨n, rfl⟩ := (Finsupp.mem_frange.mp hx).2
    exact hμ h n
  refine ⟨IntermediateField.adjoin k (S : Set K), s,
    IntermediateField.finiteDimensional_adjoin hS, hs, fun h hh n ↦ ?_⟩
  by_cases hn : (μ.hom (1 ⊗ₜ h)).coeff n = 0
  · exact hn ▸ zero_mem _
  · exact IntermediateField.subset_adjoin _ _ (Finset.mem_biUnion.mpr
      ⟨h, hh, Finsupp.mem_frange.mpr ⟨hn, n, rfl⟩⟩)

/-- Over an integral field extension, the stabilizer of a cocharacter class of a finite-type
group is open in the Krull topology. -/
theorem isOpen_stabilizer [Algebra.IsIntegral k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k)) := by
  refine CocharacterClass.induction_on X fun μ ↦ ?_
  obtain ⟨F, s, _, hs, hF⟩ := exists_finiteDimensional_forall_coeff_mem (μ := μ)
    fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  exact Subgroup.isOpen_mono (fixingSubgroup_le_stabilizer_ofHom hs hF) F.fixingSubgroup_isOpen

/-- The field of definition of a cocharacter class after base change is the fixed field of its
stabilizer in the automorphism group of the extension. -/
noncomputable def fieldOfDefinition (X : CocharacterClass (baseChange (K := K) H)) :
    IntermediateField k K :=
  IntermediateField.fixedField (MulAction.stabilizer Gal(K/k) X)

/-- The field of definition is the fixed field of the class stabilizer. -/
theorem fieldOfDefinition_eq_fixedField (X : CocharacterClass (baseChange (K := K) H)) :
    X.fieldOfDefinition = IntermediateField.fixedField (MulAction.stabilizer Gal(K/k) X) :=
  (rfl)

/-- An element lies in the field of definition exactly when every automorphism preserving the
class fixes it. -/
@[simp]
theorem mem_fieldOfDefinition_iff (X : CocharacterClass (baseChange (K := K) H)) (x : K) :
    x ∈ X.fieldOfDefinition ↔ ∀ σ ∈ MulAction.stabilizer Gal(K/k) X, σ x = x := by
  rw [fieldOfDefinition_eq_fixedField, IntermediateField.mem_fixedField_iff]

/-- Over any extension, if the class stabilizer is open then the automorphisms fixing the field of
definition are exactly those preserving the class. -/
theorem fixingSubgroup_fieldOfDefinition_of_isOpen {X : CocharacterClass (baseChange (K := K) H)}
    (hX : IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k))) :
    X.fieldOfDefinition.fixingSubgroup = MulAction.stabilizer Gal(K/k) X := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.fixingSubgroup_fixedField_of_isOpen hX

/-- Over an integral extension, the automorphisms fixing the field of definition of a cocharacter
class of a finite-type group are exactly those preserving the class. -/
@[simp]
theorem fixingSubgroup_fieldOfDefinition [Algebra.IsIntegral k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    X.fieldOfDefinition.fixingSubgroup = MulAction.stabilizer Gal(K/k) X :=
  fixingSubgroup_fieldOfDefinition_of_isOpen (isOpen_stabilizer X)

/-- If `k` is the fixed field of `Gal(K/k)`, the field of definition of a cocharacter class with
open stabilizer has finite degree over `k`. The hypothesis on `k` holds if `K / k` is Galois, and
also if `k` is perfect and `K` is algebraically closed, possibly transcendental over `k`. -/
theorem finiteDimensional_fieldOfDefinition_of_isOpen [IsGaloisGroup Gal(K/k) k K]
    {X : CocharacterClass (baseChange (K := K) H)}
    (hX : IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k))) :
    FiniteDimensional k X.fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.finiteDimensional_fixedField_of_isOpen hX

/-- Over a Galois extension, the field of definition of a cocharacter class of a finite-type
group has finite degree over the base. -/
instance instFiniteDimensionalFieldOfDefinition [IsGalois k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) :
    FiniteDimensional k X.fieldOfDefinition :=
  finiteDimensional_fieldOfDefinition_of_isOpen (isOpen_stabilizer X)

/-- An intermediate field `F` that is the fixed field of `Gal(K/F)` contains the field of definition
of a class with open stabilizer exactly when its fixing subgroup preserves the class. The
hypothesis on `F` holds if `F` is perfect and `K` is algebraically closed, possibly transcendental
over `F`. -/
theorem fieldOfDefinition_le_iff_of_isOpen
    {X : CocharacterClass (baseChange (K := K) H)}
    (hX : IsOpen (MulAction.stabilizer Gal(K/k) X : Set Gal(K/k)))
    {F : IntermediateField k K} [IsGaloisGroup Gal(K/F) F K] :
    X.fieldOfDefinition ≤ F ↔ F.fixingSubgroup ≤ MulAction.stabilizer Gal(K/k) X := by
  rw [fieldOfDefinition_eq_fixedField]
  exact IntermediateField.fixedField_le_iff_fixingSubgroup_le_of_isOpen hX

/-- Over an integral extension, an intermediate field `F` that is the fixed field of `Gal(K/F)`
contains the field of definition of a cocharacter class of a finite-type group exactly when its
fixing subgroup preserves the class. The hypothesis on `F` holds if `K / k` is Galois. -/
theorem fieldOfDefinition_le_iff [Algebra.IsIntegral k K] [Algebra.FiniteType k H]
    (X : CocharacterClass (baseChange (K := K) H)) {F : IntermediateField k K}
    [IsGaloisGroup Gal(K/F) F K] :
    X.fieldOfDefinition ≤ F ↔ F.fixingSubgroup ≤ MulAction.stabilizer Gal(K/k) X :=
  fieldOfDefinition_le_iff_of_isOpen (isOpen_stabilizer X)

/-- A group homomorphism can only shrink the field of definition of a cocharacter class. -/
theorem fieldOfDefinition_map_baseChangeMap_le (f : G ⟶ H)
    (X : CocharacterClass (baseChange (K := K) H)) :
    (map (baseChangeMap (K := K) f) X).fieldOfDefinition ≤ X.fieldOfDefinition := by
  rw [fieldOfDefinition_eq_fixedField, fieldOfDefinition_eq_fixedField]
  apply IntermediateField.fixedField_le
  intro σ hσ
  rw [MulAction.mem_stabilizer_iff] at hσ ⊢
  rw [← map_baseChangeMap_smul, hσ]

end FieldOfDefinition

end TauCeti.CocharacterClass
