/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.MixedCone
public import TauCeti.AlgebraicTopology.DoldKan.Normalized
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv

/-!
# The normalized mixed complex of a cyclic object

Let `X` be a cyclic object of an abelian category. Its mixed complex has the alternating face map
complex `(X, b)` as underlying complex, with Connes' operator `B = (1 - T) s N`. The operator `B`
maps degenerate chains to degenerate chains, so it descends to the quotient of `(X, b)` by the
degenerate chains. In an abelian category this quotient is Mathlib's normalized Moore complex
`N[X]`, the subcomplex on which all but one of the faces vanish: the projection `K[X] ⟶ N[X]` is a
split epimorphism, and a morphism out of a term of `K[X]` factors through it exactly when it
vanishes on the degeneracies. This file equips `N[X]` with the operator `B` of the quotient. On the
subobject `N[X]` of `K[X]` it is not the restriction of `B`, but the restriction followed by the
projection.

The rotations do not preserve degenerate chains: for the cyclic bar construction of an algebra, a
rotation may move a unit to the position `0`. The composite `s N` does, as `s` moves the entries to
positive positions. Moreover `T s` has degenerate values, so on the normalized complex
`B = s N`.

## Main definitions

* `TauCeti.CyclicObject.normalizedMixedComplex`: the normalized mixed complex.
* `TauCeti.CyclicObject.normalizedMixedComplexXIso`: its terms are those of the normalized Moore
  complex.
* `TauCeti.CyclicObject.normalizedMixedComplexπ`: the projection of the mixed complex onto it.
* `TauCeti.CyclicObject.normalizedMixedComplexDesc`: a morphism of mixed complexes which vanishes on
  the degeneracies factors through the projection.
* `TauCeti.CyclicObject.normalizedMixedComplexFunctor`: functoriality.

## Main results

* `TauCeti.CyclicObject.degeneraciesVanish_cyclicNorm_extraDegeneracy_one_sub_cyclicOperator_comp`:
  `B` descends to the quotient by the degenerate chains.
* `TauCeti.CyclicObject.normalizedMixedComplex_d`, `TauCeti.CyclicObject.normalizedMixedComplex_B`:
  the differential of the normalized mixed complex is that of the normalized Moore complex, and its
  operator `B` is `s N`.
* `TauCeti.CyclicObject.quasiIso_normalizedMixedComplexπ`: the projection is a quasi-isomorphism.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §§2.1.7-2.1.9.
-/

public section

open CategoryTheory Limits Simplicial HomologicalComplex AlgebraicTopology AlgebraicTopology.DoldKan
open ComplexShape (embeddingDownNatDownInt_f)

namespace TauCeti.CyclicObject

local notation "e" => ComplexShape.embeddingDownNatDownInt

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] (X : CyclicObject C) {n : ℕ} {T : C}

/-- A morphism which vanishes on the degeneracies and on the extra degeneracy still does so after a
power of the signed cyclic operator. -/
private lemma cyclicOperator_pow_comp_eq_zero {f : X.toSimplicial _⦋n + 1⦌ ⟶ T}
    (hσ : ∀ i, X.toSimplicial.σ i ≫ f = 0) (hs : X.extraDegeneracy n ≫ f = 0) (k : ℕ) :
    (∀ i, X.toSimplicial.σ i ≫ (X.toPrecyclic.cyclicOperator (n + 1) ^ k).asHom ≫ f = 0) ∧
      X.extraDegeneracy n ≫ (X.toPrecyclic.cyclicOperator (n + 1) ^ k).asHom ≫ f = 0 := by
  induction k with
  | zero => simpa using ⟨hσ, hs⟩
  | succ k ih =>
    obtain ⟨hσ', hs'⟩ := ih
    simp only [pow_succ, End.mul_asHom, PrecyclicObject.cyclicOperator_asHom, toPrecyclic_t,
      Category.assoc, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    refine ⟨fun i ↦ smul_eq_zero_of_right _ ?_, smul_eq_zero_of_right _ ?_⟩
    · induction i using Fin.lastCases with
      | last => rw [← Category.assoc, ← extraDegeneracy_def, hs']
      | cast i =>
        cases n with
        | zero => exact i.elim0
        | succ n => rw [← reassoc_of% (X.t_comp_σ_succ i), hσ', comp_zero]
    · rw [X.extraDegeneracy_comp_t_assoc, hσ', comp_zero]

/-- On morphisms which vanish on the degeneracies, the rotation of the extra degeneracy vanishes. -/
private lemma extraDegeneracy_comp_one_sub_cyclicOperator_comp
    {f : X.toSimplicial _⦋n + 1⦌ ⟶ T} (hf : DegeneraciesVanish (X := X.toSimplicial) f) :
    X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫ f =
      X.extraDegeneracy n ≫ f := by
  have h : X.extraDegeneracy n ≫ (X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫ f = 0 := by
    rw [PrecyclicObject.cyclicOperator_asHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      toPrecyclic_t, X.extraDegeneracy_comp_t_assoc, hf.σ_comp, comp_zero, smul_zero]
  rw [End.sub_asHom, End.one_asHom, Preadditive.sub_comp, Preadditive.comp_sub, h, sub_zero,
    Category.id_comp]

/-- **Connes' operator descends to the normalized quotient.** If a morphism `f` vanishes on the
degeneracies, then so does its composite with `B = (1 - T) s N`. -/
lemma degeneraciesVanish_cyclicNorm_extraDegeneracy_one_sub_cyclicOperator_comp
    {f : X.toSimplicial _⦋n + 1⦌ ⟶ T}
    (hf : DegeneraciesVanish (X := X.toSimplicial) f) :
    DegeneraciesVanish (X := X.toSimplicial) ((X.toPrecyclic.cyclicNorm n).asHom ≫
      X.extraDegeneracy n ≫ (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom ≫ f) := by
  rw [X.extraDegeneracy_comp_one_sub_cyclicOperator_comp hf]
  cases n with
  | zero => simp
  | succ n =>
    refine (degeneraciesVanish_succ_iff _).2 fun i ↦ ?_
    rw [PrecyclicObject.cyclicNorm_def, End.sum_asHom, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun k _ ↦
      (X.cyclicOperator_pow_comp_eq_zero (f := X.extraDegeneracy (n + 1) ≫ f)
        (fun i ↦ by rw [X.σ_comp_extraDegeneracy_assoc, hf.σ_comp, comp_zero])
        (by rw [X.extraDegeneracy_comp_extraDegeneracy_assoc, hf.σ_comp, comp_zero]) k).1 i

end Preadditive

section Abelian

variable {A : Type*} [Category* A] [Abelian A] (X : CyclicObject A)

/-- The normalized Moore complex `N[X]` as a retract of the Hochschild complex `(X, b)`: the
inclusion is that of the subcomplex on which all but one of the faces vanish, and the projection is
the quotient by the degenerate chains. -/
noncomputable def normalizedRetract :
    Retract ((normalizedMooreComplex A).obj X.toSimplicial) X.toPrecyclic.hochschildComplex :=
  (normalizedMooreComplexRetract X.toSimplicial).trans (.ofIso X.hochschildComplexIso.symm)

/-- In every degree, the inclusion of `normalizedRetract` is that of the normalized Moore
complex. -/
lemma normalizedRetract_i_f (n : ℕ) : X.normalizedRetract.i.f n =
    (normalizedMooreComplexRetract X.toSimplicial).i.f n := by
  simp only [normalizedRetract, Retract.trans_i, Retract.ofIso, Iso.symm_hom, comp_f,
    hochschildComplexIso_inv_f]
  -- The term of degree `n` of the Hochschild complex is `X.toSimplicial _⦋n⦌` by definition.
  exact Category.comp_id _

/-- In every degree, the projection of `normalizedRetract` is that onto the normalized Moore
complex. -/
lemma normalizedRetract_r_f (n : ℕ) : X.normalizedRetract.r.f n =
    (normalizedMooreComplexRetract X.toSimplicial).r.f n := by
  simp only [normalizedRetract, Retract.trans_r, Retract.ofIso, Iso.symm_inv, comp_f,
    hochschildComplexIso_hom_f]
  -- as above
  exact Category.id_comp _

-- The inclusion and the projection of the extended retract are the extensions of those of
-- `normalizedRetract` by definition.
private lemma map_normalizedRetract_r_f (n : ℕ) :
    (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).r.f n =
      (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫
        X.normalizedRetract.r.f n ≫ (((normalizedMooreComplex A).obj X.toSimplicial).extendXIso e
          (embeddingDownNatDownInt_f n)).inv :=
  extendMap_f _ e _

private lemma map_normalizedRetract_i_f (n : ℕ) :
    (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).i.f n =
      (((normalizedMooreComplex A).obj X.toSimplicial).extendXIso e
        (embeddingDownNatDownInt_f n)).hom ≫ X.normalizedRetract.i.f n ≫
          (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv :=
  extendMap_f _ e _

/-- A morphism out of a term of the mixed complex which vanishes on the degeneracies factors through
the projection of the extended retract. -/
private lemma map_normalizedRetract_r_f_i_f_comp {n : ℕ} {T : A}
    (g : X.mixedComplex.complex.X n ⟶ T)
    (hg : DegeneraciesVanish (X := X.toSimplicial)
      ((X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv ≫ g)) :
    (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).r.f n ≫
      (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).i.f n ≫ g = g := by
  have h := (normalizedMooreComplexRetract_r_f_i_f_comp_eq_self_iff _).2 hg
  rw [← normalizedRetract_r_f, ← normalizedRetract_i_f] at h
  rw [map_normalizedRetract_r_f, map_normalizedRetract_i_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h, Iso.hom_inv_id_assoc]

private lemma extendMap_normalizedRetract_comp_B (i j : ℤ) :
    (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).r.f i ≫
        (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).i.f i ≫
          X.mixedComplex.B i j ≫
            (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).r.f j =
      X.mixedComplex.B i j ≫
        (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).r.f j := by
  by_cases hij : i + 1 = j
  · obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
    · obtain rfl : j = (n + 1 : ℕ) := hij.symm
      refine X.map_normalizedRetract_r_f_i_f_comp _ ?_
      have h := (X.degeneraciesVanish_cyclicNorm_extraDegeneracy_one_sub_cyclicOperator_comp
        (degeneraciesVanish_normalizedMooreComplexRetract_r_f X.toSimplicial (n + 1))).comp
          (((normalizedMooreComplex A).obj X.toSimplicial).extendXIso e
            (embeddingDownNatDownInt_f (n + 1))).inv
      rw [← normalizedRetract_r_f] at h
      rw [mixedComplex_B, map_normalizedRetract_r_f]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h
    · exact (X.isZero_mixedComplex_X_of_neg hi).eq_of_src _ _
  · rw [X.mixedComplex.shape_B i j hij, zero_comp, comp_zero, comp_zero]

/-- **The normalized mixed complex** of a cyclic object `X` of an abelian category: the normalized
Moore complex of `X`, extended by zero to negative degrees, with the operator induced by Connes'
operator `B` on the quotient by the degenerate chains. -/
noncomputable def normalizedMixedComplex : MixedComplex A :=
  X.mixedComplex.ofRetract (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A))
    X.extendMap_normalizedRetract_comp_B

-- In this file, the terms of `X.normalizedMixedComplex` are identified with those of the extension
-- of the Moore complex.
attribute [local implicit_reducible] normalizedMixedComplex MixedComplex.ofRetract

/-- The complex underlying the normalized mixed complex is the normalized Moore complex. -/
lemma normalizedMixedComplex_complex : X.normalizedMixedComplex.complex =
    ((normalizedMooreComplex A).obj X.toSimplicial).extend e := (rfl)

/-- In natural degrees, the terms of the normalized mixed complex are those of the normalized Moore
complex. -/
noncomputable def normalizedMixedComplexXIso (n : ℕ) : X.normalizedMixedComplex.complex.X n ≅
    ((normalizedMooreComplex A).obj X.toSimplicial).X n :=
  ((normalizedMooreComplex A).obj X.toSimplicial).extendXIso e (embeddingDownNatDownInt_f n)

/-- The normalized mixed complex vanishes in negative degrees. -/
lemma isZero_normalizedMixedComplex_X_of_neg {i : ℤ} (hi : i < 0) :
    IsZero (X.normalizedMixedComplex.complex.X i) := by
  rw [normalizedMixedComplex_complex]
  exact isZero_extend_embeddingDownNatDownInt_X _ hi

/-- In natural degrees, the differential of the normalized mixed complex is that of the normalized
Moore complex. -/
lemma normalizedMixedComplex_d (n : ℕ) :
    X.normalizedMixedComplex.complex.d (n + 1 : ℕ) n =
      (X.normalizedMixedComplexXIso (n + 1)).hom ≫
        ((normalizedMooreComplex A).obj X.toSimplicial).d (n + 1) n ≫
          (X.normalizedMixedComplexXIso n).inv :=
  -- `normalizedMixedComplexXIso` is by definition the isomorphism `extendXIso`.
  extend_d_eq _ e _ _

/-- In natural degrees, the operator `B` of the normalized mixed complex is `s N`, on
representatives in the normalized Moore complex. -/
lemma normalizedMixedComplex_B (n : ℕ) :
    X.normalizedMixedComplex.B n (n + 1 : ℕ) =
      (X.normalizedMixedComplexXIso n).hom ≫
        (X.normalizedRetract.i.f n ≫ (X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫
          X.normalizedRetract.r.f (n + 1)) ≫ (X.normalizedMixedComplexXIso (n + 1)).inv := by
  have h := X.extraDegeneracy_comp_one_sub_cyclicOperator_comp
    (degeneraciesVanish_normalizedMooreComplexRetract_r_f X.toSimplicial (n + 1))
  rw [← normalizedRetract_r_f] at h
  -- `normalizedMixedComplex` is by definition an `ofRetract`.
  refine (MixedComplex.ofRetract_B ..).trans ?_
  rw [mixedComplex_B, map_normalizedRetract_r_f, map_normalizedRetract_i_f,
    normalizedMixedComplexXIso, normalizedMixedComplexXIso]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h]

/-- The projection of the mixed complex of a cyclic object onto the normalized mixed complex. -/
noncomputable def normalizedMixedComplexπ : X.mixedComplex ⟶ X.normalizedMixedComplex :=
  X.mixedComplex.toOfRetract _ _

/-- In natural degrees, the projection onto the normalized mixed complex is that onto the normalized
Moore complex. -/
@[simp]
lemma normalizedMixedComplexπ_hom_f (n : ℕ) : X.normalizedMixedComplexπ.hom.f n =
    (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).hom ≫
      X.normalizedRetract.r.f n ≫ (X.normalizedMixedComplexXIso n).inv := by
  rw [normalizedMixedComplexπ, MixedComplex.toOfRetract_hom, normalizedMixedComplexXIso]
  exact X.map_normalizedRetract_r_f n

instance : Epi X.normalizedMixedComplexπ :=
  -- `normalizedMixedComplexπ` is by definition a `toOfRetract`.
  inferInstanceAs (Epi (X.mixedComplex.toOfRetract _ _))

/-- The projection onto the normalized mixed complex vanishes on the degeneracies. -/
lemma degeneraciesVanish_normalizedMixedComplexπ (n : ℕ) :
    DegeneraciesVanish (X := X.toSimplicial)
      ((X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv ≫
        X.normalizedMixedComplexπ.hom.f n) := by
  rw [normalizedMixedComplexπ_hom_f, Iso.inv_hom_id_assoc, normalizedRetract_r_f]
  exact (degeneraciesVanish_normalizedMooreComplexRetract_r_f _ n).comp _

section Desc

variable {X} {M : MixedComplex A} (f : X.mixedComplex ⟶ M)
  (hf : ∀ n : ℕ, DegeneraciesVanish (X := X.toSimplicial)
    ((X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv ≫ f.hom.f n))

/-- The normalized mixed complex is the quotient by the degenerate chains: a morphism out of the
mixed complex of a cyclic object which vanishes on the degeneracies factors through it. -/
noncomputable def normalizedMixedComplexDesc : X.normalizedMixedComplex ⟶ M :=
  MixedComplex.ofRetractDesc _ _ f <| by
    ext i
    obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
    · rw [comp_f, comp_f]
      exact X.map_normalizedRetract_r_f_i_f_comp _ (hf n)
    · exact (X.isZero_mixedComplex_X_of_neg hi).eq_of_src _ _

@[reassoc (attr := simp)]
lemma normalizedMixedComplexπ_desc :
    X.normalizedMixedComplexπ ≫ normalizedMixedComplexDesc f hf = f := by
  rw [normalizedMixedComplexπ, normalizedMixedComplexDesc]
  -- `normalizedMixedComplex` is by definition an `ofRetract`.
  exact MixedComplex.toOfRetract_ofRetractDesc ..

end Desc

section Map

variable {X} {Y Z : CyclicObject A}

/-- The morphism of normalized mixed complexes induced by a morphism of cyclic objects. -/
noncomputable def normalizedMixedComplexMap (f : X ⟶ Y) :
    X.normalizedMixedComplex ⟶ Y.normalizedMixedComplex :=
  normalizedMixedComplexDesc (mixedComplexMap f ≫ Y.normalizedMixedComplexπ) fun n ↦ by
    have h := (Y.degeneraciesVanish_normalizedMixedComplexπ n).app_comp f.toSimplicial
    rw [MixedComplex.comp_hom, comp_f, mixedComplexMap_hom_f, toPrecyclicMap_app]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- The projection onto the normalized mixed complex is natural. -/
@[reassoc (attr := simp)]
lemma normalizedMixedComplexπ_naturality (f : X ⟶ Y) :
    X.normalizedMixedComplexπ ≫ normalizedMixedComplexMap f =
      mixedComplexMap f ≫ Y.normalizedMixedComplexπ :=
  normalizedMixedComplexπ_desc ..

/-- In natural degrees, the morphism of normalized mixed complexes induced by a morphism of cyclic
objects is the induced morphism of normalized Moore complexes. -/
@[simp]
lemma normalizedMixedComplexMap_hom_f (f : X ⟶ Y) (n : ℕ) :
    (normalizedMixedComplexMap f).hom.f n =
      (X.normalizedMixedComplexXIso n).hom ≫
        ((normalizedMooreComplex A).map f.toSimplicial).f n ≫
          (Y.normalizedMixedComplexXIso n).inv := by
  have h := congr(($(normalizedMixedComplexπ_naturality f)).hom.f n)
  have h' : f.toSimplicial.app (.op (.mk n)) ≫ Y.normalizedRetract.r.f n =
      X.normalizedRetract.r.f n ≫ ((normalizedMooreComplex A).map f.toSimplicial).f n := by
    rw [normalizedRetract_r_f, normalizedRetract_r_f, normalizedMooreComplexRetract_r,
      normalizedMooreComplexRetract_r]
    -- the maps in Mathlib's naturality are by definition the values of the two functors on `f`
    exact congr(($(PInftyToNormalizedMooreComplex_naturality f.toSimplicial)).f n)
  simp only [MixedComplex.comp_hom, comp_f, normalizedMixedComplexπ_hom_f, mixedComplexMap_hom_f,
    toPrecyclicMap_app, Category.assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left,
    reassoc_of% h'] at h
  rwa [cancel_epi, Iso.inv_comp_eq] at h

@[simp]
lemma normalizedMixedComplexMap_id :
    normalizedMixedComplexMap (𝟙 X) = 𝟙 X.normalizedMixedComplex := by
  simp [← cancel_epi X.normalizedMixedComplexπ]

@[reassoc]
lemma normalizedMixedComplexMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    normalizedMixedComplexMap (f ≫ g) =
      normalizedMixedComplexMap f ≫ normalizedMixedComplexMap g := by
  simp [← cancel_epi X.normalizedMixedComplexπ, mixedComplexMap_comp]

variable (A) in
/-- The normalized mixed complex as a functor from cyclic objects to mixed complexes. -/
@[expose, simps]
noncomputable def normalizedMixedComplexFunctor : CyclicObject A ⥤ MixedComplex A where
  obj X := X.normalizedMixedComplex
  map f := normalizedMixedComplexMap f
  map_comp := normalizedMixedComplexMap_comp

end Map

/-- The projection onto the normalized mixed complex is a homotopy equivalence of the underlying
complexes. -/
noncomputable def normalizedMixedComplexHomotopyEquiv :
    HomotopyEquiv X.mixedComplex.complex X.normalizedMixedComplex.complex :=
  ((HomotopyEquiv.ofIso X.hochschildComplexIso).trans
    homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.symm).extend e

@[simp]
lemma normalizedMixedComplexHomotopyEquiv_hom :
    X.normalizedMixedComplexHomotopyEquiv.hom = X.normalizedMixedComplexπ.hom := by
  -- By definition, both maps are the extension of `hochschildComplexIso` followed by the projection
  -- onto the normalized Moore complex.
  exact (HomotopyEquiv.extend_hom ((HomotopyEquiv.ofIso X.hochschildComplexIso).trans
    homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.symm) e).trans <|
      congrArg (fun f ↦ extendMap (X.hochschildComplexIso.hom ≫ f) e)
        (normalizedMooreComplexRetract_r X.toSimplicial).symm

/-- In natural degrees, the inverse of `normalizedMixedComplexHomotopyEquiv` is the inclusion of the
normalized Moore complex. -/
@[simp]
lemma normalizedMixedComplexHomotopyEquiv_inv_f (n : ℕ) :
    X.normalizedMixedComplexHomotopyEquiv.inv.f n =
      (X.normalizedMixedComplexXIso n).hom ≫ X.normalizedRetract.i.f n ≫
        (X.toPrecyclic.hochschildComplex.extendXIso e (embeddingDownNatDownInt_f n)).inv := by
  -- By definition, the inverse is the extension of the inclusion of the normalized Moore complex
  -- followed by the inverse of `hochschildComplexIso`, and so is the inclusion of the extended
  -- retract. The isomorphism `normalizedMixedComplexXIso` is by definition `extendXIso`.
  have h : X.normalizedMixedComplexHomotopyEquiv.inv =
      (X.normalizedRetract.map (ComplexShape.Embedding.extendFunctor e A)).i :=
    (HomotopyEquiv.extend_inv ((HomotopyEquiv.ofIso X.hochschildComplexIso).trans
      homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.symm) e).trans <|
        congrArg (fun f ↦ extendMap (f ≫ X.hochschildComplexIso.inv) e)
          (normalizedMooreComplexRetract_i X.toSimplicial).symm
  rw [h]
  exact X.map_normalizedRetract_i_f n

/-- The inverse of `normalizedMixedComplexHomotopyEquiv` is a section of the projection. -/
@[reassoc (attr := simp)]
lemma normalizedMixedComplexHomotopyEquiv_inv_comp_π_hom :
    X.normalizedMixedComplexHomotopyEquiv.inv ≫ X.normalizedMixedComplexπ.hom = 𝟙 _ := by
  ext i
  obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · have h : X.normalizedRetract.i.f n ≫ X.normalizedRetract.r.f n = 𝟙 _ := by
      rw [← comp_f, X.normalizedRetract.retract, id_f]
    simp [reassoc_of% h]
  · exact (X.isZero_normalizedMixedComplex_X_of_neg hi).eq_of_src _ _

/-- **The normalization theorem** for mixed complexes of cyclic objects: the projection onto the
normalized mixed complex is a quasi-isomorphism. -/
lemma quasiIso_normalizedMixedComplexπ : MixedComplex.quasiIso A X.normalizedMixedComplexπ := by
  rw [MixedComplex.mem_quasiIso_iff, ← normalizedMixedComplexHomotopyEquiv_hom]
  infer_instance

end Abelian

end TauCeti.CyclicObject
