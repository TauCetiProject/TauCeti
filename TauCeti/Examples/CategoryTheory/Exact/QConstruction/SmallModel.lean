/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.CategoryTheory.Exact.QConstruction.Equivalence
public import TauCeti.CategoryTheory.Exact.SmallModel
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Checks for small exact models

Checks of the small exact models of `TauCeti.SmallExactModel`.

* **Independence of the model.** The classifying spaces of the Q-constructions of two small exact
  models in the same universe are homotopy equivalent, through the comparison
  `TauCeti.ExactEquiv.qCompare` of their exact equivalences.
* **The zero exact category.** If every object of an exact category is zero, then every
  Q-morphism is unique, so every small exact model has a contractible classifying space
  (`TauCeti.SmallExactModelChecks.contractibleSpace_classifyingSpace_of_isZero`). This applies to
  the finitely generated modules over the zero ring
  (`TauCeti.SmallExactModelChecks.contractibleSpace_classifyingSpace_fgModuleCat_punit`), which
  have a small model by `TauCeti.SmallExactModel.ofEssentiallySmall`. In particular, the vertices
  of any two objects of a model lie in one path component, so changing the chosen zero object does
  not create a component.
* **Finite-dimensional vector spaces.** In every small model of the finite-dimensional
  `k`-vector spaces, `K₀` is identified with `ℤ` through the model's exact equivalence, and the
  image of a one-dimensional space has class `1`
  (`TauCeti.SmallExactModelChecks.finrankEquiv_mapEquiv_symm_of`).
* **The exact structure is part of the data.** On finitely generated abelian groups, the
  sequence `ℤ --2--> ℤ ⟶ ℤ/2` is a conflation of the abelian exact structure but not of the split
  one, so the identity functor, an additive equivalence, is not an exact equivalence from the
  split to the abelian exact structure
  (`TauCeti.SmallExactModelChecks.not_exists_exactEquiv_split_abelian_functor_eq_id`).

The zero exact category has zero K-groups as well; the K-groups are not yet defined in Tau Ceti,
so that part of the check waits for them.
-/

public section

open CategoryTheory Limits ZeroObject TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

namespace TauCeti.SmallExactModelChecks

universe w v u

section Independence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-- **Independence of the model.** The classifying spaces of the Q-constructions of two small
exact models in the same universe are homotopy equivalent. -/
noncomputable example (M M' : SmallExactModel.{w} E) :
    ContinuousMap.HomotopyEquiv (classifyingSpace M.exactStructure.QConstruction)
      (classifyingSpace M'.exactStructure.QConstruction) :=
  (M.exactEquiv.qCompare M'.exactEquiv).classifyingSpaceHomotopyEquiv

end Independence

section Zero

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C}

/-- If every object of `C` is zero, any two Q-morphisms with the same ends agree. -/
theorem subsingleton_hom_of_isZero (hC : ∀ X : C, IsZero X) (X Y : E.QConstruction) :
    Subsingleton (X ⟶ Y) := by
  obtain ⟨X, rfl⟩ := ExactStructure.QConstruction.mk_surjective (E := E) X
  obtain ⟨Y, rfl⟩ := ExactStructure.QConstruction.mk_surjective (E := E) Y
  refine ⟨fun f g => ?_⟩
  induction f using ExactStructure.QConstruction.hom_induction with | h M p hp i hi => ?_
  induction g using ExactStructure.QConstruction.hom_induction with | h M' p' hp' i' hi' => ?_
  exact ExactStructure.QConstruction.homMk_eq_homMk_iff.2
    ⟨(hC M).iso (hC M'), (hC M).eq_of_src _ _, (hC M).eq_of_src _ _⟩

/-- **The zero exact category.** If every object of `C` is zero, every small exact model of
`(C, E)` has a contractible classifying space: every object of the model is zero, so the object
`mk 0` of its Q-construction is initial. -/
theorem contractibleSpace_classifyingSpace_of_isZero (hC : ∀ X : C, IsZero X)
    (M : SmallExactModel.{w} E) :
    ContractibleSpace (classifyingSpace M.exactStructure.QConstruction) := by
  have hM (Z : M.carrier) : IsZero Z :=
    (M.exactEquiv.equiv.functor.map_isZero (hC _)).of_iso (M.exactEquiv.equiv.counitIso.app Z).symm
  refine IsInitial.contractibleSpace_classifyingSpace
    (i := ExactStructure.QConstruction.mk M.exactStructure (0 : M.carrier)) ?_
  refine IsInitial.ofUniqueHom (fun Y => (ExactStructure.QConstruction.ofIso
      ((hM 0).iso (hM Y.obj))).hom ≫ eqToHom (ExactStructure.QConstruction.mk_obj _ Y))
    fun Y f => (subsingleton_hom_of_isZero hM _ _).elim _ _

/-- The finitely generated modules over the zero ring, a zero exact category, have a small exact
model. -/
example : Nonempty (SmallExactModel.{u} (ExactStructure.split (FGModuleCat.{v} PUnit.{u + 1}))) :=
  ⟨.ofEssentiallySmall _⟩

/-- **The finitely generated modules over the zero ring.** Every small exact model of this zero
exact category has a contractible classifying space. -/
theorem contractibleSpace_classifyingSpace_fgModuleCat_punit
    (M : SmallExactModel.{w} (ExactStructure.split (FGModuleCat.{v} PUnit.{u + 1}))) :
    ContractibleSpace (classifyingSpace M.exactStructure.QConstruction) :=
  contractibleSpace_classifyingSpace_of_isZero (fun X => by
    have : Subsingleton X := Module.subsingleton PUnit X
    exact (IsZero.iff_id_eq_zero X).2
      (FGModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))) M

/-- **Changing the zero object does not create a component.** In every small exact model of the
finitely generated modules over the zero ring, the vertices of any two objects are joined by a
path. -/
example (M : SmallExactModel.{w} (ExactStructure.split (FGModuleCat.{v} PUnit.{u + 1})))
    (z z' : M.carrier) :
    Joined (vertex (ExactStructure.QConstruction.mk M.exactStructure z))
      (vertex (ExactStructure.QConstruction.mk M.exactStructure z')) :=
  haveI := contractibleSpace_classifyingSpace_fgModuleCat_punit M
  PathConnectedSpace.joined _ _

end Zero

section VectorSpaces

variable (k : Type u) [Field k]

/-- **`K₀` of a small model of finite-dimensional vector spaces.** For every small model `M` of
the finite-dimensional `k`-vector spaces with the abelian exact structure, the exact equivalence
of `M` identifies `K₀(M)` with `K₀` of the vector spaces, and hence with `ℤ` by dimension. Under
this identification, the image in `M` of a one-dimensional space has class `1`. -/
theorem finrankEquiv_mapEquiv_symm_of
    (M : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k)))
    (L : FGModuleCat.{u} k) (hL : Module.finrank k L = 1) :
    AbelianK0.finrankEquiv k ((AbelianK0.toExactK0 _).symm
      ((ExactK0.mapEquiv M.exactEquiv.equiv M.exactEquiv.isConflationExact
        M.exactEquiv.inverse_isConflationExact).symm
          (ExactK0.of (M.exactEquiv.equiv.functor.obj L)))) = 1 := by
  rw [ExactK0.mapEquiv_symm_of, AbelianK0.toExactK0_symm_of, AbelianK0.finrankEquiv_of]
  exact_mod_cast
    (FGModuleCat.isoToLinearEquiv (M.exactEquiv.equiv.unitIso.app L).symm).finrank_eq.trans hL

end VectorSpaces

section AbelianGroups

/-- The sequence `ℤ --2--> ℤ ⟶ ℤ/2` of finitely generated abelian groups. -/
noncomputable abbrev twoSequence : ShortComplex (FGModuleCat.{0} ℤ) :=
  .mk (X₁ := FGModuleCat.of ℤ ℤ) (X₂ := FGModuleCat.of ℤ ℤ) (X₃ := FGModuleCat.of ℤ (ZMod 2))
    (FGModuleCat.ofHom ((2 : ℤ) • LinearMap.id))
    (FGModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
    (FGModuleCat.hom_ext (LinearMap.ext fun x => by
      simp [show (2 : ZMod 2) = 0 from rfl]))

/-- The sequence `ℤ --2--> ℤ ⟶ ℤ/2` is short exact. -/
theorem shortExact_twoSequence : twoSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (FGModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)),
      ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro y
    simp [ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_iff_exists_eq_mul_right, eq_comm]
  · exact ConcreteCategory.mono_of_injective _ fun x y h => by
      simpa using h
  · refine ConcreteCategory.epi_of_surjective _ fun y => ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 2) y
    exact ⟨n, by simp⟩

/-- The sequence `ℤ --2--> ℤ ⟶ ℤ/2` does not split: every additive map `ℤ/2 ⟶ ℤ` is zero. -/
theorem isEmpty_splitting_twoSequence : IsEmpty twoSequence.Splitting := by
  refine ⟨fun s => ?_⟩
  have h₁ := congrArg (fun φ => φ.hom.hom (1 : ZMod 2)) s.s_g
  have h₂ : s.s.hom.hom (1 : ZMod 2) = 0 := by
    have h := map_zsmul s.s.hom.hom (2 : ℤ) (1 : ZMod 2)
    rw [show (2 : ℤ) • (1 : ZMod 2) = 0 from rfl, map_zero, zsmul_eq_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left two_ne_zero
  simp [h₂] at h₁

/-- **The exact structure is part of the data.** The identity functor of finitely generated
abelian groups is an additive equivalence, but no exact equivalence from the split to the abelian
exact structure has it as its functor: the sequence `ℤ --2--> ℤ ⟶ ℤ/2` is a conflation of the
abelian structure but not of the split one. -/
theorem not_exists_exactEquiv_split_abelian_functor_eq_id :
    ¬∃ h : ExactEquiv (ExactStructure.split (FGModuleCat.{0} ℤ))
      (ExactStructure.abelian (FGModuleCat.{0} ℤ)), h.equiv.functor = 𝟭 _ := by
  rintro ⟨h, hid⟩
  have hconf : (ExactStructure.split (FGModuleCat.{0} ℤ)).Conflation twoSequence := by
    refine h.reflectsConflations.reflects_conflation ?_
    rw [ExactStructure.abelian_conflation]
    exact ShortComplex.shortExact_of_iso
      (eqToIso twoSequence.map_id.symm ≪≫ twoSequence.mapNatIso (eqToIso hid.symm))
      shortExact_twoSequence
  rw [ExactStructure.split_conflation] at hconf
  exact isEmpty_splitting_twoSequence.false hconf.some

end AbelianGroups

end TauCeti.SmallExactModelChecks
