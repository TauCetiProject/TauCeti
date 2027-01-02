/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Exact.QConstruction.KGroup.SmallModel
public import TauCeti.CategoryTheory.GrothendieckGroup.FiniteDimensionalVectorSpace

/-!
# Checks for small exact models

Checks of the small exact models of `TauCeti.SmallExactModel`.

* **Zero exact categories.** The finitely generated modules over the zero ring form an essentially
  small category all of whose objects are zero. It has a small exact model, by
  `TauCeti.SmallExactModel.ofEssentiallySmall`, and its K-groups vanish.
* **Small exact categories.** The K-groups of a small exact category do not change when it is
  regarded as an essentially small one.
* **Finite-dimensional vector spaces.** Let `k` be a division ring. In every small model of the
  finite-dimensional `k`-vector spaces, `K₀` is identified with `ℤ` through the model's exact
  equivalence, and the image of a space has its dimension as class
  (`TauCeti.SmallExactModelChecks.finrankEquiv_mapEquiv_symm_of`), so that the image of the line `k`
  has class `1`. The same holds in `π₁ BQ` of the model, for the loop classes
  (`TauCeti.SmallExactModelChecks.kZeroEquivInt_loopClass`). The matrix skeleton
  `TauCeti.SmallExactModelChecks.matrixModel`, with one object `kⁿ` for each `n`, is such a model.
* **Finitely generated projective modules.** For a ring `R`, `K₀` of the finitely generated
  projective `R`-modules is their exact Grothendieck group.
* **The exact structure is part of the data.** On finitely generated abelian groups, the
  sequence `ℤ --2--> ℤ ⟶ ℤ/2` is a conflation of the abelian exact structure but not of the split
  one, so the identity functor, an additive equivalence, is not an exact equivalence from the
  split to the abelian exact structure
  (`TauCeti.SmallExactModelChecks.not_exists_exactEquiv_split_abelian_functor_eq_id`).
-/

public section

open CategoryTheory Limits TauCeti.CategoryTheory

namespace TauCeti.SmallExactModelChecks

universe w v u

section Existence

/-- The finitely generated modules over the zero ring have a small exact model. -/
example : Nonempty (SmallExactModel.{u} (ExactStructure.split (FGModuleCat.{v} PUnit.{u + 1}))) :=
  ⟨.ofEssentiallySmall _⟩

/-- The K-groups of the finitely generated modules over the zero ring vanish. -/
example (n : ℕ) : Subsingleton
    ((ExactStructure.split (FGModuleCat.{v} PUnit.{u + 1})).SmallKGroup.{u} n) :=
  ExactStructure.subsingleton_smallKGroup _ (fun Y ↦
    let F := forget₂ (FGModuleCat.{v} PUnit.{u + 1}) (ModuleCat.{v} PUnit.{u + 1})
    haveI := Module.subsingleton PUnit.{u + 1} (F.obj Y)
    IsZero.of_full_of_faithful_of_isZero F Y (ModuleCat.isZero_of_subsingleton (F.obj Y))) n

end Existence

section Small

/-- A small exact category is a small model of itself, so its K-groups as an essentially small
exact category are its K-groups. -/
noncomputable example {C : Type w} [SmallCategory C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (E : ExactStructure C) (n : ℕ) : E.SmallKGroup.{w} n ≃* E.KGroup n :=
  ExactStructure.SmallKGroup.equivOfModel (.self E) n

end Small

section VectorSpaces

variable (k : Type u) [DivisionRing k]

/-- **`K₀` of a small model of finite-dimensional vector spaces.** For every small model `M` of
the finite-dimensional `k`-vector spaces with the abelian exact structure, the exact equivalence
of `M` identifies `K₀(M)` with `K₀` of the vector spaces, and hence with `ℤ` by dimension. Under
this identification, the image in `M` of a space `L` has class `finrank L`. -/
theorem finrankEquiv_mapEquiv_symm_of
    (M : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k)))
    (L : FGModuleCat.{u} k) :
    AbelianK0.finrankEquiv k ((AbelianK0.toExactK0 _).symm
      ((ExactK0.mapEquiv M.exactEquiv.equiv M.exactEquiv.isConflationExact
        M.exactEquiv.inverse_isConflationExact).symm
          (ExactK0.of (M.exactEquiv.equiv.functor.obj L)))) = Module.finrank k L := by
  rw [ExactK0.mapEquiv_symm_of, AbelianK0.toExactK0_symm_of, AbelianK0.finrankEquiv_of]
  exact_mod_cast
    (FGModuleCat.isoToLinearEquiv (M.exactEquiv.equiv.unitIso.app L).symm).finrank_eq

/-- In every small model of the finite-dimensional `k`-vector spaces, the image of the line `k`
has class `1`. -/
example (M : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k))) :
    AbelianK0.finrankEquiv k ((AbelianK0.toExactK0 _).symm
      ((ExactK0.mapEquiv M.exactEquiv.equiv M.exactEquiv.isConflationExact
        M.exactEquiv.inverse_isConflationExact).symm
          (ExactK0.of (M.exactEquiv.equiv.functor.obj (FGModuleCat.of k k))))) = 1 := by
  rw [finrankEquiv_mapEquiv_symm_of]
  simp

/-- **`K₀ = ℤ` for finite-dimensional vector spaces.** For every small model `M` of the
finite-dimensional `k`-vector spaces, `K₀(M) = π₁(BQ(M), 0)` is infinite cyclic, by dimension. -/
noncomputable def kZeroEquivInt
    (M : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k))) :
    M.exactStructure.KGroup 0 ≃* Multiplicative ℤ :=
  M.exactEquiv.exactK0MulEquivKGroup.symm.trans
    (AddEquiv.toMultiplicative ((AbelianK0.toExactK0 _).symm.trans (AbelianK0.finrankEquiv k)))

/-- The loop class of the image of a space `L` in a small model corresponds to `finrank L`. -/
@[simp]
theorem kZeroEquivInt_loopClass
    (M : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k))) (L : FGModuleCat.{u} k) :
    kZeroEquivInt k M (M.exactStructure.loopClass (M.exactEquiv.equiv.functor.obj L)) =
      Multiplicative.ofAdd (Module.finrank k L : ℤ) := by
  simp [kZeroEquivInt]

/-- In every small model, the loop class of the line `k` has class `1`. -/
example (M : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k))) :
    kZeroEquivInt k M (M.exactStructure.loopClass
      (M.exactEquiv.equiv.functor.obj (FGModuleCat.of k k))) = Multiplicative.ofAdd 1 := by
  simp

/-- The comparison of two small models respects the identification of `K₀` with `ℤ`. -/
example (M M' : SmallExactModel.{w} (ExactStructure.abelian (FGModuleCat.{u} k)))
    (x : Multiplicative (ExactK0.{u} (ExactStructure.abelian (FGModuleCat.{u} k)))) :
    kZeroEquivInt k M' (M.exactEquiv.kGroupCompare M'.exactEquiv 0
      (M.exactEquiv.exactK0MulEquivKGroup x)) =
        kZeroEquivInt k M (M.exactEquiv.exactK0MulEquivKGroup x) := by
  simp [kZeroEquivInt]

end VectorSpaces

section MatrixSkeleton

variable (k : Type u)

/-- The matrix category of a ring `k`: one object `kⁿ` for each natural number `n`, with the linear
maps `kⁿ → kᵐ`, that is matrices, as morphisms. Over a division ring it is a skeleton of the
category of finite-dimensional `k`-vector spaces. Over a general ring the objects for different `n`
can be isomorphic, as over the zero ring, and a finitely generated module need not be isomorphic to
any `kⁿ`. -/
abbrev MatrixSkeleton [Ring k] : Type u :=
  InducedCategory (FGModuleCat.{u} k) fun n : ULift.{u} ℕ ↦ FGModuleCat.of k (Fin n.down → k)

/-- The inclusion of the matrix category of a ring `k` in the finitely generated `k`-modules,
sending the object `n` to `kⁿ`. -/
abbrev matrixInclusion [Ring k] : MatrixSkeleton k ⥤ FGModuleCat.{u} k := inducedFunctor _

variable [DivisionRing k]

/-- The inclusion of the matrix skeleton is essentially surjective over a division ring: a space of
dimension `n` is isomorphic to `kⁿ`. -/
instance : (matrixInclusion k).EssSurj where
  mem_essImage V := ⟨⟨Module.finrank k V⟩,
    ⟨(Module.finBasis k V).equivFun.symm.toFGModuleCatIso⟩⟩

instance : (matrixInclusion k).IsEquivalence where

/-- **The matrix skeleton is a small exact model** of the finite-dimensional `k`-vector spaces. -/
noncomputable def matrixModel :
    SmallExactModel.{u} (ExactStructure.abelian (FGModuleCat.{u} k)) :=
  let e := (matrixInclusion k).asEquivalence
  haveI : HasFiniteCoproducts (MatrixSkeleton k) :=
    ⟨fun _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩
  haveI : HasFiniteBiproducts (MatrixSkeleton k) := .of_hasFiniteCoproducts
  haveI : HasBinaryBiproducts (MatrixSkeleton k) := hasBinaryBiproducts_of_finite_biproducts _
  haveI : HasZeroObject (MatrixSkeleton k) := hasZeroObject_of_hasFiniteBiproducts _
  haveI : e.functor.Additive := inferInstanceAs (matrixInclusion k).Additive
  haveI : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  { carrier := MatrixSkeleton k
    exactStructure := (ExactStructure.abelian _).transport e.symm
    exactEquiv := (ExactStructure.abelian _).transportExactEquiv e.symm }

/-- The matrix skeleton computes all K-groups of finite-dimensional vector spaces. -/
noncomputable example (n : ℕ) : (ExactStructure.abelian (FGModuleCat.{u} k)).SmallKGroup.{u} n ≃*
    (matrixModel k).exactStructure.KGroup n :=
  ExactStructure.SmallKGroup.equivOfModel (matrixModel k) n

end MatrixSkeleton

section ProjectiveModules

/-- `K₀` of the finitely generated projective modules over a ring, defined by the Q-construction,
is their exact Grothendieck group. -/
noncomputable example (R : Type u) [Ring R] :
    Multiplicative (ExactK0.{u} (finiteProjectiveModulesExactStructure R)) ≃*
      (finiteProjectiveModulesExactStructure R).SmallKGroup.{u} 0 :=
  ExactStructure.SmallKGroup.exactK0MulEquiv _

end ProjectiveModules

section AbelianGroups

/-- The sequence `ℤ --2--> ℤ ⟶ ℤ/2` of finitely generated abelian groups. -/
noncomputable abbrev twoSequence : ShortComplex (FGModuleCat.{0} ℤ) :=
  .mk (X₁ := FGModuleCat.of ℤ ℤ) (X₂ := FGModuleCat.of ℤ ℤ) (X₃ := FGModuleCat.of ℤ (ZMod 2))
    (FGModuleCat.ofHom ((2 : ℤ) • LinearMap.id))
    (FGModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
    (FGModuleCat.hom_ext (LinearMap.ext fun x => by
      simp [CharTwo.two_eq_zero]))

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
    rw [two_zsmul, CharTwo.add_self_eq_zero, map_zero, zsmul_eq_mul] at h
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
