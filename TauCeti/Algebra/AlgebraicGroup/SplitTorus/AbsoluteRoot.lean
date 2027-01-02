/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Functoriality
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Torus.AbsoluteRoot.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Character.Lattice
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.BaseChange

/-!
# Absolute roots and the absolute Weyl group of a split maximal torus

Let `G = Spec H` be an affine group of finite type over a field `k`, with a chosen split maximal
torus `T : SplitMaximalTorus k H r`, that is, a closed immersion `𝔾ₘʳ → G` with coordinate map
`T.coordinateMap : H → k[ℤʳ]`. Its characters over the algebraic closure of `k` are the elements of
`ℤʳ`. This file compares, along this identification, the invariants over the algebraic closure with
those over `k`:

* the absolute roots of `T` are the nontrivial adjoint weights over `k`;
* the elements of the Weyl group `N_G(T)(k) / Z_G(T)(k)` lie in the absolute Weyl group.

No reductivity is used. With these comparisons, computations over `k` or over a commutative ring
which `k` receives, such as those for the classical groups, determine the absolute root datum.

## Main definitions

* `TauCeti.SplitMaximalTorus.characterEquiv`: `ℤʳ` is the character lattice of `T` over the
  algebraic closure.

## Main results

* `TauCeti.SplitMaximalTorus.baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv`: the
  characters as restrictions of functions on `G`.
* `TauCeti.SplitMaximalTorus.characterEquiv_mem_absoluteRoots_iff`: the absolute roots.
* `TauCeti.SplitMaximalTorus.exists_mem_absoluteWeylGroup`: the absolute Weyl group.

## References

* T. A. Springer, *Reductive groups*, §3.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SplitMaximalTorus

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
  (T : SplitMaximalTorus k H.obj r)

/-- **The characters over the algebraic closure of a chosen split maximal torus** of rank `r` are
the elements of `ℤʳ`. The character of `x` is the monomial of `x`, regarded as a function on the
torus through `TauCeti.SplitMaximalTorus.coordinateIso`
(`TauCeti.SplitMaximalTorus.val_characterEquiv`). -/
noncomputable def characterEquiv : (ULift.{u} (Fin r) →₀ ℤ) ≃ₗ[ℤ]
    CommHopfAlgCat.additiveCharacterGroup (CommHopfAlgCat.quotient H.obj T.definingIdeal) :=
  (SplitTorus.characterLatticeEquiv k (ULift.{u} (Fin r))).symm.toIntLinearEquiv.trans
    (CommHopfAlgCat.additiveCharacterLinearEquiv
      ((ObjectProperty.ι _).mapIso T.coordinateIso)).symm

/-- The group-like element underlying the character of `x` is the monomial of `x`. -/
@[simp]
theorem val_characterEquiv (x : ULift.{u} (Fin r) →₀ ℤ) :
    (T.characterEquiv x).toMul.val =
      1 ⊗ₜ T.coordinateIso.inv.hom.hom (MonoidAlgebra.single (Multiplicative.ofAdd x) 1) := by
  rw [characterEquiv, LinearEquiv.trans_apply,
    CommHopfAlgCat.additiveCharacterLinearEquiv_symm_apply,
    CommHopfAlgCat.toMul_additiveCharacterMap, CommHopfAlgCat.val_geometricCharacterMap,
    AddEquiv.coe_toIntLinearEquiv, SplitTorus.characterLatticeEquiv_symm_apply_toMul_val,
    CommHopfAlgCat.baseChangeMap_apply_tmul, Functor.mapIso_inv, ObjectProperty.ι_map]
  -- The two sides now differ only in types: `ℤʳ` and the Hopf algebras are written with and without
  -- the inclusion functor and the bundling of the character group.
  rfl

/-- The class of a function on `G` modulo the ideal of `T` is the image of its restriction to `T`
under the inverse of `TauCeti.SplitMaximalTorus.coordinateIso`. -/
private theorem coordinateIso_inv_coordinateMap_apply (h : H.obj) :
    T.coordinateIso.inv.hom.hom (T.coordinateMap.hom h) =
      (CommHopfAlgCat.mkQuotient H.obj T.definingIdeal).hom h := by
  have hx := congrArg (fun f ↦ f.hom.hom h) <|
    (Iso.eq_comp_inv T.coordinateIso).mpr T.mkQuotient_comp_coordinateIso_hom
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
    CommHopfAlgCat.hom_comp, BialgHom.comp_apply] at hx
  -- The two sides differ from `hx` only in that `T.coordinateIso` presents the quotient of `H.obj`
  -- bundled again from its underlying Hopf algebra, which is `H.obj` by definition.
  exact hx.symm

/-- **Extending a character of the torus to a function on the group**: if a function `h` on `G`
restricts to the monomial of `x` on `T`, then its restriction to `T` over the algebraic closure is
the character of `x`. -/
theorem baseChangeMap_mkQuotient_one_tmul_eq_val_characterEquiv {x : ULift.{u} (Fin r) →₀ ℤ}
    {h : H.obj} (hh : T.coordinateMap.hom h = MonoidAlgebra.single (Multiplicative.ofAdd x) 1) :
    (CommHopfAlgCat.baseChangeMap (K := AlgebraicClosure k)
      (CommHopfAlgCat.mkQuotient H.obj T.definingIdeal)).hom (1 ⊗ₜ h) =
        (T.characterEquiv x).toMul.val := by
  rw [CommHopfAlgCat.baseChangeMap_apply_tmul, ← coordinateIso_inv_coordinateMap_apply, hh]
  exact (T.val_characterEquiv x).symm

/-- The multiplicative form of `T.characterEquiv`, which relabels the characters. -/
private noncomputable def characterMulEquiv : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ≃*
    CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient H.obj T.definingIdeal) :=
  AddEquiv.toMultiplicativeLeft T.characterEquiv.toAddEquiv

private theorem characterMulEquiv_ofAdd (x : ULift.{u} (Fin r) →₀ ℤ) :
    T.characterMulEquiv (Multiplicative.ofAdd x) = (T.characterEquiv x).toMul := by
  rw [characterMulEquiv, AddEquiv.toMultiplicativeLeft_apply_apply, toAdd_ofAdd,
    LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply]

/-- Restriction of functions to the torus over the algebraic closure, in terms of its characters, is
the base change of the coordinate map of `T`, with the characters relabelled by
`T.characterEquiv`. -/
private theorem characterRestriction_one_tmul
    (hT : Submodule.span (AlgebraicClosure k) (Set.range (GroupLike.val (R := AlgebraicClosure k)
      (A := AlgebraicClosure k ⊗[k] CommHopfAlgCat.quotient H.obj T.definingIdeal))) = ⊤)
    (x : H.obj) :
    (CommHopfAlgCat.mkQuotient H.obj T.definingIdeal).hom.characterRestriction
        (K := AlgebraicClosure k) hT (1 ⊗ₜ x) =
      MonoidAlgebra.domCongr (AlgebraicClosure k) (AlgebraicClosure k) T.characterMulEquiv
        (MonoidAlgebra.mapAlgHom _ (Algebra.ofId k (AlgebraicClosure k))
          (T.coordinateMap.hom x)) := by
  rw [BialgHom.characterRestriction_eq_iff]
  -- Evaluating relabelled characters is the inverse of the coordinate isomorphism of `T`.
  have hev (y : MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :
      MonoidAlgebra.liftGroupLikeBialgHom (MonoidAlgebra.domCongr (AlgebraicClosure k)
          (AlgebraicClosure k) T.characterMulEquiv
          (MonoidAlgebra.mapAlgHom _ (Algebra.ofId k (AlgebraicClosure k)) y)) =
        (1 : AlgebraicClosure k) ⊗ₜ[k] T.coordinateIso.inv.hom.hom y := by
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz, TensorProduct.tmul_add]
    | single m a =>
      have hm : T.coordinateIso.inv.hom.hom (MonoidAlgebra.single m a) =
          a • T.coordinateIso.inv.hom.hom (MonoidAlgebra.single m 1) := by
        rw [← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hval : (T.characterMulEquiv m).val =
          1 ⊗ₜ[k] T.coordinateIso.inv.hom.hom (MonoidAlgebra.single m 1) := by
        rw [← ofAdd_toAdd m, characterMulEquiv_ofAdd]
        exact T.val_characterEquiv m.toAdd
      rw [hm, TensorProduct.tmul_smul, ← hval]
      simp [Algebra.ofId_apply]
  rw [hev, Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply,
    coordinateIso_inv_coordinateMap_apply]

/-- **The absolute roots of a chosen split maximal torus are the nontrivial adjoint weights over the
ground field.** -/
@[simp]
theorem characterEquiv_mem_absoluteRoots_iff (hT : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H T.definingIdeal))
    {x : ULift.{u} (Fin r) →₀ ℤ} :
    T.characterEquiv x ∈ T.definingIdeal.absoluteRoots hT ↔
      Multiplicative.ofAdd x ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  rw [HopfIdeal.mem_absoluteRoots_iff, ← characterMulEquiv_ofAdd]
  exact Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange _ _ _
    (T.characterRestriction_one_tmul _)

/-- The absolute roots of a chosen split maximal torus are the characters of the nontrivial adjoint
weights over the ground field. -/
theorem image_characterEquiv_eq_absoluteRoots (hT : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H T.definingIdeal)) :
    T.characterEquiv '' (Multiplicative.ofAdd ⁻¹'
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom) =
        T.definingIdeal.absoluteRoots hT := by
  ext χ
  obtain ⟨x, rfl⟩ := T.characterEquiv.surjective χ
  simp

/-- **The Weyl group over the ground field maps to the absolute Weyl group**: an automorphism of
`ℤʳ` induced by a rational point normalizing `T` is induced, on the characters over the algebraic
closure, by an element of the absolute Weyl group. -/
theorem exists_mem_absoluteWeylGroup (hT : torusCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H T.definingIdeal))
    {w : MulAut (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hw : w ∈ BialgHom.weylGroup T.coordinateMap.hom T.surjective) :
    ∃ w' ∈ T.definingIdeal.absoluteWeylGroup hT, ∀ x,
      (T.characterEquiv (w (Multiplicative.ofAdd x)).toAdd).toMul =
        w' (T.characterEquiv x).toMul := by
  refine ⟨_, HopfIdeal.absoluteWeylGroup_def _ hT ▸
    BialgHom.conj_mem_weylGroup_of_baseChange T.surjective _ T.characterMulEquiv
      (T.characterRestriction_one_tmul _) hw, fun x ↦ ?_⟩
  simp [← characterMulEquiv_ofAdd]

end TauCeti.SplitMaximalTorus
