/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
public import TauCeti.Algebra.HopfAlgebra.WeilRestriction
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.AlgebraicGroup.WeilRestriction.Property
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.TensorProduct

/-!
# Weil restriction of linearly reductive groups

A finite product of affine groups over a field is linearly reductive if and only if every factor is.
Linear reductivity is also invariant under extension of the ground field. So, by the criterion
`TauCeti.FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff`, the Weil restriction `Res_{L/k} G` of
an affine group `G` of finite type along a finite separable field extension `L / k` is linearly
reductive if and only if `G` is. In contrast to
`TauCeti.reductiveCommHopfAlgProperty.weilRestriction_iff` this includes disconnected groups.

## Main results

* `TauCeti.linearlyReductiveCommHopfAlgProperty.iteratedTensorProduct_iff`: the case of a finite
  product.
* `TauCeti.linearlyReductiveCommHopfAlgProperty.weilRestriction_iff`: the case of a Weil
  restriction.
-/

public section

open CategoryTheory

namespace TauCeti.linearlyReductiveCommHopfAlgProperty

universe u w

/-- **A finite product of affine groups is linearly reductive if and only if every factor is.** -/
theorem iteratedTensorProduct_iff {k : Type u} [Field k] {ι : Type*} [Finite ι]
    {H : ι → CommHopfAlgCat.{max u w} k} :
    linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.iteratedTensorProduct k H) ↔
      ∀ i, linearlyReductiveCommHopfAlgProperty k (H i) := by
  refine ⟨fun h i ↦ ?_, CommHopfAlgCat.iteratedTensorProduct_induction k H (fun X e ↦ ?_)
    fun X Y hX hY ↦ ?_⟩
  · -- The projection to the factor `i` has a section, so its coordinate map is injective.
    refine h.of_injective (CommHopfAlgCat.includeFactor k H i) ?_
    exact Function.LeftInverse.injective (g := (CommHopfAlgCat.projectFactor k H i).hom) fun x ↦
      congr($(CommHopfAlgCat.includeFactor_projectFactor_self k H i).hom x)
  · -- The coordinate ring of the trivial group embeds into that of a diagonalizable group.
    have hX : Function.Injective (Bialgebra.counitBialgHom k X) := fun x y hxy ↦ by
      -- Every element `z` of `X` is the scalar `e z`.
      have he (z : X) : algebraMap k X (e z) = z := by
        rw [← e.symm.commutes, Algebra.algebraMap_self_apply, e.symm_apply_apply]
      rw [← he x, ← he y] at hxy ⊢
      rw [Bialgebra.counitBialgHom_apply, Bialgebra.counitBialgHom_apply,
        Bialgebra.counit_algebraMap, Bialgebra.counit_algebraMap] at hxy
      rw [hxy]
    rw [linearlyReductiveCommHopfAlgProperty_iff]
    exact (Coalgebra.isLinearlyReductive_monoidAlgebra k PUnit.{1}).of_injective
      ((Bialgebra.unitBialgHom k (MonoidAlgebra k PUnit.{1})).comp
        (Bialgebra.counitBialgHom k X)).toCoalgHom
      ((algebraMap k (MonoidAlgebra k PUnit.{1})).injective.comp hX)
  · rw [linearlyReductiveCommHopfAlgProperty_iff] at hX hY ⊢
    exact Coalgebra.isLinearlyReductive_tensorProduct_iff.2 ⟨hX, hY⟩

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Algebra.IsSeparable k L]

/-- **The Weil restriction of an affine group along a finite separable field extension is linearly
reductive if and only if the group is.** -/
theorem weilRestriction_iff (H : FiniteTypeCommHopfAlgCat.{u, u} L) :
    linearlyReductiveCommHopfAlgProperty k (.of k (Algebra.WeilRestriction k L H)) ↔
      linearlyReductiveCommHopfAlgProperty L H.obj :=
  FiniteTypeCommHopfAlgCat.prop_weilRestriction_iff
    (fun F _ ↦ (linearlyReductiveCommHopfAlgProperty F).inverseImage
      (finiteTypeCommHopfAlgProperty F).ι)
    (fun _ E _ _ _ X ↦ linearlyReductiveCommHopfAlgProperty_baseChange_iff E X.obj)
    (fun F _ _ _ X ↦ by
      rw [ObjectProperty.prop_inverseImage_iff, ObjectProperty.ι_obj,
        FiniteTypeCommHopfAlgCat.iteratedTensorProduct_obj]
      exact iteratedTensorProduct_iff) H

end TauCeti.linearlyReductiveCommHopfAlgProperty
