/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Factor
import TauCeti.Algebra.Bialgebra.Equiv
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.TensorProduct

/-!
# Finite products of linearly reductive groups

A finite product of affine groups over a field is linearly reductive if and only if every factor is.
The groups need not be of finite type. The case of two factors is
`TauCeti.Coalgebra.isLinearlyReductive_tensorProduct_iff`.

## Main result

* `TauCeti.linearlyReductiveCommHopfAlgProperty.iteratedTensorProduct_iff`: the criterion for
  finite products.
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
    let eX := Bialgebra.counitBialgEquivOfSurjective (R := k) (A := X) fun z ↦
      ⟨e z, e.injective (e.commutes _)⟩
    let f := Bialgebra.unitBialgHom k (MonoidAlgebra k PUnit.{max u w + 1})
    have hf : Function.Injective f := RingHom.injective (f : k →+* MonoidAlgebra k PUnit)
    exact (linearlyReductiveCommHopfAlgProperty_monoidAlgebra k PUnit).of_injective
      (CommHopfAlgCat.ofHom (f.comp eX.toBialgHom)) (by simpa using hf)
  · rw [linearlyReductiveCommHopfAlgProperty_iff] at hX hY ⊢
    exact Coalgebra.isLinearlyReductive_tensorProduct_iff.2 ⟨hX, hY⟩

end TauCeti.linearlyReductiveCommHopfAlgProperty
