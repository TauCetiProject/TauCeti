/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import TauCeti.RepresentationTheory.Augmentation.Basic

/-!
# Scalar endomorphisms of the augmentation representation

Suppose `G` acts transitively on ordered pairs of distinct labels in `α`. Over any commutative
ring `k`, every `G`-equivariant endomorphism of the sum-zero submodule of `k[α]` is a scalar.
This applies in particular to the standard representation of the full permutation group,
without assuming irreducibility or finiteness.

Fix a label `x`. The stabilizer of `x` permutes the differences `δᵢ - δₓ` for `i ≠ x`
transitively. These form a basis by `Module.Basis.sumCoordsKerBasis`. For an equivariant `f`
and the `x`-coordinate `c`, the composite `c ∘ f` is therefore constant on this basis. Since `c`
is `-1` there, `c ∘ f = a • c` for some `a`. Transitivity on labels gives the same scalar
at every coordinate.
-/

public section

open MonoidAlgebra TauCeti

namespace Representation.IntertwiningMap

/-- For a `2`-pretransitive action, every equivariant endomorphism of the augmentation
representation is scalar. With at most one label the representation is zero. -/
theorem exists_eq_smul_id_augmentationSubrepresentation {k G α : Type*} [CommRing k]
    [Group G] [MulAction G α] [h₂ : MulAction.IsMultiplyPretransitive G α 2]
    (f : IntertwiningMap (augmentationSubrepresentation k G α).toRepresentation
      (augmentationSubrepresentation k G α).toRepresentation) :
    ∃ a : k, f = a • IntertwiningMap.id _ := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨x⟩⟩
  · refine ⟨0, IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subtype.ext ?_)⟩
    ext i
    exact hα.elim i
  let b := ((MonoidAlgebra.basis α k).sumCoordsKerBasis x).map
    (LinearEquiv.ofEq _ _ (toSubmodule_augmentationSubrepresentation k G α).symm)
  rcases isEmpty_or_nonempty {i : α // i ≠ x} with h | ⟨⟨y⟩⟩
  · exact ⟨0, IntertwiningMap.ext (b.ext fun i ↦ h.elim i)⟩
  have hb (i : {i : α // i ≠ x}) :
      (b i : MonoidAlgebra k α) = single i.val 1 - single x 1 := by
    simp [b]
  let c := (MonoidAlgebra.basis α k).coord x ∘ₗ
    (augmentationSubrepresentation k G α).toSubmodule.subtype
  let a := -(c (f (b y)))
  -- Transport the value at `b y` along the stabilizer of `x`.
  have hc : c ∘ₗ f.toLinearMap = a • c := by
    refine b.ext fun i ↦ ?_
    obtain ⟨g, hy, hx⟩ := MulAction.is_two_pretransitive_iff.mp h₂ y.property i.property
    have hs : (augmentationSubrepresentation k G α).toRepresentation g (b y) = b i := by
      apply Subtype.ext
      simp [hb, hy, hx]
    have hi := IntertwiningMap.isIntertwining _ _ f g (b y)
    rw [hs] at hi
    simp [c, a, Module.Basis.coord_apply, hi, hb, inv_smul_eq_iff.mpr hx.symm, i.property]
  refine ⟨a, IntertwiningMap.ext (LinearMap.ext fun v ↦ Subtype.ext ?_)⟩
  ext z
  have := MulAction.isPretransitive_of_is_two_pretransitive (G := G) (α := α)
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x z
  simpa [c, Module.Basis.coord_apply, f.isIntertwining] using
    LinearMap.congr_fun hc ((augmentationSubrepresentation k G α).toRepresentation g⁻¹ v)

end Representation.IntertwiningMap
