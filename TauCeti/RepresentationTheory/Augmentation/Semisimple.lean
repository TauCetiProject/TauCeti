/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Augmentation.Basic
import TauCeti.Algebra.BigOperators.Finprod

/-!
# An obstruction to semisimplicity of linearized transitive actions

If a monoid `G` acts transitively on a nonempty set `X`, the representation `k[X]` over a
field `k` is not semisimple if `(Nat.card X : k) = 0`
(`Representation.not_isSemisimpleRepresentation_ofMulAction`). This covers finite orbits whose
size vanishes in `k` and infinite orbits in every characteristic.

An invariant complement of the augmentation subrepresentation would be fixed pointwise: for
each vector `c` in the complement, `g • c - c` lies in both subrepresentations. Each `g` then
permutes the finite support of `c`, even if it is not injective on `X`. By transitivity the
coefficients of `c` have a common value `a`, so its augmentation is `(Nat.card X : k) * a`.
The complement would thus lie in the augmentation subrepresentation, yet a basis vector has
augmentation `1`.

For a group `G`, taking `X = G` gives `Representation.not_isSemisimpleRepresentation_leftRegular`,
the converse of Maschke's theorem for the regular representation. For finite `G`-sets, compare
`TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`, which tests whether the
invariant line itself complements the augmentation subrepresentation.
-/

public section

namespace Representation

open TauCeti

variable {k G : Type*} [Field k]

/-- If a monoid `G` acts transitively on a nonempty set `X` and `(Nat.card X : k) = 0`, the
representation `k[X]` is not semisimple. This includes every infinite transitive `G`-set. -/
theorem not_isSemisimpleRepresentation_ofMulAction [Monoid G] {X : Type*} [MulAction G X]
    [MulAction.IsPretransitive G X] [Nonempty X] (hX : (Nat.card X : k) = 0) :
    ¬ (ofMulAction k G X).IsSemisimpleRepresentation := by
  intro
  obtain ⟨C, hC⟩ := exists_isCompl (augmentationSubrepresentation k G X)
  have haug : C ≤ augmentationSubrepresentation k G X := fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hne
    · simp
    obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.2 (MonoidAlgebra.coeff_eq_zero.not.2 hne)
    have hinv (g : G) : ofMulAction k G X g c = c :=
      Subrepresentation.apply_eq_self_of_disjoint hC.disjoint hc (by
        rw [mem_augmentationSubrepresentation_iff, map_sub, sumCoords_basis_ofMulAction, sub_self])
    have hcoeff (x : X) : c.coeff x = c.coeff x₀ := by
      classical
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
      have hmap : c.coeff.mapDomain (g • ·) = c.coeff := by
        simpa [ofMulAction_def] using congrArg MonoidAlgebra.coeff (hinv g)
      -- The image covers the support, so no two supported points can coalesce.
      have hs := Finsupp.mapDomain_support (s := c.coeff) (f := (g • ·))
      rw [hmap] at hs
      have hinj : Set.InjOn (g • ·) c.coeff.support :=
        Finset.injOn_of_card_image_eq (le_antisymm Finset.card_image_le (Finset.card_le_card hs))
      simpa only [hmap] using Finsupp.mapDomain_apply' _ c.coeff subset_rfl hinj hx₀
    simp only [mem_augmentationSubrepresentation_iff, Module.Basis.coe_sumCoords_eq_finsum,
      Module.Basis.coord_apply, MonoidAlgebra.basis_repr]
    rw [finsum_congr hcoeff, finsum_const, nsmul_eq_mul, hX, zero_mul]
  have htop := hC.codisjoint.eq_top_of_le haug
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : MonoidAlgebra.single x (1 : k) ∈ augmentationSubrepresentation k G X :=
    htop ▸ Subrepresentation.mem_top
  simp at h1

/-- The left regular representation of `G` over `k` is not semisimple if `G` is infinite or
its finite order is zero in `k`. -/
theorem not_isSemisimpleRepresentation_leftRegular [Group G] (hG : (Nat.card G : k) = 0) :
    ¬ (leftRegular k G).IsSemisimpleRepresentation :=
  not_isSemisimpleRepresentation_ofMulAction hG

end Representation
