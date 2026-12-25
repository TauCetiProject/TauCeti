/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.DirectLimit
public import TauCeti.Algebra.Bialgebra.GroupLike.Map

/-!
# Group-like elements of a directed colimit of bialgebras

Let `(Aᵢ, fᵢⱼ)` be a directed system of `R`-bialgebras. Every group-like element of the colimit is
the image of a group-like element of some stage, and two group-like elements of a stage with the
same image in the colimit have the same image at a later stage. In other words, the group-like
elements of the colimit are the colimit of the group-like elements of the stages.

The same holds for the group-like elements of `K ⊗ colim Aᵢ`, for a commutative `R`-algebra `K`,
since scalar extension commutes with directed colimits. When `K` is an algebraic closure of a field
`R`, this describes the geometric characters of an inverse limit of affine groups.

## Main results

* `DirectLimit.exists_mapGroupLike_of_eq` and
  `DirectLimit.exists_mapGroupLike_eq_of_mapGroupLike_of_eq`: group-like elements of the colimit.
* `DirectLimit.exists_mapGroupLike_tensorProductMap_of_eq` and
  `DirectLimit.exists_mapGroupLike_tensorProductMap_eq_of_mapGroupLike_tensorProductMap_of_eq`:
  group-like elements of a scalar extension of the colimit.
-/

public section

open TensorProduct Coalgebra

namespace DirectLimit

variable {R : Type*} [CommSemiring R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {A : ι → Type*} [∀ i, Semiring (A i)] [∀ i, _root_.Bialgebra R (A i)]
  {f : ∀ i j, i ≤ j → A i →ₐc[R] A j} [DirectedSystem A (f · · ·)]

/-- Every group-like element of a directed colimit of bialgebras comes from a group-like element of
some stage. -/
theorem exists_mapGroupLike_of_eq (g : GroupLike R (DirectLimit A f)) :
    ∃ i, ∃ x : GroupLike R (A i), (Bialgebra.of A f i).mapGroupLike x = g := by
  obtain ⟨i, x, hx⟩ := DirectLimit.exists_eq_mk _ g.val
  have hg := g.isGroupLikeElem_val
  rw [hx] at hg
  -- A representative `x` satisfies `Δ x = x ⊗ x` in the colimit, hence at a later stage.
  have hcomul := hg.comul_eq_tmul_self
  rw [comul_mk] at hcomul
  obtain ⟨j, hij, hj⟩ :=
    exists_tensorProductMap_eq_of_tensorProductMap_of_eq (f := f) (x := comul x) (y := x ⊗ₜ x)
      (by simpa using hcomul)
  rw [CoalgHomClass.map_comp_comul_apply, TensorProduct.map_tmul, LinearMap.coe_ofClass] at hj
  have hcounit : counit (R := R) (f i j hij x) = 1 := by
    rw [CoalgHomClass.counit_comp_apply, ← counit_mk f, hg.counit_eq_one]
  refine ⟨j, ⟨f i j hij x, hcounit, hj⟩, GroupLike.val_injective ?_⟩
  rw [BialgHom.val_mapGroupLike, hx, ← Bialgebra.of_apply f i, ← Bialgebra.of_comp f hij,
    BialgHom.comp_apply]

/-- Two group-like elements of a stage with the same image in a directed colimit of bialgebras have
the same image at a later stage. -/
theorem exists_mapGroupLike_eq_of_mapGroupLike_of_eq {i : ι} {x y : GroupLike R (A i)}
    (h : (Bialgebra.of A f i).mapGroupLike x = (Bialgebra.of A f i).mapGroupLike y) :
    ∃ j, ∃ hij : i ≤ j, (f i j hij).mapGroupLike x = (f i j hij).mapGroupLike y := by
  have hval : (⟦⟨i, x.val⟩⟧ : DirectLimit A f) = ⟦⟨i, y.val⟩⟧ := by simpa using congr(($h).val)
  obtain ⟨j, hij, _, hj⟩ := Quotient.exact hval
  exact ⟨j, hij, GroupLike.val_injective (by simpa using hj)⟩

variable {K : Type*} [CommSemiring K] [Algebra R K]

/-- Every group-like element of a scalar extension of a directed colimit of bialgebras comes from a
group-like element of the scalar extension of some stage. -/
theorem exists_mapGroupLike_tensorProductMap_of_eq (g : GroupLike K (K ⊗[R] DirectLimit A f)) :
    ∃ i, ∃ x : GroupLike K (K ⊗[R] A i),
      (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K)
        (Bialgebra.of A f i)).mapGroupLike x = g := by
  obtain ⟨i, x, hx⟩ := exists_mapGroupLike_of_eq ((baseChangeEquiv f K).mapGroupLike.symm g)
  refine ⟨i, x, ?_⟩
  rw [← (baseChangeEquiv f K).mapGroupLike.apply_symm_apply g, ← hx]
  exact GroupLike.val_injective (by simp)

/-- Two group-like elements of the scalar extension of a stage with the same image in the scalar
extension of the colimit have the same image in the scalar extension of a later stage. -/
theorem exists_mapGroupLike_tensorProductMap_eq_of_mapGroupLike_tensorProductMap_of_eq {i : ι}
    {x y : GroupLike K (K ⊗[R] A i)}
    (h : (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K)
        (Bialgebra.of A f i)).mapGroupLike x =
      (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K) (Bialgebra.of A f i)).mapGroupLike y) :
    ∃ j, ∃ hij : i ≤ j,
      (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K) (f i j hij)).mapGroupLike x =
        (_root_.Bialgebra.TensorProduct.map (BialgHom.id K K) (f i j hij)).mapGroupLike y := by
  refine exists_mapGroupLike_eq_of_mapGroupLike_of_eq (A := fun i ↦ K ⊗[R] A i)
    (f := fun i j h ↦ _root_.Bialgebra.TensorProduct.map (BialgHom.id K K) (f i j h))
    ((baseChangeEquiv f K).mapGroupLike.injective (GroupLike.val_injective ?_))
  simpa using congr(($h).val)

end DirectLimit
