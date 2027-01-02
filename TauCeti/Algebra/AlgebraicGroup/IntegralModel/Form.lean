/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Point.Form
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
import TauCeti.RingTheory.TensorProduct.Generators

/-!
# Integral points of two models of a form

Let `G = Spec H` and `G' = Spec H'` be affine monoid schemes over `K` which become isomorphic over a
`K`-algebra `L`, by an isomorphism `e` of the coordinate algebras, and let `𝒢 = Spec A` and
`𝒢' = Spec A'` be models of finite type of `G` and `G'`, over rings `O` and `O'`. The isomorphism
`e` and its inverse have finitely many denominators with respect to the models. So there are
finitely many elements of `L` such that, for every `L`-algebra `B` and every subring `C` of `B` over
`O` and `O'` which contains their images, the isomorphism of `G(B)` with `G'(B)` identifies `𝒢(C)`
with `𝒢'(C)`.

For example, `C` is the ring of integers of a local field `B` which contains `L`, and the finitely
many elements are integral at all but finitely many places.

## Main results

* `TauCeti.IntegralModel.exists_finset_forall_map_mrange_pointsMap`: the statement above.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  Theorem 3.4 (models and isomorphisms over almost all places).
-/

public section

open scoped TensorProduct

namespace TauCeti.IntegralModel

universe w

variable {O O' K L A A' H H' : Type*} [CommSemiring O] [CommSemiring O'] [CommSemiring K]
  [CommSemiring L] [Algebra O K] [Algebra O' K] [Algebra K L] [Semiring A] [_root_.Bialgebra O A]
  [Semiring A'] [_root_.Bialgebra O' A'] [Semiring H] [_root_.Bialgebra K H] [Semiring H']
  [_root_.Bialgebra K H']

private theorem exists_finset_forall_formPointsMulEquiv_mem_mrange_pointsMap
    [Algebra.FiniteType O' A'] (f : K ⊗[O] A ≃ₐc[K] H) (f' : K ⊗[O'] A' ≃ₐc[K] H')
    (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] H') :
    ∃ t : Finset L, ∀ (B : Type w) [CommSemiring B] [Algebra L B] [Algebra K B]
      [IsScalarTower K L B] [Algebra O B] [IsScalarTower O K B] [Algebra O' B]
      [IsScalarTower O' K B] (C : Subalgebra O B) (C' : Subalgebra O' B),
      (∀ b, b ∈ C ↔ b ∈ C') → (∀ l ∈ t, algebraMap L B l ∈ C') →
        ∀ x ∈ MonoidHom.mrange (pointsMap f C),
          e.formPointsMulEquiv B x ∈ MonoidHom.mrange (pointsMap f' C') := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType O' A'›.out
  have hf := Algebra.TensorProduct.adjoin_range_map_one_tmul_eq_top f f.surjective (y := id)
    (by rw [Set.range_id, Algebra.adjoin_univ])
  obtain ⟨t, ht⟩ := e.exists_finset_forall_formPointsMulEquiv_apply_mem.{w} hf
    (s.image fun a ↦ f' (1 ⊗ₜ a))
  refine ⟨t, fun B _ _ _ _ _ _ _ _ C C' hC h x hx ↦
    (mem_mrange_pointsMap_iff_of_adjoin_eq_top f' C' hs).2 fun a ha ↦
      ht B C'.toSubsemiring h x (Set.forall_mem_range.2 fun b ↦ ?_) _
        (Finset.mem_image_of_mem _ ha)⟩
  exact (hC _).1 ((mem_mrange_pointsMap_iff f C).1 hx b)

/-- **An isomorphism over `L` identifies the integral points of two models, up to finitely many
denominators.** Let `A` and `A'` be models of finite type of `H` and `H'` over `O` and `O'`, and let
`e` be an isomorphism of `G = Spec H` with `G' = Spec H'` over `L`. There is a finite subset of `L`
such that, for every `L`-algebra `B` and every subring `C = C'` of `B` over `O` and `O'` which
contains the image of this subset, the isomorphism of `G(B)` with `G'(B)` given by `e` identifies
the points of `A` with values in `C` with the points of `A'` with values in `C'`. -/
theorem exists_finset_forall_map_mrange_pointsMap [Algebra.FiniteType O A]
    [Algebra.FiniteType O' A'] (f : K ⊗[O] A ≃ₐc[K] H) (f' : K ⊗[O'] A' ≃ₐc[K] H')
    (e : L ⊗[K] H ≃ₐc[L] L ⊗[K] H') :
    ∃ t : Finset L, ∀ (B : Type w) [CommSemiring B] [Algebra L B] [Algebra K B]
      [IsScalarTower K L B] [Algebra O B] [IsScalarTower O K B] [Algebra O' B]
      [IsScalarTower O' K B] (C : Subalgebra O B) (C' : Subalgebra O' B),
      (∀ b, b ∈ C ↔ b ∈ C') → (∀ l ∈ t, algebraMap L B l ∈ C) →
        (MonoidHom.mrange (pointsMap f C)).map (e.formPointsMulEquiv B).toMonoidHom =
          MonoidHom.mrange (pointsMap f' C') := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_forall_formPointsMulEquiv_mem_mrange_pointsMap.{w} f f' e
  obtain ⟨t', ht'⟩ := exists_finset_forall_formPointsMulEquiv_mem_mrange_pointsMap.{w} f' f e.symm
  refine ⟨t ∪ t', fun B _ _ _ _ _ _ _ _ C C' hC h ↦ le_antisymm ?_ fun y hy ↦ ?_⟩
  · rw [Submonoid.map_le_iff_le_comap]
    exact ht B C C' hC fun l hl ↦ (hC _).1 (h l (Finset.mem_union_left _ hl))
  · refine ⟨e.symm.formPointsMulEquiv B y, ht' B C' C (fun b ↦ (hC b).symm)
      (fun l hl ↦ h l (Finset.mem_union_right _ hl)) y hy, ?_⟩
    rw [← e.formPointsMulEquiv_symm]
    exact (e.formPointsMulEquiv B).apply_symm_apply y

end TauCeti.IntegralModel
