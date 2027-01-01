/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.Restriction
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Diagram automorphisms preserve lengths and standard parabolic subgroups

Let `cs : CoxeterSystem M W` be a Coxeter system and `e` a diagram automorphism of `M`, a
permutation of the index type with `M (e i) (e i') = M i i'`. The automorphism
`CoxeterSystem.diagramAut` of `W` it induces permutes the simple reflections, so it preserves
everything defined from them: the length function, the descents (transported along `e`), the
standard parabolic subgroups (the one of `J` is carried onto the one of `e '' J`) and the minimal
representatives of their cosets.

These are the facts needed to study the elements of `W` fixed by the automorphism, as in the
construction of the twisted groups of Lie type, where `e` is a symmetry of a Dynkin diagram.

## Main results

* `CoxeterSystem.length_diagramAut`: the automorphism preserves lengths.
* `CoxeterSystem.isRightDescent_diagramAut_iff`, `CoxeterSystem.isLeftDescent_diagramAut_iff`:
  `e i` is a descent of the image of `w` exactly when `i` is a descent of `w`.
* `CoxeterSystem.map_parabolic_diagramAut`: the image of the standard parabolic subgroup of `J` is
  the standard parabolic subgroup of `e '' J`.
* `CoxeterSystem.isMinimalCosetRep_diagramAut_iff`, `CoxeterSystem.minimalCosetRep_diagramAut`:
  the automorphism carries the minimal coset representatives for `J` to those for `e '' J`.
* `CoxeterSystem.exists_eq_diagramAut_of_forall_length_eq`: conversely, every automorphism of `W`
  that preserves lengths is induced by a diagram automorphism.
* `CoxeterSystem.map_prod_map_eq_self_of_diagramAut_eq_self`: if a family in a monoid satisfies the
  braid relations and an endomorphism permutes it through `e`, then this endomorphism fixes the
  product of the family along every reduced word of an element fixed by `cs.diagramAut e he`.

## References

The last result is the argument of J. Tits, *Normalisateurs de tores. I. Groupes de Coxeter
étendus*, J. Algebra 4 (1966), 96–116, for the representatives of the Weyl group in a normalizer.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (e : B ≃ B) (he : ∀ i i', M (e i) (e i') = M i i') {J : Set B} {w : W} {i : B}

local prefix:100 "ℓ " => cs.length

/-- **The automorphism induced by a diagram automorphism preserves lengths.** -/
@[simp]
theorem length_diagramAut (w : W) : ℓ (cs.diagramAut e he w) = ℓ w := by
  rw [diagramAut_apply, length_parabolicHom]

omit e he in
/-- **An automorphism of a Coxeter group that preserves lengths is induced by a diagram
automorphism.** -/
theorem exists_eq_diagramAut_of_forall_length_eq (ψ : W ≃* W) (hψ : ∀ w, ℓ (ψ w) = ℓ w) :
    ∃ (e : B ≃ B) (he : ∀ i i', M (e i) (e i') = M i i'), ψ = cs.diagramAut e he := by
  have hψ' (w : W) : ℓ (ψ.symm w) = ℓ w := by rw [← hψ, ψ.apply_symm_apply]
  -- The simple reflections are the elements of length one, so `ψ` and its inverse permute them.
  choose e he using fun i ↦ cs.length_eq_one_iff.mp ((hψ (cs.simple i)).trans (cs.length_simple i))
  choose e' he' using fun i ↦
    cs.length_eq_one_iff.mp ((hψ' (cs.simple i)).trans (cs.length_simple i))
  have heM (i i') : M (e i) (e i') = M i i' := by
    simpa only [map_mul, he, cs.orderOf_simple_mul_simple] using
      MulEquiv.orderOf_eq ψ (cs.simple i * cs.simple i')
  exact ⟨⟨e, e', fun i ↦ cs.simple_injective (by rw [← he', ← he, ψ.symm_apply_apply]),
    fun i ↦ cs.simple_injective (by rw [← he, ← he', ψ.apply_symm_apply])⟩, heM,
    MulEquiv.toMonoidHom_injective (cs.eq_diagramAut_of_forall_apply_simple_eq _ heM ψ he)⟩

/-- The index `e i` is a right descent of the image of `w` under the automorphism induced by a
diagram automorphism `e` exactly when `i` is a right descent of `w`. -/
@[simp]
theorem isRightDescent_diagramAut_iff :
    cs.IsRightDescent (cs.diagramAut e he w) (e i) ↔ cs.IsRightDescent w i := by
  rw [diagramAut_apply, isRightDescent_parabolicHom_iff]

/-- The index `e i` is a left descent of the image of `w` under the automorphism induced by a
diagram automorphism `e` exactly when `i` is a left descent of `w`. -/
@[simp]
theorem isLeftDescent_diagramAut_iff :
    cs.IsLeftDescent (cs.diagramAut e he w) (e i) ↔ cs.IsLeftDescent w i := by
  rw [diagramAut_apply, isLeftDescent_parabolicHom_iff]

/-- **The automorphism induced by a diagram automorphism `e` carries the standard parabolic
subgroup of `J` onto the standard parabolic subgroup of `e '' J`.** -/
theorem map_parabolic_diagramAut (J : Set B) :
    (cs.parabolic J).map (cs.diagramAut e he : W →* W) = cs.parabolic (e '' J) := by
  rw [← cs.map_parabolic_parabolicHom fun i i' ↦ (he i i').symm]
  congr 1
  ext w
  rw [MonoidHom.coe_ofClass, diagramAut_apply]

/-- The image of `w` under the automorphism induced by a diagram automorphism `e` lies in the
standard parabolic subgroup of `e '' J` exactly when `w` lies in that of `J`. -/
@[simp]
theorem diagramAut_mem_parabolic_image_iff :
    cs.diagramAut e he w ∈ cs.parabolic (e '' J) ↔ w ∈ cs.parabolic J := by
  rw [diagramAut_apply, parabolicHom_mem_parabolic_image_iff]

/-- The image of `w` under the automorphism induced by a diagram automorphism `e` is a minimal
coset representative for `e '' J` exactly when `w` is one for `J`. -/
theorem isMinimalCosetRep_diagramAut_iff :
    cs.IsMinimalCosetRep (e '' J) (cs.diagramAut e he w) ↔ cs.IsMinimalCosetRep J w := by
  simp only [isMinimalCosetRep_iff, Set.forall_mem_image, isRightDescent_diagramAut_iff]

/-- The automorphism induced by a diagram automorphism `e` carries the minimal representative of
the coset `w W_J` to the minimal representative of the coset of the image of `w` modulo the
standard parabolic subgroup of `e '' J`. -/
theorem minimalCosetRep_diagramAut (J : Set B) (w : W) :
    cs.minimalCosetRep (e '' J) (cs.diagramAut e he w) =
      cs.diagramAut e he (cs.minimalCosetRep J w) := by
  refine (cs.eq_minimalCosetRep_iff.mpr ⟨?_, ?_⟩).symm
  · exact (cs.isMinimalCosetRep_diagramAut_iff e he).mpr (cs.isMinimalCosetRep_minimalCosetRep J w)
  · rw [← map_inv, ← map_mul, diagramAut_mem_parabolic_image_iff]
    exact cs.inv_mul_minimalCosetRep_mem J w

/-- **Lifts of the fixed elements along reduced words are fixed.** Let `f` be a family in a monoid
`G` that satisfies the braid relations of `M`, and let `φ` be an endomorphism of `G` with
`φ (f i) = f (e i)`. If the element with reduced word `l` is fixed by the automorphism that `e`
induces, then `φ` fixes the product of `f` along `l`. Indeed `φ` carries this product to the one
along `e(l)`, which is another reduced word of the same element, so that Matsumoto's theorem
applies. -/
theorem map_prod_map_eq_self_of_diagramAut_eq_self {G F : Type*} [Monoid G] [FunLike F G G]
    [MonoidHomClass F G G] {f : B → G} (hf : ∀ i j, ((braidWord M i j).map f).prod =
      ((braidWord M j i).map f).prod) {φ : F} (hφ : ∀ i, φ (f i) = f (e i)) {l : List B}
    (hl : cs.IsReduced l) (h : cs.diagramAut e he (cs.wordProd l) = cs.wordProd l) :
    φ (l.map f).prod = (l.map f).prod := by
  have h' : cs.wordProd (l.map e) = cs.wordProd l := by rwa [← cs.diagramAut_wordProd e he]
  have hl' : cs.IsReduced (l.map e) := by rw [IsReduced, h', hl.eq, List.length_map]
  rw [map_list_prod, List.map_map, ← TauCeti.matsumoto cs f hf hl' hl h', List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ hφ i)

end CoxeterSystem
