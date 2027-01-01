/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.Algebra.Lie.UniversalEnveloping.Product.Center.Basic

/-!
# Vectors finite under the enveloping centre of a product

Let `L` and `M` be Lie algebras. Finiteness under the centre passes from the factors to the product
and back.

If `U(M)` and the centre of `U(L)` are free modules, for instance over a field, then a bilinear map
for which `L × M` acts on the values by the Leibniz rule takes two vectors finite under the centres
of `U(L)` and `U(M)` to a vector finite under the centre of `U(L × M)`. Over a Noetherian ring, a
linear map intertwining the action of one factor takes a vector finite under the centre of
`U(L × M)` to a vector finite under the centre of that factor. Both statements allow a Lie algebra
`P` with a given isomorphism `e : P ≃ L × M` in place of the product, such as the Lie algebra of a
product of Lie groups.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.IsCenterFinite.map₂`: finiteness for the values of a bilinear
  map.
* `TauCeti.UniversalEnvelopingAlgebra.IsCenterFinite.map_of_lie_symm_inl`, `map_of_lie_symm_inr`:
  finiteness under the centre of a factor.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapter I, §2, no. 2, Proposition 2, for the
  enveloping algebra of a product.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

section Module

variable {R : Type*} [CommRing R]
variable {L L' P M N Q : Type*} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing P] [LieAlgebra R P]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
  [AddCommGroup Q] [Module R Q] [LieRingModule P Q] [LieModule R P Q]

/-- Over a Noetherian ring, a linear map intertwining the action of the first factor `L` of
`P ≃ L × L'` takes vectors finite under the centre of `U(P)` to vectors finite under the centre of
`U(L)`. -/
theorem IsCenterFinite.map_of_lie_symm_inl [IsNoetherianRing R] {q : Q} (hq : IsCenterFinite R P q)
    (e : P ≃ₗ⁅R⁆ L × L') (f : Q →ₗ[R] M) (hf : ∀ x v, f ⁅e.symm (x, 0), v⁆ = ⁅x, f v⁆) :
    IsCenterFinite R L (f q) := by
  refine hq.map_of_lieHom (e.symm.toLieHom.comp (LieHom.inl R L L')) (fun z hz ↦ ?_) f hf
  rw [map_comp, AlgHom.comp_apply, ← mapEquiv_toAlgHom,
    ← Subalgebra.map_center_eq (mapEquiv R e.symm)]
  exact Subalgebra.mem_map.2 ⟨_, map_inl_mem_center hz, rfl⟩

/-- Over a Noetherian ring, a linear map intertwining the action of the second factor `L'` of
`P ≃ L × L'` takes vectors finite under the centre of `U(P)` to vectors finite under the centre of
`U(L')`. -/
theorem IsCenterFinite.map_of_lie_symm_inr [IsNoetherianRing R] {q : Q} (hq : IsCenterFinite R P q)
    (e : P ≃ₗ⁅R⁆ L × L') (f : Q →ₗ[R] N) (hf : ∀ x v, f ⁅e.symm (0, x), v⁆ = ⁅x, f v⁆) :
    IsCenterFinite R L' (f q) := by
  refine hq.map_of_lieHom (e.symm.toLieHom.comp (LieHom.inr R L L')) (fun z hz ↦ ?_) f hf
  rw [map_comp, AlgHom.comp_apply, ← mapEquiv_toAlgHom,
    ← Subalgebra.map_center_eq (mapEquiv R e.symm)]
  exact Subalgebra.mem_map.2 ⟨_, map_inr_mem_center hz, rfl⟩

/-- **The values of a bilinear map on vectors finite under the centres are finite under the
centre.** Let `P ≃ L × L'` act on the values of `B` by the Leibniz rule, and suppose that `U(L')`
and the centre of `U(L)` are free modules, as they always are over a field. If `m` and `n` are
finite under the centres of `U(L)` and `U(L')`, then `B m n` is finite under the centre of
`U(P)`. -/
theorem IsCenterFinite.map₂ [Module.Free R (_root_.UniversalEnvelopingAlgebra R L')]
    [Module.Free R (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L))]
    {m : M} {n : N} (hm : IsCenterFinite R L m) (hn : IsCenterFinite R L' n)
    (e : P ≃ₗ⁅R⁆ L × L') (B : M →ₗ[R] N →ₗ[R] Q)
    (hB : ∀ x m n, ⁅x, B m n⁆ = B ⁅(e x).1, m⁆ n + B m ⁅(e x).2, n⁆) :
    IsCenterFinite R P (B m n) := by
  rw [isCenterFinite_iff_fg_range] at hm hn ⊢
  convert hm.map₂ B hn using 1
  let E := (mapEquiv R e).trans (prodEquivTensor R L L')
  have hE (z) : z ∈ Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R P) ↔ E z ∈
      (Algebra.TensorProduct.map
        (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)).val
        (Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L')).val).range := by
    rw [← map_center_prodEquivTensor, ← Subalgebra.map_center_eq (mapEquiv R e)]
    exact ⟨fun h ↦ ⟨_, ⟨z, h, rfl⟩, rfl⟩,
      fun ⟨_, ⟨_, hy, rfl⟩, h⟩ ↦ E.injective h ▸ hy⟩
  have hB' (a b) : UniversalEnvelopingAlgebra.representation R P Q (E.symm (a ⊗ₜ b)) (B m n) =
      B (UniversalEnvelopingAlgebra.representation R L M a m)
        (UniversalEnvelopingAlgebra.representation R L' N b n) := by
    rw [AlgEquiv.symm_trans_apply, representation_symm_tmul_apply e B hB]
  refine le_antisymm ?_ (Submodule.map₂_le.2 ?_)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := (hE z).1 z.property
    rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply,
      ← E.symm_apply_apply z, ← hw]
    clear hw
    induction w using TensorProduct.inductionOn with
    | tmul a b =>
      have h := Submodule.apply_mem_map₂ B
        (LinearMap.mem_range_self ((centralAction R L M).toLinearMap.flip m) a)
        (LinearMap.mem_range_self ((centralAction R L' N).toLinearMap.flip n) b)
      simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply] at h
      rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, hB']
    | add v w hv hw => simpa only [map_add, LinearMap.add_apply] using add_mem hv hw
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨⟨E.symm (a.val ⊗ₜ b.val), (hE _).2 ⟨a ⊗ₜ b, by simp⟩⟩, ?_⟩
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply]
    exact hB' a b

end Module

end TauCeti.UniversalEnvelopingAlgebra
