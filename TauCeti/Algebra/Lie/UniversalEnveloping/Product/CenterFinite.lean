/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.Algebra.Lie.UniversalEnveloping.Prod
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# The enveloping centre of a product and vectors finite under it

Let `L` and `M` be Lie algebras. Under the isomorphism `U(L × M) ≃ U(L) ⊗ U(M)` the
centres of the two factors map into the centre of `U(L × M)`, and over a field the centre of
`U(L × M)` is `Z(U(L)) ⊗ Z(U(M))`.

Consequently finiteness under the centre passes from the factors to the product and back. A bilinear
map for which `L × M` acts on the values by the Leibniz rule takes two vectors finite under the
centres of `U(L)` and `U(M)` to a vector finite under the centre of `U(L × M)`, and a linear map
intertwining the action of one factor takes a vector finite under the centre of `U(L × M)` to a
vector finite under the centre of that factor. Both statements allow a Lie algebra `P` with a given
isomorphism `e : P ≃ L × M` in place of the product, such as the Lie algebra of a product of Lie
groups.

## Main results

* `TauCeti.UniversalEnvelopingAlgebra.map_inl_mem_center`, `map_inr_mem_center`: the inclusions of
  the factors map centres into the centre.
* `TauCeti.UniversalEnvelopingAlgebra.map_center_prodEquivTensor`: the centre of `U(L × M)` is
  `Z(U(L)) ⊗ Z(U(M))`.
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

section Center

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

/-- The inclusion of the first factor maps the centre of `U(L)` into the centre of `U(L × M)`. -/
theorem map_inl_mem_center {z : _root_.UniversalEnvelopingAlgebra R L}
    (hz : z ∈ Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R L)) :
    map R (LieHom.inl R L M) z ∈
      Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R (L × M)) := by
  rw [← Subalgebra.map_center_eq (prodEquivTensor R L M).symm]
  exact ⟨z ⊗ₜ 1, Algebra.TensorProduct.tmul_mem_center hz (one_mem _),
    (prodEquivTensor R L M).symm_apply_eq.2 (prodEquivTensor_map_inl R L M z).symm⟩

/-- The inclusion of the second factor maps the centre of `U(M)` into the centre of `U(L × M)`. -/
theorem map_inr_mem_center {z : _root_.UniversalEnvelopingAlgebra R M}
    (hz : z ∈ Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R M)) :
    map R (LieHom.inr R L M) z ∈
      Subalgebra.center R (_root_.UniversalEnvelopingAlgebra R (L × M)) := by
  rw [← Subalgebra.map_center_eq (prodEquivTensor R L M).symm]
  exact ⟨1 ⊗ₜ z, Algebra.TensorProduct.tmul_mem_center (one_mem _) hz,
    (prodEquivTensor R L M).symm_apply_eq.2 (prodEquivTensor_map_inr R L M z).symm⟩

end Center

section Module

variable {R : Type*} [CommRing R]
variable {L L' P M N Q : Type*} [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']
  [LieRing P] [LieAlgebra R P]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L' N] [LieModule R L' N]
  [AddCommGroup Q] [Module R Q] [LieRingModule P Q] [LieModule R P Q]

/-- If `P ≃ L × L'` acts on the values of a bilinear map by the Leibniz rule, then `U(P)` acts on
them through `U(L) ⊗ U(L')`. -/
private theorem representation_lift (e : P ≃ₗ⁅R⁆ L × L') (B : M →ₗ[R] N →ₗ[R] Q)
    (hB : ∀ x m n, ⁅x, B m n⁆ = B ⁅(e x).1, m⁆ n + B m ⁅(e x).2, n⁆)
    (u : _root_.UniversalEnvelopingAlgebra R P) (t : M ⊗[R] N) :
    representation R P Q u (TensorProduct.lift B t) =
      TensorProduct.lift B (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := M) (N := N)
        (Algebra.TensorProduct.map (representation R L M) (representation R L' N)
          (prodEquivTensor R L L' (mapEquiv R e u))) t) := by
  induction u using induction_ι generalizing t with
  | ι x =>
    rw [mapEquiv_ι, prodEquivTensor_ι, representation_ι_apply]
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      simp [hB, Module.endTensorEndAlgHom_apply, representation_ι_apply,
        -_root_.UniversalEnvelopingAlgebra.ι_apply]
    | add s t hs ht => simp only [map_add, lie_add, hs, ht]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb => simp only [map_mul, mul_apply_eq_comp, ha, hb]

/-- A linear map intertwining the action of the first factor `L` of `P ≃ L × L'` takes vectors
finite under the centre of `U(P)` to vectors finite under the centre of `U(L)`. -/
theorem IsCenterFinite.map_of_lie_symm_inl [IsNoetherianRing R] {q : Q} (hq : IsCenterFinite R P q)
    (e : P ≃ₗ⁅R⁆ L × L') (f : Q →ₗ[R] M) (hf : ∀ x v, f ⁅e.symm (x, 0), v⁆ = ⁅x, f v⁆) :
    IsCenterFinite R L (f q) := by
  refine hq.map_of_lieHom (e.symm.toLieHom.comp (LieHom.inl R L L')) (fun z hz ↦ ?_) f hf
  rw [map_comp, AlgHom.comp_apply, ← mapEquiv_toAlgHom, AlgEquiv.toAlgHom_apply]
  exact (Subalgebra.centerCongr (mapEquiv R e.symm) ⟨_, map_inl_mem_center hz⟩).property

/-- A linear map intertwining the action of the second factor `L'` of `P ≃ L × L'` takes vectors
finite under the centre of `U(P)` to vectors finite under the centre of `U(L')`. -/
theorem IsCenterFinite.map_of_lie_symm_inr [IsNoetherianRing R] {q : Q} (hq : IsCenterFinite R P q)
    (e : P ≃ₗ⁅R⁆ L × L') (f : Q →ₗ[R] N) (hf : ∀ x v, f ⁅e.symm (0, x), v⁆ = ⁅x, f v⁆) :
    IsCenterFinite R L' (f q) := by
  refine hq.map_of_lieHom (e.symm.toLieHom.comp (LieHom.inr R L L')) (fun z hz ↦ ?_) f hf
  rw [map_comp, AlgHom.comp_apply, ← mapEquiv_toAlgHom, AlgEquiv.toAlgHom_apply]
  exact (Subalgebra.centerCongr (mapEquiv R e.symm) ⟨_, map_inr_mem_center hz⟩).property

end Module

section Field

variable {K : Type*} [Field K]
variable {L L' P M N Q : Type*} [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
  [LieRing P] [LieAlgebra K P]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L' N] [LieModule K L' N]
  [AddCommGroup Q] [Module K Q] [LieRingModule P Q] [LieModule K P Q]

variable (K L L') in
/-- **The centre of the enveloping algebra of a product** of two Lie algebras over a field is the
tensor product of the centres. -/
theorem map_center_prodEquivTensor :
    (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K (L × L'))).map
        (prodEquivTensor K L L' : _ →ₐ[K] _) =
      (Algebra.TensorProduct.map
        (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L)).val
        (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L')).val).range := by
  rw [Subalgebra.map_center_eq, Subalgebra.center_tensorProduct_eq_range]

/-- **The values of a bilinear map on vectors finite under the centres are finite under the
centre.** Let `P ≃ L × L'` act on the values of `B` by the Leibniz rule. If `m` and `n` are finite
under the centres of `U(L)` and `U(L')`, then `B m n` is finite under the centre of `U(P)`. -/
theorem IsCenterFinite.map₂ {m : M} {n : N} (hm : IsCenterFinite K L m) (hn : IsCenterFinite K L' n)
    (e : P ≃ₗ⁅K⁆ L × L') (B : M →ₗ[K] N →ₗ[K] Q)
    (hB : ∀ x m n, ⁅x, B m n⁆ = B ⁅(e x).1, m⁆ n + B m ⁅(e x).2, n⁆) :
    IsCenterFinite K P (B m n) := by
  rw [isCenterFinite_iff_fg_range] at hm hn ⊢
  refine (hm.map₂ B hn).of_le ?_
  rintro _ ⟨z, rfl⟩
  have hz : prodEquivTensor K L L' (mapEquiv K e z) ∈
      (Algebra.TensorProduct.map
        (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L)).val
        (Subalgebra.center K (_root_.UniversalEnvelopingAlgebra K L')).val).range := by
    rw [← map_center_prodEquivTensor]
    exact ⟨_, (Subalgebra.centerCongr (mapEquiv K e) z).property, rfl⟩
  obtain ⟨w, hw⟩ := hz
  have h := representation_lift e B hB z (m ⊗ₜ n)
  rw [TensorProduct.lift.tmul] at h
  rw [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply, h, ← hw]
  clear h hw
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    have h := Submodule.apply_mem_map₂ B
      (LinearMap.mem_range_self ((centralAction K L M).toLinearMap.flip m) a)
      (LinearMap.mem_range_self ((centralAction K L' N).toLinearMap.flip n) b)
    simpa [Module.endTensorEndAlgHom_apply] using h
  | add v w hv hw => simpa only [map_add, LinearMap.add_apply] using add_mem hv hw

end Field

end TauCeti.UniversalEnvelopingAlgebra
