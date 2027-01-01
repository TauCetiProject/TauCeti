/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CentralSimple.Degree
public import Mathlib.RingTheory.Nilpotent.Defs
import TauCeti.Algebra.CentralSimple.Splitting
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Semisimple.BaseChange
import TauCeti.RingTheory.Semisimple.SeparatingVector
import TauCeti.RingTheory.TensorProduct.ConjugacyDescent

/-!
# Embeddings of reduced commutative algebras into a central simple algebra

Let `A` be a central simple algebra of degree `n` over a field `K`, and let `E` be a reduced
commutative `K`-algebra of dimension `n` with an injective homomorphism `f : E →ₐ[K] A`. Then

* `f` is unique up to conjugation by units of `A`, and
* the image of `f` is its own centralizer.

For a field `E` the uniqueness is a case of the Skolem–Noether theorem. That theorem does not apply
to a product of fields, which is not simple, and there the dimension matters: the diagonal
embeddings `(x, y) ↦ diag(x, x, y)` and `(x, y) ↦ diag(x, y, y)` of `K × K` into `M₃(K)` are not
conjugate. Reducedness is needed too: `K[x, y] / (x, y)²` has dimension `3`, and its actions on
itself and on its dual are embeddings into `M₃(K)` that are not conjugate.

The proofs extend scalars to a separable closure `L` of `K`, over which `A` becomes the algebra of
endomorphisms of a vector space `V` of dimension `n`. The ring `L ⊗[K] E` is reduced, hence
semisimple, and acts faithfully on `V`. Since it has dimension `n`, the module `V` is free of rank
one over it (`AlgHom.exists_linearEquiv_map_mul_eq`), which determines the action up to conjugation
and its commutant. The results descend to `K` by
`TauCeti.exists_units_forall_mul_eq_mul_of_baseChange` and faithful flatness.

## Main results

* `TauCeti.Algebra.exists_unit_conj_of_finrank_eq_deg`: two embeddings of `E` are conjugate if `E`
  has dimension `n`.
* `TauCeti.Algebra.mem_range_of_forall_commute`: the image of `E` is its own centralizer if `E` has
  dimension `n`.
-/

public section

open scoped TensorProduct

open Module

namespace TauCeti.Algebra

section Split

-- The splitting field `L` is abstract here. Unfolding `SeparableClosure K` would be expensive.
variable {K A L E : Type*} [Field K] [Ring A] [Algebra K A] [Field L] [Algebra K L]
  [CommRing E] [Algebra K E] {n : ℕ} (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L)

/-- The action of `L ⊗[K] E` on `Fin n → L` given by `f : E →ₐ[K] A` and a splitting of `A`. -/
private noncomputable def splitHom (f : E →ₐ[K] A) : L ⊗[K] E →ₐ[L] Module.End L (Fin n → L) :=
  ((e.trans Matrix.toLinAlgEquiv').toAlgHom).comp (Algebra.TensorProduct.map (.id L L) f)

private theorem splitHom_apply (f : E →ₐ[K] A) (z : L ⊗[K] E) :
    splitHom e f z =
      (e.trans Matrix.toLinAlgEquiv') (Algebra.TensorProduct.map (.id L L) f z) := rfl

private theorem splitHom_one_tmul (f : E →ₐ[K] A) (x : E) :
    splitHom e f (1 ⊗ₜ x) = (e.trans Matrix.toLinAlgEquiv') (1 ⊗ₜ f x) := by
  simp [splitHom_apply]

private theorem splitHom_injective {f : E →ₐ[K] A} (hf : Function.Injective f) :
    Function.Injective (splitHom e f) :=
  (e.trans Matrix.toLinAlgEquiv').injective.comp
    (Algebra.TensorProduct.map_injective_of_flat_flat (.id L L) f Function.injective_id hf)

variable [Algebra.IsSeparable K L] [IsReduced E] [FiniteDimensional K A]

/-- If `E` has dimension `n`, then the action of `L ⊗[K] E` on `Fin n → L` is isomorphic to the
regular representation. -/
private theorem exists_linearEquiv_splitHom (hE : finrank K E = n) {f : E →ₐ[K] A}
    (hf : Function.Injective f) :
    ∃ ef : L ⊗[K] E ≃ₗ[L] (Fin n → L), ∀ r s, ef (r * s) = splitHom e f r (ef s) := by
  have : FiniteDimensional K E := .of_injective f.toLinearMap hf
  have : IsArtinianRing E := .of_finite K E
  have := IsArtinianRing.isSemisimpleRing_of_isReduced E
  exact (splitHom e f).exists_linearEquiv_map_mul_eq (splitHom_injective e hf) (by simpa using hE)

include e in
private theorem exists_unit_conj_of_splitting (hE : finrank K E = n) {f g : E →ₐ[K] A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ u : Aˣ, ∀ x, g x = (u : A) * f x * (↑u⁻¹ : A) := by
  -- Both actions of `L ⊗[K] E` are isomorphic to the regular one, by `ef` and `eg`.
  obtain ⟨ef, hef⟩ := exists_linearEquiv_splitHom e hE hf
  obtain ⟨eg, heg⟩ := exists_linearEquiv_splitHom e hE hg
  let Φ := e.trans Matrix.toLinAlgEquiv'
  let u : (L ⊗[K] A)ˣ := Units.map (Φ.symm : _ →* _)
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (ef.symm.trans eg))
  have hu (y) : Φ u.val (ef y) = eg y := by simp [u]
  obtain ⟨w, hw⟩ := exists_units_forall_mul_eq_mul_of_baseChange L (a := f) (b := g) ⟨u, fun x ↦ by
    apply Φ.injective
    rw [map_mul, map_mul, ← splitHom_one_tmul, ← splitHom_one_tmul]
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨s, rfl⟩ := ef.surjective v
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hu, ← hef, hu, heg]⟩
  exact ⟨w, fun x ↦ by rw [hw, Units.mul_inv_cancel_right]⟩

include e in
private theorem mem_range_of_splitting (hE : finrank K E = n) {f : E →ₐ[K] A}
    (hf : Function.Injective f) {a : A} (ha : ∀ x, Commute a (f x)) : a ∈ f.range := by
  obtain ⟨ef, hef⟩ := exists_linearEquiv_splitHom e hE hf
  let Φ := e.trans Matrix.toLinAlgEquiv'
  have hcomm (z : L ⊗[K] E) : Commute (Φ (1 ⊗ₜ a)) (splitHom e f z) := by
    rw [splitHom_apply]
    refine Commute.map ?_ Φ
    induction z with
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | tmul c x => simp [Commute, SemiconjBy, (ha x).eq]
  -- An endomorphism commuting with the action is determined by the image of `ef 1`.
  obtain ⟨r, hr⟩ := ef.surjective (Φ (1 ⊗ₜ a) (ef 1))
  have hΦ : Φ (1 ⊗ₜ a) = splitHom e f r := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨s, rfl⟩ := ef.surjective v
    calc Φ (1 ⊗ₜ a) (ef s)
        = Φ (1 ⊗ₜ a) (splitHom e f s (ef 1)) := by rw [← hef, mul_one]
      _ = splitHom e f s (Φ (1 ⊗ₜ a) (ef 1)) := by
        rw [← mul_apply_eq_comp, (hcomm s).eq, mul_apply_eq_comp]
      _ = ef (s * r) := by rw [← hr, hef]
      _ = ef (r * s) := by rw [mul_comm s r]
      _ = splitHom e f r (ef s) := hef r s
  rw [splitHom_apply] at hΦ
  have hbc : f.toLinearMap.baseChange L =
      (Algebra.TensorProduct.map (.id L L) f).toLinearMap := by
    ext
    simp
  refine (LinearMap.one_tmul_mem_range_baseChange_iff f.toLinearMap a).1 ⟨r, ?_⟩
  rw [hbc, AlgHom.toLinearMap_apply, Φ.injective hΦ]

end Split

variable {K A E : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A] [CommRing E] [Algebra K E] [IsReduced E]

/-- **Conjugacy of embeddings.** If the dimension of a reduced commutative `K`-algebra `E` is the
degree of the central simple algebra `A`, then any two embeddings of `E` into `A` are conjugate by
a unit of `A`. -/
theorem exists_unit_conj_of_finrank_eq_deg (hE : finrank K E = deg K A) {f g : E →ₐ[K] A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ u : Aˣ, ∀ x, g x = (u : A) * f x * (↑u⁻¹ : A) :=
  exists_unit_conj_of_splitting (sepClosureSplitting K A) hE hf hg

/-- If the dimension of a reduced commutative `K`-algebra `E` is the degree of the central simple
algebra `A`, then the image of every embedding of `E` into `A` is its own centralizer: an element
commuting with the image lies in it. -/
theorem mem_range_of_forall_commute (hE : finrank K E = deg K A) {f : E →ₐ[K] A}
    (hf : Function.Injective f) {a : A} (ha : ∀ x, Commute a (f x)) : a ∈ f.range :=
  mem_range_of_splitting (sepClosureSplitting K A) hE hf ha

end TauCeti.Algebra
