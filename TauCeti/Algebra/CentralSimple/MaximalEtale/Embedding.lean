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
import TauCeti.RingTheory.Semisimple.SeparatingVector
import TauCeti.RingTheory.TensorProduct.ConjugacyDescent
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Embeddings of reduced commutative algebras into a central simple algebra

Let `A` be a central simple algebra of degree `n` over a field `K`, and let `E` be a reduced
commutative `K`-algebra with an injective homomorphism `f : E →ₐ[K] A`. Then `E` has dimension at
most `n`. If the dimension is `n`, then

* `f` is unique up to conjugation by units of `A`, and
* the image of `f` is its own centralizer.

For a field `E` the uniqueness is a case of the Skolem–Noether theorem. That theorem does not apply
to a product of fields, which is not simple, and there the dimension matters: the diagonal
embeddings `(x, y) ↦ diag(x, x, y)` and `(x, y) ↦ diag(x, y, y)` of `K × K` into `M₃(K)` are not
conjugate. Reducedness is needed too: `K[x, y] / (x, y)²` has dimension `3`, and its actions on
itself and on its dual are embeddings into `M₃(K)` that are not conjugate.

The proofs extend scalars to a separable closure `L` of `K`, over which `A` becomes the algebra of
endomorphisms of a vector space `V` of dimension `n`. The ring `L ⊗[K] E` is reduced, hence
semisimple, and acts faithfully on `V`. If it has dimension `n`, then `V` is free of rank one over
it (`IsSemisimpleRing.nonempty_linearEquiv_of_finrank_eq`), which determines the action up to
conjugation and its commutant. The results descend to `K` by
`TauCeti.exists_units_forall_mul_eq_mul_of_baseChange` and faithful flatness.

## Main results

* `TauCeti.Algebra.finrank_le_deg_of_isReduced`: the bound on the dimension of `E`.
* `TauCeti.Algebra.exists_units_conj_of_finrank_eq_deg`: two embeddings of `E` are conjugate if `E`
  has dimension `n`.
* `TauCeti.Algebra.mem_range_of_forall_commute`: the image of `E` is its own centralizer if `E` has
  dimension `n`.
-/

public section

open scoped TensorProduct

open Module

namespace TauCeti.Algebra

section Faithful

variable {K R V : Type*} [Field K] [CommRing R] [Algebra K R] [IsSemisimpleRing R]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem finrank_le_of_injective (f : R →ₐ[K] Module.End K V)
    (hf : Function.Injective f) : finrank K R ≤ finrank K V := by
  let := Module.compHom V f.toRingHom
  have : IsScalarTower K R V := ⟨fun c r v ↦ congr($(map_smul f c r) v)⟩
  have : FaithfulSMul R V := ⟨fun h ↦ hf (LinearMap.ext h)⟩
  exact IsSemisimpleRing.finrank_le_finrank_of_faithfulSMul K R V

private theorem exists_linearEquiv_mul (f : R →ₐ[K] Module.End K V) (hf : Function.Injective f)
    (h : finrank K R = finrank K V) : ∃ e : R ≃ₗ[K] V, ∀ r s, e (r * s) = f r (e s) := by
  let := Module.compHom V f.toRingHom
  have : IsScalarTower K R V := ⟨fun c r v ↦ congr($(map_smul f c r) v)⟩
  have : FaithfulSMul R V := ⟨fun h ↦ hf (LinearMap.ext h)⟩
  obtain ⟨e⟩ := IsSemisimpleRing.nonempty_linearEquiv_of_finrank_eq K R V h
  exact ⟨e.restrictScalars K, fun r s ↦ e.map_smul r s⟩

end Faithful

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
    (Module.Flat.lTensor_preserves_injective_linearMap (M := L) f.toLinearMap hf)

variable [Algebra.IsSeparable K L] [IsReduced E]

variable (K L E) in
private theorem isSemisimpleRing_tensorProduct [FiniteDimensional K E] :
    IsSemisimpleRing (L ⊗[K] E) := by
  have : IsReduced (L ⊗[K] E) := isReduced_of_injective (Algebra.TensorProduct.comm K L E)
    (Algebra.TensorProduct.comm K L E).injective
  have : IsArtinianRing (L ⊗[K] E) := isArtinian_of_tower L inferInstance
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

variable [FiniteDimensional K A]

include e in
private theorem finrank_le_of_splitting {f : E →ₐ[K] A} (hf : Function.Injective f) :
    finrank K E ≤ n := by
  have : FiniteDimensional K E := .of_injective f.toLinearMap hf
  have := isSemisimpleRing_tensorProduct K L E
  simpa using finrank_le_of_injective _ (splitHom_injective e hf)

include e in
private theorem exists_units_conj_of_splitting (hE : finrank K E = n) {f g : E →ₐ[K] A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ u : Aˣ, ∀ x, g x = (u : A) * f x * (↑u⁻¹ : A) := by
  have : FiniteDimensional K E := .of_injective f.toLinearMap hf
  have := isSemisimpleRing_tensorProduct K L E
  -- Both actions of `L ⊗[K] E` are isomorphic to the regular one, by `ef` and `eg`.
  obtain ⟨ef, hef⟩ := exists_linearEquiv_mul _ (splitHom_injective e hf) (by simpa using hE)
  obtain ⟨eg, heg⟩ := exists_linearEquiv_mul _ (splitHom_injective e hg) (by simpa using hE)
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
  have : FiniteDimensional K E := .of_injective f.toLinearMap hf
  have := isSemisimpleRing_tensorProduct K L E
  obtain ⟨ef, hef⟩ := exists_linearEquiv_mul _ (splitHom_injective e hf) (by simpa using hE)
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
    rw [← hef, mul_comm, hef, hr, ← mul_apply_eq_comp, ← (hcomm s).eq,
      mul_apply_eq_comp, ← hef, mul_one]
  rw [splitHom_apply] at hΦ
  exact (LinearMap.one_tmul_mem_range_baseChange_iff f.toLinearMap a).1 ⟨r, (Φ.injective hΦ).symm⟩

end Split

variable {K A E : Type*} [Field K] [Ring A] [Algebra K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  [FiniteDimensional K A] [CommRing E] [Algebra K E] [IsReduced E]

/-- A reduced commutative algebra that embeds into a central simple algebra `A` has dimension at
most the degree of `A`. -/
theorem finrank_le_deg_of_isReduced {f : E →ₐ[K] A} (hf : Function.Injective f) :
    finrank K E ≤ deg K A :=
  finrank_le_of_splitting (sepClosureSplitting K A) hf

/-- **Conjugacy of embeddings.** If the dimension of a reduced commutative `K`-algebra `E` is the
degree of the central simple algebra `A`, then any two embeddings of `E` into `A` are conjugate by
a unit of `A`. -/
theorem exists_units_conj_of_finrank_eq_deg (hE : finrank K E = deg K A) {f g : E →ₐ[K] A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ u : Aˣ, ∀ x, g x = (u : A) * f x * (↑u⁻¹ : A) :=
  exists_units_conj_of_splitting (sepClosureSplitting K A) hE hf hg

/-- If the dimension of a reduced commutative `K`-algebra `E` is the degree of the central simple
algebra `A`, then the image of every embedding of `E` into `A` is its own centralizer: an element
commuting with the image lies in it. -/
theorem mem_range_of_forall_commute (hE : finrank K E = deg K A) {f : E →ₐ[K] A}
    (hf : Function.Injective f) {a : A} (ha : ∀ x, Commute a (f x)) : a ∈ f.range :=
  mem_range_of_splitting (sepClosureSplitting K A) hE hf ha

end TauCeti.Algebra
