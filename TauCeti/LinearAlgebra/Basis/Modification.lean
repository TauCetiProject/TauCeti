/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Basis.ExtendedIdeal
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.Basis.SMul
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Bases for elementary modifications

Consider a reduction map from a finite module to a module over a quotient ring.
If the kernel consists of multiples of a regular element `z` in the Jacobson radical,
a spanning family downstairs lifts to a basis upstairs when its size is at most the source rank.
The inverse image of the span of a subfamily has a basis obtained by multiplying
the complementary basis vectors by `z`. This produces the two frames for an
elementary modification over a base which may have zero divisors.
-/

public section

open Submodule
open scoped Pointwise

namespace Module.Basis

variable {ι R M : Type*}

section Scaling

variable [CommSemiring R] [AddCommMonoid M] [Module R M] (b : Basis ι R M)
  (s : Set ι) [DecidablePred (· ∈ s)] (z : R)

/-- Keeping the vectors indexed by `s` and scaling the others by `z` generates the sum
of the span of the retained vectors and `z` times the original span. -/
theorem span_range_ite_smul (v : ι → M) :
    span R (Set.range fun i ↦ (if i ∈ s then 1 else z) • v i) =
      span R (v '' s) ⊔ z • span R (Set.range v) := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, one_smul]
      exact mem_sup_left (subset_span (Set.mem_image_of_mem v hi))
    · rw [ite_eq_right hi]
      exact mem_sup_right (smul_mem_pointwise_smul _ _ _ (subset_span (Set.mem_range_self i)))
  · refine sup_le (span_le.mpr ?_) ?_
    · rintro _ ⟨i, hi, rfl⟩
      exact subset_span ⟨i, by simp [hi]⟩
    rw [smul_span]
    refine span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ z (subset_span ⟨i, by simp [hi]⟩)
    exact subset_span ⟨i, by simp [hi]⟩

/-- For regular `z`, the basis of `span R (b '' s) ⊔ z • ⊤` with vector `b i` for `i ∈ s`
and `z • b i` for `i ∉ s`. -/
noncomputable def modification (hz : IsRightRegular z) :
    Basis ι R (span R (b '' s) ⊔ z • (⊤ : Submodule R M) : Submodule R M) :=
  let w := fun i ↦ if i ∈ s then (1 : R) else z
  have hw : ∀ i, IsRightRegular (w i) := fun i ↦ by
    dsimp [w]
    split
    · exact isRegular_one.right
    · exact hz
  b.smulOfIsRightRegular w hw (by
    simpa only [b.span_eq] using span_range_ite_smul s z b)

@[simp]
theorem coe_modification_apply (hz : IsRightRegular z) (i : ι) :
    (b.modification s z hz i : M) = (if i ∈ s then 1 else z) • b i := by
  rw [modification, coe_smulOfIsRightRegular_apply]

/-- Coordinates of the inclusion are diagonal in the original and modified bases. -/
theorem repr_coe_eq_mul_modification_repr (hz : IsRightRegular z)
    (x : (span R (b '' s) ⊔ z • (⊤ : Submodule R M) : Submodule R M)) (i : ι) :
    b.repr (x : M) i = (if i ∈ s then 1 else z) * (b.modification s z hz).repr x i := by
  rw [modification, mul_comm, repr_coe_eq_smulOfIsRightRegular_repr_mul b _ _ _]

end Scaling

section Reduction

variable {A N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]

section

variable [Semiring A] [Module A N] {σ : R →+* A} [RingHomSurjective σ]
  (f : M →ₛₗ[σ] N)

/-- Let `M` be finite and `f` a surjective semilinear map over a surjective ring map,
with kernel `z • ⊤` for a regular element `z` of the Jacobson radical. A spanning family of size
at most `finrank R M` in the target lifts to a basis of `M`. The inverse image of the span
of a subfamily has diagonal entries one on its indices and `z` elsewhere. -/
theorem exists_basis_comap_span_image [Fintype ι] [Module.Finite R M]
    (b : ι → N) (hb : ⊤ ≤ span A (Set.range b))
    (hf : Function.Surjective f) {z : R} (hz : IsRightRegular z)
    (hj : z ∈ Ring.jacobson R) (hk : f.ker = z • (⊤ : Submodule R M))
    (hr : Fintype.card ι ≤ finrank R M) (s : Set ι) [DecidablePred (· ∈ s)] :
    ∃ (e : Basis ι R M) (d : Basis ι R ((span A (b '' s)).comap f)),
      (∀ i, f (e i) = b i) ∧ ∀ i, (d i : M) = (if i ∈ s then 1 else z) • e i := by
  choose v hv using fun i ↦ hf (b i)
  obtain ⟨e, he⟩ := exists_coe_eq_of_ker_le f
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr hj)
    (by rw [hk, ideal_span_singleton_smul]) hr v (by
      rw [show f ∘ v = b from funext hv]; exact hb)
  have he' : ∀ i, f (e i) = b i := by rw [he]; exact hv
  have hp : (span A (b '' s)).comap f = span R (e '' s) ⊔ f.ker := by
    rw [← comap_map_eq, map_span, Set.image_image]
    simp_rw [he']
  rw [hk] at hp
  refine ⟨e, (e.modification s z hz).map (LinearEquiv.ofEq _ _ hp.symm), he', fun i ↦ ?_⟩
  rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  exact e.coe_modification_apply s z hz i

end

variable [CommRing A] [Module A N] {σ : R →+* A} [RingHomSurjective σ]
  (f : M →ₛₗ[σ] N) {κ : Type*} {P : Submodule A N}

/-- Let `M` be a finite `R`-module and `f : M → N` a surjection semilinear over a surjective
ring map `R → A`. Suppose its kernel is `z • ⊤`, where `z` is regular and lies in the
Jacobson radical, and the rank of `N` is at most that of `M`. For bases `u` of `P` and `v` of
`N ⧸ P`, we get a lift `e` to a basis of `M` and a basis `d` of the inverse image of `P` in which
the inclusion is diagonal, with entries `1` on indices of `u` and `z` on indices of `v`. -/
theorem exists_basis_comap_of_quotient
    [Module.Finite R M]
    (hf : Function.Surjective f) {z : R} (hz : IsRightRegular z)
    (hj : z ∈ Ring.jacobson R) (hk : f.ker = z • (⊤ : Submodule R M))
    (hr : finrank A N ≤ finrank R M) (u : Basis ι A P) (v : Basis κ A (N ⧸ P)) :
    ∃ (e : Basis (ι ⊕ κ) R M) (d : Basis (ι ⊕ κ) R (P.comap f)),
      (∀ i, f (e (.inl i)) = u i) ∧ (∀ j, P.mkQ (f (e (.inr j))) = v j) ∧
      (∀ i, (d (.inl i) : M) = e (.inl i)) ∧ ∀ j, (d (.inr j) : M) = z • e (.inr j) := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · have := Module.subsingleton A N
    have := Module.subsingleton A (N ⧸ P)
    have htop : (⊤ : Submodule R M) = ⊥ := by
      apply eq_bot_of_le_smul_of_le_jacobson (Ideal.span {z}) _ Finite.fg_top
      · rw [ideal_span_singleton_smul, ← hk]
        exact fun _ _ ↦ LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj)
    have : Subsingleton M := subsingleton_of_forall_eq 0 fun x ↦
      (Submodule.mem_bot R).mp (htop ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule R M)))
    rcases subsingleton_or_nontrivial R with _ | _
    · exact ⟨.ofRepr (.ofSubsingleton _ _), .ofRepr (.ofSubsingleton _ _),
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
    rw [finrank_subsingleton, finrank_zero_of_subsingleton] at hr
    exact absurd hr (by decide)
  let c := u.sumQuot v
  have : Module.Finite A N := Module.Finite.of_surjective f hf
  have : Finite (ι ⊕ κ) := Module.Finite.finite_basis c
  let := Fintype.ofFinite (ι ⊕ κ)
  have hp : span A (c '' Set.range Sum.inl) = P := by
    rw [← Set.range_comp, show c ∘ Sum.inl = fun i ↦ (u i : N) from funext (u.sumQuot_inl v),
      u.span_range_coe]
  obtain ⟨e, d, he, hd⟩ := exists_basis_comap_span_image f c c.span_eq.ge hf hz hj hk
    ((finrank_eq_card_basis c).symm.le.trans hr) (Set.range Sum.inl)
  refine ⟨e, d.map (LinearEquiv.ofEq _ _ (congrArg (comap f) hp)),
    fun i ↦ (he _).trans (u.sumQuot_inl v i), fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [he, Submodule.mkQ_apply]
    exact u.sumQuot_inr v j
  · rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply]
    simp [hd]
  · rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply]
    simp [hd]

end Reduction

end Module.Basis
