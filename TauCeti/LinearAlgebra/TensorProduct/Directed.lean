/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Algebra.Colimit.TensorProduct
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Tensor products and directed unions of submodules

Let a nonempty directed family of submodules of `M` have the whole module as its supremum. Then
every finite set of tensors in `A ⊗[R] M` lies in the image of `A ⊗[R] P` for one member `P` of the
family. No flatness is needed.

For a linear map between two exhausted modules, injectivity after tensoring can be tested
on cofinally many restrictions. In particular, stagewise splittings suffice, even when
they do not commute with the transition maps.

## Main results

* `TensorProduct.exists_subset_range_lTensor_subtype_of_directed`: the statement for a finite set
  of tensors.
* `TensorProduct.exists_mem_range_lTensor_subtype_of_directed`: the statement for one tensor.
* `LinearMap.rTensor_injective_of_cofinal_restrict`: the finite witness criterion.
* `LinearMap.lTensor_injective_of_directed`: the criterion for two directed exhaustions.
* `LinearMap.lTensor_injective_of_split_exhaustion`: the case of split restrictions.

## References

* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. (2) 186
  (2017), Lemma 2.4.2, p. 107, for the application to filtered unions.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable {R A M ι : Type*} [CommSemiring R]
variable [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M]

/-- For a nonempty directed family of submodules with supremum the whole module, every finite set
of tensors lies in the range of the tensor product of one of the inclusions with the identity. -/
theorem exists_subset_range_lTensor_subtype_of_directed [Nonempty ι] (P : ι → Submodule R M)
    (hd : Directed (· ≤ ·) P) (hP : ⨆ i, P i = ⊤) (s : Set (A ⊗[R] M)) (hs : s.Finite) :
    ∃ i, s ⊆ LinearMap.range ((P i).subtype.lTensor A) := by
  obtain ⟨N, hN, hsN⟩ := exists_finite_submodule_right_of_setFinite s hs
  obtain ⟨k, hle⟩ := (Module.Finite.iff_fg.1 hN).exists_le_of_le_iSup hd (hP ▸ le_top)
  refine ⟨k, hsN.trans ?_⟩
  rw [← Submodule.subtype_comp_inclusion _ _ hle, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_le_range _ _

/-- For a nonempty directed family of submodules with supremum the whole module, every tensor
lies in the range of the tensor product of one of the inclusions with the identity. -/
theorem exists_mem_range_lTensor_subtype_of_directed [Nonempty ι] (P : ι → Submodule R M)
    (hd : Directed (· ≤ ·) P) (hP : ⨆ i, P i = ⊤) (z : A ⊗[R] M) :
    ∃ i, z ∈ LinearMap.range ((P i).subtype.lTensor A) := by
  simpa using exists_subset_range_lTensor_subtype_of_directed P hd hP {z} (Set.finite_singleton z)

end TensorProduct

namespace LinearMap

variable {R A M N ι κ : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A tensor equality in the target can be witnessed on a finitely generated submodule.
Consequently it is enough to check injectivity after tensoring on restrictions containing
arbitrary finitely generated pieces of both modules. -/
theorem rTensor_injective_of_cofinal_restrict (f : M →ₗ[R] N)
    (h : ∀ (U : Submodule R M) (V : Submodule R N), U.FG → V.FG →
      ∃ (P : Submodule R M) (Q : Submodule R N) (e : P ≤ Q.comap f),
        U ≤ P ∧ V ≤ Q ∧ Function.Injective ((f.restrict e).rTensor A)) :
    Function.Injective (f.rTensor A) := by
  intro x y he
  obtain ⟨U, hU, hs⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype {x, y} (by simp)
  obtain ⟨u, rfl⟩ := hs (.inl rfl)
  obtain ⟨v, rfl⟩ := hs (.inr rfl)
  simp_rw [← rTensor_comp_apply, show f ∘ₗ U.subtype = (U.map f).subtype ∘ₗ f.submoduleMap U
    by ext; simp, rTensor_comp_apply] at he
  obtain ⟨V, hV, _, hv⟩ := (hU.map f).exists_rTensor_fg_inclusion_eq he
  obtain ⟨P, Q, e, hp, hq, hi⟩ := h U V hU hV
  have hw := congrArg ((V.inclusion hq).rTensor A) hv
  simp only [← rTensor_comp_apply] at hw
  have huv : (U.inclusion hp).rTensor A u = (U.inclusion hp).rTensor A v := by
    apply hi
    rw [← rTensor_comp_apply, ← rTensor_comp_apply]
    -- Both composites send an element of U to its image under f, viewed in Q.
    exact hw
  rw [← Submodule.subtype_comp_inclusion _ _ hp, rTensor_comp_apply, rTensor_comp_apply, huv]

/-- Injectivity after tensoring on cofinally many restrictions between two directed
exhaustions implies injectivity after tensoring on the whole map. The two exhaustions
may use different index types. -/
theorem lTensor_injective_of_directed [Nonempty ι] [Nonempty κ] (f : M →ₗ[R] N)
    (P : ι → Submodule R M) (Q : κ → Submodule R N)
    (hp : Directed (· ≤ ·) P) (hq : Directed (· ≤ ·) Q)
    (hP : ⨆ i, P i = ⊤) (hQ : ⨆ j, Q j = ⊤)
    (h : ∀ i j, ∃ (k : ι) (l : κ) (e : P k ≤ (Q l).comap f),
      P i ≤ P k ∧ Q j ≤ Q l ∧ Function.Injective ((f.restrict e).lTensor A)) :
    Function.Injective (f.lTensor A) := by
  apply (f.lTensor_inj_iff_rTensor_inj A).mpr
  apply rTensor_injective_of_cofinal_restrict
  intro U V hU hV
  obtain ⟨i, hi⟩ := hU.exists_le_of_le_iSup hp (hP ▸ le_top)
  obtain ⟨j, hj⟩ := hV.exists_le_of_le_iSup hq (hQ ▸ le_top)
  obtain ⟨k, l, e, hik, hjl, hinj⟩ := h i j
  exact ⟨P k, Q l, e, hi.trans hik, hj.trans hjl,
    ((f.restrict e).lTensor_inj_iff_rTensor_inj A).mp hinj⟩

/-- A map split on every stage of a pair of increasing exhaustions stays injective after
tensoring with any module. Retractions may be chosen independently at each stage. -/
theorem lTensor_injective_of_split_exhaustion [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (f : M →ₗ[R] N) {P : ι → Submodule R M} {Q : ι → Submodule R N}
    (hp : Monotone P) (hq : Monotone Q)
    (hP : ⨆ i, P i = ⊤) (hQ : ⨆ i, Q i = ⊤)
    (e : ∀ i, P i ≤ (Q i).comap f)
    (h : ∀ i, ∃ g : Q i →ₗ[R] P i, g ∘ₗ f.restrict (e i) = LinearMap.id) :
    Function.Injective (f.lTensor A) := by
  apply f.lTensor_injective_of_directed P Q hp.directed_le hq.directed_le hP hQ
  intro i j
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  obtain ⟨g, hg⟩ := h k
  refine ⟨k, k, e k, hp hi, hq hj, Function.LeftInverse.injective (g := g.lTensor A) ?_⟩
  intro x
  rw [← lTensor_comp_apply, hg, lTensor_id, id_apply]

end LinearMap
