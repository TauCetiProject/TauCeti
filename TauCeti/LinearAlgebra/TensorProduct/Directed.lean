/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Tensor products and directed unions of submodules

Every tensor belongs to the image of a member of a nonempty directed family of submodules
whose supremum is the whole module. In particular, finitely generated submodules suffice.

## Main results

* `TauCeti.exists_mem_range_lTensor_of_directed`: exhaustion by directed submodules.
* `TauCeti.exists_fg_mem_range_lTensor`: exhaustion by finitely generated submodules.

## References

* Temkin (2017), Lemma 2.4.2(i)–(ii), p. 107 (application to filtered unions).
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {R A M ι : Type*} [CommSemiring R]
variable [AddCommMonoid A] [Module R A] [AddCommMonoid M] [Module R M]

/-- For a nonempty directed family of submodules with supremum the whole module, every tensor
belongs to the range of the tensor product of one of the inclusions with the identity. -/
theorem exists_mem_range_lTensor_of_directed [Nonempty ι] (P : ι → Submodule R M)
    (hd : Directed (· ≤ ·) P) (hP : (⨆ i, P i) = ⊤) (z : A ⊗[R] M) :
    ∃ i, z ∈ LinearMap.range ((P i).subtype.lTensor A) := by
  have hmono (i j : ι) (h : P i ≤ P j) :
      LinearMap.range ((P i).subtype.lTensor A) ≤
        LinearMap.range ((P j).subtype.lTensor A) := by
    have hc : ((P j).subtype.lTensor A).comp ((Submodule.inclusion h).lTensor A) =
        (P i).subtype.lTensor A := by
      apply TensorProduct.ext'
      intro a m
      simp
    rintro _ ⟨x, rfl⟩
    exact ⟨(Submodule.inclusion h).lTensor A x, DFunLike.congr_fun hc x⟩
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
      have hm : m ∈ ⨆ i, P i := by rw [hP]; exact Submodule.mem_top
      obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed P hd).mp hm
      exact ⟨i, a ⊗ₜ[R] (⟨m, hi⟩ : P i), by simp⟩
  | add x y hx hy =>
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      obtain ⟨k, hik, hjk⟩ := hd i j
      exact ⟨k, add_mem (hmono i k hik hi) (hmono j k hjk hj)⟩

/-- Every tensor belongs to the image of the inclusion of some finitely generated submodule
of the right factor after tensoring with the left factor. -/
theorem exists_fg_mem_range_lTensor (z : A ⊗[R] M) :
    ∃ P : Submodule R M, P.FG ∧ z ∈ LinearMap.range (P.subtype.lTensor A) := by
  classical
  let P (s : Finset M) : Submodule R M := Submodule.span R (s : Set M)
  have hd : Directed (· ≤ ·) P := by
    intro s t
    exact ⟨s ∪ t, Submodule.span_mono (by simp), Submodule.span_mono (by simp)⟩
  have hP : (⨆ s, P s) = ⊤ := by
    apply top_unique
    intro m _
    exact le_iSup P {m} (Submodule.subset_span (by simp))
  obtain ⟨s, hs⟩ := exists_mem_range_lTensor_of_directed P hd hP z
  exact ⟨P s, ⟨s, rfl⟩, hs⟩

end TauCeti
