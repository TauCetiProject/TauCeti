/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Descent for finite-dimensional coordinate images

Let `φ : V →ₗ[L] (ι → L)` have finite-dimensional image, stable under coordinatewise
application of a family `a : G → L → L` of maps fixing zero and one. Then vectors whose
coordinates are fixed by every `a g` span `V`. If `V` is finite-dimensional, these vectors
contain a basis. Neither index type needs to be finite, and `φ` need not be injective.

## Main results

* `LinearMap.span_setOf_forall_apply_eq_eq_top`: vectors with fixed coordinates span.
* `LinearMap.exists_basis_forall_apply_eq`: a basis with fixed coordinates.

## Proof

Apply `Module.Dual.exists_bijective_pi_of_iInf_ker_eq_bot` to the image of `φ` to select
coordinates identifying it with a finite power of `L`. Pull back the standard basis.
Stability supplies a preimage `w` of each coordinatewise transformed basis function. Since
`a g` fixes zero and one, agreement on the selected coordinates forces `w` to equal the
original basis vector. Finally, `Submodule.span_preimage_eq` lifts spanning to `V`, including
the kernel, whose coordinates are zero.
-/

public section

open Module

namespace LinearMap

variable {ι V G L : Type*} [Field L]

section Span

variable [AddCommMonoid V] [Module L V]

/-- **Coordinatewise descent, spanning form.** If the finite-dimensional image of `φ` is
stable under coordinatewise application of maps `a g` fixing zero and one, then vectors
whose coordinates are fixed by every `a g` span the source. -/
theorem span_setOf_forall_apply_eq_eq_top (φ : V →ₗ[L] ι → L)
    [FiniteDimensional L (range φ)] (a : G → L → L)
    (h0 : ∀ g, a g 0 = 0) (h1 : ∀ g, a g 1 = 1)
    (hG : ∀ (g : G) (v : V), ∃ w, φ w = fun i ↦ a g (φ v i)) :
    Submodule.span L {v | ∀ (g : G) i, a g (φ v i) = φ v i} = ⊤ := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup L
  let ψ := (range φ).subtype
  obtain ⟨c, -, hc⟩ := Dual.exists_bijective_pi_of_iInf_ker_eq_bot
    (fun i ↦ LinearMap.proj i ∘ₗ ψ) (by
      rw [← ker_pi, pi_proj_comp]
      exact ker_eq_bot_of_injective (Submodule.injective_subtype _))
  let e := LinearEquiv.ofBijective _ hc
  have he (v : range φ) (k' : Fin (finrank L (range φ))) : e v k' = ψ v (c k') := by
    simp [e]
  let b := (Pi.basisFun L _).map e.symm
  have hb : ∀ k (g : G) i, a g (ψ (b k) i) = ψ (b k) i := by
    intro k g i
    obtain ⟨v, hv⟩ := mem_range.mp (b k).property
    obtain ⟨w, hw⟩ := hG g v
    let w' : range φ := ⟨φ w, mem_range_self φ w⟩
    have hw' : ψ w' = fun i ↦ a g (ψ (b k) i) := by simpa [ψ, w', hv] using hw
    -- Stability gives a preimage; the selected coordinates force it to be `b k`.
    have hwk : w' = b k := e.injective <| funext fun k' ↦ by
      have hb : e (b k) = Pi.single k 1 := by simp [b]
      rw [he, congr_fun hw', ← he, hb, Pi.single_apply]
      split_ifs <;> simp [h0, h1]
    rw [← congr_fun hw' i, hwk]
  let T := {v : range φ | ∀ (g : G) i, a g (ψ v i) = ψ v i}
  have hT : Submodule.span L T = ⊤ := eq_top_iff.mpr <| b.span_eq ▸
    Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact hb k)
  -- Fixed coordinates of `v` are fixed coordinates of its image in `range φ`.
  have hpre : {v : V | ∀ (g : G) i, a g (φ v i) = φ v i} = φ.rangeRestrict ⁻¹' T := by
    ext v
    simp [T, ψ]
  rw [hpre, Submodule.span_preimage_eq (s := T) ⟨0, by simp [T, h0]⟩ (by
    rw [range_rangeRestrict]; exact Set.subset_univ _), hT, Submodule.comap_top]

end Span

variable [AddCommGroup V] [Module L V]

/-- **Coordinatewise descent.** A finite-dimensional space whose coordinate image under `φ`
is stable under coordinatewise application of maps `a g` fixing zero and one has a basis
whose coordinates are fixed by every `a g`. -/
theorem exists_basis_forall_apply_eq (φ : V →ₗ[L] ι → L) [FiniteDimensional L V]
    (a : G → L → L) (h0 : ∀ g, a g 0 = 0) (h1 : ∀ g, a g 1 = 1)
    (hG : ∀ (g : G) (v : V), ∃ w, φ w = fun i ↦ a g (φ v i)) :
    ∃ b : Basis (Fin (finrank L V)) L V, ∀ k (g : G) i, a g (φ (b k) i) = φ (b k) i := by
  let b := Basis.ofSpan (φ.span_setOf_forall_apply_eq_eq_top a h0 h1 hG).ge
  exact ⟨b.reindex (b.indexEquiv (finBasis L V)), fun k ↦
    Basis.ofSpan_subset _ ⟨_, (b.reindex_apply _ k).symm⟩⟩

end LinearMap
