/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis

/-!
# Families placed factorwise in a product

Given a family of vectors `f k : ι k → X k` of every factor of a product `∀ k, X k`, placing each
vector in its own factor with `Pi.single` gives a family of vectors of the product indexed by the
disjoint union `Σ k, ι k`. This file records how injectivity, spanning, linear independence and
additive closures pass from the families of the factors to this family of the product.

## Main results

* `Pi.injective_sigma_single`: injective families with no zero member give an injective family.
* `Submodule.span_range_sigma_single_eq_top`: over finitely many factors, families spanning every
  factor give a family spanning the product.
* `Pi.linearIndepOn_sigma_single`: independent families give an independent family.
* `Pi.single_mem_closure_image_sigma_single`: a vector of the additive closure of a family of one
  factor, placed in that factor, lies in the additive closure of the family of the product.
-/

public section

open Function Set

variable {κ : Type*} {ι X : κ → Type*} [DecidableEq κ]

namespace Pi

/-- A family of vectors of the factors, each placed in its own factor of the product, is injective
on the disjoint union of the index types when every member is injective and nonzero. -/
theorem injective_sigma_single [∀ k, Zero (X k)] {f : ∀ k, ι k → X k}
    (hf : ∀ k, Injective (f k)) (h0 : ∀ k i, f k i ≠ 0) :
    Injective fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) : ∀ k, X k) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ h
  obtain rfl : l = k := by
    by_contra hlk
    have := congr_fun h k
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne' hlk] at this
    exact h0 k i this
  exact congrArg (Sigma.mk _) (hf _ (Pi.single_injective _ h))

/-- Independent families of the factors, each placed in its own factor, form an independent family
on the disjoint union of the index sets. -/
theorem linearIndepOn_sigma_single [Fintype κ] {R : Type*} [Semiring R] [∀ k, AddCommMonoid (X k)]
    [∀ k, Module R (X k)] {f : ∀ k, ι k → X k} {s : ∀ k, Finset (ι k)}
    (hf : ∀ k, LinearIndepOn R (f k) (s k)) :
    LinearIndepOn R (fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) : ∀ k, X k))
      (Finset.univ.sigma s : Finset (Σ k, ι k)) := by
  -- An index of the set `Finset.univ.sigma s` is an index `⟨k, i⟩` with `i` in the set `s k`.
  have hφ : Injective fun i : ((Finset.univ.sigma s : Finset (Σ k, ι k)) : Set (Σ k, ι k)) ↦
      (⟨i.val.fst, ⟨i.val.snd, Finset.mem_coe.mpr (Finset.mem_sigma.mp i.property).2⟩⟩ :
        Σ k, (s k : Set (ι k))) := by
    rintro ⟨⟨k, i⟩, hi⟩ ⟨⟨l, j⟩, hj⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [heq_eq_eq, Subtype.mk.injEq] at h
    subst h
    rfl
  exact linearIndependent_restrict_iff.mp <|
    (Pi.linearIndependent_single (fun k (i : (s k : Set (ι k))) ↦ f k i)
      fun k ↦ (hf k).linearIndependent).comp _ hφ

/-- A vector of the additive closure of a family of vectors of the factor `k`, placed in that
factor, lies in the additive closure of the family on the disjoint union of the index sets. -/
theorem single_mem_closure_image_sigma_single [Fintype κ] [∀ k, AddZeroClass (X k)]
    {f : ∀ k, ι k → X k} {s : ∀ k, Finset (ι k)} {k : κ} {x : X k}
    (hx : x ∈ AddSubmonoid.closure (f k '' s k)) :
    Pi.single k x ∈ AddSubmonoid.closure ((fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) :
      ∀ k, X k)) '' (Finset.univ.sigma s : Finset (Σ k, ι k))) := by
  have h := AddSubmonoid.mem_map_of_mem (AddMonoidHom.single X k) hx
  rw [AddMonoidHom.map_mclosure, AddMonoidHom.coe_single] at h
  refine AddSubmonoid.closure_mono ?_ h
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact ⟨⟨k, i⟩, by simpa using hi, rfl⟩

end Pi

namespace Submodule

/-- Vectors spanning every factor span the product once placed in their factors. -/
theorem span_range_sigma_single_eq_top [Finite κ] {R : Type*} [Semiring R]
    [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)] {f : ∀ k, ι k → X k}
    (hf : ∀ k, span R (range (f k)) = ⊤) :
    span R (range fun i : Σ k, ι k ↦ (Pi.single i.1 (f i.1 i.2) : ∀ k, X k)) = ⊤ := by
  rw [eq_top_iff, ← LinearMap.iSup_range_single, iSup_le_iff]
  rintro k _ ⟨x, rfl⟩
  have hx := mem_map_of_mem (f := LinearMap.single R X k) ((hf k).ge (mem_top (x := x)))
  rw [map_span, LinearMap.coe_single] at hx
  refine span_mono ?_ hx
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨⟨k, i⟩, rfl⟩

end Submodule
