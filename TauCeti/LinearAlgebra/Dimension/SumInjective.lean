/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Independent families of maps into the range of a finite-dimensional space

If linear maps `gᵢ : Vᵢ → W'` from finitely many vector spaces have an injective sum
`(vᵢ)ᵢ ↦ ∑ᵢ gᵢ vᵢ`, and all take values in the range of a linear map `f : W → W'` from a
finite-dimensional space, then every `Vᵢ` is finite-dimensional and `∑ᵢ dim Vᵢ ≤ dim W`
(`TauCeti.finite_and_sum_finrank_le_of_injective`). This is how a lower bound on the dimension of an
image is read off from independent families inside it.
-/

public section

open Module

namespace TauCeti

/-- If the sum of linear maps from finitely many vector spaces is injective, with values in the
range of a map from a finite-dimensional space `W`, then these spaces are finite-dimensional and the
sum of their dimensions is at most that of `W`. -/
theorem finite_and_sum_finrank_le_of_injective {k : Type*} [DivisionRing k] {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] {W W' : Type*}
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] [Module.Finite k W]
    (g : ∀ i, V i →ₗ[k] W') (f : W →ₗ[k] W') (hg : ∀ i v, g i v ∈ LinearMap.range f)
    (hinj : Function.Injective fun v : ∀ i, V i ↦ ∑ i, g i (v i)) :
    (∀ i, Module.Finite k (V i)) ∧ ∑ i, finrank k (V i) ≤ finrank k W := by
  classical
  let φ : (∀ i, V i) →ₗ[k] LinearMap.range f :=
    ∑ i, (g i).codRestrict (LinearMap.range f) (hg i) ∘ₗ LinearMap.proj i
  have hφ : Function.Injective φ := fun v w h ↦ hinj <| by
    simpa [φ, LinearMap.sum_apply] using congrArg Subtype.val h
  have := Module.Finite.of_injective φ hφ
  have hfin (i : ι) : Module.Finite k (V i) :=
    Module.Finite.of_injective (LinearMap.single k V i) (Pi.single_injective i)
  refine ⟨hfin, ?_⟩
  rw [← Module.finrank_pi_fintype]
  exact (LinearMap.finrank_le_finrank_of_injective hφ).trans f.finrank_range_le

end TauCeti
