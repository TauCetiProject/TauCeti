/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.EntryFamily
import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Testing smoothness on matrix entries

For a family of points of an affine group with a closed immersion into a general linear group,
it suffices to test regular functions on the entries of the matrix and of its inverse. The
coefficient map allows one to evaluate in a chosen embedding of the field of definition.
-/

public section

open WithConv
open scoped ContDiff Manifold

namespace TauCeti.GeneralLinear.ClosedImmersion

variable {k R H : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [Semiring H] [HopfAlgebra k H] (e : ClosedImmersion k H)
  {𝕜 E B M S : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace B] {I : ModelWithCorners 𝕜 E B} [TopologicalSpace M] [ChartedSpace B M]
  [NormedRing S] [NormedAlgebra 𝕜 S] {n : ℕ∞ω}

open scoped IsMulCommutative in
/-- A family of points evaluates every regular function to a `C^n` function if and only if
the entries and inverse entries are `C^n` after applying the same coefficient map. -/
theorem contMDiff_eval_iff (σ : R →+* S) (p : M → WithConv (H →ₐ[k] R)) :
    (∀ a : H, ContMDiff I 𝓘(𝕜, S) n fun x ↦ σ ((p x).ofConv a)) ↔
      ∀ i j : Fin e.dim,
        (ContMDiff I 𝓘(𝕜, S) n fun x ↦ σ ((e.onPoints R (p x)).val i j)) ∧
        (ContMDiff I 𝓘(𝕜, S) n fun x ↦ σ ((e.onPoints R (p x)⁻¹).val i j)) := by
  have : IsMulCommutative H := e.surjective.isMulCommutative
  let : CommRing H := (algebraMap k H).commSemiringToCommRing
  simp only [onPoints_apply, WithConv.algHom_inv_apply]
  constructor
  · exact fun h i j ↦ ⟨h _, h _⟩
  intro h a
  have ha : a ∈ (⊤ : Subalgebra k H) := Algebra.mem_top
  rw [← adjoin_range_entryFamily e.surjective] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩ | ⟨i, j⟩, rfl⟩ := hx
    · rw [entryFamily_inl]
      exact (h i j).1
    · rw [entryFamily_inr, BialgHomClass.map_antipode]
      exact (h i j).2
  | algebraMap r =>
    simp only [AlgHomClass.commutes]
    exact contMDiff_const
  | add a b _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul a b _ _ ha hb =>
    simp only [map_mul]
    exact contDiff_mul.contMDiff.comp (ha.prodMk_space hb)

end TauCeti.GeneralLinear.ClosedImmersion
