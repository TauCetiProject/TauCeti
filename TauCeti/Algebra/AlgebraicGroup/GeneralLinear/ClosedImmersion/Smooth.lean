/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Testing smoothness on matrix entries

For a family of points of an affine monoid with a closed immersion into a general linear group,
it suffices to test regular functions on the entries of the matrix and of its inverse. The
coefficient map allows one to evaluate in a chosen embedding of the field of definition.
The inverse is taken in the matrix group, so the target bialgebra needs no antipode.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.GeneralLinear.ClosedImmersion

variable {k R H : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [Semiring H] [Bialgebra k H] (e : ClosedImmersion k H)
  {𝕜 E B M S : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace B] {I : ModelWithCorners 𝕜 E B} [TopologicalSpace M] [ChartedSpace B M]
  [NormedRing S] [NormedAlgebra 𝕜 S] {n : ℕ∞ω}

/-- A family of points evaluates every regular function to a `C^n` function if and only if
the entries and inverse entries are `C^n` after applying the same coefficient map. -/
theorem contMDiff_eval_iff (σ : R →+* S) (p : M → WithConv (H →ₐ[k] R)) :
    (∀ a : H, ContMDiff I 𝓘(𝕜, S) n fun x ↦ σ ((p x).ofConv a)) ↔
      ∀ i j : Fin e.dim,
        (ContMDiff I 𝓘(𝕜, S) n fun x ↦ σ ((e.onPoints R (p x)).val i j)) ∧
        (ContMDiff I 𝓘(𝕜, S) n fun x ↦ σ (((e.onPoints R (p x))⁻¹).val i j)) := by
  simp_rw [onPoints_apply, onPoints_eq, coe_inv_pointsMulEquiv_apply,
    BialgHom.mapDomain_apply_apply]
  constructor
  · exact fun h i j ↦ ⟨h _, h _⟩
  intro h a
  obtain ⟨a, rfl⟩ := e.surjective a
  have ha : a ∈ (⊤ : Subalgebra k (coordinateHopfAlgebra k e.dim)) := Algebra.mem_top
  rw [← adjoin_coordinateHopfAlgebra_X_union_antipode_X k e.dim] at ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩ := hx
    · simpa only [genericMatrix_apply] using (h i j).1
    · exact (h i j).2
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
