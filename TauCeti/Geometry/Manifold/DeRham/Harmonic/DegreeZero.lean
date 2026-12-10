/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic

/-!
# The Hodge decomposition of functions

Let `M` be a compact oriented manifold of positive dimension `m` without boundary, with a smooth
Riemannian metric. This file proves the Hodge decomposition in degree zero: every smooth function
is a harmonic function plus a coexact function,

`f = h + d*b`, `h` locally constant, `b` a smooth one-form

(`TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`). The two summands are independent
(`TauCeti.disjoint_closedForms_coexactForms`), so the harmonic and the coexact functions are
complementary subspaces (`TauCeti.isCompl_harmonicForms_coexactForms_zero`). There are no exact
functions, so this is the degree-zero case of
`TauCeti.harmonicForms_sup_exactForms_sup_coexactForms_eq_top`.

The proof uses no elliptic theory beyond the Hodge theorem in the top degree
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_top`). The top form `⋆f` is closed, so it is
a harmonic top form `h'` plus an exact form `dα`. Applying the Hodge star again gives
`f = ⋆h' - ⋆dα`, where `⋆h'` is a harmonic function and `⋆dα = ± d*(⋆α)` is coexact
(`TauCeti.SmoothForm.hodgeStar_mextDeriv`).

## Main results

* `TauCeti.harmonicForms_sup_coexactForms_eq_top_zero`: every smooth function is harmonic plus
  coexact.
* `TauCeti.isCompl_harmonicForms_coexactForms_zero`: the harmonic and the coexact functions are
  complementary.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8 (the Hodge decomposition).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m l : ℕ}

/-- **The Hodge decomposition of functions.** On a compact oriented manifold of positive dimension
without boundary, with a smooth Riemannian metric, every smooth function is the sum of a harmonic
function and a coexact function `d*b`. -/
theorem harmonicForms_sup_coexactForms_eq_top_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + (l + 1) = m) : harmonicForms o hl ⊔ coexactForms o hl = ⊤ := by
  obtain rfl : m = l + 1 := by omega
  refine eq_top_iff.2 fun f _ ↦ ?_
  have hm : l + 1 + 0 = l + 1 := rfl
  -- The top form `⋆f` is closed, since there are no nonzero forms above the top degree.
  have hτ : SmoothForm.hodgeStar o hl f ∈ closedForms I M (l + 1) :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero I _).2 <| SmoothForm.eq_zero_of_finrank_lt
      (by simpa using (o.card_eq.symm.trans (Fintype.card_fin _)).le) _
  -- By the Hodge theorem in the top degree, `⋆f = h' - dα` with `h'` harmonic.
  obtain ⟨h', hh'⟩ := (harmonicForms.toDeRhamCohomology_bijective_top o hm).2
    (deRhamCohomology.mk I (l + 1) ⟨_, hτ⟩)
  rw [harmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff,
    exactForms_succ] at hh'
  obtain ⟨α, hα⟩ := hh'
  -- Applying `⋆` once more, `f = ⋆h' - ⋆dα`.
  have hf : f = SmoothForm.hodgeStar o hm h' - SmoothForm.hodgeStar o hm (mextDerivₗ I l α) := by
    rw [hα, map_sub, sub_sub_cancel, SmoothForm.hodgeStar_hodgeStar, zero_mul, pow_zero,
      one_smul]
  rw [hf, SmoothForm.hodgeStar_mextDeriv o (show l + (0 + 1) = l + 1 by omega)
    (show 0 + 1 + l = l + 1 by omega) hm]
  exact sub_mem (Submodule.mem_sup_left (hodgeStar_mem_harmonicForms o hm hl h'.property))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _
      ((mem_coexactForms_add_one o hl _).2 ⟨_, rfl⟩)))

/-- **The Hodge decomposition of functions is direct.** On a compact oriented manifold of positive
dimension without boundary, with a smooth Riemannian metric, the harmonic and the coexact functions
are complementary subspaces of the smooth functions. -/
theorem isCompl_harmonicForms_coexactForms_zero (o : Manifold.Orientation I M (Fin m))
    (hl : 0 + (l + 1) = m) : IsCompl (harmonicForms o hl) (coexactForms o hl) :=
  ⟨(disjoint_closedForms_coexactForms o hl).mono_left (harmonicForms_le_closedForms o hl),
    codisjoint_iff.2 (harmonicForms_sup_coexactForms_eq_top_zero o hl)⟩

end TauCeti
