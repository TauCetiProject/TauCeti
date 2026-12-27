/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Homogeneity at infinity on products

For a noncompact second factor, every vertical fibre escapes any given compact subset
of the product. Thus the homogeneity equation for a function pulled back from the first
factor must hold everywhere on that factor. This explains the global homogeneity condition
in the straightening step for products of Liouville sectors (Ganatra, Pardon and Shende,
*Covariantly functorial wrapped Floer theory on Liouville sectors*, Lemma 2.21).
-/

public section

open Set Filter
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- A compactly supported function is homogeneous at infinity of every degree. -/
theorem IsHomogeneousAtInfinity.of_hasCompactSupport {F : M → ℝ} (hF : HasCompactSupport F)
    (Z : (x : M) → TangentSpace I x) (α : ℝ) : IsHomogeneousAtInfinity Z α F := by
  refine isHomogeneousAtInfinity_iff_exists_isCompact.mpr ⟨_, hF.isCompact, ?_⟩
  intro x hx
  have h := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [h.mvfderiv_eq, h.eq_of_nhds]
  simp

variable [NoncompactSpace N] (Y : (y : N) → TangentSpace J y)

/-- On a product with a noncompact factor, homogeneity at infinity of a pullback along
the first projection detects global homogeneity on the first factor. -/
theorem isHomogeneousAtInfinity_comp_fst_iff {Z : (x : M) → TangentSpace I x}
    {α : ℝ} {F : M → ℝ} :
    IsHomogeneousAtInfinity (Manifold.prodVectorField Z Y) α (F ∘ Prod.fst) ↔
      ∀ x, mvfderiv I F x (Z x) = α * F x := by
  constructor
  · intro h x
    obtain ⟨K, hK, heq⟩ := isHomogeneousAtInfinity_iff_exists_isCompact.mp h
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).mp (hK.image continuous_snd).ne_univ
    have hp := heq (x, y) (fun hxy ↦ hy ⟨(x, y), hxy, rfl⟩)
    rw [mvfderiv_comp_fst_apply, Manifold.prodVectorField_fst] at hp
    exact hp
  · intro h
    apply IsHomogeneousAtInfinity.of_forall
    intro p
    rw [mvfderiv_comp_fst_apply, Manifold.prodVectorField_fst]
    exact h p.1

/-- A smooth bump with a plateau of height one satisfies the homogeneity equation at infinity
but its pullback fails it at every point above the centre, for any nonzero degree. -/
theorem exists_contDiff_isHomogeneousAtInfinity_not_comp_fst [FiniteDimensional ℝ E]
    (Z : (x : E) → TangentSpace 𝓘(ℝ, E) x) {α : ℝ} (hα : α ≠ 0) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ IsHomogeneousAtInfinity Z α F ∧
      ¬ IsHomogeneousAtInfinity (Manifold.prodVectorField Z Y) α (F ∘ Prod.fst) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, .of_hasCompactSupport b.hasCompactSupport Z α, ?_⟩
  intro h
  have heq := (isHomogeneousAtInfinity_comp_fst_iff Y).mp h 0
  rw [b.eventuallyEq_one.mvfderiv_eq, b.eventuallyEq_one.eq_of_nhds] at heq
  simp [Ne.symm hα] at heq

end TauCeti
