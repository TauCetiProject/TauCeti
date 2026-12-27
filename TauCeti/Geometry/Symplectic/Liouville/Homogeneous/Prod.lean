/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous.Basic
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Homogeneity at infinity on products

For a noncompact second factor, every vertical fibre escapes any given compact subset
of the product. Thus the homogeneity equation for a function pulled back from the first
factor must hold everywhere on that factor. This explains the global homogeneity condition
in the straightening step for products of Liouville sectors (Ganatra, Pardon and Shende,
*Sectorial descent for wrapped Fukaya categories*, Lemma 12.12 and Remark 12.13). By contrast,
in *Covariantly functorial wrapped Floer theory on Liouville sectors*, the proof of Lemma 2.21
modifies the defining function on the product.
-/

public section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

variable [NoncompactSpace N] (Y : (y : N) → TangentSpace J y)

/-- On a product with a noncompact second factor, homogeneity at infinity of a pullback along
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

/-- For each nonzero degree there is a smooth compactly supported function equal to one
near a prescribed point and homogeneous at infinity whose pullback along the first projection
fails to be homogeneous at infinity. -/
theorem exists_contMDiff_isHomogeneousAtInfinity_not_comp_fst [FiniteDimensional ℝ E]
    [T2Space M] [IsManifold I ∞ M] (x : M) (Z : (z : M) → TangentSpace I z)
    {α : ℝ} (hα : α ≠ 0) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧ HasCompactSupport F ∧ F =ᶠ[𝓝 x] 1 ∧
      IsHomogeneousAtInfinity Z α F ∧
      ¬ IsHomogeneousAtInfinity (Manifold.prodVectorField Z Y) α (F ∘ Prod.fst) := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (SmoothBumpFunction I x))
  refine ⟨b, b.contMDiff, b.hasCompactSupport, b.eventuallyEq_one,
    b.hasCompactSupport.isHomogeneousAtInfinity Z α, ?_⟩
  intro h
  have heq := (isHomogeneousAtInfinity_comp_fst_iff Y).mp h x
  rw [b.eventuallyEq_one.mvfderiv_eq, b.eventuallyEq_one.eq_of_nhds] at heq
  change mvfderiv I (fun _ : M ↦ (1 : ℝ)) x (Z x) = α * 1 at heq
  simp [mvfderiv_const, Ne.symm hα] at heq

end TauCeti
