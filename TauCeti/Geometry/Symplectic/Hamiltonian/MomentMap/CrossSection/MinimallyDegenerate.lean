/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.MinimallyDegenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Transverse
import TauCeti.Geometry.Manifold.Morse.Submersion
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Minimal degeneracy is read on a symplectic cross-section

Let a Lie group `G` act smoothly on a manifold `M` with a nondegenerate two-form `σ` and a
coadjoint-equivariant moment map `μ : M → 𝔤*`, let `S` be a subspace of `𝔤`, and let
`Y = {x ∈ U | μ(x) ∈ S°}` be a regular cross-section of an open set `U`, with the submanifold
structure `TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. At a point `z ∈ Y` where
the Kirillov form of `μ(z)` is nondegenerate on `S`, the map `(g, y) ↦ g • y` from `G × Y` to `M`
is a submersion at `(1, z)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.surjective_mfderiv_smul_crossSection`).

So for a `G`-invariant function `f` on `M`, `C²` at `z`, the function `f ∘ (g, y) ↦ g • y` is
`(f|_Y) ∘ pr₂`, and minimal degeneracy passes in both directions along both submersions
(`TauCeti.isMinimallyDegenerateAt_comp_iff`): `f` is minimally degenerate at `z` exactly when its
restriction to `Y` is
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMinimallyDegenerateAt_coe_crossSection_iff`).

This is how Kirwan proves the minimal degeneracy of the norm square `f = ‖μ‖²` of a nonabelian
moment map at a critical point `x` with noncentral value `β = μ x`: on the cross-section `Y_β` at
`β`, a Hamiltonian space of the coadjoint stabilizer `G_β` on which `β` is fixed by the acting
group, the norm square is minimally degenerate by the argument at central values, and it is so on
`M` by this transfer.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isMinimallyDegenerateAt_coe_crossSection_iff`: a
  `G`-invariant function is minimally degenerate at a point of a cross-section exactly when its
  restriction to the cross-section is.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_criticalPoints_comp_coe_crossSection_iff`: a
  `G`-invariant function has a critical point at a point of a cross-section exactly when its
  restriction to the cross-section has.

## References

* F. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical Notes
  31, Princeton University Press, 1984, §10 (minimal degeneracy of the norm square, read on a
  slice at a noncentral critical value).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping, II*, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function Manifold Set
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {S : Submodule ℝ (GroupLieAlgebra I G)}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
  {n : ℕ}

include hσ in
/-- The action map `(g, y) ↦ g • y` from `G × Y` to `M` and the projection `(g, y) ↦ y` onto a
regular cross-section `Y` are submersions at `(1, z)`, at a point `z` of `Y` at which the Kirillov
form of `μ(z)` is nondegenerate on `S`. -/
private theorem isSubmersionAt_smul_and_snd_crossSection {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E' - finrank ℝ S = n) (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator})
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0) :
    letI := h.crossSectionChartedSpace hreg hn
    IsSubmersionAt (I.prod 𝓘(ℝ, Fin n → ℝ)) I' ∞
        (fun p : G × {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ p.1 • (p.2 : M)) (1, z) ∧
      IsSubmersionAt (I.prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ Prod.snd ((1 : G), z) := by
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hπs : ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) I' ∞
      (fun p : G × {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ p.1 • (p.2 : M)) :=
    ContMDiffSMul.contMDiff_smul.comp
      (contMDiff_fst.prodMk ((h.contMDiff_coe_crossSection hreg hn).comp contMDiff_snd))
  exact ⟨(hπs.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ _)
      (by simp) (h.surjective_mfderiv_smul_crossSection hσ hreg hn z hS)).isSubmersionAt,
    (contMDiff_snd.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ
      (mem_univ _) (by simp) (by rw [mfderiv_snd]; exact fun v ↦ ⟨(0, v), rfl⟩)).isSubmersionAt⟩

include hσ in
/-- **Minimal degeneracy is read on a cross-section.** Let `z` be a point of a regular
cross-section `Y = {x ∈ U | μ(x) ∈ S°}`, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, at which the Kirillov form of `μ(z)`
is nondegenerate on `S`. A `G`-invariant function `f` on `M`, `C²` at `z`, is minimally degenerate
at `z` exactly when its restriction to `Y` is. -/
theorem isMinimallyDegenerateAt_coe_crossSection_iff {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E' - finrank ℝ S = n) (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator})
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0) {f : M → ℝ}
    (hfG : ∀ (g : G) (x : M), f (g • x) = f x) (hf : ContMDiffAt I' 𝓘(ℝ) 2 f z) :
    letI := h.crossSectionChartedSpace hreg hn
    IsMinimallyDegenerateAt 𝓘(ℝ, Fin n → ℝ) (f ∘ Subtype.val) z ↔
      IsMinimallyDegenerateAt I' f z := by
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  have hval := h.contMDiff_coe_crossSection hreg hn
  -- The action map `π (g, y) = g • y` and the projection `(g, y) ↦ y` are submersions at `(1, z)`.
  obtain ⟨hπ, hsnd⟩ := h.isSubmersionAt_smul_and_snd_crossSection hσ hreg hn z hS
  -- Since `f` is invariant, `f ∘ π = (f ∘ Subtype.val) ∘ Prod.snd` for `π (g, y) = g • y`.
  have hfπ : (f ∘ fun p : G × {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ p.1 • (p.2 : M)) =
      (f ∘ Subtype.val) ∘ Prod.snd := funext fun p ↦ hfG p.1 p.2
  have h1 := isMinimallyDegenerateAt_comp_iff (hf.comp z ((hval z).of_le (by simp))) hsnd
  have h2 := isMinimallyDegenerateAt_comp_iff (n₀ := ((1 : G), z)) (by simpa using hf) hπ
  rw [hfπ] at h2
  exact h1.symm.trans (by simpa only [one_smul] using h2)

include hσ in
/-- **Critical points are read on a cross-section.** Let `z` be a point of a regular
cross-section `Y = {x ∈ U | μ(x) ∈ S°}`, with the manifold structure of
`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`, at which the Kirillov form of `μ(z)`
is nondegenerate on `S`. A `G`-invariant function `f` on `M`, differentiable at `z`, has a
critical point at `z` exactly when its restriction to `Y` has. -/
theorem mem_criticalPoints_comp_coe_crossSection_iff {U : TopologicalSpace.Opens M}
    (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
    (hn : finrank ℝ E' - finrank ℝ S = n) (z : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator})
    (hS : ∀ Z ∈ S, (∀ Z' ∈ S, μ z ⁅Z, Z'⁆ = 0) → Z = 0) {f : M → ℝ}
    (hfG : ∀ (g : G) (x : M), f (g • x) = f x) (hf : MDifferentiableAt I' 𝓘(ℝ) f z) :
    letI := h.crossSectionChartedSpace hreg hn
    z ∈ criticalPoints 𝓘(ℝ, Fin n → ℝ) (f ∘ Subtype.val) ↔ (z : M) ∈ criticalPoints I' f := by
  let _ := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  obtain ⟨hπ, hsnd⟩ := h.isSubmersionAt_smul_and_snd_crossSection hσ hreg hn z hS
  -- Since `f` is invariant, `f ∘ π = (f ∘ Subtype.val) ∘ Prod.snd` for `π (g, y) = g • y`.
  have hfπ : (f ∘ fun p : G × {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} ↦ p.1 • (p.2 : M)) =
      (f ∘ Subtype.val) ∘ Prod.snd := funext fun p ↦ hfG p.1 p.2
  have h1 := hsnd.mem_criticalPoints_comp_iff (by simp)
    (hf.comp z (((h.contMDiff_coe_crossSection hreg hn) z).mdifferentiableAt (by simp)))
  have h2 := hπ.mem_criticalPoints_comp_iff (by simp) (by simpa using hf)
  rw [hfπ] at h2
  exact h1.symm.trans (by simpa only [one_smul] using h2)

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
