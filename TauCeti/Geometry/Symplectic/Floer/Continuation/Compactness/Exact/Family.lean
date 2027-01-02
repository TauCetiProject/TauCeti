/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Exact.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.ShiftedCylinder.Family.Space
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Exact

/-!
# Compactness and the tilted action of the shifted continuation cylinders of a family

Let `ω = dα` be a nondegenerate exact two-form on a manifold `M`, and let `(G_p, J_p)` be a smooth
family of homotopies of Floer data, constant in `s` for `s ≤ -r` and for `s ≥ r`. The space of
shifted cylinders of the family with parameters in `K`
(`TauCeti.SmoothTwoForm.shiftedCylinderFamilySpace`) consists of the triples `(e, σ, u)` of the
curve `e` of a parameter `p ∈ K`, a shift `σ ∈ [-∞, ∞]` and a solution `u` of the Floer equation of
the data of `p` shifted by `σ`. This file proves that, for compact `K` and values in a compact set,
this space is compact. If moreover the data of the two ends do not depend on the parameter, the
tilted action `A(σ, u) - m tanh σ` of the data of the parameter is a continuous function on it.
These are the family versions of
`TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.compactSpace_shiftedCylinderSpace` and
`TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopy.continuous_tiltedAction`.

## Main definitions

* `TauCeti.Floer.familyTiltedAction`: the tilted action of a family.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsFloerHomotopyFamily`:

* `compactSpace_shiftedCylinderFamilySpace`: the space is compact.
* `continuous_familyTiltedAction`: the tilted action is continuous, if the data of the two ends do
  not depend on the parameter.

In the namespace `TauCeti.SmoothTwoForm`, with the same assumption on the ends:

* `familyTiltedAction_shiftedCylinderFamilyFlow_lt`: the tilted action decreases strictly along the
  orbits that are not rest points, if it does for every parameter.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on parametrized moduli spaces.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer, 2014,
  Chapter 11, on homotopies of homotopies.
-/

public section

open Filter Function Set Topology
open scoped Manifold NNReal

namespace TauCeti

namespace Floer

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The tilted action of a family**: the value at `(e, σ, u)` is the tilted action of `(σ, u)` for
the Hamiltonians of the parameter of the curve `e` over `σ`. -/
noncomputable def familyTiltedAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M]
    (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : P → ℝ × ℝ → M → ℝ) (m : ℝ)
    (x : C(ℝ, P) × (EReal × C(ℝ × ℝ, M))) : ℝ :=
  tiltedAction α r (G (curveParameter x.1 x.2.1)) m x.2

/-- The tilted action of a family, written out. -/
theorem familyTiltedAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] (α : SmoothForm I M ℝ 1) (r : ℝ≥0) (G : P → ℝ × ℝ → M → ℝ) (m : ℝ)
    (x : C(ℝ, P) × (EReal × C(ℝ × ℝ, M))) :
    familyTiltedAction α r G m x = tiltedAction α r (G (curveParameter x.1 x.2.1)) m x.2 :=
  (rfl)

end Floer

namespace SmoothTwoForm

open Floer

variable {E H M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {r : ℝ≥0} {G : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {K : Set P} {Q : Set M}
  {p : P}

namespace IsNondegenerate.IsFloerHomotopyFamily

variable [FiniteDimensional ℝ E] [I.Boundaryless] {hω : ω.IsNondegenerate}
  (h : hω.IsFloerHomotopyFamily r G J)

section Compact

variable [T2Space M] [FiniteDimensional ℝ P]

include h

/-- Every sequence of shifted cylinders of a family with parameters in a compact set has a
subsequence that converges together with its parameters. -/
private theorem exists_subseq_tendsto_incl (hα : mextDeriv α.val = ω.val) (hK : IsCompact K)
    (hQ : IsCompact Q) (x : ℕ → shiftedCylinderFamilySpace ω r G J K Q) :
    ∃ (p : ℕ → P) (hp : ∀ n, p n ∈ K) (y : ∀ n, shiftedCylinderSpace ω r (G (p n)) (J (p n)) Q)
      (p₀ : P) (hp₀ : p₀ ∈ K) (y₀ : shiftedCylinderSpace ω r (G p₀) (J p₀) Q) (φ : ℕ → ℕ),
      (∀ n, shiftedCylinderFamilyIncl (hp n) (y n) = x n) ∧ StrictMono φ ∧
        Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧
          Tendsto (x ∘ φ) atTop (𝓝 (shiftedCylinderFamilyIncl hp₀ y₀)) := by
  choose p hp y hy using fun n ↦ exists_shiftedCylinderFamilyIncl_eq (x n)
  obtain ⟨p₀, hp₀, ψ, hψ, hlim⟩ := hK.tendsto_subseq hp
  obtain ⟨φ, y₀, hφ, hyS, hlim', -⟩ := h.exists_subseq_tendsto hα hQ hlim
    (x := fun n ↦ (y (ψ n)).val) fun n ↦ (y (ψ n)).property
  have hlim₀ := hlim.comp hφ.tendsto_atTop
  refine ⟨p, hp, y, p₀, hp₀, ⟨y₀, hyS⟩, ψ ∘ φ, hy, hψ.comp hφ, hlim₀, tendsto_subtype_rng.2 ?_⟩
  simp only [comp_def, ← hy, coe_shiftedCylinderFamilyIncl]
  exact ((continuous_parameterCurve.tendsto (p₀, y₀.1)).comp
    (hlim₀.prodMk_nhds ((continuous_fst.tendsto y₀).comp hlim'))).prodMk_nhds hlim'

/-- **The space of shifted cylinders of a family is compact**, for an exact form, a compact set of
parameters, and values in a compact set. -/
theorem compactSpace_shiftedCylinderFamilySpace (hα : mextDeriv α.val = ω.val) (hK : IsCompact K)
    (hQ : IsCompact Q) : CompactSpace (shiftedCylinderFamilySpace ω r G J K Q) := by
  have := metrizableSpace_shiftedCylinderFamilySpace (ω := ω) (r := r) (G := G) (J := J) (K := K) hQ
  refine compactSpace_iff_seqCompactSpace.2 ⟨fun x _ ↦ ?_⟩
  obtain ⟨_, _, _, _, _, y₀, φ, -, hφ, -, hlim⟩ := h.exists_subseq_tendsto_incl hα hK hQ x
  exact ⟨_, mem_univ _, φ, hφ, hlim⟩

end Compact

/-! ### The tilted action over an end -/

section End

variable {σ : EReal} {H' : ℝ → M → ℝ}
  {J' : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  (hE : ∀ p, IsFloerEnd r (G p) (J p) σ H' J') (hK : K.Nonempty)

/-- **The tilted action over an end** `σ` is the action of the end, minus `m tanh σ`. -/
theorem familyTiltedAction_endCylinder {m : ℝ} (u : floerCylinderSpace ω H' J' Q) :
    familyTiltedAction α r G m (h.endCylinder hE hK u).val =
      exactLoopAction α.val H' (fun t ↦ u.val (0, t)) - m * EReal.tanh σ := by
  rw [familyTiltedAction_def, coe_endCylinder, tiltedAction_def, shiftedAction_def,
    exactLoopAction_def]
  simp only [(hE _).hamiltonian_eq]

end End

end IsNondegenerate.IsFloerHomotopyFamily

/-! ### The tilted action -/

section Action

variable {H₀ H₁ : ℝ → M → ℝ} {J₀ J₁ : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {m : ℝ} (h₀ : ∀ p, IsFloerEnd r (G p) (J p) ⊥ H₀ J₀) (h₁ : ∀ p, IsFloerEnd r (G p) (J p) ⊤ H₁ J₁)

include h₀ h₁

/-- **The tilted action of a family on the cylinders of one parameter** `p` is the tilted action for
the data of `p`, if the data of the two ends do not depend on the parameter. -/
theorem familyTiltedAction_shiftedCylinderFamilyIncl (hp : p ∈ K)
    (y : shiftedCylinderSpace ω r (G p) (J p) Q) :
    familyTiltedAction α r G m (shiftedCylinderFamilyIncl (G := G) (J := J) hp y).val =
      tiltedAction α r (G p) m y.val := by
  rw [familyTiltedAction_def, coe_shiftedCylinderFamilyIncl]
  by_cases hσ : y.val.1 = ⊥ ∨ y.val.1 = ⊤
  · -- Over an end, the Hamiltonians in the action are those of the end for every parameter.
    simp only [tiltedAction_def, shiftedAction_def]
    rcases hσ with hσ | hσ <;>
      simp only [hσ, (h₀ _).hamiltonian_eq, (h₁ _).hamiltonian_eq]
  · rw [curveParameter_parameterCurve p hσ]

/-- **The tilted action of a family decreases strictly** along the orbits that are not rest points,
if the data of the two ends do not depend on the parameter and the tilted action for the data of
every parameter in `K` does. -/
theorem familyTiltedAction_shiftedCylinderFamilyFlow_lt
    (hlt : ∀ p ∈ K, ∀ (x : shiftedCylinderSpace ω r (G p) (J p) Q) (c : ℝ), 0 < c →
      shiftedCylinderFlow ω r (G p) (J p) Q c x ≠ x →
        tiltedAction α r (G p) m (shiftedCylinderFlow ω r (G p) (J p) Q c x).val <
          tiltedAction α r (G p) m x.val)
    (x : shiftedCylinderFamilySpace ω r G J K Q) (c : ℝ) (hc : 0 < c)
    (hx : shiftedCylinderFamilyFlow ω r G J K Q c x ≠ x) :
    familyTiltedAction α r G m (shiftedCylinderFamilyFlow ω r G J K Q c x).val <
      familyTiltedAction α r G m x.val := by
  obtain ⟨p, hp, y, rfl⟩ := exists_shiftedCylinderFamilyIncl_eq x
  rw [← shiftedCylinderFamilyIncl_shiftedCylinderFlow] at hx ⊢
  simpa only [familyTiltedAction_shiftedCylinderFamilyIncl h₀ h₁] using
    hlt p hp y c hc (ne_of_apply_ne _ hx)

/-- **The tilted action of a family is continuous** on the space of shifted cylinders, for an exact
form, a compact set of parameters, values in a compact set, and data of the two ends that do not
depend on the parameter. -/
theorem IsNondegenerate.IsFloerHomotopyFamily.continuous_familyTiltedAction
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ P]
    {hω : ω.IsNondegenerate} (h : hω.IsFloerHomotopyFamily r G J) (hα : mextDeriv α.val = ω.val)
    (hK : IsCompact K) (hQ : IsCompact Q) (m : ℝ) :
    Continuous fun x : shiftedCylinderFamilySpace ω r G J K Q ↦
      familyTiltedAction α r G m x.val := by
  have := metrizableSpace_shiftedCylinderFamilySpace (ω := ω) (r := r) (G := G) (J := J) (K := K) hQ
  refine continuous_iff_seqContinuous.2 fun x y hxy ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨p, hp, z, p₀, hp₀, z₀, φ, hz, hφ, hlim, hlim'⟩ :=
    h.exists_subseq_tendsto_incl hα hK hQ (x ∘ ns)
  obtain rfl := tendsto_nhds_unique hlim' ((hxy.comp hns).comp hφ.tendsto_atTop)
  simp only [comp_def] at hz
  have hzlim : Tendsto (fun n ↦ (z (φ n)).val) atTop (𝓝 z₀.val) := by
    simpa only [comp_def, ← hz, coe_shiftedCylinderFamilyIncl] using
      ((continuous_snd.comp continuous_subtypeVal).tendsto _).comp hlim'
  refine ⟨φ, ?_⟩
  simp only [← hz, comp_def, familyTiltedAction_shiftedCylinderFamilyIncl h₀ h₁, tiltedAction_def]
  exact (h.tendsto_shiftedAction hα hQ hlim (fun n ↦ (z (φ n)).property) hzlim).sub
    (tendsto_const_nhds.mul (((EReal.continuous_tanh.comp continuous_fst).tendsto _).comp hzlim))

end Action

end SmoothTwoForm

end TauCeti
