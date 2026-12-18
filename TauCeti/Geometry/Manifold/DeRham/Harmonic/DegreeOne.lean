/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.CoulombGauge.Disconnected

/-!
# The Hodge theorem in degree one

Let `M` be a compact oriented manifold without boundary with a smooth Riemannian metric. This file
proves the Hodge theorem for one-forms: every de Rham class of degree one has exactly one harmonic
representative (`TauCeti.harmonicForms.toDeRhamCohomology_bijective_one`). Uniqueness holds in
every degree (`TauCeti.harmonicForms.toDeRhamCohomology_injective`); existence comes from the
decomposition

`φ = h + df`, `h` harmonic, `f` a smooth function,

of every closed one-form `φ` (`TauCeti.exists_sub_mextDerivₗ_mem_harmonicForms`). The global
Coulomb gauge gives a smooth `f` with `d*(φ - df) = 0`
(`TauCeti.SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero_of_compactSpace`), and `φ - df`
is closed since `φ` is, so it is harmonic (`TauCeti.mem_harmonicForms_add_one_iff`).

Together with the Hodge theorem in degree zero and in the top degree
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_zero`,
`TauCeti.harmonicForms.toDeRhamCohomology_bijective_top`), this gives the Hodge theorem in every
degree on manifolds of dimension at most two, such as closed oriented surfaces
(`TauCeti.harmonicForms.toDeRhamCohomology_bijective_of_le_two`). In the degrees `2 ≤ k < m` the
potential of a closed `k`-form is a form of positive degree, and this argument does not apply; on
manifolds modelled on `ℝⁿ` the Hodge theorem in every degree is proved through the Poisson equation
in `TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem`.

## Main results

* `TauCeti.exists_sub_mextDerivₗ_mem_harmonicForms`: every closed one-form is a harmonic one-form
  plus the differential of a smooth function.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective_one`: the Hodge theorem in degree one.
* `TauCeti.harmonicForms.toDeRhamCohomology_bijective_of_le_two`: the Hodge theorem in every degree
  in dimension at most two.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m l : ℕ}

/-- **Harmonic representatives of closed one-forms.** On a compact oriented manifold without
boundary with a smooth Riemannian metric, every closed one-form `φ` differs from a harmonic one-form
by the differential of a smooth function: `φ - df` is harmonic for some smooth `f`. -/
theorem exists_sub_mextDerivₗ_mem_harmonicForms (o : Manifold.Orientation I M (Fin m))
    (hl : 1 + l = m) {φ : SmoothForm I M ℝ 1} (hφ : φ ∈ closedForms I M 1) :
    ∃ f : SmoothForm I M ℝ 0, φ - mextDerivₗ I 0 f ∈ harmonicForms o hl := by
  have hl' : 0 + 1 + l = m := by omega
  -- `φ - df` is coclosed by the choice of `f`, and closed since `φ` is.
  obtain ⟨f, hf⟩ := SmoothForm.exists_codifferential_sub_mextDerivₗ_eq_zero_of_compactSpace o hl' φ
  refine ⟨f, (mem_harmonicForms_add_one_iff o hl' _).2 ⟨?_, hf⟩⟩
  exact (mem_closedForms_iff_mextDerivₗ_eq_zero I _).1
    (sub_mem hφ (exactForms_le_closedForms I 1 (by rw [exactForms_succ]; exact ⟨f, rfl⟩)))

/-- **The Hodge theorem in degree one**: on a compact oriented manifold without boundary with a
smooth Riemannian metric, every de Rham class of degree one has exactly one harmonic
representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective_one (o : Manifold.Orientation I M (Fin m))
    (hl : 1 + l = m) : Function.Bijective (harmonicForms.toDeRhamCohomology o hl) := by
  refine ⟨harmonicForms.toDeRhamCohomology_injective o hl, fun c ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I 1 c
  obtain ⟨f, hf⟩ := exists_sub_mextDerivₗ_mem_harmonicForms o hl φ.property
  refine ⟨⟨_, hf⟩, ?_⟩
  rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
    deRhamCohomology.mk_eq_zero_iff, exactForms_succ]
  exact ⟨-f, by simp⟩

/-- **The Hodge theorem in dimension at most two**: on a compact oriented manifold of dimension
`m ≤ 2` without boundary with a smooth Riemannian metric, such as a closed oriented surface, every
de Rham class of every degree has exactly one harmonic representative. -/
theorem harmonicForms.toDeRhamCohomology_bijective_of_le_two
    (o : Manifold.Orientation I M (Fin m)) (hm : m ≤ 2) {k : ℕ} (hkl : k + l = m) :
    Function.Bijective (harmonicForms.toDeRhamCohomology o hkl) := by
  rcases k with _ | _ | k
  · exact harmonicForms.toDeRhamCohomology_bijective_zero o hkl
  · exact harmonicForms.toDeRhamCohomology_bijective_one o hkl
  · obtain ⟨rfl, rfl⟩ : l = 0 ∧ m = k + 1 + 1 := by omega
    exact harmonicForms.toDeRhamCohomology_bijective_top o hkl

end TauCeti
