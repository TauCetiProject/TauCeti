/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Development.Basic
import TauCeti.Analysis.PDE.CompressibleEuler.CausalCurve.Material
import TauCeti.Analysis.PDE.CompressibleEuler.Entropy

/-!
# Entropy on developments

Let `(D, U)`, `U = (ρ, v, s)`, be a development of initial data `(ρ̄, v̄, s̄)` on `S` for the
compressible Euler equations. The material curve `x' = v (t, x)` through a point of `D` is a causal
curve of the acoustical cone field, so by the domain-of-dependence condition it runs back in `D` to
the initial time, where it starts in `S`. The entropy is constant along it. Hence the entropy takes
only the values of the data, and it is constant on `D` if it is constant initially. No bound on the
velocity is needed, in contrast to entropy propagation on slabs
(`TauCeti.CompressibleEuler.EquationOfState.IsSolution.entropy_eq_of_initial`).

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.exists_material_curve`: the material
  curve from the data to a point of a development.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.exists_entropy_eq_initial`: the entropy
  takes only its initial values.
* `TauCeti.CompressibleEuler.EquationOfState.IsDevelopment.entropy_eq_of_initial`: developments of
  data with constant entropy have constant entropy.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: transport of entropy and developments of initial data.
-/

public section

open Set

namespace TauCeti.CompressibleEuler.EquationOfState.IsDevelopment

variable {n : ℕ} {e : EquationOfState} {t₀ : ℝ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
  {S : Set (EuclideanSpace ℝ (Fin n))}
  {Ubar : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}

/-- **Material curves in developments.** Through every point `p` of a development there is a
material curve `x' = v (t, x)` in the development on the times `[t₀, p.1]`, which starts from the
data. -/
theorem exists_material_curve (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ D) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), x p.1 = p.2 ∧ x t₀ ∈ S ∧
      (∀ t ∈ Icc t₀ p.1, (t, x t) ∈ D) ∧
      ∀ t ∈ Icc t₀ p.1, HasDerivWithinAt x (U (t, x t)).2.1 (Icc t₀ p.1) t := by
  obtain ⟨x, hxp, hxS, hxD, hx⟩ := exists_material_curve_of_mem_futureDomainOfDependence
    h.isHalfSpaceDomain
    (fun q hq ↦ by simpa using (e.soundSpeed_pos (h.isSolution.mem_domain q hq)).le)
    (by simpa using h.isHalfSpaceDomain.locallyLipschitzOn h.isSolution.contDiffOn.snd.fst)
    (prod_mono_right (subset_univ S)) (h.futureDomainOfDependence_eq.symm ▸ hp)
  exact ⟨x, hxp, hxS.2, hxD, by simpa using hx⟩

/-- **The entropy of a development takes only its initial values.** -/
theorem exists_entropy_eq_initial (h : e.IsDevelopment t₀ Λ S Ubar D U)
    {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ D) :
    ∃ y ∈ S, (U p).2.2 = (Ubar y).2.2 := by
  obtain ⟨x, hxp, hxS, hxD, hx⟩ := h.exists_material_curve hp
  have hle : t₀ ≤ p.1 := h.isHalfSpaceDomain.le_fst hp
  refine ⟨x t₀, hxS, ?_⟩
  rw [← h.apply_initial _ hxS, ← h.isSolution.entropy_eq_of_material_curve isPreconnected_Icc hxD hx
    (right_mem_Icc.2 hle) (left_mem_Icc.2 hle), hxp]

/-- **Constant entropy propagates to developments.** If the data have the constant entropy `s₀`,
then so does every development of them. -/
theorem entropy_eq_of_initial (h : e.IsDevelopment t₀ Λ S Ubar D U) {s₀ : ℝ}
    (hs : ∀ y ∈ S, (Ubar y).2.2 = s₀) {p : ℝ × EuclideanSpace ℝ (Fin n)} (hp : p ∈ D) :
    (U p).2.2 = s₀ := by
  obtain ⟨y, hy, h'⟩ := h.exists_entropy_eq_initial hp
  rw [h', hs y hy]

end TauCeti.CompressibleEuler.EquationOfState.IsDevelopment
