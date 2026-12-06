/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Manifold.MFDeriv.Translation
public import TauCeti.Geometry.Symplectic.Floer.Manifold

/-!
# Translations and time rotations of Floer cylinders

Let `ω` be a two-form on a manifold `M`. A Floer cylinder is a map `u : ℝ × ℝ → M` solving
`∂_s u - X_{K_s} + J (∂_t u - X_{K_t}) = 0` for a Hamiltonian one-form `K = K_s ds + K_t dt` and
almost complex structures `J`. Translating the domain by `c`, `w ↦ u (w + c)`, translates the
perturbed derivative (`TauCeti.SmoothTwoForm.perturbedMFDeriv_comp_add_right`). So where the data
`K` and `J` are invariant under `c`, the translate of a solution is again a solution. This is
stated pointwise as `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`.
For autonomous data, a Hamiltonian `H` on `M` with `K = H dt` and almost complex structures
depending only on the target point, this holds for every `c`. So the translations
`u ↦ u(· + a, ·)` and the time rotations `u ↦ u(·, · + θ)`, the translation flows
`TauCeti.translationFlow` along `(1, 0)` and `(0, 1)`, preserve the differentiable solutions
(`TauCeti.SmoothTwoForm.isInvariant_translationFlow_setOf_autonomous`).

The maps fixed by all time rotations are those with `∂_t u = 0`
(`MDifferentiable.forall_periodic_smul_iff`). On them the autonomous Floer equation reduces to the
ordinary differential equation `∂_s u = J X_H(u)`
(`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_autonomous_iff`). Away from them, for
cylinders with a constant end, the stabilizer of the translation and rotation action is finite
(`Function.Periodic.exists_periodic_iff_of_tendsto_atBot`). Infinitesimally, a constant
combination `a ∂_s u + b ∂_t u` is the derivative of `u` in the direction `(a, b)`; if it vanishes
identically, `u` is invariant under all translations along `(a, b)`, so for such a cylinder
`(a, b) = 0`: `∂_s u` and `∂_t u` are linearly independent as global sections
(`MDifferentiable.eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot`). These are the
inputs, on classical solutions, to the dimension count for autonomous Floer cylinders which are
not time-independent.

These are statements about classical solutions; no Sobolev completion, regularity or
transversality is asserted.

## Main results

* `MDifferentiable.eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot`: for a cylinder with
  a constant end which is not invariant under every time rotation, a direction in which the
  derivative vanishes everywhere is zero.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_add_right`: translates of
  solutions are solutions where the data are invariant.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right`:
  translates of Floer cylinders over a strip of `s`-values are Floer cylinders over the translated
  strip, with the same energy bound.
* `TauCeti.SmoothTwoForm.isInvariant_translationFlow_setOf_autonomous`: the translation flows
  preserve the differentiable solutions of the autonomous Floer equation.
* `TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_autonomous_iff`: on a map with
  `∂_t u = 0` the autonomous Floer equation is `∂_s u = J X_H(u)`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §3.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the translation action on connecting trajectories and on
  time-independent solutions for autonomous Hamiltonians.
-/

public section

open Filter Function Topology
open scoped Manifold

namespace MDifferentiable

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Independence of `∂_s u` and `∂_t u` for a cylinder with a constant end.** Let `u` be a
differentiable map on the cylinder `ℝ × ℝ` tending to `x` as `s → -∞` uniformly in `t`, and not
invariant under every time rotation `(s, t) ↦ (s, t + θ)`. If the derivative of `u` in the
direction `w = (a, b)`, that is `a ∂_s u + b ∂_t u`, vanishes everywhere, then `w = 0`. -/
theorem eq_zero_of_forall_mfderiv_apply_eq_zero_of_tendsto_atBot [T2Space M] {u : ℝ × ℝ → M}
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) {x : M} (hx : Tendsto u (atBot ×ˢ ⊤) (𝓝 x))
    (hθ : ∃ θ : ℝ, ¬Periodic u (0, θ)) {w : ℝ × ℝ}
    (hw : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I u z w = 0) : w = 0 := by
  have hper := hu.forall_periodic_smul_iff.2 hw
  have hw₁ : w.1 = 0 := by simpa using (hper 1).fst_eq_zero_of_tendsto_atBot hx hθ
  -- Then the multiples of `w` are time rotations, and all of them would be periods.
  have hw₂ : w.2 = 0 := by
    by_contra hw₂
    obtain ⟨θ, hθ⟩ := hθ
    refine hθ ?_
    convert hper (θ / w.2) using 1
    ext <;> simp [hw₁, div_mul_cancel₀ θ hw₂]
  exact Prod.ext hw₁ hw₂

end MDifferentiable

namespace TauCeti.SmoothTwoForm

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] (ω : SmoothTwoForm I M)

/-- **Translations preserve Floer solutions.** If `u` solves the Floer equation at `z + c`, and the
Hamiltonian one-form `K = Ks ds + Kt dt` takes the same value at `z + c` as at `z`, then the
translate `w ↦ u (w + c)` solves the Floer equation at `z`, for the same almost complex structure
on the tangent space at `u (z + c)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_comp_add_right {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {z c : ℝ × ℝ} (hKs : Ks (z + c) = Ks z) (hKt : Kt (z + c) = Kt z)
    {J : AlmostComplexStructure (TangentSpace I (u (z + c)))}
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u (z + c)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt (fun w ↦ u (w + c)) z).toLinearMap := by
  -- At `z` the perturbed derivative only sees the values of the data at `z`.
  have hK : ω.perturbedMFDeriv (fun w ↦ Ks (w + c)) (fun w ↦ Kt (w + c)) (fun w ↦ u (w + c)) z =
      ω.perturbedMFDeriv Ks Kt (fun w ↦ u (w + c)) z := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [perturbedMFDeriv_apply, perturbedMFDeriv_apply, hKs, hKt]
  rwa [← ω.perturbedMFDeriv_comp_add_right Ks Kt u c z, hK] at hF

section Cylindrical

open MeasureTheory Set

/-- **Translates of Floer cylinders over a set of `s`-values.** Let `u` solve the Floer equation
for `H_t dt` and `J_t` at the points `z` with `z.1 ∈ S`, with integrable energy density over the
strip `S × [0, 1)` and energy at most `E₀` there. Then its translate `w ↦ u(w + (R, 0))` solves the
same equation at the points `z` with `z.1 + R ∈ S`, with integrable energy density over the
translated strip `{s | s + R ∈ S} × [0, 1)` and energy at most `E₀` there. For `S = univ` this is
a statement about Floer cylinders, for `S = Ici b` about Floer half-cylinders. -/
theorem isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_add_right {H : ℝ → M → ℝ}
    {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {S : Set ℝ}
    {R E₀ : ℝ}
    (hfl : ∀ z, z.1 ∈ S → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) (S ×ˢ Ico 0 1))
    (hE : ∫ z in S ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z ≤ E₀) :
    (∀ z, z.1 ∈ (· + R) ⁻¹' S → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J z.2 (u (z + (R, 0))))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (R, 0))) z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (R, 0)))
        (((· + R) ⁻¹' S) ×ˢ Ico 0 1) ∧
      ∫ z in ((· + R) ⁻¹' S) ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ u (w + (R, 0))) z ≤ E₀ := by
  -- The translation by `(R, 0)` preserves Lebesgue measure and carries the translated strip onto
  -- `S × [0, 1)`.
  have hmp : MeasurePreserving (· + ((R, 0) : ℝ × ℝ)) volume volume :=
    (measurePreserving_add_right volume R).prod (measurePreserving_add_right volume 0)
  have hpre : (· + ((R, 0) : ℝ × ℝ)) ⁻¹' (S ×ˢ Ico 0 1) = ((· + R) ⁻¹' S) ×ˢ Ico 0 1 := by
    ext ⟨s, t⟩
    simp
  have hρ : (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) fun w ↦ u (w + (R, 0))) =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u ∘ (· + ((R, 0) : ℝ × ℝ)) :=
    funext (ω.floerEnergyDensity_cylindrical_comp_add_right H u R)
  refine ⟨fun z hz ↦ ?_, ?_, ?_⟩
  · -- The data take the same value at `z` and at `z + (R, 0)`.
    have ht : (z + ((R, 0) : ℝ × ℝ)).2 = z.2 := by simp
    have h := hfl (z + (R, 0)) (by simpa using hz)
    rw [ht] at h
    exact ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl (by simp) h
  · rw [hρ, ← hpre]
    exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addRight _)).2 hint
  · rw [hρ, ← hpre]
    exact (hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) _ _).trans_le hE

end Cylindrical

/-- **The translation flows preserve autonomous Floer cylinders.** For a Hamiltonian `H` on `M`
and almost complex structures `J` depending only on the target point, the continuous maps
`u : ℝ × ℝ → M` which are differentiable and solve `∂_s u + J (∂_t u - X_H(u)) = 0` form an
invariant set of the translation flow along every vector `v`; for `v = (1, 0)` and `v = (0, 1)`
these are the translations and the time rotations of the cylinder. -/
theorem isInvariant_translationFlow_setOf_autonomous (H : M → ℝ)
    (J : (x : M) → AlmostComplexStructure (TangentSpace I x)) (v : ℝ × ℝ) :
    IsInvariant (translationFlow v)
      {u : C(ℝ × ℝ, M) | MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u ∧
        ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (u z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ H) u z).toLinearMap} := by
  intro t u ⟨hu, hF⟩
  have he : ⇑(translationFlow v t u) = fun w ↦ u (w + t • v) :=
    funext fun w ↦ translationFlow_apply v t u w
  rw [Set.mem_ofPred_eq, he]
  refine ⟨fun z ↦ (hu (z + t • v)).comp z
    (differentiableAt_id.add_const (t • v)).mdifferentiableAt, fun z ↦ ?_⟩
  exact ω.isComplexLinearMap_perturbedMFDeriv_comp_add_right rfl rfl (hF (z + t • v))

/-- **Time-independent autonomous Floer cylinders.** At a point where `∂_t u = 0`, for instance on
a map fixed by all time rotations, the autonomous Floer equation
`∂_s u + J (∂_t u - X_H(u)) = 0` says `∂_s u = J X_H(u)`. -/
theorem isComplexLinearMap_perturbedMFDeriv_autonomous_iff (H : M → ℝ) {u : ℝ × ℝ → M}
    {z : ℝ × ℝ} (J : AlmostComplexStructure (TangentSpace I (u z)))
    (hz : mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1) = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ ↦ H) u z).toLinearMap ↔
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0) = J (ω.hamiltonianVectorField H (u z)) := by
  rw [isComplexLinearMap_perturbedMFDeriv_iff, stdComplexLineImag_eq, stdComplexLineReal_eq, hz]
  simp [hamiltonianVectorField_const, add_neg_eq_zero]

end TauCeti.SmoothTwoForm
