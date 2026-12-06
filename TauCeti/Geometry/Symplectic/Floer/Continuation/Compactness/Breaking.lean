/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Tameness

/-!
# Continuation cylinders in a closed manifold break off Floer cylinders at both ends

Let `ω` be a nondegenerate two-form on a closed manifold `M`, such as a closed symplectic
manifold, and let `H₀`, `H₁` be Hamiltonians of period one in time. A continuation cylinder from
`H₀` to `H₁` is a map `u : ℝ × ℝ → M` of period one in `t` solving the Floer equation
`∂ₛu + J_z(u) (∂ₜu - X_{H_z}(u)) = 0` for the continuation homotopy
`H_{(s, t)} = H₀(t) + β(s) (H₁(t) - H₀(t))` (`TauCeti.Floer.continuationHomotopy`), with almost
complex structures `J_z` tamed by `ω`, of period one in `t`, equal to `J(0, t)` for `s ≤ 0` and to
`J(1, t)` for `s ≥ 1`. Continuation cylinders define the continuation maps between Floer
complexes.

A sequence of continuation cylinders of energy at most `E₀` converges off finitely many bubbling
points to a continuation cylinder of finite energy
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.Regularity`), which runs between an
orbit of `H₀` and an orbit of `H₁`
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.LimitOrbit`).
Energy may also escape along either end, where Floer cylinders of `H₀` or of `H₁` break off. This
file finds them.

* **The positive end.** For `s ≥ 1` the data are `H₁(t) dt` and `J(1, t)`, so each `uₖ` is a Floer
  half-cylinder of these data on `s ≥ 1`, with energy at most `E₀` there. Read at heights `Rₖ → ∞`,
  the translates `uₖ(s + Rₖ, t)` converge, off the translates `Z + (0, n)` of a finite set `Z`, to
  a Floer cylinder of `H₁` and `J(1, t)` of energy at most `E₀`
  (`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy`),
  which runs between two orbits of `H₁` when they are nondegenerate
  (`exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_continuationHomotopy`).
* **The negative end.** The point reflection `(s, t) ↦ (-s, -t)` exchanges the two ends
  (`TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection`): the reflected cylinders
  `w ↦ uₖ(-w)` solve the reflected equation, and for `s ≥ 0` its data are the reflected Hamiltonian
  `-H₀(-t)` and the structures `J(0, -t)`, with the same energy over the strip
  (`TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico`). So the
  negative end, read in the coordinates `w ↦ -w` in which it is a positive end, is the positive end
  of the reflected cylinders: the translates `uₖ(-(z + (Rₖ, 0)))` converge to a Floer cylinder of
  `-H₀(-t)` and `J(0, -t)` of energy at most `E₀`
(`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy`),
  which runs between two orbits of `-H₀(-t)` when they are nondegenerate
  (`exists_pos_forall_exists_mem_periodicSolutions_off_translates_neg_add_continuationHomotopy`).
  Reflected back, `w ↦ v(-w)` is a Floer cylinder of `H₀` and `J(0, t)`
  (`TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff`), and its orbits are
  those of `v` run backwards
  (`TauCeti.SmoothTwoForm.comp_neg_mem_periodicSolutions_hamiltonianVectorField_iff`).

Both ends are instances of the breaking of Floer half-cylinders,
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`. Only the end Hamiltonian and the end
structures need to be regular; nothing is assumed of `J` between the ends beyond tameness. All
results are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

These are the first levels of the broken limit along the two ends. That consecutive levels meet is
`TauCeti.Geometry.Symplectic.Floer.Trajectory.Compactness.Breaking`; the selection of the heights of
all levels with no loss of energy, and the bubbles at the points of `Z`, are not treated here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3, on continuation cylinders and Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F} {H₀ H₁ : ℝ → M → ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [I.Boundaryless] [CompactSpace M] in
/-- An end structure `t ↦ J(σ, f t)` of `J`, read in the chart at `α`, is as regular as the
cylindrical structures `(s, t) ↦ J(σ, t)` read there, for a `Cⁿ` reparametrization `f` of time. -/
private theorem contDiffOn_almostComplexInChartAt_comp {n : WithTop ℕ∞} {σ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f)
    (hJs : ∀ α, ContDiffOn ℝ n (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (σ, z.2))
      (univ ×ˢ (extChartAt I α).target)) (α : M) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun t ↦ J (σ, f t))
      (univ ×ˢ (extChartAt I α).target) :=
  ((hJs α).comp (((contDiff_const (c := (0 : ℝ))).prodMk (hf.comp contDiff_fst)).prodMk
    contDiff_snd).contDiffOn fun _ (hp : _ ∈ univ ×ˢ (extChartAt I α).target) ↦
      ⟨mem_univ _, hp.2⟩).congr fun p _ ↦
      almostComplexInChartAt_comp (J := fun z : ℝ × ℝ ↦ J (σ, z.2)) (fun t ↦ ((0 : ℝ), f t)) p

omit [I.Boundaryless] in
/-- The end structures `t ↦ J(σ, t)` are uniformly tame with respect to `e`, by periodicity in
`t`, when they are continuous in the charts of `M` and tamed by `ω`. -/
private theorem exists_pos_forall_mul_norm_mvfderiv_sq_le_end (hω : ω.IsNondegenerate) {σ : ℝ}
    (hJs : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (σ, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJσper : Periodic (fun t ↦ J (σ, t)) 1) (he : ContMDiff I 𝓘(ℝ, F) 1 e) :
    ∃ c > 0, ∀ t x (v : TangentSpace I x),
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J (σ, t) x v) := by
  obtain ⟨c, hc, h⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_of_periodic one_pos
    (J := fun t ↦ J (σ, t)) hJσper isCompact_univ
    (fun α _ ↦ (contDiffOn_almostComplexInChartAt_comp contDiff_id hJs α).continuousOn.mono
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩) (fun t _ x _ ↦ hJt _ x) he
  exact ⟨c, hc, fun t x ↦ h t x (mem_univ x)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **A continuation cylinder is a Floer half-cylinder of `H₁` on `s ≥ 1`.** A continuation
cylinder from `H₀` to `H₁` for structures tamed by `ω`, with integrable energy density over the
strip `ℝ × [0, 1)` and energy at most `E₀` there, solves the Floer equation for `H₁(t) dt` and
`J(1, t)` on the half-cylinder `s ≥ 1`, with integrable energy density over the half-strip
`[1, ∞) × [0, 1)` and energy at most `E₀` there. -/
private theorem floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one
    (hω : ω.IsNondegenerate) (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t)) {u : ℝ × ℝ → M} {E₀ : ℝ}
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u)
      (univ ×ˢ Ico 0 1))
    (hE : ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z ≤ E₀) :
    (∀ z, 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, z.2) (u z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u) (Ici 1 ×ˢ Ico 0 1) ∧
      ∫ z in Ici 1 ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u z ≤ E₀ := by
  obtain ⟨hint', hE'⟩ := integrableOn_and_setIntegral_Ici_prod_le hω hJt hfl hint hE 1
  -- On the half-cylinder `s ≥ 1` the continuation homotopy is `H₁`.
  have hK (z : ℝ × ℝ) (hz : 1 ≤ z.1) : continuationHomotopy H₀ H₁ z = H₁ z.2 :=
    funext (continuationHomotopy_of_one_le hz)
  have hρ : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u)
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) u) (Ici 1 ×ˢ Ico 0 1) :=
    fun z hz ↦ ω.floerEnergyDensity_congr_perturbation u rfl (hK z hz.1)
  have hm : MeasurableSet (Ici (1 : ℝ) ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  refine ⟨fun z hz ↦ ?_, hint'.congr_fun hρ hm, (setIntegral_congr_fun hm hρ).symm.trans_le hE'⟩
  have h := hfl z
  rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w ↦ H₁ w.2) u rfl (hK z hz),
    show J z = J (1, z.2) from hJ₁ z.1 z.2 hz] at h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **A reflected continuation cylinder is a Floer half-cylinder of `-H₀(-t)` on `s ≥ 0`.** Let `u`
be a continuation cylinder from `H₀` to `H₁`, both of period one in time, of period one in `t`, for
structures tamed by `ω` and equal to `J(0, t)` for `s ≤ 0`, with integrable energy density over the
strip `ℝ × [0, 1)` and energy at most `E₀` there. Then the reflected map `w ↦ u(-w)` solves the
Floer equation for the reflected Hamiltonian `-H₀(-t)` and the structures `J(0, -t)` on the
half-cylinder `s ≥ 0`, with integrable energy density over the half-strip `[0, ∞) × [0, 1)` and
energy at most `E₀` there. -/
private theorem floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero
    (hω : ω.IsNondegenerate) (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t)) {u : ℝ × ℝ → M} {E₀ : ℝ}
    (hper : ∀ s t, u (s, t + 1) = u (s, t))
    (hfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z).toLinearMap)
    (hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u)
      (univ ×ˢ Ico 0 1))
    (hE : ∫ z in univ ×ˢ Ico 0 1,
      ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) u z ≤ E₀) :
    (∀ z, 0 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -z.2) (u (-z)))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (fun w ↦ u (-w))
          z).toLinearMap) ∧
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) fun w ↦ u (-w))
        (Ici 0 ×ˢ Ico 0 1) ∧
      ∫ z in Ici 0 ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (fun w ↦ u (-w)) z ≤ E₀ := by
  -- The reflected cylinder solves the reflected continuation equation everywhere, with the same
  -- energy over the strip.
  have hs : ∀ (w : ℝ × ℝ) (x : M), (fun _ _ ↦ (0 : ℝ)) w x = -(fun _ _ ↦ (0 : ℝ)) (-w) x :=
    fun _ _ ↦ neg_zero.symm
  have ht : ∀ (w : ℝ × ℝ) (x : M), (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x) w x =
      -continuationHomotopy H₀ H₁ (-w) x := fun _ _ ↦ rfl
  have hfl' (z : ℝ × ℝ) : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (-z) (u (-z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x)
        (fun w ↦ u (-w)) z).toLinearMap :=
    (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z _ hs ht).2 (by simpa using hfl (-z))
  have hKper := continuationHomotopy_add_one hH₀per hH₁per
  obtain ⟨hint', hE'⟩ := integrableOn_and_setIntegral_Ici_prod_le hω (fun z ↦ hJt (-z)) hfl'
    ((ω.integrableOn_floerEnergyDensity_comp_neg_univ_prod_Ico_iff u hs ht hper
      (fun _ _ ↦ rfl) hKper).2 hint)
    ((ω.setIntegral_floerEnergyDensity_comp_neg_univ_prod_Ico u hs ht hper
      (fun _ _ ↦ rfl) hKper).trans_le hE) 0
  -- On the half-cylinder `s ≥ 0` the reflected continuation homotopy is the reflection of `H₀`.
  have hK (z : ℝ × ℝ) (hz : 0 ≤ z.1) :
      (fun x ↦ -continuationHomotopy H₀ H₁ (-z) x) = fun x ↦ -H₀ (-z.2) x :=
    funext fun x ↦ by rw [continuationHomotopy_of_nonpos (by simpa using hz)]; rfl
  have hρ : EqOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -continuationHomotopy H₀ H₁ (-w) x) fun w ↦ u (-w))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) fun w ↦ u (-w))
      (Ici 0 ×ˢ Ico 0 1) :=
    fun z hz ↦ ω.floerEnergyDensity_congr_perturbation _ rfl (hK z hz.1)
  have hm : MeasurableSet (Ici (0 : ℝ) ×ˢ Ico (0 : ℝ) 1) := measurableSet_Ici.prod measurableSet_Ico
  refine ⟨fun z hz ↦ ?_, hint'.congr_fun hρ hm, (setIntegral_congr_fun hm hρ).symm.trans_le hE'⟩
  have h := hfl' z
  rwa [ω.perturbedMFDeriv_congr_perturbation (Kt' := fun w x ↦ -H₀ (-w.2) x) _ rfl (hK z hz),
    show J (-z) = J (0, -z.2) from hJ₀ (-z.1) (-z.2) (by linarith)] at h

/-- **At their positive end, continuation cylinders in a closed manifold break off a Floer cylinder
of `H₁`.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H₀` and
`H₁` be Hamiltonians, `H₁` of period one in time and `C³`, and let `J(z, x)` be almost complex
structures on the tangent spaces of `M`, tamed by `ω` and equal to `J(1, t)` for `s ≥ 1`, where the
end structures `J(1, t)` are of period one in `t` and `C²` in the charts of `M`. Let `e : M → F` be
an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth continuation cylinders from
`H₀` to `H₁`, of period one in `t`, with integrable energy density over the strip `ℝ × [0, 1)` and
energy at most `E₀` there, and let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite
set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`,
for the translates `vₖ(z) = uₖ(z + (Rₖ, 0))` and writing `G` for the complement of the translates
`Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for `H₁(t) dt`;
* `v` is `C¹` on `G`, and the translates converge to `v` on `G`, locally uniformly after applying
  `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J(1, t)(v) (∂ₜv - X_{H₁(t)}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₁))
    (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) (fun w ↦ u (φ n) (w + (R (φ n), 0))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (z + (R (φ n), 0))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (w + (R (φ n), 0))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici hH₁
      hH₁per (J := fun t ↦ J (1, t)) (contDiffOn_almostComplexInChartAt_comp contDiff_id hJ₁s)
      (fun t x ↦ hJt _ x) hJ₁per he he_inj
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- On `s ≥ 1` the cylinders are Floer half-cylinders of `H₁` and `J(1, t)`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one hω hJt hJ₁ (hfl k)
      (hint k) (hE k)
  exact h hR hu hper (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2

/-- **At their positive end, continuation cylinders in a closed manifold break off a Floer cylinder
of `H₁` between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy`,
let moreover `H₁` be `C⁴`, the end structures `J(1, t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of `H₁` be
nondegenerate. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
continuation cylinders from `H₀` to `H₁`, of period one in `t`, with integrable energy density over
the strip `ℝ × [0, 1)` and energy at most `E₀` there, and let `Rₖ → ∞` be heights. Then there are a
subsequence `φ`, a finite set `Z` in the strip with `#Z * δ ≤ E₀`, and a map `v` of period one in
`t`, `C¹` off the translates `Z + (0, n)` of `Z` and solving there the Floer equation for
`H₁(t) dt` and `J(1, t)`, whose energy density is integrable over the strip with integral at most
`E₀`, such that the translates `u_{φ n}(z + (R_{φ n}, 0))` converge to `v` off the translates of
`Z`, locally uniformly after applying `e`, and the loops of `v` converge uniformly after applying
`e`, and pointwise in `M`, to a one-periodic orbit `x₋` of `H₁` as `s → -∞` and to a one-periodic
orbit `x₊` of `H₁` as `s → ∞`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_continuationHomotopy
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₁)) (hH₁per : Periodic H₁ 1)
    (hJ₁s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (1, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₁per : Periodic (fun t ↦ J (1, t)) 1) (hJ₁ : ∀ s t, 1 ≤ s → J (s, t) = J (1, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
      IsNondegenerateFixedPt I (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 0 1)
        (x 0)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (w + (R (φ n), 0)))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (1, y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v) (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H₁ w.2) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H₁ t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨c, hc, hJc⟩ := exists_pos_forall_mul_norm_mvfderiv_sq_le_end hω hJ₁s hJt hJ₁per he
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici hH₁
      hH₁per (J := fun t ↦ J (1, t)) (contDiffOn_almostComplexInChartAt_comp contDiff_id hJ₁s)
      (fun t x ↦ hJt _ x) hJ₁per he he_inj hde hc hJc hnd
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- On `s ≥ 1` the cylinders are Floer half-cylinders of `H₁` and `J(1, t)`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_Ici_one hω hJt hJ₁ (hfl k)
      (hint k) (hE k)
  exact h hR hu hper (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2

/-- **At their negative end, continuation cylinders in a closed manifold break off a Floer cylinder
of `H₀`.** Let `ω` be a nondegenerate two-form on a compact boundaryless manifold `M`, let `H₀` and
`H₁` be Hamiltonians of period one in time, `H₀` of class `C³`, and let `J(z, x)` be almost complex
structures on the tangent spaces of `M`, tamed by `ω` and equal to `J(0, t)` for `s ≤ 0`, where the
end structures `J(0, t)` are of period one in `t` and `C²` in the charts of `M`. Let `e : M → F` be
an injective `C¹` map into a normed space, such as the Whitney embedding. There is a threshold
`δ > 0` with the following property. Let `uₖ : ℝ × ℝ → M` be smooth continuation cylinders from
`H₀` to `H₁`, of period one in `t`, with integrable energy density over the strip `ℝ × [0, 1)` and
energy at most `E₀` there, and let `Rₖ → ∞` be heights. Read the negative end in the reflected
coordinates `w ↦ -w`, in which it is a positive end, through the translates
`vₖ(z) = uₖ(-(z + (Rₖ, 0)))`. Then there are a subsequence `φ`, a finite set `Z` in the strip with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, writing `G` for the
complement of the translates `Z + (0, n)` of `Z`, the conclusions of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_continuationHomotopy` hold
for the reflected end data: the reflected Hamiltonian `-H₀(-t)` and the structures `J(0, -t)`. In
particular `v` solves `∂ₛv + J(0, -t)(v) (∂ₜv - X_{-H₀(-t)}(v)) = 0` on `G`, with energy at most
`E₀` over the strip, so that `w ↦ v(-w)` is a Floer cylinder of `H₀` and `J(0, t)`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy
    (hω : ω.IsNondegenerate) (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry H₀))
    (hH₀per : Periodic H₀ 1) (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) (fun w ↦ u (φ n) (-(w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (-(w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (-(z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (-(w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y ≤ E₀ := by
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
      (H := fun t x ↦ -H₀ (-t) x) (J := fun t ↦ J (0, -t))
      (hH₀.comp ((contDiff_neg.contMDiff (n := 3)).prodMap contMDiff_id)).neg
      (hH₀per.comp_neg.comp Neg.neg) (contDiffOn_almostComplexInChartAt_comp contDiff_neg hJ₀s)
      (fun t x ↦ hJt _ x) hJ₀per.comp_neg he he_inj
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- The reflected cylinders are Floer half-cylinders of `-H₀(-t)` and `J(0, -t)` on `s ≥ 0`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero hω hH₀per
      hH₁per hJt hJ₀ (hper k) (hfl k) (hint k) (hE k)
  exact h hR (u := fun k w ↦ u k (-w)) (fun k ↦ (hu k).comp contDiff_neg.contMDiff)
    (fun k s t ↦ by
      simp only [Prod.neg_mk]
      rw [← hper k (-s) (-(t + 1)), neg_add, neg_add_cancel_right])
    (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2

/-- **At their negative end, continuation cylinders in a closed manifold break off a Floer cylinder
of `H₀` between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_neg_add_continuationHomotopy`,
let moreover `H₀` be `C⁴`, the end structures `J(0, t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of the
reflected Hamiltonian `-H₀(-t)` be nondegenerate. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth continuation cylinders from `H₀` to `H₁`, of period one in `t`, with
integrable energy density over the strip `ℝ × [0, 1)` and energy at most `E₀` there, and let
`Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip with
`#Z * δ ≤ E₀`, and a map `v` of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and
solving there the Floer equation for `-H₀(-t) dt` and `J(0, -t)`, whose energy density is
integrable over the strip with integral at most `E₀`, such that the reflected translates
`u_{φ n}(-(z + (R_{φ n}, 0)))` converge to `v` off the translates of `Z`, locally uniformly after
applying `e`, and the loops of `v` converge uniformly after applying `e`, and pointwise in `M`, to a
one-periodic orbit `x₋` of `-H₀(-t)` as `s → -∞` and to a one-periodic orbit `x₊` of `-H₀(-t)` as
`s → ∞`. Reflected back, `w ↦ v(-w)` runs from the orbit `t ↦ x₊(-t)` of `H₀` to the orbit
`t ↦ x₋(-t)` of `H₀`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_neg_add_continuationHomotopy
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate)
    (hH₀ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry H₀)) (hH₀per : Periodic H₀ 1)
    (hH₁per : Periodic H₁ 1)
    (hJ₀s : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ J (0, z.2))
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hJ₀per : Periodic (fun t ↦ J (0, t)) 1) (hJ₀ : ∀ s t, s ≤ 0 → J (s, t) = J (0, t))
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃R : ℕ → ℝ⦄ ⦃E₀ : ℝ⦄, Tendsto R atTop atTop →
      (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k)) →
      (∀ k s t, u k (s, t + 1) = u k (s, t)) →
      (∀ k z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u k z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z).toLinearMap) →
      (∀ k, IntegrableOn
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k))
        (univ ×ˢ Ico 0 1)) →
      (∀ k, ∫ z in univ ×ˢ Ico 0 1,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (continuationHomotopy H₀ H₁) (u k) z ≤ E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn (fun n w ↦ e (u (φ n) (-(w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (0, -y.2) (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ -H₀ (-w.2) x) v y ≤ E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (fun y ↦ -H₀ (-t) y)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  obtain ⟨c, hc, hJc⟩ := exists_pos_forall_mul_norm_mvfderiv_sq_le_end hω hJ₀s hJt hJ₀per he
  obtain ⟨δ, hδ, h⟩ :=
    hω.exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
      (H := fun t x ↦ -H₀ (-t) x) (J := fun t ↦ J (0, -t))
      (hH₀.comp ((contDiff_neg.contMDiff (n := 4)).prodMap contMDiff_id)).neg
      (hH₀per.comp_neg.comp Neg.neg) (contDiffOn_almostComplexInChartAt_comp contDiff_neg hJ₀s)
      (fun t x ↦ hJt _ x) hJ₀per.comp_neg he he_inj hde hc
      (fun t ↦ hJc (-t)) hnd
  refine ⟨δ, hδ, fun u R E₀ hR hu hper hfl hint hE ↦ ?_⟩
  -- The reflected cylinders are Floer half-cylinders of `-H₀(-t)` and `J(0, -t)` on `s ≥ 0`.
  have hend (k : ℕ) :=
    floer_and_integrableOn_and_setIntegral_le_continuationHomotopy_comp_neg_Ici_zero hω hH₀per
      hH₁per hJt hJ₀ (hper k) (hfl k) (hint k) (hE k)
  exact h hR (u := fun k w ↦ u k (-w)) (fun k ↦ (hu k).comp contDiff_neg.contMDiff)
    (fun k s t ↦ by
      simp only [Prod.neg_mk]
      rw [← hper k (-s) (-(t + 1)), neg_add, neg_add_cancel_right])
    (fun k ↦ (hend k).1) (fun k ↦ (hend k).2.1) fun k ↦ (hend k).2.2

end TauCeti.SmoothTwoForm.IsNondegenerate
