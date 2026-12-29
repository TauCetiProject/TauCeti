/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# Rotating the time origin of the Floer complex

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a Hamiltonian of period one in
time, `J_t` a loop of almost complex structures, and `a` a real number. The rotation
`(s, t) ↦ (s, t + a)` of the cylinder turns a Floer trajectory `u` of `(H_t, J_t)` from `x₀` to `x₁`
into the Floer trajectory `(s, t) ↦ u (s, t + a)` of the rotated data `(H_{t + a}, J_{t + a})` from
`t ↦ x₀ (t + a)` to `t ↦ x₁ (t + a)`
(`TauCeti.SymplecticForm.isConnectingTrajectory_rotate_iff`). It commutes with the translations in
`s`, so it induces a bijection of moduli spaces
(`TauCeti.SymplecticForm.ConnectingModuliSpace.rotate`).

The rotation of the one-periodic orbits (`TauCeti.SymplecticForm.periodicOrbitsIn.rotate`) preserves
the degrees (`TauCeti.SymplecticForm.floerDegree_rotate`). So it identifies the matrix of the
mod-two Floer differential of the rotated data with that of the original data
(`TauCeti.SymplecticForm.floerMatrix_rotate`).

Rotated data arise when the asymptotic marker of an end of a Floer solution is moved. For example,
the exchange `w ↦ 1 - w` of the two inputs of a pair of pants rotates its output end by half a
period.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on connecting orbits and the Floer complex.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- **The rotation of a connecting trajectory.** If `u` is a connecting trajectory of the `C¹`
Hamiltonian `H` of period one from `x₀` to `x₁`, then `(s, t) ↦ u (s, t + a)` is a connecting
trajectory of the rotated data `(H_{t + a}, J_{t + a})` between the rotated loops. -/
theorem IsConnectingTrajectory.rotate (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1) (a : ℝ) :
    ω.IsConnectingTrajectory (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
      (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) fun z ↦ u (z + (0, a)) where
  contDiff := h.contDiff.comp (contDiff_id.add contDiff_const)
  periodic s := by
    simpa only [Periodic, Prod.mk_add_mk, add_zero] using (h.periodic s).add_const a
  mem _ := h.mem _
  isComplexLinearMap z := by
    have hz := h.isComplexLinearMap (z + (0, a))
    rwa [← ω.perturbedFDeriv_comp_add_right] at hz
  lintegral_floerEnergyDensity_ne_top := by
    have hpre : (· + ((0, a) : ℝ × ℝ)) ⁻¹' ((univ : Set ℝ) ×ˢ Icc a (a + 1)) =
        univ ×ˢ Icc 0 1 := by
      ext ⟨s, t⟩
      simp [add_comm a 1]
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (0, a) (univ ×ˢ Icc a (a + 1))
    simp only [floerEnergyDensity_constSmooth, hpre, Prod.snd_add] at hE
    have hcont : Continuous (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u) :=
      continuousOn_univ.1 <| ω.continuousOn_floerEnergyDensity isOpen_univ
        (h.contDiff.of_le (mod_cast le_top)).contDiffOn contDiffOn_const
        (hH.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
    have hper (s t : ℝ) : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t + 1) =
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u (s, t) := by
      simpa only [floerEnergyDensity_constSmooth] using
        ω.constSmooth.floerEnergyDensity_add_one hHper h.periodic s t
    exact (hE.trans (setLIntegral_univ_prod_Icc_add_eq_of_periodic one_pos
      hcont.measurable.ennreal_ofReal (fun s t ↦ by rw [hper]) a)).trans_ne
      h.lintegral_floerEnergyDensity_ne_top
  tendstoUniformly_atBot := by
    simpa only [Prod.mk_add_mk, add_zero, comp_def] using h.tendstoUniformly_atBot.comp (· + a)
  tendstoUniformly_atTop := by
    simpa only [Prod.mk_add_mk, add_zero, comp_def] using h.tendstoUniformly_atTop.comp (· + a)

/-- **The rotation exchanges connecting trajectories.** For a `C¹` Hamiltonian `H` of period one,
the map `(s, t) ↦ u (s, t + a)` is a connecting trajectory of the rotated data between the rotated
loops exactly when `u` is one of the original data. -/
theorem isConnectingTrajectory_rotate_iff (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
    (a : ℝ) :
    ω.IsConnectingTrajectory (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
      (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) (fun z ↦ u (z + (0, a))) ↔
      ω.IsConnectingTrajectory H J K x₀ x₁ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rotate hH hHper a⟩
  have h' := h.rotate (hH.uncurry_comp_add_right a) (hHper.add_const a) (-a)
  simpa only [add_assoc, Prod.mk_add_mk, neg_add_cancel, add_neg_cancel, add_zero,
    Prod.mk_zero_zero] using h'

/-- **The rotation of the space of connecting trajectories.** For a `C¹` Hamiltonian `H` of period
one, `u ↦ u (·, · + a)` is a bijection from the connecting trajectories of `(H_t, J_t)` in `K` from
`x₀` to `x₁` to those of the rotated data between the rotated loops. -/
def connectingTrajectorySpace.rotate (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
    (a : ℝ) :
    ω.connectingTrajectorySpace H J K x₀ x₁ ≃
      ω.connectingTrajectorySpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) :=
  ((translationFlow ((0, 1) : ℝ × ℝ)).toHomeomorph a).toEquiv.subtypeEquiv fun u ↦ by
    rw [mem_connectingTrajectorySpace, mem_connectingTrajectorySpace,
      ← isConnectingTrajectory_rotate_iff hH hHper a]
    have h : ⇑(translationFlow ((0, 1) : ℝ × ℝ) a u) = fun z ↦ u (z + (0, a)) :=
      funext fun z ↦ by simp
    exact iff_of_eq (congrArg _ h.symm)

/-- The rotation acts on trajectories as the translation flow along `(0, 1)` at time `a`. -/
@[simp]
theorem connectingTrajectorySpace.coe_rotate (hH : ContDiff ℝ 1 (uncurry H))
    (hHper : Periodic H 1) (a : ℝ) (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    (connectingTrajectorySpace.rotate hH hHper a u).val =
      translationFlow ((0, 1) : ℝ × ℝ) a u.val :=
  (rfl)

/-- **The rotation of the moduli space of connecting trajectories.** For a `C¹` Hamiltonian `H` of
period one, `u ↦ u (·, · + a)` commutes with the translations in `s`, and so induces a bijection
from the moduli space of connecting trajectories of `(H_t, J_t)` in `K` from `x₀` to `x₁` to that
of the rotated data between the rotated loops. -/
def ConnectingModuliSpace.rotate (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1) (a : ℝ) :
    ω.ConnectingModuliSpace H J K x₀ x₁ ≃
      ω.ConnectingModuliSpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) :=
  Quotient.congr (connectingTrajectorySpace.rotate hH hHper a) fun u v ↦ by
    rw [Flow.orbitRelOn_apply, Flow.orbitRelOn_apply]
    refine exists_congr fun c ↦ ?_
    rw [connectingTrajectorySpace.coe_rotate, connectingTrajectorySpace.coe_rotate,
      translationFlow_comm]
    exact ((translationFlow ((0, 1) : ℝ × ℝ)).toHomeomorph a).injective.eq_iff.symm

/-- The rotation of the class of a connecting trajectory is the class of its rotation. -/
@[simp]
theorem ConnectingModuliSpace.rotate_mk (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
    (a : ℝ) (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    ConnectingModuliSpace.rotate hH hHper a (Quotient.mk _ u) =
      Quotient.mk _ (connectingTrajectorySpace.rotate hH hHper a u) :=
  (rfl)

/-- **Moving the time origin preserves the Floer differential.** For a one-periodic Hamiltonian, the
rotation of the one-periodic orbits identifies the matrix of the mod-two Floer differential of the
rotated data `(H_{t + a}, J_{t + a})` with that of `(H_t, J_t)`. -/
theorem floerMatrix_rotate (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1) (a : ℝ)
    (x y : ω.periodicOrbitsIn H K) :
    ω.floerMatrix (fun t ↦ J (t + a)) K (hH.uncurry_comp_add_right a)
        (periodicOrbitsIn.rotate a x) (periodicOrbitsIn.rotate a y) =
      ω.floerMatrix J K hH x y := by
  rw [floerMatrix_apply, floerMatrix_apply, floerDegree_rotate hH hHper,
    floerDegree_rotate hH hHper, periodicOrbitsIn.coe_rotate, periodicOrbitsIn.coe_rotate,
    ← Nat.card_congr (ConnectingModuliSpace.rotate (hH.of_le one_le_two) hHper a)]

end TauCeti.SymplecticForm
