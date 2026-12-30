/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
public import TauCeti.Geometry.Symplectic.Hamiltonian.OrbitRotation
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm

/-!
# Rotating the time origin of the Floer differential

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a Hamiltonian of period one in
time and `J_t` a time-dependent almost complex structure, which need not be periodic. Moving the
time origin by `a` gives the data `H_a(t) = H(t + a)` and `J_a(t) = J(t + a)`. This is how the data
at an end of a Floer solution read when the asymptotic marker of the end is rotated. For instance
the exchange `w ↦ 1 - w` of the inputs of a pair of pants turns its output end by half a period.

This file identifies the mod-two Floer complexes of the two sets of data:

* The bijection `x ↦ x(· + a)` from the one-periodic orbits of `H` in a set `K` to those of `H_a`
  (`TauCeti.SymplecticForm.periodicOrbitsIn.rotate`) preserves the degree
  (`TauCeti.SymplecticForm.floerDegree_rotate`, in `TauCeti.Geometry.Symplectic.Floer.OrbitDegree`).
* The rotation `u ↦ u(·, · + a)` of the cylinder turns the connecting trajectories of `(H, J)` into
  those of `(H_a, J_a)` (`TauCeti.SymplecticForm.isConnectingTrajectory_comp_rotate_iff`), and
  commutes with the translations in `s`. So it induces a bijection of the moduli spaces
  (`TauCeti.SymplecticForm.ConnectingModuliSpace.rotate`), which have the same number of elements
  (`TauCeti.SymplecticForm.natCard_connectingModuliSpace_comp_add_right`).
* So the matrices of the two Floer differentials agree under the bijection of the orbits
  (`TauCeti.SymplecticForm.floerMatrix_submatrix_rotate`). The same holds for data which are only
  propositionally equal to `H_a` and `J_a`
  (`TauCeti.SymplecticForm.floerMatrix_submatrix_eq_of_comp_add_right`).

That the rotation also preserves the action is
`TauCeti.SymplecticForm.hamiltonianAction_comp_add_right`, in
`TauCeti.Geometry.Symplectic.Floer.Action`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on connecting orbits and the Floer complex.
-/

public section

noncomputable section

open Function MeasureTheory Set

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V}

/-- **The rotation of a connecting trajectory.** If `u` is a connecting trajectory of `(H, J)` from
`x₀` to `x₁`, for `H` of period one in time, then `(s, t) ↦ u (s, t + a)` is a connecting
trajectory of the data `t ↦ H (t + a)` and `t ↦ J (t + a)` from `x₀(· + a)` to `x₁(· + a)`. -/
theorem IsConnectingTrajectory.comp_rotate {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hH : Periodic H 1) (a : ℝ) :
    ω.IsConnectingTrajectory (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K (fun t ↦ x₀ (t + a))
      (fun t ↦ x₁ (t + a)) fun z ↦ u (z + (0, a)) where
  contDiff := h.contDiff.comp (contDiff_id.add contDiff_const)
  periodic s t := by simpa [add_right_comm] using h.periodic s (t + a)
  mem _ := h.mem _
  isComplexLinearMap z := by
    have := h.isComplexLinearMap (z + (0, a))
    rwa [← ω.perturbedFDeriv_comp_add_right] at this
  lintegral_floerEnergyDensity_ne_top := by
    -- The strip `ℝ × [a, a + 1]` is covered by three periods of the energy density.
    set g : ℝ × ℝ → ENNReal := fun z ↦
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)
    have hg : Periodic g ((0 : ℝ), (1 : ℝ)) := fun z ↦
      congrArg ENNReal.ofReal (ω.periodic_floerEnergyDensity (Ks := fun _ _ ↦ 0)
        (Kt := fun w ↦ H w.2) (u := u) (v := (0, 1)) (fun _ ↦ rfl) (fun w ↦ hH w.2)
        (fun ⟨s, t⟩ ↦ by simpa using h.periodic s t) z)
    have hsub : Icc a (a + 1) ⊆ Ico (⌊a⌋ : ℝ) (⌊a⌋ + (3 : ℕ)) := fun t ht ↦
      ⟨(Int.floor_le a).trans ht.1, by push_cast; linarith [Int.lt_floor_add_one a, ht.2]⟩
    have hle := hg.setLIntegral_prod_le_natCast_mul_of_subset_Ico MeasurableSet.univ hsub
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (0, a) (univ ×ˢ Icc a (a + 1))
    have hpre : (· + ((0, a) : ℝ × ℝ)) ⁻¹' ((univ : Set ℝ) ×ˢ Icc a (a + 1)) =
        univ ×ˢ Icc 0 1 := by
      ext ⟨s, t⟩
      simp [add_comm a]
    simp only [floerEnergyDensity_constSmooth, hpre, Prod.snd_add] at hE
    rw [hE]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top 3) h.lintegral_floerEnergyDensity_ne_top) hle
  tendstoUniformly_atBot := by
    simpa [comp_def] using h.tendstoUniformly_atBot.comp (· + a)
  tendstoUniformly_atTop := by
    simpa [comp_def] using h.tendstoUniformly_atTop.comp (· + a)

/-- **The rotation of connecting trajectories**, as a characterization: for `H` of period one in
time, `(s, t) ↦ u (s, t + a)` is a connecting trajectory of the rotated data between the rotated
loops exactly when `u` is a connecting trajectory of the data. -/
theorem isConnectingTrajectory_comp_rotate_iff {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}
    (hH : Periodic H 1) (a : ℝ) :
    ω.IsConnectingTrajectory (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K (fun t ↦ x₀ (t + a))
        (fun t ↦ x₁ (t + a)) (fun z ↦ u (z + (0, a))) ↔
      ω.IsConnectingTrajectory H J K x₀ x₁ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_rotate hH a⟩
  -- Rotating back by `-a` recovers the map and the data.
  have h' := h.comp_rotate (hH.add_const a) (-a)
  simp only [add_assoc, Prod.mk_add_mk, neg_add_cancel, add_zero, Prod.mk_zero_zero] at h'
  exact h'

/-- **The rotation of the space of connecting trajectories.** For a Hamiltonian `H` of period
one, `u ↦ u (·, · + a)` is a bijection from the connecting trajectories of `(H_t, J_t)` in `K` from
`x₀` to `x₁` to those of the rotated data between the rotated loops. -/
def connectingTrajectorySpace.rotate {x₀ x₁ : ℝ → V} (hH : Periodic H 1) (a : ℝ) :
    ω.connectingTrajectorySpace H J K x₀ x₁ ≃
      ω.connectingTrajectorySpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) :=
  ((translationFlow ((0, 1) : ℝ × ℝ)).toHomeomorph a).toEquiv.subtypeEquiv fun u ↦ by
    rw [mem_connectingTrajectorySpace, mem_connectingTrajectorySpace,
      ← isConnectingTrajectory_comp_rotate_iff hH a]
    have h : ⇑(translationFlow ((0, 1) : ℝ × ℝ) a u) = fun z ↦ u (z + (0, a)) :=
      funext fun z ↦ by simp
    exact iff_of_eq (congrArg _ h.symm)

/-- The rotation acts on trajectories as the translation flow along `(0, 1)` at time `a`. -/
@[simp]
theorem connectingTrajectorySpace.coe_rotate {x₀ x₁ : ℝ → V} (hH : Periodic H 1) (a : ℝ)
    (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    (connectingTrajectorySpace.rotate hH a u).val =
      translationFlow ((0, 1) : ℝ × ℝ) a u.val :=
  (rfl)

/-- **The rotation of the moduli space of connecting trajectories.** For a Hamiltonian `H` of
period one, `u ↦ u (·, · + a)` commutes with the translations in `s`, and so induces a bijection
from the moduli space of connecting trajectories of `(H_t, J_t)` in `K` from `x₀` to `x₁` to that
of the rotated data between the rotated loops. -/
def ConnectingModuliSpace.rotate {x₀ x₁ : ℝ → V} (hH : Periodic H 1) (a : ℝ) :
    ω.ConnectingModuliSpace H J K x₀ x₁ ≃
      ω.ConnectingModuliSpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) :=
  Quotient.congr (connectingTrajectorySpace.rotate hH a) fun u v ↦ by
    rw [Flow.orbitRelOn_apply, Flow.orbitRelOn_apply]
    refine exists_congr fun c ↦ ?_
    rw [connectingTrajectorySpace.coe_rotate, connectingTrajectorySpace.coe_rotate,
      translationFlow_comm]
    exact ((translationFlow ((0, 1) : ℝ × ℝ)).toHomeomorph a).injective.eq_iff.symm

/-- The rotation of the class of a connecting trajectory is the class of its rotation. -/
@[simp]
theorem ConnectingModuliSpace.rotate_mk {x₀ x₁ : ℝ → V} (hH : Periodic H 1) (a : ℝ)
    (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    ConnectingModuliSpace.rotate hH a (Quotient.mk _ u) =
      Quotient.mk _ (connectingTrajectorySpace.rotate hH a u) :=
  (rfl)

/-- **Rotating the time origin preserves the number of connecting trajectories** modulo
translation, for `H` of period one in time. -/
theorem natCard_connectingModuliSpace_comp_add_right (hH : Periodic H 1) (a : ℝ) (x₀ x₁ : ℝ → V) :
    Nat.card (ω.ConnectingModuliSpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) fun t ↦ x₁ (t + a)) =
      Nat.card (ω.ConnectingModuliSpace H J K x₀ x₁) :=
  (Nat.card_congr (ConnectingModuliSpace.rotate hH a)).symm

/-- **The Floer matrix does not depend on the time origin**, for data given up to equality. Let `H`
have period one in time, let `H' = H(· + a)` and `J' = J(· + a)`, and let `e` be the bijection
`x ↦ x(· + a)` from the one-periodic orbits of `H` in `K` to those of `H'`. Then `e` carries the
matrix of the mod-two Floer differential of `(H, J)` to that of `(H', J')`. No periodicity of `J` is
needed. -/
theorem floerMatrix_submatrix_eq_of_comp_add_right {H' : ℝ → V → ℝ}
    {J' : ℝ → V → AlmostComplexStructure V} {hH : ContDiff ℝ 2 (uncurry H)}
    {hH' : ContDiff ℝ 2 (uncurry H')} (hHp : Periodic H 1) {a : ℝ}
    (hHe : H' = fun t ↦ H (t + a)) (hJe : J' = fun t ↦ J (t + a))
    (e : ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn H' K)
    (he : ∀ x, (e x).val = fun t ↦ x.val (t + a)) :
    (ω.floerMatrix J' K hH').submatrix e e = ω.floerMatrix J K hH := by
  subst hHe hJe
  obtain rfl : e = periodicOrbitsIn.rotate a :=
    Equiv.ext fun x ↦ Subtype.ext ((he x).trans (periodicOrbitsIn.coe_rotate a x).symm)
  ext x y
  rw [Matrix.submatrix_apply, floerMatrix_apply, floerMatrix_apply, floerDegree_rotate hHp,
    floerDegree_rotate hHp, periodicOrbitsIn.coe_rotate, periodicOrbitsIn.coe_rotate,
    natCard_connectingModuliSpace_comp_add_right hHp]

/-- **The Floer matrix does not depend on the time origin.** For `H` of period one in time, the
bijection `x ↦ x(· + a)` from the one-periodic orbits of `H` in `K` to those of `t ↦ H (t + a)`
carries the matrix of the mod-two Floer differential of `(H, J)` to that of `t ↦ H (t + a)` and
`t ↦ J (t + a)`. -/
theorem floerMatrix_submatrix_rotate {hH : ContDiff ℝ 2 (uncurry H)} (hHp : Periodic H 1) (a : ℝ) :
    (ω.floerMatrix (fun t ↦ J (t + a)) K (hH.uncurry_comp_add_right a)).submatrix
        (periodicOrbitsIn.rotate a) (periodicOrbitsIn.rotate a) = ω.floerMatrix J K hH :=
  floerMatrix_submatrix_eq_of_comp_add_right hHp rfl rfl _ (periodicOrbitsIn.coe_rotate a)

end TauCeti.SymplecticForm
