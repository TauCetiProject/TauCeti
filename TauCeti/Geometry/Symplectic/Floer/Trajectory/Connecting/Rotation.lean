/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation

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

/-- The translation by `(0, b)` pulls the strip `ℝ × [b, b + 1]` back to `ℝ × [0, 1]`. -/
private theorem preimage_add_right_univ_prod_Icc (b : ℝ) :
    (· + ((0, b) : ℝ × ℝ)) ⁻¹' ((univ : Set ℝ) ×ˢ Icc b (b + 1)) = univ ×ˢ Icc 0 1 := by
  ext ⟨s, t⟩
  simp [add_comm b 1]

/-- A connecting trajectory has the same energy over all strips `ℝ × [n, n + 1]` with `n` an
integer, since `u` and `H` have period one. No regularity of `H` is needed, as the strips are
translates of each other. -/
private theorem IsConnectingTrajectory.setLIntegral_floerEnergyDensity_Icc_intCast
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hHper : Periodic H 1) (n : ℤ) :
    ∫⁻ z in univ ×ˢ Icc (n : ℝ) (n + 1),
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ∫⁻ z in univ ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) := by
  have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
    (fun w ↦ H w.2) u (0, (n : ℝ)) (univ ×ˢ Icc (n : ℝ) (n + 1))
  have hu : (fun w : ℝ × ℝ ↦ u (w + (0, (n : ℝ)))) = u := funext fun w ↦ by
    simpa only [Prod.add_def, add_zero, mul_one] using (h.periodic w.1).int_mul n w.2
  have hH : (fun w : ℝ × ℝ ↦ H (w.2 + n)) = fun w ↦ H w.2 := funext fun w ↦ by
    simpa only [mul_one] using hHper.int_mul n w.2
  simp only [floerEnergyDensity_constSmooth, preimage_add_right_univ_prod_Icc, Prod.snd_add, hu,
    hH] at hE
  exact hE.symm

/-- **The rotation of a connecting trajectory.** If `u` is a connecting trajectory of the
Hamiltonian `H` of period one from `x₀` to `x₁`, then `(s, t) ↦ u (s, t + a)` is a connecting
trajectory of the rotated data `(H_{t + a}, J_{t + a})` between the rotated loops. No regularity of
`H` is needed: the energy of the rotated trajectory is at most twice that of `u`. -/
theorem IsConnectingTrajectory.rotate (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hHper : Periodic H 1) (a : ℝ) :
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
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (0, a) (univ ×ˢ Icc a (a + 1))
    simp only [floerEnergyDensity_constSmooth, preimage_add_right_univ_prod_Icc, Prod.snd_add] at hE
    -- The strip `[a, a + 1]` is covered by the strips of width one from `⌊a⌋` and from `⌊a⌋ + 1`.
    have hcover : (univ : Set ℝ) ×ˢ Icc a (a + 1) ⊆
        univ ×ˢ Icc (⌊a⌋ : ℝ) (⌊a⌋ + 1) ∪ univ ×ˢ Icc ((⌊a⌋ + 1 : ℤ) : ℝ) ((⌊a⌋ + 1 : ℤ) + 1) := by
      rw [← prod_union]
      refine prod_mono_right fun t ht ↦ ?_
      push_cast
      obtain h' | h' := le_total t (⌊a⌋ + 1)
      · exact .inl ⟨(Int.floor_le a).trans ht.1, h'⟩
      · exact .inr ⟨h', by linarith [ht.2, Int.lt_floor_add_one a]⟩
    rw [hE]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
      ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _))
    all_goals
      rw [h.setLIntegral_floerEnergyDensity_Icc_intCast hHper]
      exact h.lintegral_floerEnergyDensity_ne_top
  tendstoUniformly_atBot := by
    simpa only [Prod.mk_add_mk, add_zero, comp_def] using h.tendstoUniformly_atBot.comp (· + a)
  tendstoUniformly_atTop := by
    simpa only [Prod.mk_add_mk, add_zero, comp_def] using h.tendstoUniformly_atTop.comp (· + a)

/-- **The rotation exchanges connecting trajectories.** For a Hamiltonian `H` of period one,
the map `(s, t) ↦ u (s, t + a)` is a connecting trajectory of the rotated data between the rotated
loops exactly when `u` is one of the original data. -/
theorem isConnectingTrajectory_rotate_iff (hHper : Periodic H 1) (a : ℝ) :
    ω.IsConnectingTrajectory (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
      (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) (fun z ↦ u (z + (0, a))) ↔
      ω.IsConnectingTrajectory H J K x₀ x₁ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rotate hHper a⟩
  have h' := h.rotate (hHper.add_const a) (-a)
  simpa only [add_assoc, Prod.mk_add_mk, neg_add_cancel, add_neg_cancel, add_zero,
    Prod.mk_zero_zero] using h'

/-- **The rotation of the space of connecting trajectories.** For a Hamiltonian `H` of period
one, `u ↦ u (·, · + a)` is a bijection from the connecting trajectories of `(H_t, J_t)` in `K` from
`x₀` to `x₁` to those of the rotated data between the rotated loops. -/
def connectingTrajectorySpace.rotate (hHper : Periodic H 1) (a : ℝ) :
    ω.connectingTrajectorySpace H J K x₀ x₁ ≃
      ω.connectingTrajectorySpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) :=
  ((translationFlow ((0, 1) : ℝ × ℝ)).toHomeomorph a).toEquiv.subtypeEquiv fun u ↦ by
    rw [mem_connectingTrajectorySpace, mem_connectingTrajectorySpace,
      ← isConnectingTrajectory_rotate_iff hHper a]
    have h : ⇑(translationFlow ((0, 1) : ℝ × ℝ) a u) = fun z ↦ u (z + (0, a)) :=
      funext fun z ↦ by simp
    exact iff_of_eq (congrArg _ h.symm)

/-- The rotation acts on trajectories as the translation flow along `(0, 1)` at time `a`. -/
@[simp]
theorem connectingTrajectorySpace.coe_rotate (hHper : Periodic H 1) (a : ℝ)
    (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    (connectingTrajectorySpace.rotate hHper a u).val =
      translationFlow ((0, 1) : ℝ × ℝ) a u.val :=
  (rfl)

/-- **The rotation of the moduli space of connecting trajectories.** For a Hamiltonian `H` of
period one, `u ↦ u (·, · + a)` commutes with the translations in `s`, and so induces a bijection
from the moduli space of connecting trajectories of `(H_t, J_t)` in `K` from `x₀` to `x₁` to that
of the rotated data between the rotated loops. -/
def ConnectingModuliSpace.rotate (hHper : Periodic H 1) (a : ℝ) :
    ω.ConnectingModuliSpace H J K x₀ x₁ ≃
      ω.ConnectingModuliSpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) (fun t ↦ x₁ (t + a)) :=
  Quotient.congr (connectingTrajectorySpace.rotate hHper a) fun u v ↦ by
    rw [Flow.orbitRelOn_apply, Flow.orbitRelOn_apply]
    refine exists_congr fun c ↦ ?_
    rw [connectingTrajectorySpace.coe_rotate, connectingTrajectorySpace.coe_rotate,
      translationFlow_comm]
    exact ((translationFlow ((0, 1) : ℝ × ℝ)).toHomeomorph a).injective.eq_iff.symm

/-- The rotation of the class of a connecting trajectory is the class of its rotation. -/
@[simp]
theorem ConnectingModuliSpace.rotate_mk (hHper : Periodic H 1) (a : ℝ)
    (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    ConnectingModuliSpace.rotate hHper a (Quotient.mk _ u) =
      Quotient.mk _ (connectingTrajectorySpace.rotate hHper a u) :=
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
    ← Nat.card_congr (ConnectingModuliSpace.rotate hHper a)]

end TauCeti.SymplecticForm
