/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Hamiltonian.OrbitRotation
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm

/-!
# Rotating the time origin of the Floer differential

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a Hamiltonian of period one in
time and `J_t` almost complex structures of period one in time. Moving the time origin by `a` gives
the data `H_a(t) = H(t + a)` and `J_a(t) = J(t + a)`. This is how the data at an end of a Floer
solution read when the asymptotic marker of the end is rotated. For instance the exchange
`w ↦ 1 - w` of the inputs of a pair of pants turns its output end by half a period.

This file identifies the mod-two Floer complexes of the two sets of data:

* `TauCeti.SymplecticForm.periodicOrbitsIn.rotate` is the bijection `x ↦ x(· + a)` from the
  one-periodic orbits of `H` in a set `K` to those of `H_a`. It preserves the degree
  (`TauCeti.SymplecticForm.floerDegree_rotate`).
* The rotation `u ↦ u(·, · + a)` of the cylinder turns the connecting trajectories of `(H, J)` into
  those of `(H_a, J_a)` (`TauCeti.SymplecticForm.isConnectingTrajectory_comp_add_right_iff`), and
  commutes with the translations in `s`. So the moduli spaces have the same number of elements
  (`TauCeti.SymplecticForm.natCard_connectingModuliSpace_comp_add_right`).
* So the matrices of the two Floer differentials agree under the bijection of the orbits
  (`TauCeti.SymplecticForm.floerMatrix_submatrix_rotate`).

That the rotation also preserves the action is
`TauCeti.SymplecticForm.hamiltonianAction_comp_add_right`, in
`TauCeti.Geometry.Symplectic.Floer.Action.Rotation`.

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

/-- Moving the time origin by `a` turns the one-periodic orbits of `H` in `K` into those of
`t ↦ H (t + a)`. -/
theorem comp_add_right_mem_periodicOrbitsIn {x : ℝ → V} (hx : x ∈ ω.periodicOrbitsIn H K)
    (a : ℝ) : (fun t ↦ x (t + a)) ∈ ω.periodicOrbitsIn (fun t ↦ H (t + a)) K := by
  obtain ⟨hp, hd, hm⟩ := mem_periodicOrbitsIn.1 hx
  exact mem_periodicOrbitsIn.2 ⟨fun t ↦ by simp only [add_right_comm t 1 a, hp (t + a)],
    fun t ↦ (hd (t + a)).comp_add_const t a, fun t ↦ hm (t + a)⟩

/-- **The rotation of the one-periodic orbits**: the bijection `x ↦ x(· + a)` from the one-periodic
orbits of `H` in `K` to those of the Hamiltonian `t ↦ H (t + a)`. -/
def periodicOrbitsIn.rotate (a : ℝ) :
    ω.periodicOrbitsIn H K ≃ ω.periodicOrbitsIn (fun t ↦ H (t + a)) K where
  toFun x := ⟨fun t ↦ x.val (t + a), comp_add_right_mem_periodicOrbitsIn x.property a⟩
  invFun y := ⟨fun t ↦ y.val (t + -a), by
    simpa only [neg_add_cancel_right] using comp_add_right_mem_periodicOrbitsIn y.property (-a)⟩
  left_inv x := by simp
  right_inv y := by simp

/-- The rotated orbit is `t ↦ x (t + a)`. -/
@[simp]
theorem periodicOrbitsIn.coe_rotate (a : ℝ) (x : ω.periodicOrbitsIn H K) :
    (periodicOrbitsIn.rotate a x).val = fun t ↦ x.val (t + a) :=
  (rfl)

/-- The inverse of the rotation by `a` is the rotation by `-a`. -/
@[simp]
theorem periodicOrbitsIn.coe_rotate_symm (a : ℝ)
    (y : ω.periodicOrbitsIn (fun t ↦ H (t + a)) K) :
    ((periodicOrbitsIn.rotate a).symm y).val = fun t ↦ y.val (t + -a) :=
  (rfl)

/-- **The degree of an orbit does not depend on the time origin.** -/
theorem floerDegree_rotate {hH : ContDiff ℝ 2 (uncurry H)} (hHp : Periodic H 1) (a : ℝ)
    (x : ω.periodicOrbitsIn H K) :
    floerDegree (hH.uncurry_comp_add_right a) (periodicOrbitsIn.rotate a x) = floerDegree hH x := by
  rw [floerDegree_def, floerDegree_def]
  exact congrArg _ (ω.orbitConleyZehnderIndex_comp_add_right hH hHp
    (periodicOrbitsIn.continuous x) (periodicOrbitsIn.periodic x) a)

/-- **The rotation of a connecting trajectory.** If `u` is a connecting trajectory of `(H, J)` from
`x₀` to `x₁`, for data of period one in time, then `(s, t) ↦ u (s, t + a)` is a connecting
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

/-- **The rotation of connecting trajectories**, as a characterization: `(s, t) ↦ u (s, t + a)` is
a connecting trajectory of the rotated data between the rotated loops exactly when `u` is a
connecting trajectory of the data. -/
theorem isConnectingTrajectory_comp_add_right_iff {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}
    (hH : Periodic H 1) (a : ℝ) :
    ω.IsConnectingTrajectory (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K (fun t ↦ x₀ (t + a))
        (fun t ↦ x₁ (t + a)) (fun z ↦ u (z + (0, a))) ↔
      ω.IsConnectingTrajectory H J K x₀ x₁ u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_rotate hH a⟩
  -- Rotating back by `-a` recovers the map and the data.
  have h' := h.comp_rotate (hH.add_const a) (-a)
  simp only [add_assoc, Prod.mk_add_mk, neg_add_cancel, add_zero, Prod.mk_zero_zero] at h'
  exact h'

/-- **Rotating the time origin preserves the number of connecting trajectories** modulo
translation, for data of period one in time. -/
theorem natCard_connectingModuliSpace_comp_add_right (hH : Periodic H 1) (a : ℝ) (x₀ x₁ : ℝ → V) :
    Nat.card (ω.ConnectingModuliSpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K
        (fun t ↦ x₀ (t + a)) fun t ↦ x₁ (t + a)) =
      Nat.card (ω.ConnectingModuliSpace H J K x₀ x₁) := by
  -- The rotation of the cylinder commutes with the translations in `s`.
  let e : ω.connectingTrajectorySpace H J K x₀ x₁ ≃
      ω.connectingTrajectorySpace (fun t ↦ H (t + a)) (fun t ↦ J (t + a)) K (fun t ↦ x₀ (t + a))
        fun t ↦ x₁ (t + a) :=
    ((Homeomorph.addRight ((0, a) : ℝ × ℝ)).symm.arrowCongr (.refl V)).toEquiv.subtypeEquiv
      fun u ↦ by
        rw [mem_connectingTrajectorySpace, mem_connectingTrajectorySpace]
        exact (isConnectingTrajectory_comp_add_right_iff hH a).symm
  have he (u) (z : ℝ × ℝ) : (e u).val z = u.val (z + (0, a)) := rfl
  refine (Nat.card_congr (Quotient.congr e fun u v ↦ ?_)).symm
  rw [← Quotient.eq, ← Quotient.eq, ConnectingModuliSpace.mk_eq_mk_iff,
    ConnectingModuliSpace.mk_eq_mk_iff]
  refine exists_congr fun c ↦ ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [he, he, ← h, add_right_comm]
  · have := h (z - (0, a))
    rwa [he, he, add_right_comm, sub_add_cancel] at this

/-- **The Floer matrix does not depend on the time origin.** For data `(H, J)` of period one in
time, the bijection `x ↦ x(· + a)` from the one-periodic orbits of `H` in `K` to those of
`t ↦ H (t + a)` carries the matrix of the mod-two Floer differential of `(H, J)` to that of
`t ↦ H (t + a)` and `t ↦ J (t + a)`. -/
theorem floerMatrix_submatrix_rotate {hH : ContDiff ℝ 2 (uncurry H)} (hHp : Periodic H 1) (a : ℝ) :
    (ω.floerMatrix (fun t ↦ J (t + a)) K (hH.uncurry_comp_add_right a)).submatrix
        (periodicOrbitsIn.rotate a) (periodicOrbitsIn.rotate a) = ω.floerMatrix J K hH := by
  ext x y
  rw [Matrix.submatrix_apply, floerMatrix_apply, floerMatrix_apply, floerDegree_rotate hHp,
    floerDegree_rotate hHp, periodicOrbitsIn.coe_rotate, periodicOrbitsIn.coe_rotate,
    natCard_connectingModuliSpace_comp_add_right hHp]

end TauCeti.SymplecticForm
