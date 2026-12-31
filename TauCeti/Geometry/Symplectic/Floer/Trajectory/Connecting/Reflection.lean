/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection

/-!
# The reflection of connecting trajectories

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `H` be a Hamiltonian of period
one in time. The point reflection `(s, t) ↦ (-s, -t)` of the cylinder turns a Floer trajectory `u`
of `(H_t, J_t)` from `x₀` to `x₁` into the Floer trajectory `z ↦ u (-z)` of the reversed data
`(-H_{-t}, J_{-t})`, which runs from the reversed loop `t ↦ x₁(-t)` to `t ↦ x₀(-t)`
(`TauCeti.SymplecticForm.IsConnectingTrajectory.comp_neg`). Reversing time negates the action, so
connections along which the action increases are reflected to such connections, in the opposite
direction (`TauCeti.SymplecticForm.IsActionIncreasingConnection.comp_neg`), and so are finite chains
of them (`TauCeti.SymplecticForm.reflTransGen_isActionIncreasingConnection_comp_neg_iff`).

So the reversed data have as many connecting trajectories modulo translation, between the reversed
loops in the opposite order
(`TauCeti.SymplecticForm.natCard_connectingModuliSpace_comp_neg`).

The reflection turns a statement about the positive end of a cylinder into one about its negative
end.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on connecting orbits and the action functional.
-/

public section

open Filter Function MeasureTheory Set

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- **The reflection of a connecting trajectory.** If `u` is a connecting trajectory of the
one-periodic Hamiltonian `H` from `x₀` to `x₁`, then `z ↦ u (-z)` is a connecting trajectory of the
reversed data `(-H_{-t}, J_{-t})` from `t ↦ x₁(-t)` to `t ↦ x₀(-t)`. -/
theorem IsConnectingTrajectory.comp_neg (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : Periodic H 1) :
    ω.IsConnectingTrajectory (fun t y ↦ -H (-t) y) (fun t ↦ J (-t)) K
      (fun t ↦ x₁ (-t)) (fun t ↦ x₀ (-t)) fun z ↦ u (-z) where
  contDiff := h.contDiff.comp contDiff_neg
  periodic s := Periodic.comp_neg (h.periodic (-s))
  mem _ := h.mem _
  isComplexLinearMap z := (ω.isComplexLinearMap_perturbedFDeriv_comp_neg_iff
    (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2) u z _ (fun _ _ ↦ neg_zero.symm)
    fun w _ ↦ by rw [Prod.snd_neg]).2 (by simpa only [Prod.snd_neg] using h.isComplexLinearMap (-z))
  lintegral_floerEnergyDensity_ne_top :=
    (ω.setLIntegral_floerEnergyDensity_comp_neg_univ_prod_Icc (Ks := fun _ _ ↦ 0)
      (Kt := fun w ↦ H w.2) u (fun _ _ ↦ neg_zero.symm)
      (fun w _ ↦ by rw [Prod.snd_neg]) (fun s t ↦ h.periodic s t) (fun _ _ ↦ rfl)
      fun _ t ↦ hH t).trans_ne h.lintegral_floerEnergyDensity_ne_top
  tendstoUniformly_atBot := fun U hU ↦ (tendsto_neg_atBot_atTop.eventually
    (h.tendstoUniformly_atTop U hU)).mono fun _ hs t ↦ hs (-t)
  tendstoUniformly_atTop := fun U hU ↦ (tendsto_neg_atTop_atBot.eventually
    (h.tendstoUniformly_atBot U hU)).mono fun _ hs t ↦ hs (-t)

/-- **The reflection of connecting trajectories**, as a characterization: for a one-periodic
Hamiltonian `H`, the reflection `z ↦ u (-z)` is a connecting trajectory of the reversed data between
the reversed loops exactly when `u` is a connecting trajectory of the data. -/
theorem isConnectingTrajectory_comp_neg_iff (hH : Periodic H 1) :
    ω.IsConnectingTrajectory (fun t y ↦ -H (-t) y) (fun t ↦ J (-t)) K
        (fun t ↦ x₁ (-t)) (fun t ↦ x₀ (-t)) (fun z ↦ u (-z)) ↔
      ω.IsConnectingTrajectory H J K x₀ x₁ u :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.comp_neg ((Periodic.comp_neg hH).comp Neg.neg),
    fun h ↦ h.comp_neg hH⟩

/-- **Reflection preserves the number of connecting trajectories** modulo translation, for a
one-periodic Hamiltonian `H`: the trajectories of the reversed data `(-H_{-t}, J_{-t})` from
`t ↦ x₁(-t)` to `t ↦ x₀(-t)` are as many as those of `(H_t, J_t)` from `x₀` to `x₁`. -/
theorem natCard_connectingModuliSpace_comp_neg (hH : Periodic H 1) (x₀ x₁ : ℝ → V) :
    Nat.card (ω.ConnectingModuliSpace (fun t y ↦ -H (-t) y) (fun t ↦ J (-t)) K
        (fun t ↦ x₁ (-t)) fun t ↦ x₀ (-t)) =
      Nat.card (ω.ConnectingModuliSpace H J K x₀ x₁) := by
  let r : Equiv.Perm C(ℝ × ℝ, V) :=
    Involutive.toPerm (fun f ↦ f.comp (-ContinuousMap.id (ℝ × ℝ)))
      fun f ↦ ContinuousMap.ext fun z ↦ by simp
  have hr (f : C(ℝ × ℝ, V)) : ⇑(r f) = fun z ↦ f (-z) := by
    ext z
    change f ((-ContinuousMap.id (ℝ × ℝ)) z) = _
    simp
  let e : ω.connectingTrajectorySpace H J K x₀ x₁ ≃ ω.connectingTrajectorySpace
      (fun t y ↦ -H (-t) y) (fun t ↦ J (-t)) K (fun t ↦ x₁ (-t)) (fun t ↦ x₀ (-t)) :=
    r.subtypeEquiv fun f ↦ by
      rw [mem_connectingTrajectorySpace, mem_connectingTrajectorySpace, hr,
        isConnectingTrajectory_comp_neg_iff hH]
  -- The reflection exchanges the translations by `c` and by `-c`.
  refine (Nat.card_congr (Quotient.congr e fun u v ↦ ?_)).symm
  rw [← Quotient.eq, ← Quotient.eq, ConnectingModuliSpace.mk_eq_mk_iff,
    ConnectingModuliSpace.mk_eq_mk_iff]
  refine (Equiv.neg ℝ).exists_congr fun c ↦ (Equiv.neg (ℝ × ℝ)).forall_congr fun z ↦ ?_
  simp [e, hr, add_comm]

/-- **The reflection of an action-increasing connection.** For a one-periodic Hamiltonian `H`, an
action-increasing connection from `x₀` to `x₁` gives one from `t ↦ x₁(-t)` to `t ↦ x₀(-t)` for the
reversed data `(-H_{-t}, J_{-t})`. -/
theorem IsActionIncreasingConnection.comp_neg (h : ω.IsActionIncreasingConnection H J K x₀ x₁)
    (hH : Periodic H 1) :
    ω.IsActionIncreasingConnection (fun t y ↦ -H (-t) y) (fun t ↦ J (-t)) K
      (fun t ↦ x₁ (-t)) fun t ↦ x₀ (-t) := by
  obtain ⟨h₀, h₁, hA, w, hw⟩ := h
  refine (hw.comp_neg hH).isActionIncreasingConnection
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField h₁)
    (ω.hasDerivAt_comp_neg_reverse_of_hasDerivAt_hamiltonianVectorField h₀) ?_
  rw [ω.hamiltonianAction_comp_neg hH hw.right_periodic,
    ω.hamiltonianAction_comp_neg hH hw.left_periodic]
  exact neg_lt_neg hA

/-- **The reflection of a chain of connections.** For a one-periodic Hamiltonian `H`, the loops `y`
and `x` are joined by a finite chain of action-increasing connections if and only if the reversed
loops `t ↦ x(-t)` and `t ↦ y(-t)` are, for the reversed data `(-H_{-t}, J_{-t})`. -/
theorem reflTransGen_isActionIncreasingConnection_comp_neg_iff (hH : Periodic H 1) {x y : ℝ → V} :
    Relation.ReflTransGen
        (ω.IsActionIncreasingConnection (fun t y ↦ -H (-t) y) (fun t ↦ J (-t)) K)
        (fun t ↦ x (-t)) (fun t ↦ y (-t)) ↔
      Relation.ReflTransGen (ω.IsActionIncreasingConnection H J K) y x := by
  constructor <;> intro h
  · have h' : Relation.ReflTransGen
        (ω.IsActionIncreasingConnection (fun t y ↦ - -H (- -t) y) (fun t ↦ J (- -t)) K)
        (fun t ↦ y (- -t)) fun t ↦ x (- -t) :=
      h.swap.lift (fun (z : ℝ → V) t ↦ z (-t)) fun _ _ hab ↦
        IsActionIncreasingConnection.comp_neg hab ((Periodic.comp_neg hH).comp Neg.neg)
    simpa only [neg_neg] using h'
  · exact h.swap.lift (fun (z : ℝ → V) t ↦ z (-t)) fun _ _ hab ↦
      IsActionIncreasingConnection.comp_neg hab hH

end TauCeti.SymplecticForm
