/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Exchange
public import TauCeti.Geometry.Symplectic.Floer.Cap.Rotation.Orbit

/-!
# The capped orbits of the exchanged end data

Let `H_0`, `H_1`, `H_∞` be Hamiltonians at the ends of the pair of pants. The exchange of the inputs
replaces them by `H_1`, `H_0` and `H_∞(t + 1/2)` (`TauCeti.Floer.exchangeEndData`). This file
identifies the capped contractible orbits of the exchanged Hamiltonians with those of the `H_q`: at
the inputs the capped orbits are the same, and at the output the orbits and their caps are rotated
by half a period (`TauCeti.Floer.CappedOrbit.rotateEquiv`). On cap classes these identifications are
the exchange `TauCeti.Floer.OrbitCapClass.exchange`. For Hamiltonians of period one in time they
preserve the action and the grading.

## Main definitions

In the namespace `TauCeti.Floer.CappedOrbit`:

* `exchangeZero`, `exchangeOne`, `exchangeInf`: the identifications at the inputs `0` and `1` and at
  the output.

## Main results

In the namespace `TauCeti.Floer.CappedOrbit`:

* `exchangeZero_def`, `exchangeOne_def`, `exchangeInf_def`: the identifications are rotations,
  by `0` at the inputs and by half a period at the output.
* `exchangeZero_mk`, `exchangeOne_mk`, `exchangeInf_mk`: the comparison with the exchange of cap
  classes.
* `exchangeZero_vadd`, `exchangeOne_vadd`, `exchangeInf_vadd`: the identifications commute with
  recapping.
* `hamiltonianAction_exchangeZero`, `hamiltonianGrading_exchangeZero`, and likewise at the other
  ends: the action and the grading are preserved.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open Function TauCeti.ThricePuncturedSphere AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.Floer.CappedOrbit

open TauCeti.ThricePuncturedSphere.Puncture

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} {M : Type} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : Puncture → ℝ → M → ℝ}

variable (σ H a c) in
/-- The capped orbits of the exchanged end data at the input `0` are the capped orbits of `H_1`. -/
def exchangeZero : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .one t)) ≃
    CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (exchangeEndData H .zero t) :=
  rotateEquiv (θ := 0) fun t ↦ by rw [exchangeEndData_zero, add_zero]

variable (σ H a c) in
/-- The capped orbits of the exchanged end data at the input `1` are the capped orbits of `H_0`. -/
def exchangeOne : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .zero t)) ≃
    CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (exchangeEndData H .one t) :=
  rotateEquiv (θ := 0) fun t ↦ by rw [exchangeEndData_one, add_zero]

variable (σ H a c) in
/-- The capped orbits of the exchanged end data at the output are the capped orbits of `H_∞`,
rotated by half a period (`TauCeti.Floer.CappedOrbit.rotateEquiv`). -/
def exchangeInf : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H .inf t)) ≃
    CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (exchangeEndData H .inf t) :=
  rotateEquiv (θ := 1 / 2) fun t ↦ by rw [exchangeEndData_inf]

/-- The identification at the exchanged input `0` is the rotation by `0`. -/
theorem exchangeZero_def : exchangeZero σ a c H =
    rotateEquiv (θ := 0) fun t ↦ by rw [exchangeEndData_zero, add_zero] :=
  (rfl)

/-- The identification at the exchanged input `1` is the rotation by `0`. -/
theorem exchangeOne_def : exchangeOne σ a c H =
    rotateEquiv (θ := 0) fun t ↦ by rw [exchangeEndData_one, add_zero] :=
  (rfl)

/-- The identification at the exchanged output is the rotation by half a period. -/
theorem exchangeInf_def : exchangeInf σ a c H =
    rotateEquiv (θ := 1 / 2) fun t ↦ by rw [exchangeEndData_inf] :=
  (rfl)

/-- The orbit at the exchanged input `0` is the orbit of `H_1`. -/
@[simp]
theorem exchangeZero_fst_apply
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) (t : ℝ) :
    (exchangeZero σ a c H p).1.val t = p.1.val t :=
  (rotateEquiv_fst_apply _ p t).trans (congrArg _ (add_zero t))

/-- The orbit at the exchanged input `1` is the orbit of `H_0`. -/
@[simp]
theorem exchangeOne_fst_apply
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)) (t : ℝ) :
    (exchangeOne σ a c H p).1.val t = p.1.val t :=
  (rotateEquiv_fst_apply _ p t).trans (congrArg _ (add_zero t))

/-- The orbit at the exchanged output is the orbit of `H_∞` rotated by half a period. -/
@[simp]
theorem exchangeInf_fst_apply
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) (t : ℝ) :
    (exchangeInf σ a c H p).1.val t = p.1.val (t + 1 / 2) :=
  rotateEquiv_fst_apply _ p t

section Recapping

variable [PathConnectedSpace M]
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .one t)) 1}
  {y : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .zero t)) 1}
  {z : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H .inf t)) 1}
  (B : SphericalPeriodGroup a c)

/-- The identification at the exchanged input `0` commutes with recapping. -/
@[simp]
theorem exchangeZero_vadd (q : OrbitCapClass a c x) :
    exchangeZero σ a c H ⟨x, B +ᵥ q⟩ =
      ⟨(exchangeZero σ a c H ⟨x, q⟩).1, B +ᵥ (exchangeZero σ a c H ⟨x, q⟩).2⟩ :=
  rotateEquiv_vadd _ _ _ _

/-- The identification at the exchanged input `1` commutes with recapping. -/
@[simp]
theorem exchangeOne_vadd (q : OrbitCapClass a c y) :
    exchangeOne σ a c H ⟨y, B +ᵥ q⟩ =
      ⟨(exchangeOne σ a c H ⟨y, q⟩).1, B +ᵥ (exchangeOne σ a c H ⟨y, q⟩).2⟩ :=
  rotateEquiv_vadd _ _ _ _

/-- The rotation at the exchanged output commutes with recapping. -/
@[simp]
theorem exchangeInf_vadd (q : OrbitCapClass a c z) :
    exchangeInf σ a c H ⟨z, B +ᵥ q⟩ =
      ⟨(exchangeInf σ a c H ⟨z, q⟩).1, B +ᵥ (exchangeInf σ a c H ⟨z, q⟩).2⟩ :=
  rotateEquiv_vadd _ _ _ _

end Recapping

section Exchange

variable {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {x' : ∀ q, contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1}
  (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
  (κ : ∀ q, OrbitCapClass a c (x q))

/-- The capped orbit at the exchanged input `0`, in terms of the exchanged cap classes. -/
theorem exchangeZero_mk : exchangeZero σ a c H ⟨x .one, κ .one⟩ =
    ⟨x' .zero, OrbitCapClass.exchange hx κ .zero⟩ := by
  rw [OrbitCapClass.exchange_zero, ← OrbitCapClass.rotate_zero fun t ↦ by
    rw [hx, exchangeEndData_zero, add_zero]]
  exact rotateEquiv_mk _ _ _

/-- The capped orbit at the exchanged input `1`, in terms of the exchanged cap classes. -/
theorem exchangeOne_mk : exchangeOne σ a c H ⟨x .zero, κ .zero⟩ =
    ⟨x' .one, OrbitCapClass.exchange hx κ .one⟩ := by
  rw [OrbitCapClass.exchange_one, ← OrbitCapClass.rotate_zero fun t ↦ by
    rw [hx, exchangeEndData_one, add_zero]]
  exact rotateEquiv_mk _ _ _

/-- The capped orbit at the exchanged output, in terms of the exchanged cap classes. -/
theorem exchangeInf_mk : exchangeInf σ a c H ⟨x .inf, κ .inf⟩ =
    ⟨x' .inf, OrbitCapClass.exchange hx κ .inf⟩ := by
  rw [OrbitCapClass.exchange_inf]
  exact rotateEquiv_mk _ _ _

end Exchange

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (hσ : σ.IsSymplectic)
  (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))

/-- The capped orbits of `H_1` keep their grading at the exchanged input `0`. -/
theorem hamiltonianGrading_exchangeZero (hH : Periodic (H .one) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    hamiltonianGrading hσ hc (contMDiff_uncurry_exchangeEndData hHs .zero)
      (exchangeZero σ a c H p) = hamiltonianGrading hσ hc (hHs .one) p :=
  hamiltonianGrading_rotateEquiv hσ _ _ hc hH
    (fun t ↦ by rw [exchangeEndData_zero, add_zero]) p

/-- The capped orbits of `H_0` keep their grading at the exchanged input `1`. -/
theorem hamiltonianGrading_exchangeOne (hH : Periodic (H .zero) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)) :
    hamiltonianGrading hσ hc (contMDiff_uncurry_exchangeEndData hHs .one)
      (exchangeOne σ a c H p) = hamiltonianGrading hσ hc (hHs .zero) p :=
  hamiltonianGrading_rotateEquiv hσ _ _ hc hH
    (fun t ↦ by rw [exchangeEndData_one, add_zero]) p

/-- The capped orbits of `H_∞` keep their grading at the exchanged output. -/
theorem hamiltonianGrading_exchangeInf (hH : Periodic (H .inf) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    hamiltonianGrading hσ hc (contMDiff_uncurry_exchangeEndData hHs .inf)
      (exchangeInf σ a c H p) = hamiltonianGrading hσ hc (hHs .inf) p :=
  hamiltonianGrading_rotateEquiv hσ _ _ hc hH
    (fun t ↦ by rw [exchangeEndData_inf]) p

section Action

variable {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)

/-- The capped orbits of `H_1` keep their action at the exchanged input `0`. -/
theorem hamiltonianAction_exchangeZero (hH : Periodic (H .one) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .one t)) :
    hamiltonianAction hσ ha (contMDiff_uncurry_exchangeEndData hHs .zero)
      (exchangeZero σ a c H p) = hamiltonianAction hσ ha (hHs .one) p :=
  hamiltonianAction_rotateEquiv hσ _ _ ha hH
    (fun t ↦ by rw [exchangeEndData_zero, add_zero]) p

/-- The capped orbits of `H_0` keep their action at the exchanged input `1`. -/
theorem hamiltonianAction_exchangeOne (hH : Periodic (H .zero) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .zero t)) :
    hamiltonianAction hσ ha (contMDiff_uncurry_exchangeEndData hHs .one)
      (exchangeOne σ a c H p) = hamiltonianAction hσ ha (hHs .zero) p :=
  hamiltonianAction_rotateEquiv hσ _ _ ha hH
    (fun t ↦ by rw [exchangeEndData_one, add_zero]) p

/-- The capped orbits of `H_∞` keep their action at the exchanged output. -/
theorem hamiltonianAction_exchangeInf (hH : Periodic (H .inf) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H .inf t)) :
    hamiltonianAction hσ ha (contMDiff_uncurry_exchangeEndData hHs .inf)
      (exchangeInf σ a c H p) = hamiltonianAction hσ ha (hHs .inf) p :=
  hamiltonianAction_rotateEquiv hσ _ _ ha hH
    (fun t ↦ by rw [exchangeEndData_inf]) p

end Action

end TauCeti.Floer.CappedOrbit
