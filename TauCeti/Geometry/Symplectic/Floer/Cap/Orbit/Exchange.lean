/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Exchange
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit.Rotation

/-!
# The capped orbits of the exchanged Hamiltonians

Let `H_0`, `H_1` and `H_∞` be time-dependent Hamiltonians on a closed symplectic manifold, the end
data of a Floer datum on the pair of pants. Exchanging the two inputs gives the end data
`H'_0 = H_1`, `H'_1 = H_0` and `H'_∞(t) = H_∞(t + 1/2)` (`TauCeti.Floer.exchangeEndData`), since the
exchange `w ↦ 1 - w` of the punctures `0` and `1` turns the output end by half a period.

This file identifies the capped orbits of the `H'_q` with those of the `H_q`: at the inputs they are
the same curves with the same caps, and at the output a capped orbit is rotated by half a period.
The identifications preserve the action and the grading, at the output for a Hamiltonian `H_∞` of
period one in time. So the Floer chains of the exchanged end data are those of the original end
data, with the inputs in the other order, and the product with exchanged inputs can be compared,
coefficient by coefficient, with the operation of the original data with the output end recentred at
`1` (`TauCeti.SmoothTwoForm.recenteredPairOfPantsKernel`).

## Main definitions

In the namespace `TauCeti.Floer.CappedOrbit`:

* `exchangeZero`, `exchangeOne` and `exchangeInf`: the bijections from the capped orbits of `H_1`,
  `H_0` and `H_∞` to those of the exchanged end data at `0`, `1` and `∞`.

## Main results

In the namespace `TauCeti.Floer.CappedOrbit`:

* `exchangeZero_def`, `exchangeOne_def` and `exchangeInf_def`: the bijections are rotations, by `0`
  at the inputs and by half a period at the output.
* `exchangeZero_mk`, `exchangeOne_mk` and `exchangeInf_mk`: the caps are the exchanged cap classes
  of `TauCeti.Floer.OrbitCapClass.exchange`.
* `exchangeZero_vadd`, `exchangeOne_vadd` and `exchangeInf_vadd`: the bijections commute with
  recapping.
* `hamiltonianAction_exchangeZero`, `hamiltonianAction_exchangeOne` and
  `hamiltonianAction_exchangeInf`: the action is preserved.
* `hamiltonianGrading_exchangeZero`, `hamiltonianGrading_exchangeOne` and
  `hamiltonianGrading_exchangeInf`: the grading is preserved.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

noncomputable section

open AlgebraicTopology Function HomotopyGroup TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.Floer.CappedOrbit

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G}
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {σ : SmoothTwoForm I M}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

section Equiv

variable (H : Puncture → ℝ → M → ℝ)

/-- The capped orbits of `H_1` are the capped orbits of the exchanged end data at the input `0`. -/
def exchangeZero : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H one t)) ≃
    CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (exchangeEndData H zero t) :=
  hamiltonianRotateEquiv 0 fun t ↦ by rw [exchangeEndData_zero, add_zero]

/-- The capped orbits of `H_0` are the capped orbits of the exchanged end data at the input `1`. -/
def exchangeOne : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H zero t)) ≃
    CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (exchangeEndData H one t) :=
  hamiltonianRotateEquiv 0 fun t ↦ by rw [exchangeEndData_one, add_zero]

/-- The capped orbits of `H_∞`, rotated by half a period, are the capped orbits of the exchanged end
data at the output. -/
def exchangeInf : CappedOrbit a c (fun t ↦ σ.hamiltonianVectorField (H inf t)) ≃
    CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (exchangeEndData H inf t) :=
  hamiltonianRotateEquiv (1 / 2) fun t ↦ by rw [exchangeEndData_inf]

/-- The exchange of capped orbits at the input `0` is the rotation by `0`. -/
theorem exchangeZero_def : exchangeZero (σ := σ) (a := a) (c := c) H =
    hamiltonianRotateEquiv 0 fun t ↦ by rw [exchangeEndData_zero, add_zero] :=
  (rfl)

/-- The exchange of capped orbits at the input `1` is the rotation by `0`. -/
theorem exchangeOne_def : exchangeOne (σ := σ) (a := a) (c := c) H =
    hamiltonianRotateEquiv 0 fun t ↦ by rw [exchangeEndData_one, add_zero] :=
  (rfl)

/-- The exchange of capped orbits at the output is the rotation by half a period. -/
theorem exchangeInf_def : exchangeInf (σ := σ) (a := a) (c := c) H =
    hamiltonianRotateEquiv (1 / 2) fun t ↦ by rw [exchangeEndData_inf] :=
  (rfl)

/-- A capped orbit of `H_1` keeps its curve at the input `0`. -/
@[simp]
theorem exchangeZero_fst_val (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H one t))
    (t : ℝ) : (exchangeZero H p).1.val t = p.1.val t :=
  (rotateEquiv_fst_val _ p t).trans (by rw [add_zero])

/-- A capped orbit of `H_0` keeps its curve at the input `1`. -/
@[simp]
theorem exchangeOne_fst_val (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H zero t))
    (t : ℝ) : (exchangeOne H p).1.val t = p.1.val t :=
  (rotateEquiv_fst_val _ p t).trans (by rw [add_zero])

/-- A capped orbit of `H_∞` is rotated by half a period at the output. -/
@[simp]
theorem exchangeInf_fst_val (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H inf t))
    (t : ℝ) : (exchangeInf H p).1.val t = p.1.val (t + 1 / 2) :=
  rotateEquiv_fst_val _ p t

section Vadd

variable [PathConnectedSpace M]

/-- The exchange of capped orbits at the input `0` commutes with recapping. -/
@[simp]
theorem exchangeZero_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H one t)) 1)
    (B : SphericalPeriodGroup a c) (q : OrbitCapClass a c x) :
    exchangeZero H ⟨x, B +ᵥ q⟩ = ⟨(exchangeZero H ⟨x, q⟩).1, B +ᵥ (exchangeZero H ⟨x, q⟩).2⟩ :=
  rotateEquiv_vadd _ x B q

/-- The exchange of capped orbits at the input `1` commutes with recapping. -/
@[simp]
theorem exchangeOne_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H zero t)) 1)
    (B : SphericalPeriodGroup a c) (q : OrbitCapClass a c x) :
    exchangeOne H ⟨x, B +ᵥ q⟩ = ⟨(exchangeOne H ⟨x, q⟩).1, B +ᵥ (exchangeOne H ⟨x, q⟩).2⟩ :=
  rotateEquiv_vadd _ x B q

/-- The exchange of capped orbits at the output commutes with recapping. -/
@[simp]
theorem exchangeInf_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H inf t)) 1)
    (B : SphericalPeriodGroup a c) (q : OrbitCapClass a c x) :
    exchangeInf H ⟨x, B +ᵥ q⟩ = ⟨(exchangeInf H ⟨x, q⟩).1, B +ᵥ (exchangeInf H ⟨x, q⟩).2⟩ :=
  rotateEquiv_vadd _ x B q

end Vadd

section Mk

variable {H}
  {x : ∀ q, contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  {x' : ∀ q, contractiblePeriodicSolutions
    (fun t ↦ σ.hamiltonianVectorField (exchangeEndData H q t)) 1}
  (hx : ∀ q t, (x' q).val t = exchangeEndData (fun q ↦ (x q).val) q t)
  (κ : ∀ q, OrbitCapClass a c (x q))

/-- At the input `0` the exchange of capped orbits is that of cap classes. -/
theorem exchangeZero_mk :
    exchangeZero H ⟨x one, κ one⟩ = ⟨x' zero, OrbitCapClass.exchange hx κ zero⟩ := by
  rw [OrbitCapClass.exchange_zero, ← OrbitCapClass.rotate_zero fun t ↦ by
    rw [hx, exchangeEndData_zero, add_zero]]
  exact rotateEquiv_mk _ _ _

/-- At the input `1` the exchange of capped orbits is that of cap classes. -/
theorem exchangeOne_mk :
    exchangeOne H ⟨x zero, κ zero⟩ = ⟨x' one, OrbitCapClass.exchange hx κ one⟩ := by
  rw [OrbitCapClass.exchange_one, ← OrbitCapClass.rotate_zero fun t ↦ by
    rw [hx, exchangeEndData_one, add_zero]]
  exact rotateEquiv_mk _ _ _

/-- At the output the exchange of capped orbits is that of cap classes. -/
theorem exchangeInf_mk :
    exchangeInf H ⟨x inf, κ inf⟩ = ⟨x' inf, OrbitCapClass.exchange hx κ inf⟩ := by
  rw [OrbitCapClass.exchange_inf]
  exact rotateEquiv_mk _ _ _

end Mk

end Equiv

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0} {H : Puncture → ℝ → M → ℝ}
  (hσ : σ.IsSymplectic)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))

section Action

variable (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)

/-- The capped orbits of `H_1` keep their action at the input `0`. -/
theorem hamiltonianAction_exchangeZero
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H one t)) :
    hamiltonianAction hσ ha (contMDiff_uncurry_exchangeEndData hHs zero) (exchangeZero H p) =
      hamiltonianAction hσ ha (hHs one) p :=
  hamiltonianAction_hamiltonianRotateEquiv_zero hσ (hHs one) _ ha
    (fun t ↦ by rw [exchangeEndData_zero, add_zero]) p

/-- The capped orbits of `H_0` keep their action at the input `1`. -/
theorem hamiltonianAction_exchangeOne
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H zero t)) :
    hamiltonianAction hσ ha (contMDiff_uncurry_exchangeEndData hHs one) (exchangeOne H p) =
      hamiltonianAction hσ ha (hHs zero) p :=
  hamiltonianAction_hamiltonianRotateEquiv_zero hσ (hHs zero) _ ha
    (fun t ↦ by rw [exchangeEndData_one, add_zero]) p

/-- **The half-period rotation of the output preserves the action.** -/
theorem hamiltonianAction_exchangeInf (hH : Periodic (H inf) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H inf t)) :
    hamiltonianAction hσ ha (contMDiff_uncurry_exchangeEndData hHs inf) (exchangeInf H p) =
      hamiltonianAction hσ ha (hHs inf) p :=
  hamiltonianAction_hamiltonianRotateEquiv hσ (hHs inf) _ ha hH
    (fun t ↦ by rw [exchangeEndData_inf]) p

end Action

section Grading

variable (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)

/-- The capped orbits of `H_1` keep their grading at the input `0`. -/
theorem hamiltonianGrading_exchangeZero
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H one t)) :
    hamiltonianGrading hσ hc (contMDiff_uncurry_exchangeEndData hHs zero) (exchangeZero H p) =
      hamiltonianGrading hσ hc (hHs one) p :=
  hamiltonianGrading_hamiltonianRotateEquiv_zero hσ (hHs one) _ hc
    (fun t ↦ by rw [exchangeEndData_zero, add_zero]) p

/-- The capped orbits of `H_0` keep their grading at the input `1`. -/
theorem hamiltonianGrading_exchangeOne
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H zero t)) :
    hamiltonianGrading hσ hc (contMDiff_uncurry_exchangeEndData hHs one) (exchangeOne H p) =
      hamiltonianGrading hσ hc (hHs zero) p :=
  hamiltonianGrading_hamiltonianRotateEquiv_zero hσ (hHs zero) _ hc
    (fun t ↦ by rw [exchangeEndData_one, add_zero]) p

/-- **The half-period rotation of the output preserves the grading.** -/
theorem hamiltonianGrading_exchangeInf (hH : Periodic (H inf) 1)
    (p : CappedOrbit a c fun t ↦ σ.hamiltonianVectorField (H inf t)) :
    hamiltonianGrading hσ hc (contMDiff_uncurry_exchangeEndData hHs inf) (exchangeInf H p) =
      hamiltonianGrading hσ hc (hHs inf) p :=
  hamiltonianGrading_hamiltonianRotateEquiv hσ (hHs inf) _ hc hH
    (fun t ↦ by rw [exchangeEndData_inf]) p

end Grading

end TauCeti.Floer.CappedOrbit
