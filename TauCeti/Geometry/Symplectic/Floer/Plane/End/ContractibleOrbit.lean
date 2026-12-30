/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ContractibleOrbit

/-!
# Contractible orbits read on the end of the positive plane

Let `p` be a PSS plane with end sign `ε = ±1` and `H` a Hamiltonian of period one. The end of `p`
with the perturbation `H(t) dt` is the end of the positive plane with that of the Hamiltonian
`ε H(ε t)` (`TauCeti.Floer.PSSPlane.perturbation_eq_positive`). So the levels which break off along
the end of a Floer plane of `p` are Floer trajectories of `ε H(ε t)`, while the asymptotic orbit of
the plane is an orbit of `H`. This file translates between the two.

Reading a contractible one-periodic orbit `x` of `H` with the time `ε t` is a bijection onto the
contractible one-periodic orbits of `ε H(ε t)` (`TauCeti.SmoothTwoForm.pssPlaneEndOrbit`). It
preserves nondegeneracy, multiplies the augmented action in a spherically monotone manifold by `ε`,
and preserves the parity of the grading. These are the statements for the positive end charts of the
pair of pants in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.ContractibleOrbit`, since every
sign `ε` is the sign of an end of the pair of pants.

## Main definitions

* `TauCeti.SmoothTwoForm.pssPlaneEndOrbit`: the bijection between the contractible one-periodic
  orbits of `H` and of `ε H(ε t)`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isNondegenerateFixedPt_endSign_mul`: if the one-periodic orbits of `H` are nondegenerate, then so
  are those of `ε H(ε t)`.
* `augmentedAction_pssPlaneEndOrbit`: the augmented action of the orbit of `ε H(ε t)`.
* `even_hamiltonianGrading_pssPlaneEndOrbit_sub`: the parity of its grading.
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer Floer.PSSPlane TauCeti.ThricePuncturedSphere

section Orbits

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

omit [TopologicalSpace M] in
/-- The Hamiltonian `ε H(ε t)` of a PSS plane is the positive end Hamiltonian of an end of the pair
of pants of the same sign. -/
private theorem exists_positiveEndHamiltonian_eq (p : PSSPlane) (H : ℝ → M → ℝ) :
    ∃ q : Puncture, q.endSign = p.endSign ∧ positiveEndHamiltonian (fun _ ↦ H) q =
      fun t x ↦ p.endSign * H (p.endSign * t) x := by
  obtain ⟨q, hq⟩ : ∃ q : Puncture, q.endSign = p.endSign := by
    cases p
    · exact ⟨.zero, by simp⟩
    · exact ⟨.inf, by simp⟩
  exact ⟨q, hq, funext fun t ↦ funext fun x ↦ by rw [positiveEndHamiltonian_apply, hq]⟩

/-- Reading a loop with the time `ε t` of the end identifies the contractible one-periodic orbits of
`H` and of `ε H(ε t)`. -/
private theorem comp_endSign_mul_mem_contractiblePeriodicSolutions_iff (ω : SmoothTwoForm I M)
    (H : ℝ → M → ℝ) (p : PSSPlane) {x : ℝ → M} :
    (fun t ↦ x (p.endSign * t)) ∈ contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField fun y ↦ p.endSign * H (p.endSign * t) y) 1 ↔
      x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 := by
  obtain ⟨q, hq, h⟩ := exists_positiveEndHamiltonian_eq p H
  have key := mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff (ω := ω)
    (H := fun _ ↦ H) (q := q) (x := fun t ↦ x (p.endSign * t))
  simp only [h, hq, ← mul_assoc, endSign_mul_endSign, one_mul] at key
  exact key

/-- **Contractible orbits read on the end of the positive plane.** The contractible one-periodic
orbits of `H` correspond to those of the Hamiltonian `ε H(ε t)`, where `ε` is the end sign of the
PSS plane `p`: the orbit `x` is read as `t ↦ x (ε t)`. -/
def pssPlaneEndOrbit (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) (p : PSSPlane) :
    contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ≃
      contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField fun y ↦ p.endSign * H (p.endSign * t) y) 1 where
  toFun x := ⟨fun t ↦ x.val (p.endSign * t),
    (comp_endSign_mul_mem_contractiblePeriodicSolutions_iff ω H p).2 x.property⟩
  invFun x := ⟨fun t ↦ x.val (p.endSign * t),
    (comp_endSign_mul_mem_contractiblePeriodicSolutions_iff ω H p).1 <| by
      simpa only [← mul_assoc, endSign_mul_endSign, one_mul] using x.property⟩
  left_inv x := Subtype.ext <| funext fun t ↦ by
    simp only [← mul_assoc, endSign_mul_endSign, one_mul]
  right_inv x := Subtype.ext <| funext fun t ↦ by
    simp only [← mul_assoc, endSign_mul_endSign, one_mul]

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {p : PSSPlane}

@[simp]
theorem pssPlaneEndOrbit_apply
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) (t : ℝ) :
    (pssPlaneEndOrbit ω H p x).val t = x.val (p.endSign * t) := (rfl)

@[simp]
theorem pssPlaneEndOrbit_symm_apply (x : contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ p.endSign * H (p.endSign * t) y) 1) (t : ℝ) :
    ((pssPlaneEndOrbit ω H p).symm x).val t = x.val (p.endSign * t) := (rfl)

/-- **If the one-periodic orbits of `H` are nondegenerate, then so are those of `ε H(ε t)`**, for
the end sign `ε` of a PSS plane, in a closed manifold and for a smooth Hamiltonian of period one. -/
theorem isNondegenerateFixedPt_endSign_mul [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [CompactSpace M] (p : PSSPlane) (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0)) {x : ℝ → M}
    (hx : x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ p.endSign * H (p.endSign * t) y) 1) :
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ p.endSign * H (p.endSign * t) y) 0 1) (x 0) := by
  obtain ⟨q, -, h⟩ := exists_positiveEndHamiltonian_eq p H
  have h' (t : ℝ) : (fun y ↦ p.endSign * H (p.endSign * t) y) =
      positiveEndHamiltonian (fun _ ↦ H) q t := (congrFun h t).symm
  simp only [h'] at hx ⊢
  exact isNondegenerateFixedPt_positiveEndHamiltonian_of_isNondegenerateFixedPt hω hH hHs hx <| by
    simpa only [mul_zero] using hnd _ (mem_periodicSolutions_comp_endSign_mul hx)

end Orbits

section Monotone

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [CompactSpace M] [T2Space M] {σ : SmoothTwoForm I M}
  {hσ₁ : IsSmoothForm I 1 σ.val} {hdσ : mextDeriv σ.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {H : ℝ → M → ℝ} {p : PSSPlane} {τ : ℝ} (hσ : σ.IsSymplectic) (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  (hHs' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
    (uncurry fun t x ↦ p.endSign * H (p.endSign * t) x))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hx : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))

include hH hx

/-- **The augmented action of an orbit read on the end of the positive plane** is the augmented
action of the orbit, multiplied by the end sign: `Â_{H'}(x(ε ·)) = ε Â_H(x)` for
`H'(t) = ε H(ε t)`. -/
theorem augmentedAction_pssPlaneEndOrbit
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s) :
    augmentedAction τ hσ ha hc hHs' (pssPlaneEndOrbit σ H p x) =
      p.endSign * augmentedAction τ hσ ha hc hHs x := by
  obtain ⟨q, hq, h⟩ := exists_positiveEndHamiltonian_eq p H
  have key {H' : ℝ → M → ℝ} (h : positiveEndHamiltonian (fun _ ↦ H) q = H')
      (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
      (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
      (hx' : x'.val = fun t ↦ x.val (q.endSign * t)) :
      augmentedAction τ hσ ha hc hH' x' = q.endSign * augmentedAction τ hσ ha hc hHs x := by
    subst h
    obtain rfl : x' = positiveEndOrbit σ (fun _ ↦ H) q x := Subtype.ext <| hx'.trans <|
      funext fun t ↦ (positiveEndOrbit_apply (H := fun _ ↦ H) x t).symm
    exact augmentedAction_positiveEndOrbit hσ hH hHs hx ha hc hmon
  exact (key h hHs' _ (funext fun t ↦ by rw [pssPlaneEndOrbit_apply, hq])).trans (by rw [hq])

/-- **The parity of the grading of an orbit does not change when it is read on the end of the
positive plane**, whatever the caps. -/
theorem even_hamiltonianGrading_pssPlaneEndOrbit_sub
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (κ' : OrbitCapClass a c (pssPlaneEndOrbit σ H p x)) (κ : OrbitCapClass a c x) :
    Even (CappedOrbit.hamiltonianGrading hσ hc hHs' ⟨pssPlaneEndOrbit σ H p x, κ'⟩ -
      CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
  obtain ⟨q, hq, h⟩ := exists_positiveEndHamiltonian_eq p H
  have key {H' : ℝ → M → ℝ} (h : positiveEndHamiltonian (fun _ ↦ H) q = H')
      (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
      (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
      (hx' : x'.val = fun t ↦ x.val (q.endSign * t)) (k : OrbitCapClass a c x') :
      Even (CappedOrbit.hamiltonianGrading hσ hc hH' ⟨x', k⟩ -
        CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
    subst h
    obtain rfl : x' = positiveEndOrbit σ (fun _ ↦ H) q x := Subtype.ext <| hx'.trans <|
      funext fun t ↦ (positiveEndOrbit_apply (H := fun _ ↦ H) x t).symm
    exact even_hamiltonianGrading_positiveEndOrbit_sub hσ hH hHs hx hc k κ
  exact key h hHs' _ (funext fun t ↦ by rw [pssPlaneEndOrbit_apply, hq]) κ'

end Monotone

end TauCeti.SmoothTwoForm
