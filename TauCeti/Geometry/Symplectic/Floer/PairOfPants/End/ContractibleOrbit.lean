/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.SignedOrbit

/-!
# Contractible orbits read in the positive end charts of the pair of pants

Along an end `q` of a Floer pair of pants, read in the positive end chart, the Hamiltonian is
`H'_q(t) = ±H_q(±t)` (`TauCeti.Floer.positiveEndHamiltonian`), with the sign of the end: `H_q` on
the two inputs, and `(t, x) ↦ -H_∞(-t, x)` on the output. The levels that break off along the end
are Floer trajectories of `H'_q`, while the orbits of the pair of pants are generators for `H_q`.
This file translates between the two.

Reading a contractible one-periodic orbit `x` of `H_q` with the time `±t` of the end gives a
contractible one-periodic orbit of `H'_q`, and this is a bijection
(`TauCeti.SmoothTwoForm.positiveEndOrbit`). It preserves nondegeneracy. In a closed spherically
monotone manifold it multiplies the augmented action by the sign of the end, and it preserves the
parity of the grading. These are the statements of
`TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.SignedOrbit`, for the sign of the end `q`.

## Main definitions

* `TauCeti.SmoothTwoForm.positiveEndOrbit`: the bijection between the contractible one-periodic
  orbits of `H_q` and of `H'_q`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isNondegenerateFixedPt_positiveEndHamiltonian_of_isNondegenerateFixedPt`: an orbit of `H'_q` is
  nondegenerate if the corresponding orbit of `H_q` is.
* `augmentedAction_positiveEndOrbit`: the augmented action of the orbit of `H'_q`.
* `even_hamiltonianGrading_positiveEndOrbit_sub`: the parity of its grading.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the orientation of the ends of a pair of pants.
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

section Orbits

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]

omit [TopologicalSpace M] in
/-- The positive end Hamiltonian as the Hamiltonian `ε H_q(ε t)`, for the sign `ε` of the end. -/
private theorem positiveEndHamiltonian_eq (H : Puncture → ℝ → M → ℝ) (q : Puncture) :
    positiveEndHamiltonian H q = fun t y ↦ q.endSign * H q (q.endSign * t) y :=
  funext₂ (positiveEndHamiltonian_apply H q)

/-- **Contractible orbits read in the positive end chart.** The contractible one-periodic orbits of
`H_q` correspond to those of the positive end Hamiltonian `H'_q(t) = ±H_q(±t)`: the orbit `x` is
read as `t ↦ x (±t)`, with the sign of the end. This is `TauCeti.SmoothTwoForm.signedOrbit` for that
sign. -/
def positiveEndOrbit (ω : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ) (q : Puncture) :
    contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ≃
      contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 :=
  (signedOrbit ω (H q) q.endSign_mul_self).trans <|
    Set.equivOfEq (by rw [positiveEndHamiltonian_eq])

variable {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {q : Puncture}

@[simp]
theorem positiveEndOrbit_apply
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) (t : ℝ) :
    (positiveEndOrbit ω H q x).val t = x.val (q.endSign * t) :=
  signedOrbit_apply q.endSign_mul_self x t

@[simp]
theorem positiveEndOrbit_symm_apply (x : contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) (t : ℝ) :
    ((positiveEndOrbit ω H q).symm x).val t = x.val (q.endSign * t) :=
  signedOrbit_symm_apply q.endSign_mul_self _ t

/-- **An orbit of `H'_q` is nondegenerate if the corresponding orbit of `H_q` is**, in a closed
manifold and for a smooth Hamiltonian `H_q` of period one. A one-periodic orbit `x` of `H'_q` is
read as the orbit `t ↦ x (±t)` of `H_q`, which starts at the same point `x 0`. Compared with
`TauCeti.SmoothTwoForm.isNondegenerateFixedPt_positiveEndHamiltonian`, nothing is assumed of the
reversed output Hamiltonian: the return map of an orbit run backwards has the inverse
differential. -/
theorem isNondegenerateFixedPt_positiveEndHamiltonian_of_isNondegenerateFixedPt
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] (hω : ω.IsNondegenerate)
    (hH : Periodic (H q) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry (H q)))
    {x : ℝ → M} (hx : x ∈ periodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1) (x 0)) :
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 0 1) (x 0) := by
  simp only [positiveEndHamiltonian_eq]
  exact isNondegenerateFixedPt_sign_mul q.endSign_mul_self hω hH hHs
    (mem_periodicSolutions_comp_endSign_mul hx) hnd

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
  {H : Puncture → ℝ → M → ℝ} {q : Puncture} {τ : ℝ} (hσ : σ.IsSymplectic)
  (hH : Periodic (H q) 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry (H q)))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H q t)) 1}
  (hx : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H q t)) 0 1) (x.val 0))

include hH hx

/-- **The augmented action of an orbit read in the positive end chart** is the augmented action of
the orbit, multiplied by the sign of the end: `Â_{H'_q}(x(±·)) = ±Â_{H_q}(x)`. -/
theorem augmentedAction_positiveEndOrbit
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s) :
    augmentedAction τ hσ ha hc (contMDiff_uncurry_positiveEndHamiltonian hHs)
      (positiveEndOrbit σ H q x) = q.endSign * augmentedAction τ hσ ha hc hHs x := by
  have key {H' : ℝ → M → ℝ} (h : H' = fun t y ↦ q.endSign * H q (q.endSign * t) y)
      (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
      (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
      (hx' : ∀ t, x'.val t = x.val (q.endSign * t)) :
      augmentedAction τ hσ ha hc hH' x' = q.endSign * augmentedAction τ hσ ha hc hHs x := by
    subst h
    obtain rfl : x' = signedOrbit σ (H q) q.endSign_mul_self x := Subtype.ext <|
      funext fun t ↦ (hx' t).trans (signedOrbit_apply _ x t).symm
    exact augmentedAction_signedOrbit _ hσ hH hHs hx ha hc hmon
  exact key (positiveEndHamiltonian_eq H q) _ _ (positiveEndOrbit_apply x)

/-- **The parity of the grading of an orbit does not change when it is read in the positive end
chart**, whatever the caps. -/
theorem even_hamiltonianGrading_positiveEndOrbit_sub
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (κ' : OrbitCapClass a c (positiveEndOrbit σ H q x)) (κ : OrbitCapClass a c x) :
    Even (CappedOrbit.hamiltonianGrading hσ hc (contMDiff_uncurry_positiveEndHamiltonian hHs)
      ⟨positiveEndOrbit σ H q x, κ'⟩ - CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
  have key {H' : ℝ → M → ℝ} (h : H' = fun t y ↦ q.endSign * H q (q.endSign * t) y)
      (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
      (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
      (hx' : ∀ t, x'.val t = x.val (q.endSign * t)) (k : OrbitCapClass a c x') :
      Even (CappedOrbit.hamiltonianGrading hσ hc hH' ⟨x', k⟩ -
        CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
    subst h
    obtain rfl : x' = signedOrbit σ (H q) q.endSign_mul_self x := Subtype.ext <|
      funext fun t ↦ (hx' t).trans (signedOrbit_apply _ x t).symm
    exact even_hamiltonianGrading_signedOrbit_sub _ hσ hH hHs hx hc k κ
  exact key (positiveEndHamiltonian_eq H q) _ _ (positiveEndOrbit_apply x) κ'

end Monotone

end TauCeti.SmoothTwoForm
