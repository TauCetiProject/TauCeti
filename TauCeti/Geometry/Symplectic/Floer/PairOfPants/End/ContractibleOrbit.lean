/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized.Reverse

/-!
# Contractible orbits read in the positive end charts of the pair of pants

Along an end `q` of a Floer pair of pants, read in the positive end chart, the Hamiltonian is
`H'_q(t) = ±H_q(±t)` (`TauCeti.Floer.positiveEndHamiltonian`), with the sign of the end: `H_q` on
the two inputs, and `(t, x) ↦ -H_∞(-t, x)` on the output. The levels that break off along the end
are Floer trajectories of `H'_q`, while the orbits of the pair of pants are generators for `H_q`.
This file translates between the two.

Reading a contractible one-periodic orbit `x` of `H_q` with the time `±t` of the end gives a
contractible one-periodic orbit of `H'_q`, and this is a bijection
(`TauCeti.SmoothTwoForm.positiveEndOrbit`). It preserves nondegeneracy. On the output it is the
reflection `t ↦ x (1 - t)`, since `H_∞` has period one, so in a closed spherically monotone manifold
it multiplies the augmented action by the sign of the end, and it changes the sign of the grading,
and so preserves its parity.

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

/-- **Contractible orbits read in the positive end chart.** The contractible one-periodic orbits of
`H_q` correspond to those of the positive end Hamiltonian `H'_q(t) = ±H_q(±t)`: the orbit `x` is
read as `t ↦ x (±t)`, with the sign of the end. -/
def positiveEndOrbit (ω : SmoothTwoForm I M) (H : Puncture → ℝ → M → ℝ) (q : Puncture) :
    contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1 ≃
      contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1 where
  toFun x := ⟨fun t ↦ x.val (q.endSign * t),
    mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff.2 (by
      simpa only [endSign_mul_endSign_mul] using x.property)⟩
  invFun x := ⟨fun t ↦ x.val (q.endSign * t),
    mem_contractiblePeriodicSolutions_positiveEndHamiltonian_iff.1 x.property⟩
  left_inv x := Subtype.ext (funext fun t ↦ by simp only [endSign_mul_endSign_mul])
  right_inv x := Subtype.ext (funext fun t ↦ by simp only [endSign_mul_endSign_mul])

variable {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {q : Puncture}

@[simp]
theorem positiveEndOrbit_apply
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) (t : ℝ) :
    (positiveEndOrbit ω H q x).val t = x.val (q.endSign * t) := (rfl)

@[simp]
theorem positiveEndOrbit_symm_apply (x : contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1) (t : ℝ) :
    ((positiveEndOrbit ω H q).symm x).val t = x.val (q.endSign * t) := (rfl)

omit [TopologicalSpace M] in
/-- On an output end, for a Hamiltonian of period one, `H'_q(t) = -H_q(1 - t)`. -/
private theorem positiveEndHamiltonian_eq_neg_one_sub (hH : Periodic (H q) 1)
    (hq : q.endSign = -1) (t : ℝ) : positiveEndHamiltonian H q t = -H q (1 - t) := by
  rw [positiveEndHamiltonian_of_endSign_eq_neg_one H hq, hH.sub_eq']
  rfl

/-- On an output end, for a Hamiltonian of period one, the Hamiltonian vector fields of `H'_q` are
those of `H_q` run backwards. -/
private theorem hamiltonianVectorField_positiveEndHamiltonian_eq_neg (hH : Periodic (H q) 1)
    (hq : q.endSign = -1) (t : ℝ) (y : M) :
    ω.hamiltonianVectorField (positiveEndHamiltonian H q t) y =
      -ω.hamiltonianVectorField (H q (1 - t)) y := by
  rw [positiveEndHamiltonian_eq_neg_one_sub hH hq, hamiltonianVectorField_neg]

/-- On an output end, for a Hamiltonian of period one, an orbit of `H_q` is read in the positive end
chart as the reflected orbit `t ↦ x (1 - t)`. -/
private theorem positiveEndOrbit_eq_reflectOrbit (hH : Periodic (H q) 1) (hq : q.endSign = -1)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1) :
    positiveEndOrbit ω H q x =
      reflectOrbit (hamiltonianVectorField_positiveEndHamiltonian_eq_neg hH hq) x := by
  refine Subtype.ext (funext fun t ↦ ?_)
  rw [positiveEndOrbit_apply, reflectOrbit_apply, hq, neg_one_mul,
    (periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property)).sub_eq']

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
  rcases q.endSign_eq_one_or_eq_neg_one with hq | hq
  · rw [positiveEndHamiltonian_of_endSign_eq_one H hq]
    exact hnd
  · have hy := mem_periodicSolutions_comp_endSign_mul hx
    have hX := (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs).of_le
      (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    have hnd' : IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H q t)) 0 1)
        (x (q.endSign * 0)) := by
      rwa [mul_zero]
    have h := hnd'.reverse (γ := fun t ↦ x (q.endSign * t)) hX
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX)
      ((hω.contMDiff_hamiltonianVectorField_uncurry le_rfl
        (contMDiff_uncurry_positiveEndHamiltonian hHs)).of_le (by simp))
      (hamiltonianVectorField_positiveEndHamiltonian_eq_neg hH hq) hy
    simpa only [mul_zero] using h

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
  rcases q.endSign_eq_one_or_eq_neg_one with hq | hq
  · -- On an input end the two Hamiltonians and the two orbits are equal.
    have key {H' : ℝ → M → ℝ} (h : H' = H q)
        (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
        (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
        (hx' : x'.val = x.val) :
        augmentedAction τ hσ ha hc hH' x' = augmentedAction τ hσ ha hc hHs x := by
      subst h
      rw [Subtype.ext hx']
    rw [hq, one_mul]
    exact key (positiveEndHamiltonian_of_endSign_eq_one H hq) _ _
      (funext fun t ↦ by rw [positiveEndOrbit_apply, hq, one_mul])
  · rw [positiveEndOrbit_eq_reflectOrbit hH hq, hq, neg_one_mul]
    exact augmentedAction_reflectOrbit hσ ha hc hHs hmon _
      (fun t y ↦ congrFun (positiveEndHamiltonian_eq_neg_one_sub hH hq t) y) _ x hx

/-- **The parity of the grading of an orbit does not change when it is read in the positive end
chart**, whatever the caps: on an input end the gradings of the same cap agree, and on the output
end reflection changes the sign. -/
theorem even_hamiltonianGrading_positiveEndOrbit_sub
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (κ' : OrbitCapClass a c (positiveEndOrbit σ H q x)) (κ : OrbitCapClass a c x) :
    Even (CappedOrbit.hamiltonianGrading hσ hc (contMDiff_uncurry_positiveEndHamiltonian hHs)
      ⟨positiveEndOrbit σ H q x, κ'⟩ - CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
  rcases q.endSign_eq_one_or_eq_neg_one with hq | hq
  · have key {H' : ℝ → M → ℝ} (h : H' = H q)
        (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
        (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
        (hx' : x'.val = x.val) (k : OrbitCapClass a c x') :
        Even (CappedOrbit.hamiltonianGrading hσ hc hH' ⟨x', k⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
      subst h
      obtain rfl : x' = x := Subtype.ext hx'
      exact CappedOrbit.even_hamiltonianGrading_sub hσ hc hH' k κ
    exact key (positiveEndHamiltonian_of_endSign_eq_one H hq) _ _
      (funext fun t ↦ by rw [positiveEndOrbit_apply, hq, one_mul]) κ'
  · have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs
    have hH' := contMDiff_uncurry_positiveEndHamiltonian hHs
    -- The reflected cap has the opposite grading, and other caps have gradings of the same parity.
    have key (x' : contractiblePeriodicSolutions
          (fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) 1)
        (k : OrbitCapClass a c x') (p : CappedOrbit a c
          fun t ↦ σ.hamiltonianVectorField (positiveEndHamiltonian H q t)) (hp : p.1 = x')
        (hpμ : CappedOrbit.hamiltonianGrading hσ hc hH' p =
          -CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) :
        Even (CappedOrbit.hamiltonianGrading hσ hc hH' ⟨x', k⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
      subst hp
      have h := CappedOrbit.even_hamiltonianGrading_sub hσ hc hH' k p.2
      rw [Sigma.eta, hpμ] at h
      rw [Int.even_iff] at h ⊢
      lia
    exact key _ κ' (CappedOrbit.reflect
      (hamiltonianVectorField_positiveEndHamiltonian_eq_neg hH hq) ⟨x, κ⟩)
      ((CappedOrbit.reflect_fst _ _).trans (positiveEndOrbit_eq_reflectOrbit hH hq x).symm)
      (CappedOrbit.grading_reflect _ hX _ hσ _ _ _ _ hc
        (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hX.of_le (by simp)))
        _ hx)

end Monotone

end TauCeti.SmoothTwoForm
