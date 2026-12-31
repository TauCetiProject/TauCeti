/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Symplectic.Floer.Cap.Monotone.Orbit
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized.Reverse

/-!
# Contractible orbits read with the time of an oriented end

Let `H` be a Hamiltonian and `ε = ±1` a sign, given as a real number with `ε * ε = 1`. On a
cylindrical end of sign `ε` of a punctured surface, read in the coordinates of a positive end, the
perturbation `H(t) dt` is that of the Hamiltonian `ε H(ε t)`. So the levels which break off along
the end are Floer trajectories of `ε H(ε t)`, while the asymptotic orbit at the end is an orbit of
`H`. This file translates between the two.

Reading a contractible one-periodic orbit `x` of `H` with the time `ε t` is a bijection onto the
contractible one-periodic orbits of `ε H(ε t)` (`TauCeti.SmoothTwoForm.signedOrbit`). For a
Hamiltonian of period one it preserves nondegeneracy, since for `ε = -1` it is the reflection
`t ↦ x (1 - t)`. In a closed spherically monotone manifold it multiplies the augmented action by
`ε`, and it multiplies the grading by `ε` and so preserves its parity.

The ends of the PSS planes and of the pair of pants are special cases, for the end signs
`TauCeti.Floer.PSSPlane.endSign` and `TauCeti.ThricePuncturedSphere.Puncture.endSign`.

## Main definitions

* `TauCeti.SmoothTwoForm.signedOrbit`: the bijection between the contractible one-periodic orbits of
  `H` and of `ε H(ε t)`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `isNondegenerateFixedPt_sign_mul`: an orbit of `ε H(ε t)` is nondegenerate if the corresponding
  orbit of `H` is.
* `augmentedAction_signedOrbit`: the augmented action of the orbit of `ε H(ε t)`.
* `even_hamiltonianGrading_signedOrbit_sub`: the parity of its grading.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the orientation of the ends of a punctured surface.
-/

public section

noncomputable section

open Function Set AlgebraicTopology HomotopyGroup
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

section Orbits

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {ε : ℝ}

/-- Reading a contractible one-periodic orbit of `H` with the time `ε t`, for a sign `ε`, gives a
contractible one-periodic orbit of `ε H(ε t)`. -/
private theorem comp_sign_mul_mem_contractiblePeriodicSolutions (hε : ε * ε = 1) {x : ℝ → M}
    (hx : x ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    (fun t ↦ x (ε * t)) ∈ contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ ε * H (ε * t) y) 1 := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · simpa only [one_mul] using hx
  · have h (t : ℝ) : (ω.hamiltonianVectorField fun y ↦ -H (-t) y) =
        fun y ↦ -ω.hamiltonianVectorField (H (-t)) y :=
      funext fun y ↦ ω.hamiltonianVectorField_neg (f := H (-t)) y
    simpa only [h, neg_one_mul, zero_sub] using
      comp_const_sub_mem_contractiblePeriodicSolutions hx 0

/-- **Contractible orbits read with the time of an oriented end.** For a sign `ε`, that is
`ε * ε = 1`, the contractible one-periodic orbits of `H` correspond to those of the Hamiltonian
`ε H(ε t)`: the orbit `x` is read as `t ↦ x (ε t)`. -/
def signedOrbit (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) (hε : ε * ε = 1) :
    contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1 ≃
      contractiblePeriodicSolutions
        (fun t ↦ ω.hamiltonianVectorField fun y ↦ ε * H (ε * t) y) 1 where
  toFun x := ⟨fun t ↦ x.val (ε * t),
    comp_sign_mul_mem_contractiblePeriodicSolutions hε x.property⟩
  invFun x := ⟨fun t ↦ x.val (ε * t), by
    simpa only [← mul_assoc, hε, one_mul] using
      comp_sign_mul_mem_contractiblePeriodicSolutions hε x.property⟩
  left_inv x := Subtype.ext <| funext fun t ↦ by simp only [← mul_assoc, hε, one_mul]
  right_inv x := Subtype.ext <| funext fun t ↦ by simp only [← mul_assoc, hε, one_mul]

@[simp]
theorem signedOrbit_apply (hε : ε * ε = 1)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) (t : ℝ) :
    (signedOrbit ω H hε x).val t = x.val (ε * t) := (rfl)

@[simp]
theorem signedOrbit_symm_apply (hε : ε * ε = 1) (x : contractiblePeriodicSolutions
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ ε * H (ε * t) y) 1) (t : ℝ) :
    ((signedOrbit ω H hε).symm x).val t = x.val (ε * t) := (rfl)

/-- For a Hamiltonian `H` of period one, the Hamiltonian vector fields of `-H(-t)` are those of `H`
run backwards over one period. -/
private theorem hamiltonianVectorField_neg_one_mul_eq_neg (hH : Periodic H 1) (t : ℝ) (y : M) :
    ω.hamiltonianVectorField (fun y ↦ -1 * H (-1 * t) y) y =
      -ω.hamiltonianVectorField (H (1 - t)) y := by
  rw [← hamiltonianVectorField_neg, hH.sub_eq']
  simp only [neg_one_mul]
  rfl

/-- For a Hamiltonian `H` of period one, an orbit `x` of `H` read with the time `-t` is the
reflected orbit `t ↦ x (1 - t)`. -/
private theorem signedOrbit_neg_one_eq_reflectOrbit (hH : Periodic H 1)
    (hε : (-1 : ℝ) * -1 = 1)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1) :
    signedOrbit ω H hε x = reflectOrbit (hamiltonianVectorField_neg_one_mul_eq_neg hH) x := by
  refine Subtype.ext (funext fun t ↦ ?_)
  rw [signedOrbit_apply, reflectOrbit_apply, neg_one_mul,
    (periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property)).sub_eq']

/-- **An orbit of `ε H(ε t)` is nondegenerate if the corresponding orbit of `H` is**, for a sign
`ε`, in a closed manifold and for a smooth Hamiltonian `H` of period one. A one-periodic orbit `x`
of `ε H(ε t)` is read as the orbit `t ↦ x (ε t)` of `H`, which starts at the same point `x 0`. For
`ε = -1` the return map of the orbit run backwards has the inverse differential. -/
theorem isNondegenerateFixedPt_sign_mul [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [CompactSpace M] (hε : ε * ε = 1) (hω : ω.IsNondegenerate) (hH : Periodic H 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) {x : ℝ → M}
    (hx : (fun t ↦ x (ε * t)) ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1)
    (hnd : IsNondegenerateFixedPt I
      (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x 0)) :
    IsNondegenerateFixedPt I (timeDependentFlowOf
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ ε * H (ε * t) y) 0 1) (x 0) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · simpa only [one_mul] using hnd
  · have hX := (hω.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs).of_le
      (show (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    have hnd' : IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H t)) 0 1) (x (-1 * 0)) := by
      rwa [mul_zero]
    have h := hnd'.reverse (γ := fun t ↦ x (-1 * t)) hX
      (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace hX)
      ((hω.contMDiff_hamiltonianVectorField_uncurry le_rfl
        (contMDiff_uncurry_const_mul_comp_const_mul (-1) hHs)).of_le (by simp))
      (hamiltonianVectorField_neg_one_mul_eq_neg hH) hx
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
  {H : ℝ → M → ℝ} {ε τ : ℝ} (hε : ε * ε = 1) (hσ : σ.IsSymplectic) (hH : Periodic H 1)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H))
  {x : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) 1}
  (hx : IsNondegenerateFixedPt I
    (timeDependentFlowOf (fun t ↦ σ.hamiltonianVectorField (H t)) 0 1) (x.val 0))

include hH hx

/-- **The augmented action of an orbit read with the time `ε t`** is the augmented action of the
orbit, multiplied by the sign: `Â_{H'}(x(ε ·)) = ε Â_H(x)` for `H'(t) = ε H(ε t)`. -/
theorem augmentedAction_signedOrbit
    (ha : ∀ y b, a (hurewiczIntHom M y 1 b) = sphereIntegralHom y hσ₁ hdσ b)
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (hmon : ∀ s ∈ sphericalClasses M 1, a s = τ * c s) :
    augmentedAction τ hσ ha hc (contMDiff_uncurry_const_mul_comp_const_mul ε hHs)
      (signedOrbit σ H hε x) = ε * augmentedAction τ hσ ha hc hHs x := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · -- The two Hamiltonians and the two orbits are equal.
    have key {H' : ℝ → M → ℝ} (h : H' = H)
        (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
        (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
        (hx' : x'.val = x.val) :
        augmentedAction τ hσ ha hc hH' x' = augmentedAction τ hσ ha hc hHs x := by
      subst h
      rw [Subtype.ext hx']
    rw [one_mul]
    exact key (by simp only [one_mul]) _ _
      (funext fun t ↦ by rw [signedOrbit_apply, one_mul])
  · rw [signedOrbit_neg_one_eq_reflectOrbit hH, neg_one_mul]
    exact augmentedAction_reflectOrbit hσ ha hc hHs hmon _
      (fun t y ↦ by rw [neg_one_mul, neg_one_mul, hH.sub_eq']) _ x hx

/-- **The parity of the grading of an orbit does not change when it is read with the time `ε t`**,
whatever the caps: for `ε = 1` the gradings of the same cap agree, and for `ε = -1` reflection
changes the sign. -/
theorem even_hamiltonianGrading_signedOrbit_sub
    (hc : ∀ y b, c (hurewiczIntHom M y 1 b) = hσ.isNondegenerate.firstChernHom y b)
    (κ' : OrbitCapClass a c (signedOrbit σ H hε x)) (κ : OrbitCapClass a c x) :
    Even (CappedOrbit.hamiltonianGrading hσ hc
      (contMDiff_uncurry_const_mul_comp_const_mul ε hHs) ⟨signedOrbit σ H hε x, κ'⟩ -
        CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · have key {H' : ℝ → M → ℝ} (h : H' = H)
        (hH' : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (uncurry H'))
        (x' : contractiblePeriodicSolutions (fun t ↦ σ.hamiltonianVectorField (H' t)) 1)
        (hx' : x'.val = x.val) (k : OrbitCapClass a c x') :
        Even (CappedOrbit.hamiltonianGrading hσ hc hH' ⟨x', k⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
      subst h
      obtain rfl : x' = x := Subtype.ext hx'
      exact CappedOrbit.even_hamiltonianGrading_sub hσ hc hH' k κ
    exact key (by simp only [one_mul]) _ _
      (funext fun t ↦ by rw [signedOrbit_apply, one_mul]) κ'
  · have hX := hσ.isNondegenerate.contMDiff_hamiltonianVectorField_uncurry le_rfl hHs
    have hH' := contMDiff_uncurry_const_mul_comp_const_mul (-1) hHs
    -- The reflected cap has the opposite grading, and other caps have gradings of the same parity.
    have key (x' : contractiblePeriodicSolutions
          (fun t ↦ σ.hamiltonianVectorField fun y ↦ -1 * H (-1 * t) y) 1)
        (k : OrbitCapClass a c x') (p : CappedOrbit a c
          fun t ↦ σ.hamiltonianVectorField fun y ↦ -1 * H (-1 * t) y) (hp : p.1 = x')
        (hpμ : CappedOrbit.hamiltonianGrading hσ hc hH' p =
          -CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) :
        Even (CappedOrbit.hamiltonianGrading hσ hc hH' ⟨x', k⟩ -
          CappedOrbit.hamiltonianGrading hσ hc hHs ⟨x, κ⟩) := by
      subst hp
      have h := CappedOrbit.even_hamiltonianGrading_sub hσ hc hH' k p.2
      rw [Sigma.eta, hpμ] at h
      rw [Int.even_iff] at h ⊢
      lia
    exact key _ κ' (CappedOrbit.reflect (hamiltonianVectorField_neg_one_mul_eq_neg hH) ⟨x, κ⟩)
      ((CappedOrbit.reflect_fst _ _).trans (signedOrbit_neg_one_eq_reflectOrbit hH hε x).symm)
      (CappedOrbit.grading_reflect _ hX _ hσ _ _ _ _ hc
        (isCompleteVectorField_timeDependentSuspensionField_of_compactSpace (hX.of_le (by simp)))
        _ hx)

end Monotone

end TauCeti.SmoothTwoForm
