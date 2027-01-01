/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix.Family
public import TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Once-broken solutions of a family of continuation data

Let `(J_p, K_{s,p}, K_{t,p})` be Floer data on the cylinder between `(H₋, J₋)` and `(H₊, J₊)` that
depend on a parameter `p` in a finite-dimensional space `P`, let `C ⊆ P` be a set of parameters and
`B` a subset of the symplectic vector space. The solutions of the family between two orbits are the
pairs `(p, u)` of a parameter `p ∈ C` and a Floer cylinder `u` for the data at `p`. A *once-broken
solution* from the orbit `x` of `H₋` to the orbit `z` of `H₊`
(`TauCeti.SymplecticForm.BrokenCylinderFamilySpace`) is such a solution, together with a connecting
trajectory of `(H₋, J₋)` from `x` or of `(H₊, J₊)` to `z`, modulo translation, which ends or starts
where the solution does.

For a regular family over a compact set `C`, there are finitely many once-broken solutions from `x`
to `z` if `deg z + dim P = deg x + 1`
(`TauCeti.SymplecticForm.finite_brokenCylinderFamilySpace`), and their number modulo two is the
entry at `(x, z)` of `∂₋ T + T ∂₊`, where `T` is the matrix of the family and `∂₋` and `∂₊` are the
matrices of the Floer differentials of the ends
(`TauCeti.SymplecticForm.finite_brokenCylinderFamilySpace_and_floerMatrix_mul_add_apply`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on the chain homotopy between two continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Function Matrix Module Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space of **once-broken solutions of a family of continuation data** from the orbit `x` of
`H₋` to the orbit `z` of `H₊`: the once-broken configurations
(`TauCeti.SymplecticForm.OnceBrokenSpace`) made of a pair of a parameter `p ∈ C` and a Floer
cylinder in `B` for the data at `p`, and of a connecting trajectory of one of the ends, modulo
translation. -/
abbrev BrokenCylinderFamilySpace (ω : SymplecticForm V)
    (J : P → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : P → ℝ × ℝ → V → ℝ) (C : Set P)
    (Jm Jp : ℝ → V → AlmostComplexStructure V) {Hm Hp : ℝ → V → ℝ} {B : Set V}
    (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  ω.OnceBrokenSpace Jm Jp (fun x z ↦ ω.connectingCylinderFamilySet J Ks Kt C B x z) x z

end Defs

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F} {O C : Set P}
  {J : P → ℝ × ℝ → F → AlmostComplexStructure F} {H : P → ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (P × (ℝ × ℝ)) × F ↦
    (J q.1.1 q.1.2 q.2).toLinearMap.toContinuousLinearMap) ((O ×ˢ univ) ×ˢ univ))
  (hHper : ∀ p ∈ O, ∀ s t, H p (s, t + 1) = H p (s, t))
  (hJper : ∀ p ∈ O, ∀ s t, J p (s, t + 1) = J p (s, t))
  (hB : IsCompact B) (hJc : ∀ p ∈ O, ∀ z x, ω.Compatible (J p z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg : ∀ p ∈ C, ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (fun _ _ ↦ 0) (H p) B E,
    Surjective (ω.floerCylinderExtendedOperator J (fun _ _ _ ↦ 0) H p u))
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

include hω hO hC hCO hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp

/-- **`∂₋ T + T ∂₊` counts the once-broken solutions of a regular family.** Let `ω = Im ⟪·, ·⟫`. Let
`H_p` be homotopies from `H₋` to `H₊` and `J_p` almost complex structures compatible with `ω`,
smooth in `(p, z, x)` for `p` in an open neighbourhood `O` of the compact set `C` of parameters, of
period one in `t` and cylindrical near the ends, with radius and end data independent of `p`. Let
the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic orbits
of `H₋` and `H₊` in the compact set `B` be nondegenerate.

Suppose that the family is regular: the extended operator at every finite-energy Floer cylinder in
`B` for the data at a parameter in `C` is surjective (`hreg`), and so is the linearized operator of
every nonstationary connecting trajectory in `B` of the two ends (`hregm`, `hregp`).

If the orbits `x` of `H₋` and `z` of `H₊` satisfy `deg z + dim P = deg x + 1`, there are finitely
many once-broken solutions in `B` from `x` to `z`, and their number modulo two is the entry of
`∂₋ T + T ∂₊` at `(x, z)`. Here `T` is the matrix of the family over `C`, and `∂₋` and `∂₊` are the
Floer matrices of the two ends. -/
theorem finite_brokenCylinderFamilySpace_and_floerMatrix_mul_add_apply
    [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z + finrank ℝ P = floerDegree hHm x + 1) :
    Finite (ω.BrokenCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z) ∧
      (ω.floerMatrix Jm B hHm * ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp C B +
          ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp C B *
            ω.floerMatrix Jp B hHp) x z =
        (Nat.card (ω.BrokenCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z) : ZMod 2) := by
  obtain rfl | ⟨p₀, hp₀⟩ := C.eq_empty_or_nonempty
  · -- Without parameters there are no solutions, and the matrix of the family is zero.
    have hempty (x z) : IsEmpty (ω.connectingCylinderFamilySet J (fun _ _ _ ↦ 0) H ∅ B
        (Subtype.val (p := (· ∈ ω.periodicOrbitsIn Hm B)) x)
        (Subtype.val (p := (· ∈ ω.periodicOrbitsIn Hp B)) z)) :=
      ⟨fun q ↦ (mem_connectingCylinderFamilySet.1 q.property).1⟩
    have hzero : ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp ∅ B = 0 :=
      Matrix.ext fun x z ↦ by_contra fun hne ↦ not_isEmpty_iff.2
        (nonempty_connectingCylinderFamilySet_of_continuationFamilyMatrix_ne_zero hne).to_subtype
        (hempty x z)
    exact ⟨inferInstance, by simp [hzero]⟩
  have h₀ := hCO hp₀
  have hc₀ := hcyl p₀ h₀
  have hH₀ := hH.contDiff_slice h₀
  have hJ₀ := hJ.contDiff_slice h₀
  obtain ⟨hJm, hHm'⟩ := hc₀.contDiff_endData_neg hJ₀ hH₀
  obtain ⟨hJp, hHp'⟩ := hc₀.contDiff_endData_pos hJ₀ hH₀
  -- The solutions of a regular family have expected degree `-dim P`.
  refine finite_onceBrokenSpace_and_floerMatrix_mul_add_mul_floerMatrix_apply hω hB hHm' hHp' hJm
    hJp (hc₀.periodic_hamiltonian_neg (hHper p₀ h₀)) (hc₀.periodic_hamiltonian_pos (hHper p₀ h₀))
    (hc₀.periodic_almostComplex_neg (hJper p₀ h₀)) (hc₀.periodic_almostComplex_pos (hJper p₀ h₀))
    (fun t x ↦ hc₀.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc p₀ h₀ z x) t x
      (mem_univ x))
    (fun t x ↦ hc₀.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc p₀ h₀ z x) t x
      (mem_univ x)) hLm hLp hndm hndp hregm hregp (d := -finrank ℝ P) (fun x z hxz ↦ ?_)
    (fun x z hne ↦ ?_) (by omega)
  · have hxz' : floerDegree hHp z + finrank ℝ P = floerDegree hHm x := by omega
    exact ⟨(finite_connectingCylinderFamilySet_of_floerDegree_add_finrank_eq hω hO hC hCO hcyl hH hJ
      hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp hxz').to_subtype,
      continuationFamilyMatrix_apply_of_floerDegree_eq hxz'⟩
  · have hle := floerDegree_le_add_finrank_of_nonempty_connectingCylinderFamilySet (hHm := hHm)
      (hHp := hHp) hω (fun p hp ↦ hcyl p (hCO hp)) (fun _ _ ↦ contDiff_const)
      (fun p hp ↦ hH.contDiff_slice (hCO hp)) (fun p hp ↦ hJ.contDiff_slice (hCO hp))
      (fun _ _ _ _ ↦ rfl) (fun p hp ↦ hHper p (hCO hp)) hB (fun p hp ↦ hJc p (hCO hp)) hLm hLp hreg
      (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
        (periodicOrbitsIn.apply_mem x))
      (hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
        (periodicOrbitsIn.apply_mem z)) (nonempty_coe_sort.1 hne)
    omega

/-- **Finiteness of the once-broken solutions of a regular family.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_brokenCylinderFamilySpace_and_floerMatrix_mul_add_apply` on the data,
on `C` and on `B`, there are finitely many once-broken solutions in `B` from the orbit `x` of `H₋`
to the orbit `z` of `H₊` if `deg z + dim P = deg x + 1`. -/
theorem finite_brokenCylinderFamilySpace {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z + finrank ℝ P = floerDegree hHm x + 1) :
    Finite (ω.BrokenCylinderFamilySpace J (fun _ _ _ ↦ 0) H C Jm Jp x z) := by
  have := (ω.finite_periodicOrbitsIn hLm hB hndm).fintype
  have := (ω.finite_periodicOrbitsIn hLp hB hndp).fintype
  exact (finite_brokenCylinderFamilySpace_and_floerMatrix_mul_add_apply hω hO hC hCO hcyl hH hJ
    hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp h).1

end TauCeti.SymplecticForm
