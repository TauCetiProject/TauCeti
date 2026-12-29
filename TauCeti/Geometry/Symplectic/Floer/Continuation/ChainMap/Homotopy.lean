/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix.Family
public import TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken
import Mathlib.Algebra.CharP.Two
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# The chain homotopy between two continuation maps

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, and let `B` be a compact set. Let `(J_p, H_p)`, for `p ∈ [0, 1]`, be a smooth path
of homotopies of Floer data from `(H₋, J₋)` to `(H₊, J₊)`, with ends that do not depend on `p`.
Write `∂₋` and `∂₊` for the matrices `TauCeti.SymplecticForm.floerMatrix` of the mod-two Floer
differentials of the two ends, `Φ₀` and `Φ₁` for the matrices
`TauCeti.SymplecticForm.continuationMatrix` of the continuation maps of the data at `p = 0` and at
`p = 1`, and `T` for the matrix `TauCeti.SymplecticForm.continuationFamilyMatrix` of the family over
`[0, 1]`, all read by rows. An entry of `T` counts the pairs of a parameter `p` and a Floer cylinder
of index `-1` for the data at `p`. The matrix `T` is a chain homotopy from `Φ₀` to `Φ₁` when
`Φ₀ + Φ₁ = ∂₋ T + T ∂₊`. This file expresses the failure of this equation as a count.

The results assume that the suspended Hamiltonian vector fields of `H₋` and `H₊` are globally
Lipschitz, that the one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate, and that the path
is *regular*: the extended operator (`TauCeti.SymplecticForm.floerCylinderExtendedOperator`) at
every finite-energy solution of the path in `B` is surjective, and so are the linearized operators
of the finite-energy Floer cylinders in `B` for the data at `0` and at `1`, and of the nonstationary
connecting trajectories in `B` of the two ends.

* **Boundary points.** `TauCeti.SymplecticForm.CylinderPathBoundary` is the space of the expected
  boundary points of the one-dimensional space of solutions `(p, u)` between two orbits of the same
  degree. These are the Floer cylinders for the data at `0` and at `1`, and the pairs of a solution
  of the path and a connecting trajectory of one of the ends that meet at an orbit. For a regular
  path they are finite in number (`TauCeti.SymplecticForm.finite_cylinderPathBoundary`).
* **The count.** For orbits `x` and `z` of the same degree, the entry of
  `Φ₀ + Φ₁ + (∂₋ T + T ∂₊)` at `(x, z)` is the number modulo two of boundary points
  (`TauCeti.SymplecticForm.continuationMatrix_add_add_floerMatrix_mul_add_apply`). So `T` is a chain
  homotopy exactly when all these numbers are even
  (`TauCeti.SymplecticForm.continuationMatrix_add_eq_iff`).
* **Homology.** In that case the two continuation maps send a cycle to cochains that differ by a
  boundary (`TauCeti.SymplecticForm.vecMul_continuationMatrix_eq_add_of_even`).

Only solutions with values in `B` are counted. The numbers of boundary points are expected to be
even when `B` satisfies an a priori bound: every finite-energy solution of the path between orbits
in `B`, and every connecting trajectory of its ends between such orbits, has its values in `B`. For
an arbitrary compact set `B` a one-dimensional family of solutions may leave `B`, and the numbers
need not be even. The results here do not assume the bound, and evenness is not proved here.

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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space of **boundary points of a path of continuation data** in `B`, for Floer data
`(J_p, K_{s,p}, K_{t,p})`, `p ∈ [0, 1]`, between `(H₋, J₋)` and `(H₊, J₊)`, from the orbit `x` of
`H₋` to the orbit `z` of `H₊`. An element is a Floer cylinder from `x` to `z` for the data at `0`,
or one for the data at `1`, or a once-broken configuration
(`TauCeti.SymplecticForm.OnceBrokenSpace`) made of a pair of a parameter and a Floer cylinder for
the data at this parameter, and of a connecting trajectory of one of the ends, modulo
translation. -/
abbrev CylinderPathBoundary (ω : SymplecticForm V)
    (J : ℝ → ℝ × ℝ → V → AlmostComplexStructure V) (Ks Kt : ℝ → ℝ × ℝ → V → ℝ)
    (Jm Jp : ℝ → V → AlmostComplexStructure V) {Hm Hp : ℝ → V → ℝ} {B : Set V}
    (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  (ω.connectingCylinderSet (J 0) (Ks 0) (Kt 0) B x z ⊕
      ω.connectingCylinderSet (J 1) (Ks 1) (Kt 1) B x z) ⊕
    ω.OnceBrokenSpace Jm Jp
      (fun x z ↦ ω.connectingCylinderFamilySet J Ks Kt (Icc (0 : ℝ) 1) B x z) x z

end Defs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}
  {J : ℝ → ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ → ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}
  {O : Set ℝ}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hO : IsOpen O) (hIO : Icc (0 : ℝ) 1 ⊆ O)
  (hcyl : ∀ p ∈ O, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
  (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
  (hJ : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : (ℝ × (ℝ × ℝ)) × F ↦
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
  (hreg : ∀ p ∈ Icc (0 : ℝ) 1, ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (fun _ _ ↦ 0) (H p) B E,
    Surjective (ω.floerCylinderExtendedOperator J (fun _ _ _ ↦ 0) H p u))
  (hreg₀ : ∀ E, ∀ u ∈ ω.floerCylinderSet (J 0) (fun _ _ ↦ 0) (H 0) B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J 0 w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H 0) u))
  (hreg₁ : ∀ E, ∀ u ∈ ω.floerCylinderSet (J 1) (fun _ _ ↦ 0) (H 1) B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J 1 w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H 1) u))
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

include hω hO hIO hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hregm hregp

omit hO in
/-- For regular data at a parameter `p ∈ [0, 1]`, there are finitely many Floer cylinders between
orbits of the same degree, and the continuation matrix counts them. -/
private theorem finite_connectingCylinderSet_and_continuationMatrix_apply {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1)
    (hregp' : ∀ E, ∀ u ∈ ω.floerCylinderSet (J p) (fun _ _ ↦ 0) (H p) B E,
      Surjective (ω.floerSobolevOperator 2
        (fun w y ↦ (J p w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (H p) u))
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHm x = floerDegree hHp z) :
    Finite (ω.connectingCylinderSet (J p) (fun _ _ ↦ 0) (H p) B x z) ∧
      ω.continuationMatrix (J p) (fun _ _ ↦ 0) (H p) hHm hHp B x z =
        Nat.card (ω.connectingCylinderSet (J p) (fun _ _ ↦ 0) (H p) B x z) :=
  ⟨(finite_connectingCylinderSet_of_floerDegree_eq hω (hcyl p (hIO hp))
    (hH.contDiff_slice (hIO hp)) (hJ.contDiff_slice (hIO hp)) (hHper p (hIO hp)) (hJper p (hIO hp))
    hHm hHp hB (hJc p (hIO hp)) hLm hLp hndm hndp hregp' hregm hregp h).to_subtype,
  continuationMatrix_apply_of_floerDegree_eq hLm hLp
    (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))
    (hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
      (periodicOrbitsIn.apply_mem z)) h⟩

include hreg

/-- The solutions of a regular path have expected degree `-1`, so for orbits `x` and `z` of the same
degree the once-broken solutions are finite in number and counted by `∂₋ T + T ∂₊`. -/
private theorem finite_onceBrokenSpace_and_apply
    [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHm x = floerDegree hHp z) :
    Finite (ω.OnceBrokenSpace Jm Jp (fun x z ↦
        ω.connectingCylinderFamilySet J (fun _ _ _ ↦ 0) H (Icc (0 : ℝ) 1) B x z) x z) ∧
      (ω.floerMatrix Jm B hHm *
            ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B +
          ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B *
            ω.floerMatrix Jp B hHp) x z =
        (Nat.card (ω.OnceBrokenSpace Jm Jp (fun x z ↦
          ω.connectingCylinderFamilySet J (fun _ _ _ ↦ 0) H (Icc (0 : ℝ) 1) B x z) x z) :
            ZMod 2) := by
  have h₀ : (0 : ℝ) ∈ O := hIO (by simp)
  have hc₀ := hcyl 0 h₀
  have hH₀ := hH.contDiff_slice h₀
  have hJ₀ := hJ.contDiff_slice h₀
  obtain ⟨hJm, hHm'⟩ := hc₀.contDiff_endData_neg hJ₀ hH₀
  obtain ⟨hJp, hHp'⟩ := hc₀.contDiff_endData_pos hJ₀ hH₀
  refine finite_onceBrokenSpace_and_floerMatrix_mul_add_mul_floerMatrix_apply hω hB hHm' hHp' hJm
    hJp (hc₀.periodic_hamiltonian_neg (hHper 0 h₀)) (hc₀.periodic_hamiltonian_pos (hHper 0 h₀))
    (hc₀.periodic_almostComplex_neg (hJper 0 h₀)) (hc₀.periodic_almostComplex_pos (hJper 0 h₀))
    (fun t x ↦ hc₀.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc 0 h₀ z x) t x
      (mem_univ x))
    (fun t x ↦ hc₀.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc 0 h₀ z x) t x
      (mem_univ x)) hLm hLp hndm hndp hregm hregp (d := -1) (fun x z hxz ↦ ?_) (fun x z hne ↦ ?_)
    (by omega)
  · have hxz' : floerDegree hHp z + finrank ℝ ℝ = floerDegree hHm x := by
      rw [finrank_self]
      omega
    exact ⟨(finite_connectingCylinderFamilySet_of_floerDegree_add_finrank_eq hω hO isCompact_Icc hIO
      hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp hxz').to_subtype,
      continuationFamilyMatrix_apply_of_floerDegree_eq hxz'⟩
  · have hle := floerDegree_le_add_finrank_of_nonempty_connectingCylinderFamilySet (hHm := hHm)
      (hHp := hHp) hω (fun p hp ↦ hcyl p (hIO hp)) (fun _ _ ↦ contDiff_const)
      (fun p hp ↦ hH.contDiff_slice (hIO hp)) (fun p hp ↦ hJ.contDiff_slice (hIO hp))
      (fun _ _ _ _ ↦ rfl) (fun p hp ↦ hHper p (hIO hp)) hB (fun p hp ↦ hJc p (hIO hp)) hLm hLp hreg
      (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
        (periodicOrbitsIn.apply_mem x))
      (hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
        (periodicOrbitsIn.apply_mem z)) (nonempty_coe_sort.1 hne)
    rw [finrank_self] at hle
    omega

include hreg₀ hreg₁

/-- **Finiteness of the boundary points of a regular path.** Let `ω = Im ⟪·, ·⟫`. Let `H_p` be
homotopies from `H₋` to `H₊` and `J_p` almost complex structures compatible with `ω`, smooth in
`(p, z, x)` for `p` in an open neighbourhood `O` of `[0, 1]`, of period one in `t` and cylindrical
near the ends, with radius and end data independent of `p`. Let the suspended vector fields of `H₋`
and `H₊` be globally Lipschitz, and let the one-periodic orbits of `H₋` and `H₊` in the compact set
`B` be nondegenerate.

Suppose that the path is regular: for every finite-energy Floer cylinder in `B` the extended
operator is surjective for the data at every `p ∈ [0, 1]` (`hreg`), and the linearized operator is
surjective for the data at `0` (`hreg₀`) and at `1` (`hreg₁`), and the linearized operator of every
nonstationary connecting trajectory in `B` of the two ends is surjective (`hregm`, `hregp`).

Then the path has only finitely many boundary points in `B` from `x` to `z` if the orbits `x` of
`H₋` and `z` of `H₊` have the same degree. -/
theorem finite_cylinderPathBoundary {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHm x = floerDegree hHp z) :
    Finite (ω.CylinderPathBoundary J (fun _ _ _ ↦ 0) H Jm Jp x z) := by
  have := (ω.finite_periodicOrbitsIn hLm hB hndm).fintype
  have := (ω.finite_periodicOrbitsIn hLp hB hndp).fintype
  have := (finite_connectingCylinderSet_and_continuationMatrix_apply hω hIO hcyl hH hJ hHper hJper
    hB hJc hLm hLp hndm hndp hregm hregp (by simp) hreg₀ h).1
  have := (finite_connectingCylinderSet_and_continuationMatrix_apply hω hIO hcyl hH hJ hHper hJper
    hB hJc hLm hLp hndm hndp hregm hregp (by simp) hreg₁ h).1
  have := (finite_onceBrokenSpace_and_apply hω hO hIO hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
    hndp hreg hregm hregp h).1
  infer_instance

variable [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]

/-- **`Φ₀ + Φ₁ + (∂₋ T + T ∂₊)` counts boundary points.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_cylinderPathBoundary`, if the orbits `x` of `H₋` and `z` of `H₊` have
the same degree, the entry of `Φ₀ + Φ₁ + (∂₋ T + T ∂₊)` at `(x, z)` is the number modulo two of
boundary points of the path in `B` from `x` to `z`. Here `Φ₀` and `Φ₁` are the continuation matrices
of the data at `0` and at `1`, `T` is the matrix of the family over `[0, 1]`, and `∂₋` and `∂₊` are
the Floer matrices of the two ends. -/
theorem continuationMatrix_add_add_floerMatrix_mul_add_apply {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHm x = floerDegree hHp z) :
    (ω.continuationMatrix (J 0) (fun _ _ ↦ 0) (H 0) hHm hHp B +
        ω.continuationMatrix (J 1) (fun _ _ ↦ 0) (H 1) hHm hHp B +
      (ω.floerMatrix Jm B hHm *
          ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B +
        ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B *
          ω.floerMatrix Jp B hHp)) x z =
      (Nat.card (ω.CylinderPathBoundary J (fun _ _ _ ↦ 0) H Jm Jp x z) : ZMod 2) := by
  obtain ⟨_, h₀⟩ := finite_connectingCylinderSet_and_continuationMatrix_apply hω hIO hcyl hH hJ
    hHper hJper hB hJc hLm hLp hndm hndp hregm hregp (by simp) hreg₀ h
  obtain ⟨_, h₁⟩ := finite_connectingCylinderSet_and_continuationMatrix_apply hω hIO hcyl hH hJ
    hHper hJper hB hJc hLm hLp hndm hndp hregm hregp (by simp) hreg₁ h
  obtain ⟨_, hT⟩ := finite_onceBrokenSpace_and_apply hω hO hIO hcyl hH hJ hHper hJper hB hJc hLm hLp
    hndm hndp hreg hregm hregp h
  have hcard : Nat.card (ω.CylinderPathBoundary J (fun _ _ _ ↦ 0) H Jm Jp x z) = _ + _ :=
    Nat.card_sum.trans (congrArg (· + _) Nat.card_sum)
  rw [Matrix.add_apply, Matrix.add_apply, h₀, h₁, hT, hcard, Nat.cast_add, Nat.cast_add]

/-- **The count of a path is a chain homotopy exactly when boundary points are even in number.**
Under the hypotheses of `TauCeti.SymplecticForm.finite_cylinderPathBoundary`, the matrix `T` of the
family over `[0, 1]` satisfies `Φ₀ + Φ₁ = ∂₋ T + T ∂₊`, where `Φ₀` and `Φ₁` are the continuation
matrices of the data at `0` and at `1` and `∂₋` and `∂₊` are the Floer matrices of the two ends, if
and only if, for all orbits `x` of `H₋` and `z` of `H₊` in `B` of the same degree, the number of
boundary points of the path in `B` from `x` to `z` is even. For an arbitrary compact set `B` these
numbers need not be even, since cylinders may leave `B`. -/
theorem continuationMatrix_add_eq_iff :
    ω.continuationMatrix (J 0) (fun _ _ ↦ 0) (H 0) hHm hHp B +
          ω.continuationMatrix (J 1) (fun _ _ ↦ 0) (H 1) hHm hHp B =
        ω.floerMatrix Jm B hHm *
            ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B +
          ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B *
            ω.floerMatrix Jp B hHp ↔
      ∀ (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B),
        floerDegree hHm x = floerDegree hHp z →
          Even (Nat.card (ω.CylinderPathBoundary J (fun _ _ _ ↦ 0) H Jm Jp x z)) := by
  have hcount {x z} (h : floerDegree hHm x = floerDegree hHp z) :=
    continuationMatrix_add_add_floerMatrix_mul_add_apply hω hO hIO hcyl hH hJ hHper hJper hB hJc hLm
      hLp hndm hndp hreg hreg₀ hreg₁ hregm hregp h
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 x z h ↦ ?_, fun h0 ↦ Matrix.ext fun x z ↦ ?_⟩
  · rw [← hcount h, h0, Matrix.add_apply, CharTwo.add_self_eq_zero]
  · by_cases h : floerDegree hHm x = floerDegree hHp z
    · rw [← CharTwo.add_eq_zero, ← Matrix.add_apply, hcount h, h0 x z h]
    · -- All four matrices preserve the degree.
      obtain ⟨h₁, h₂⟩ := floerMatrix_mul_apply_eq_zero_and_mul_floerMatrix_apply_eq_zero
        (Jm := Jm) (Jp := Jp) (hHm := hHm) (hHp := hHp) (d := -1)
        (M := ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B)
        (fun x z hne ↦ by
          have := floerDegree_add_finrank_eq_of_continuationFamilyMatrix_ne_zero hne
          rw [finrank_self] at this
          omega) (x := x) (z := z) (by omega)
      have hΦ (p : ℝ) : ω.continuationMatrix (J p) (fun _ _ ↦ 0) (H p) hHm hHp B x z = 0 :=
        not_imp_comm.1 floerDegree_eq_of_continuationMatrix_ne_zero h
      rw [Matrix.add_apply, Matrix.add_apply, hΦ, hΦ, h₁, h₂]

/-- **If the boundary points are even in number, the two continuation maps agree on cycles up to
a boundary.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_cylinderPathBoundary`, suppose that the number of boundary points of
the path in `B` is even between any two orbits of the same degree. If the coefficients `f` on the
orbits of `H₋` are a cycle, `f ᵥ* ∂₋ = 0`, then its images under the continuation maps of the data
at `0` and at `1` differ by the boundary of `f ᵥ* T`. -/
theorem vecMul_continuationMatrix_eq_add_of_even
    (heven : ∀ (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B),
      floerDegree hHm x = floerDegree hHp z →
        Even (Nat.card (ω.CylinderPathBoundary J (fun _ _ _ ↦ 0) H Jm Jp x z)))
    {f : ω.periodicOrbitsIn Hm B → ZMod 2} (hf : f ᵥ* ω.floerMatrix Jm B hHm = 0) :
    f ᵥ* ω.continuationMatrix (J 1) (fun _ _ ↦ 0) (H 1) hHm hHp B =
      f ᵥ* ω.continuationMatrix (J 0) (fun _ _ ↦ 0) (H 0) hHm hHp B +
        (f ᵥ* ω.continuationFamilyMatrix J (fun _ _ _ ↦ 0) H hHm hHp (Icc (0 : ℝ) 1) B) ᵥ*
          ω.floerMatrix Jp B hHp := by
  have h := congrArg (f ᵥ* ·) ((continuationMatrix_add_eq_iff hω hO hIO hcyl hH hJ hHper hJper hB
    hJc hLm hLp hndm hndp hreg hreg₀ hreg₁ hregm hregp).2 heven)
  simp only [vecMul_add, ← vecMul_vecMul, hf, zero_vecMul, zero_add] at h
  rw [← h, ← add_assoc]
  exact funext fun z ↦ by simp [CharTwo.add_self_eq_zero]

end TauCeti.SymplecticForm
