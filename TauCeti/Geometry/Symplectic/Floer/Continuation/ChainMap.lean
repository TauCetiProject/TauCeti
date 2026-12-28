/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import Mathlib.Algebra.CharP.Two
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Finite

/-!
# The continuation map and the Floer differentials

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`, let `H_{(s, t)}` be a smooth homotopy of period one in `t` from the Hamiltonian
`H₋` to the Hamiltonian `H₊`, with almost complex structures `J` that are compatible with `ω` and
cylindrical near the ends, and let `B` be a compact set. Write `∂₋` and `∂₊` for the matrices
`TauCeti.SymplecticForm.floerMatrix` of the mod-two Floer differentials of `(H₋, J₋)` and
`(H₊, J₊)`, and `Φ` for the matrix `TauCeti.SymplecticForm.continuationMatrix` of the mod-two
continuation map, all read by rows. The continuation map is a chain map when `∂₋ Φ = Φ ∂₊`.
This file expresses the failure of this equation as a count.

* **Once-broken cylinders.** `TauCeti.SymplecticForm.BrokenCylinderSpace` is the space of
  once-broken continuation cylinders between an orbit `x` of `H₋` and an orbit `z` of `H₊`. Such a
  cylinder is either a connecting trajectory of `(H₋, J₋)` from `x` to a different orbit `y`, modulo
  translation, with a Floer cylinder of the homotopy from `y` to `z`, or a Floer cylinder of the
  homotopy from `x` to an orbit `y` different from `z`, with a connecting trajectory of `(H₊, J₊)`
  from `y` to `z`, modulo translation.
* **Finiteness.** For regular data, this space is finite when the degree of `z` is that of `x` plus
  one (`TauCeti.SymplecticForm.finite_brokenCylinderSpace`).
* **The count.** For such `x` and `z`, the entry of `∂₋ Φ + Φ ∂₊` at `(x, z)` is the number modulo
  two of once-broken cylinders
  (`TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_add_apply`). So the continuation map
  is a chain map exactly when all these numbers are even
  (`TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_eq_iff`).

A sequence of cylinders from `x` to `z` that breaks has a limit of this form, by
`exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_eq_add_one`, in the namespace
`TauCeti.SymplecticForm`.

Only solutions with values in `B` are counted. The numbers of once-broken cylinders are expected to
be even when `B` satisfies an a priori bound: every finite-energy Floer cylinder of the homotopy
between orbits in `B`, and every connecting trajectory of its ends between such orbits, has its
values in `B`. For an arbitrary compact set `B` a one-dimensional family of cylinders may leave `B`,
and the numbers need not be even. The results here do not assume the bound, and evenness is not
proved here.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the invariance of Floer homology.
-/

public section

open Function Matrix Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space of **once-broken continuation cylinders** in `B`, for Floer data `(J, K_s, K_t)`
between `(H₋, J₋)` and `(H₊, J₊)`, from the orbit `x` of `H₋` to the orbit `z` of `H₊`. An element
is of one of two kinds:

* an orbit `y ≠ x` of `H₋` in `B`, the class modulo translation of a connecting trajectory of
  `(H₋, J₋)` from `x` to `y`, and a Floer cylinder of `(J, K_s, K_t)` from `y` to `z`;
* an orbit `y ≠ z` of `H₊` in `B`, a Floer cylinder of `(J, K_s, K_t)` from `x` to `y`, and the
  class modulo translation of a connecting trajectory of `(H₊, J₊)` from `y` to `z`.

The orbits `y = x` and `y = z` are excluded since the stationary cylinder over an orbit connects it
to itself. -/
abbrev BrokenCylinderSpace (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (Jm Jp : ℝ → V → AlmostComplexStructure V) {Hm Hp : ℝ → V → ℝ}
    {B : Set V} (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  (Σ y : {y : ω.periodicOrbitsIn Hm B // y ≠ x},
      ω.ConnectingModuliSpace Hm Jm B x y.val × ω.connectingCylinderSet J Ks Kt B y.val z) ⊕
    Σ y : {y : ω.periodicOrbitsIn Hp B // y ≠ z},
      ω.connectingCylinderSet J Ks Kt B x y.val × ω.ConnectingModuliSpace Hp Jp B y.val z

end Defs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}
  {J : ℝ × ℝ → F → AlmostComplexStructure F} {H : ℝ × ℝ → F → ℝ}
  {Jm Jp : ℝ → F → AlmostComplexStructure F} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hJper : ∀ s t, J (s, t + 1) = J (s, t))
  (hB : IsCompact B) (hJc : ∀ z x, ω.Compatible (J z x)) {Lm Lp : ℝ≥0}
  (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg : ∀ E, ∀ u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H u))
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hHp : ContDiff ℝ 2 (uncurry Hp)}

section Degree

include hLm hLp hndm hndp

/-- For nondegenerate orbits, two orbits of `H₋` and `H₊` have the same degree exactly when they
have the same Conley–Zehnder index. -/
private theorem floerDegree_eq_iff {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B} :
    floerDegree hHm x = floerDegree hHp y ↔
      ω.orbitConleyZehnderIndex hHm (periodicOrbitsIn.continuous x) =
        ω.orbitConleyZehnderIndex hHp (periodicOrbitsIn.continuous y) := by
  rw [← intCast_floerDegree hHm hLm x (hndm _ (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)),
    ← intCast_floerDegree hHp hLp y (hndp _ (periodicOrbitsIn.periodic y)
      (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.apply_mem y)), Int.cast_inj]

end Degree

include hω hcyl hH hJ hHper hB hJc hLm hLp hndm hndp hreg

/-- **Regular continuation cylinders do not lower the degree.** Let `ω = Im ⟪·, ·⟫`. Let
`H_{(s, t)}` be a smooth homotopy of period one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for
`s ≥ R`, and let `J` be smooth, cylindrical near the ends and compatible with `ω`. Let the suspended
vector fields of `H₋` and `H₊` be globally Lipschitz, let their one-periodic orbits in the compact
set `B` be nondegenerate, and suppose that the linearized operator on `W^{1,2}` of every
finite-energy Floer cylinder in `B` is surjective. If there is a Floer cylinder in `B` from the
orbit `x` of `H₋` to the orbit `y` of `H₊`, then the degree of `x` is at most that of `y`. -/
theorem floerDegree_le_of_nonempty_connectingCylinderSet {x : ω.periodicOrbitsIn Hm B}
    {y : ω.periodicOrbitsIn Hp B}
    (h : (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x y).Nonempty) :
    floerDegree hHm x ≤ floerDegree hHp y := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨⟨E, hu⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  rw [floerDegree_def, floerDegree_def]
  exact Int.floor_mono (orbitConleyZehnderIndex_le_of_mem_floerCylinderSet hω hcyl contDiff_const
    hH hJ (fun _ _ ↦ rfl) hHper hHm hHp hB hJc hLm hLp (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y)
    (hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
      (periodicOrbitsIn.apply_mem x))
    (hndp _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
      (periodicOrbitsIn.apply_mem y)) hu hum hup (hreg E u hu))

include hJper hregm hregp

/-- The cylinders between two orbits of the same degree are finite in number, and the entry of the
continuation matrix counts them. -/
private theorem finite_connectingCylinderSet_and_continuationMatrix_apply
    {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHm x = floerDegree hHp y) :
    Finite (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x y) ∧
      ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B x y =
        Nat.card (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x y) := by
  have hidx := (floerDegree_eq_iff hLm hLp hndm hndp).1 h
  exact ⟨(finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq hω hcyl hH hJ hHper hJper hHm
    hHp hB hJc hLm hLp hndm hndp hreg hregm hregp (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.hasDerivAt y) hidx).to_subtype, continuationMatrix_apply_of_eq hidx⟩

/-- For regular data and orbits `x`, `z` with `deg z = deg x + 1`, the cylinders broken at an orbit
`y ≠ x` of `H₋` are finite in number, and the product of the entries of `∂₋` and `Φ` counts them. -/
private theorem finite_and_floerMatrix_mul_continuationMatrix
    {x y : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B} (hxy : y ≠ x)
    (h : floerDegree hHp z = floerDegree hHm x + 1) :
    Finite (ω.ConnectingModuliSpace Hm Jm B x y ×
        ω.connectingCylinderSet J (fun _ _ ↦ 0) H B y z) ∧
      ω.floerMatrix Jm B hHm x y * ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B y z =
        (Nat.card (ω.ConnectingModuliSpace Hm Jm B x y ×
          ω.connectingCylinderSet J (fun _ _ ↦ 0) H B y z) : ZMod 2) := by
  obtain ⟨hJm, hHm'⟩ := hcyl.contDiff_endData_neg hJ hH
  have hJmc (t : ℝ) (x : F) := hcyl.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc z x)
    t x (mem_univ x)
  have hHmper := hcyl.periodic_hamiltonian_neg hHper
  have hJmper := hcyl.periodic_almostComplex_neg hJper
  by_cases hy : floerDegree hHm y = floerDegree hHm x + 1
  · obtain ⟨_, hΦ⟩ := finite_connectingCylinderSet_and_continuationMatrix_apply hω hcyl hH hJ hHper
      hJper hB hJc hLm hLp hndm hndp hreg hregm hregp (hHm := hHm) (hHp := hHp) (hy.trans h.symm)
    have hndw (w : ω.periodicOrbitsIn Hm B) := hndm _ (periodicOrbitsIn.periodic w)
      (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
    have : Finite (ω.ConnectingModuliSpace Hm Jm B x y) :=
      finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq hω hHm' hHmper hJm hJmper hB hJmc
        hLm hndm hregm (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y) (by
          rw [← intCast_floerDegree hHm hLm x (hndw x), ← intCast_floerDegree hHm hLm y (hndw y),
            hy]
          push_cast
          rfl)
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq hy, hΦ, Nat.card_prod, Nat.cast_mul]⟩
  · -- Otherwise there is no trajectory from `x` to `y` or no cylinder from `y` to `z`.
    have : IsEmpty (ω.ConnectingModuliSpace Hm Jm B x y ×
        ω.connectingCylinderSet J (fun _ _ ↦ 0) H B y z) := by
      refine ⟨fun p ↦ hy ?_⟩
      have : Nonempty (ω.ConnectingModuliSpace Hm Jm B x y) := ⟨p.1⟩
      have h₁ := floerDegree_add_one_le (hH₂ := hHm) hω hHmper hJmper hB hJmc hLm hndm hregm
        (hHm'.of_le (by simp)) (hJm.of_le (by simp)) hxy.symm
      have h₂ := floerDegree_le_of_nonempty_connectingCylinderSet (hHm := hHm) (hHp := hHp) hω hcyl
        hH hJ hHper hB hJc hLm hLp hndm hndp hreg ⟨p.2.val, p.2.property⟩
      omega
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_ne hy, zero_mul, Nat.card_of_isEmpty, Nat.cast_zero]⟩

/-- For regular data and orbits `x`, `z` with `deg z = deg x + 1`, the cylinders broken at an orbit
`y ≠ z` of `H₊` are finite in number, and the product of the entries of `Φ` and `∂₊` counts them. -/
private theorem finite_and_continuationMatrix_mul_floerMatrix
    {x : ω.periodicOrbitsIn Hm B} {y z : ω.periodicOrbitsIn Hp B} (hyz : y ≠ z)
    (h : floerDegree hHp z = floerDegree hHm x + 1) :
    Finite (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x y ×
        ω.ConnectingModuliSpace Hp Jp B y z) ∧
      ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B x y * ω.floerMatrix Jp B hHp y z =
        (Nat.card (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x y ×
          ω.ConnectingModuliSpace Hp Jp B y z) : ZMod 2) := by
  obtain ⟨hJp, hHp'⟩ := hcyl.contDiff_endData_pos hJ hH
  have hJpc (t : ℝ) (x : F) := hcyl.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc z x)
    t x (mem_univ x)
  have hHpper := hcyl.periodic_hamiltonian_pos hHper
  have hJpper := hcyl.periodic_almostComplex_pos hJper
  by_cases hy : floerDegree hHm x = floerDegree hHp y
  · obtain ⟨_, hΦ⟩ := finite_connectingCylinderSet_and_continuationMatrix_apply hω hcyl hH hJ hHper
      hJper hB hJc hLm hLp hndm hndp hreg hregm hregp hy
    have hz : floerDegree hHp z = floerDegree hHp y + 1 := h.trans (by rw [hy])
    have hndw (w : ω.periodicOrbitsIn Hp B) := hndp _ (periodicOrbitsIn.periodic w)
      (periodicOrbitsIn.hasDerivAt w) (periodicOrbitsIn.apply_mem w)
    have : Finite (ω.ConnectingModuliSpace Hp Jp B y z) :=
      finite_connectingModuliSpace_of_orbitConleyZehnderIndex_eq hω hHp' hHpper hJp hJpper hB hJpc
        hLp hndp hregp (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.hasDerivAt z) (by
          rw [← intCast_floerDegree hHp hLp y (hndw y), ← intCast_floerDegree hHp hLp z (hndw z),
            hz]
          push_cast
          rfl)
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_eq hz, hΦ, Nat.card_prod, Nat.cast_mul]⟩
  · -- Otherwise there is no cylinder from `x` to `y` or no trajectory from `y` to `z`.
    have : IsEmpty (ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x y ×
        ω.ConnectingModuliSpace Hp Jp B y z) := by
      refine ⟨fun p ↦ hy ?_⟩
      have : Nonempty (ω.ConnectingModuliSpace Hp Jp B y z) := ⟨p.2⟩
      have h₁ := floerDegree_add_one_le (hH₂ := hHp) hω hHpper hJpper hB hJpc hLp hndp hregp
        (hHp'.of_le (by simp)) (hJp.of_le (by simp)) hyz
      have h₂ := floerDegree_le_of_nonempty_connectingCylinderSet (hHm := hHm) (hHp := hHp) hω hcyl
        hH hJ hHper hB hJc hLm hLp hndm hndp hreg ⟨p.1.val, p.1.property⟩
      omega
    have hz : floerDegree hHp z ≠ floerDegree hHp y + 1 := by omega
    exact ⟨inferInstance, by
      rw [floerMatrix_apply_of_floerDegree_ne hz, mul_zero, Nat.card_of_isEmpty, Nat.cast_zero]⟩

/-- **Finiteness of the once-broken cylinders of index one.** Under the hypotheses of
`TauCeti.SymplecticForm.floerDegree_le_of_nonempty_connectingCylinderSet`, let `J` also be of period
one in `t`, and suppose that the linearized operators of the nonstationary connecting trajectories
in `B` for `(H₋, J₋)` and for `(H₊, J₊)` are surjective. If the degree of the orbit `z` of `H₊` is
that of the orbit `x` of `H₋` plus one, then there are only finitely many once-broken continuation
cylinders in `B` from `x` to `z`. -/
theorem finite_brokenCylinderSpace {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z = floerDegree hHm x + 1) :
    Finite (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) := by
  have := (ω.finite_periodicOrbitsIn hLm hB hndm).to_subtype
  have := (ω.finite_periodicOrbitsIn hLp hB hndp).to_subtype
  have (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x}) :=
    (finite_and_floerMatrix_mul_continuationMatrix hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg hregm hregp y.property h).1
  have (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z}) :=
    (finite_and_continuationMatrix_mul_floerMatrix hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg hregm hregp y.property h).1
  infer_instance

variable [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]

/-- **`∂₋ Φ + Φ ∂₊` counts once-broken cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_brokenCylinderSpace`, if the degree of the orbit `z` of `H₊` is that
of the orbit `x` of `H₋` plus one, the entry at `(x, z)` of `∂₋ Φ + Φ ∂₊` is the number modulo two
of once-broken continuation cylinders in `B` from `x` to `z`. Here `∂₋` and `∂₊` are the Floer
matrices of the two ends and `Φ` is the continuation matrix. -/
theorem floerMatrix_mul_continuationMatrix_add_apply {x : ω.periodicOrbitsIn Hm B}
    {z : ω.periodicOrbitsIn Hp B} (h : floerDegree hHp z = floerDegree hHm x + 1) :
    (ω.floerMatrix Jm B hHm * ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B +
        ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B * ω.floerMatrix Jp B hHp) x z =
      (Nat.card (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) : ZMod 2) := by
  classical
  have hm (y : {y : ω.periodicOrbitsIn Hm B // y ≠ x}) :=
    finite_and_floerMatrix_mul_continuationMatrix hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg hregm hregp y.property h
  have hp (y : {y : ω.periodicOrbitsIn Hp B // y ≠ z}) :=
    finite_and_continuationMatrix_mul_floerMatrix hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm
      hndp hreg hregm hregp y.property h
  have := fun y ↦ (hm y).1
  have := fun y ↦ (hp y).1
  -- The terms with `y = x` or `y = z` vanish, since a diagonal entry of a Floer matrix does.
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_eq_add_sum_subtype_ne _ x, Fintype.sum_eq_add_sum_subtype_ne _ z,
    floerMatrix_apply_self, floerMatrix_apply_self, zero_mul, mul_zero, zero_add, zero_add,
    Nat.card_sum, Nat.card_sigma, Nat.card_sigma, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun y _ ↦ (hm y).2)
    (Finset.sum_congr rfl fun y _ ↦ (hp y).2)

/-- **The continuation map is a chain map exactly when once-broken cylinders are even in number.**
Under the hypotheses of `TauCeti.SymplecticForm.finite_brokenCylinderSpace`, the continuation matrix
`Φ` satisfies `∂₋ Φ = Φ ∂₊`, where `∂₋` and `∂₊` are the Floer matrices of the two ends, if and only
if, for all orbits `x` of `H₋` and `z` of `H₊` in `B` such that the degree of `z` is that of `x`
plus one, the number of once-broken continuation cylinders in `B` from `x` to `z` is even. For an
arbitrary compact set `B` these numbers need not be even, since cylinders may leave `B`. -/
theorem floerMatrix_mul_continuationMatrix_eq_iff :
    ω.floerMatrix Jm B hHm * ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B =
        ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B * ω.floerMatrix Jp B hHp ↔
      ∀ (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B),
        floerDegree hHp z = floerDegree hHm x + 1 →
          Even (Nat.card (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z)) := by
  have hcount {x z} (h : floerDegree hHp z = floerDegree hHm x + 1) :=
    floerMatrix_mul_continuationMatrix_add_apply hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp
      hreg hregm hregp h
  have hdeg {x : ω.periodicOrbitsIn Hm B} {y : ω.periodicOrbitsIn Hp B}
      (hne : ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B x y ≠ 0) :
      floerDegree hHm x = floerDegree hHp y :=
    (floerDegree_eq_iff hLm hLp hndm hndp).2
      (orbitConleyZehnderIndex_eq_of_continuationMatrix_ne_zero hne)
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 x z h ↦ ?_, fun h0 ↦ Matrix.ext fun x z ↦ ?_⟩
  · rw [← hcount h, h0, Matrix.add_apply, CharTwo.add_self_eq_zero]
  · by_cases h : floerDegree hHp z = floerDegree hHm x + 1
    · rw [← CharTwo.add_eq_zero, ← Matrix.add_apply, hcount h, h0 x z h]
    · -- Both composites raise the degree by one.
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine (Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ h ?_).trans
        (Finset.sum_eq_zero fun y _ ↦ by_contra fun hne ↦ h ?_).symm
      · rw [← hdeg (right_ne_zero_of_mul hne),
          floerDegree_eq_add_one_of_floerMatrix_ne_zero (left_ne_zero_of_mul hne)]
      · rw [hdeg (left_ne_zero_of_mul hne),
          floerDegree_eq_add_one_of_floerMatrix_ne_zero (right_ne_zero_of_mul hne)]

end TauCeti.SymplecticForm
