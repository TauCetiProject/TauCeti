/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
public import TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken
import Mathlib.Algebra.CharP.Two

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

The results assume that the suspended Hamiltonian vector fields of `H₋` and `H₊`
(`TauCeti.SymplecticForm.timeDependentHamiltonianSuspension`) are globally Lipschitz, and that the
one-periodic orbits of `H₋` and `H₊` in `B` are nondegenerate. The data are called *regular* when
the linearized operator on `W^{1,2}` of every finite-energy Floer cylinder of the homotopy in `B` is
surjective, and so is that of every nonstationary connecting trajectory in `B` of `(H₋, J₋)` and of
`(H₊, J₊)`.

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

For regular data, if the index of `z` is that of `x` plus one, a sequence of cylinders from `x` to
`z` of bounded energy has a subsequence converging in `C¹` on compact sets, either to a cylinder
from `x` to `z` or to the cylinder component of a once-broken cylinder. In the second case,
translates of the subsequence converge to the connecting trajectory of the once-broken cylinder
(`exists_subseq_tendstoUniformly_or_broken_of_orbitConleyZehnderIndex_eq_add_one`, in the namespace
`TauCeti.SymplecticForm`). So the once-broken cylinders account for all the ends of the space of
cylinders from `x` to `z`
(`TauCeti.Geometry.Symplectic.Floer.Continuation.Connecting.Breaking`).

The counting argument, for solutions of any expected degree, is in
`TauCeti.Geometry.Symplectic.Floer.Continuation.OnceBroken`. The chain homotopy between the
continuation maps of two choices of data is treated in
`TauCeti.Geometry.Symplectic.Floer.Continuation.ChainMap.Homotopy`.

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
between `(H₋, J₋)` and `(H₊, J₊)`, from the orbit `x` of `H₋` to the orbit `z` of `H₊`: the
once-broken configurations (`TauCeti.SymplecticForm.OnceBrokenSpace`) for the Floer cylinders of
`(J, K_s, K_t)`. An element is of one of two kinds:

* an orbit `y ≠ x` of `H₋` in `B`, the class modulo translation of a connecting trajectory of
  `(H₋, J₋)` from `x` to `y`, and a Floer cylinder of `(J, K_s, K_t)` from `y` to `z`;
* an orbit `y ≠ z` of `H₊` in `B`, a Floer cylinder of `(J, K_s, K_t)` from `x` to `y`, and the
  class modulo translation of a connecting trajectory of `(H₊, J₊)` from `y` to `z`. -/
abbrev BrokenCylinderSpace (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (Jm Jp : ℝ → V → AlmostComplexStructure V) {Hm Hp : ℝ → V → ℝ}
    {B : Set V} (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  ω.OnceBrokenSpace Jm Jp (fun x z ↦ ω.connectingCylinderSet J Ks Kt B x z) x z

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

include hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg hregm hregp

/-- The Floer cylinders of regular data have expected degree zero, so the once-broken cylinders from
`x` to `z`, for `deg z = deg x + 1`, are finite in number and counted by `∂₋ Φ + Φ ∂₊`. -/
private theorem finite_brokenCylinderSpace_and_apply
    [Fintype (ω.periodicOrbitsIn Hm B)] [Fintype (ω.periodicOrbitsIn Hp B)]
    {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z = floerDegree hHm x + 1) :
    Finite (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) ∧
      (ω.floerMatrix Jm B hHm * ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B +
          ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B * ω.floerMatrix Jp B hHp) x z =
        (Nat.card (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) : ZMod 2) := by
  obtain ⟨hJm, hHm'⟩ := hcyl.contDiff_endData_neg hJ hH
  obtain ⟨hJp, hHp'⟩ := hcyl.contDiff_endData_pos hJ hH
  have hndx (x : ω.periodicOrbitsIn Hm B) := hndm _ (periodicOrbitsIn.periodic x)
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)
  have hndz (z : ω.periodicOrbitsIn Hp B) := hndp _ (periodicOrbitsIn.periodic z)
    (periodicOrbitsIn.hasDerivAt z) (periodicOrbitsIn.apply_mem z)
  refine finite_onceBrokenSpace_and_floerMatrix_mul_add_mul_floerMatrix_apply hω hB hHm' hHp' hJm
    hJp (hcyl.periodic_hamiltonian_neg hHper) (hcyl.periodic_hamiltonian_pos hHper)
    (hcyl.periodic_almostComplex_neg hJper) (hcyl.periodic_almostComplex_pos hJper)
    (fun t x ↦ hcyl.compatible_almostComplex_neg (B := univ) (fun z x _ ↦ hJc z x) t x (mem_univ x))
    (fun t x ↦ hcyl.compatible_almostComplex_pos (B := univ) (fun z x _ ↦ hJc z x) t x (mem_univ x))
    hLm hLp hndm hndp hregm hregp (d := 0) (fun x z hxz ↦ ?_) (fun x z hne ↦ ?_)
    (by rw [h, add_zero])
  · have hxz' : floerDegree hHm x = floerDegree hHp z := by rw [hxz, add_zero]
    exact ⟨(finite_connectingCylinderSet_of_floerDegree_eq hω hcyl hH hJ hHper hJper hHm hHp hB hJc
      hLm hLp hndm hndp hreg hregm hregp hxz').to_subtype,
      continuationMatrix_apply_of_floerDegree_eq hLm hLp (hndx x) (hndz z) hxz'⟩
  · rw [add_zero]
    exact floerDegree_le_of_nonempty_connectingCylinderSet hω hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJc hLm hLp hreg (hndx x) (hndz z) (nonempty_coe_sort.1 hne)

/-- **Finiteness of the once-broken cylinders of index one.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_connectingCylinderSet_of_orbitConleyZehnderIndex_eq` on the data and
on `B`, if the degree of the orbit `z` of `H₊` is that of the orbit `x` of `H₋` plus one, then there
are only finitely many once-broken continuation cylinders in `B` from `x` to `z`. -/
theorem finite_brokenCylinderSpace {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}
    (h : floerDegree hHp z = floerDegree hHm x + 1) :
    Finite (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) := by
  have := (ω.finite_periodicOrbitsIn hLm hB hndm).fintype
  have := (ω.finite_periodicOrbitsIn hLp hB hndp).fintype
  exact (finite_brokenCylinderSpace_and_apply hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp
    hreg hregm hregp h).1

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
      (Nat.card (ω.BrokenCylinderSpace J (fun _ _ ↦ 0) H Jm Jp x z) : ZMod 2) :=
  (finite_brokenCylinderSpace_and_apply hω hcyl hH hJ hHper hJper hB hJc hLm hLp hndm hndp hreg
    hregm hregp h).2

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
  simp_rw [← ZMod.natCast_eq_zero_iff_even]
  refine ⟨fun h0 x z h ↦ ?_, fun h0 ↦ Matrix.ext fun x z ↦ ?_⟩
  · rw [← hcount h, h0, Matrix.add_apply, CharTwo.add_self_eq_zero]
  · by_cases h : floerDegree hHp z = floerDegree hHm x + 1
    · rw [← CharTwo.add_eq_zero, ← Matrix.add_apply, hcount h, h0 x z h]
    · -- Both composites raise the degree by one.
      obtain ⟨h₁, h₂⟩ := floerMatrix_mul_apply_eq_zero_and_mul_floerMatrix_apply_eq_zero
        (Jm := Jm) (Jp := Jp) (hHm := hHm) (hHp := hHp) (d := 0)
        (M := ω.continuationMatrix J (fun _ _ ↦ 0) H hHm hHp B)
        (fun x z hne ↦ by rw [floerDegree_eq_of_continuationMatrix_ne_zero hne, add_zero])
        (x := x) (z := z) (by rwa [add_zero])
      rw [h₁, h₂]

end TauCeti.SymplecticForm
