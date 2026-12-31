/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Basic
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Rigid.Index
import TauCeti.Geometry.Symplectic.Floer.Continuation.Concatenation.Gluing
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The composition of two continuation maps and the concatenated homotopy

Let `F` be a finite-dimensional complex inner product space with the symplectic form
`ω = Im ⟪·, ·⟫`. Let `(J₁, H₁)` be a homotopy of Floer data from `(J₋, H₋)` to `(J, H)` and
`(J₂, H₂)` one from `(J, H)` to `(J₊, H₊)`, with continuation matrices `Φ₁` and `Φ₂`
(`TauCeti.SymplecticForm.continuationMatrix`) for a compact set `B`. This file compares the product
`Φ₁ Φ₂` with the continuation matrix of the concatenation `(H₁ #_R H₂, J₁ #_R J₂)`
(`TauCeti.Floer.concatHomotopy`) for large `R`. The data are smooth, of period one in `t`,
cylindrical near the ends and compatible with `ω`, the suspended Hamiltonian vector fields of `H₋`,
`H` and `H₊` are globally Lipschitz, their orbits in `B` are nondegenerate, and the data are regular
in `B`. The orbits `x` of `H₋` and `z` of `H₊` have the same degree.

* **The product counts pairs.** The pairs `(u, v)` of a continuation cylinder `u` of `(J₁, H₁)` from
  `x` to an orbit `y` of `H` and a continuation cylinder `v` of `(J₂, H₂)` from `y` to `z`
  (`TauCeti.SymplecticForm.CylinderPairSpace`) are finite in number
  (`TauCeti.SymplecticForm.finite_cylinderPairSpace`), and the entry of `Φ₁ Φ₂` at `(x, z)` is their
  number modulo two (`TauCeti.SymplecticForm.continuationMatrix_mul_apply_eq_card`).
* **Pairs glue injectively.** Suppose that the continuation cylinders in `B` of the first
  homotopy from `x` and those of the second to `z` have their values in a compact subset of the
  interior of `B`. Then for large `R` the pairs inject into the continuation
  cylinders of the concatenated data from `x` to `z`, and as `R → ∞` the translates of the cylinder
  glued from `(u, v)` converge to `u` and to `v`
  (`TauCeti.SymplecticForm.`
  `exists_tendstoLocallyUniformly_eventually_injective_cylinderPairSpace`).
* **Comparison.** So the entry at `(x, z)` of the continuation matrix of the concatenated data is
  that of `Φ₁ Φ₂` plus the number modulo two of its cylinders from `x` to `z` that are not glued
  from a pair, if the set of all its cylinders from `x` to `z` is finite (`TauCeti.SymplecticForm.`
  `exists_tendstoLocallyUniformly_and_continuationMatrix_concatHomotopy_apply_eq_add`).

That every cylinder is glued from a pair for large `R` is a compactness statement for long necks,
which is not proved here. With it, the continuation map of the concatenation is the composition of
the two continuation maps.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Section 3.4, on the composition of continuation maps.
* M. Audin, M. Damian, *Morse theory and Floer homology*, Universitext, Springer (2014), Chapter 11,
  on the composition of continuation maps.
-/

public section

open Filter Function Matrix Set Topology
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space of **pairs of continuation cylinders** in `B` that can be glued, for data `(J₁, H₁)`
ending at the Hamiltonian `H` and data `(J₂, H₂)` starting at `H`, from the orbit `x` of `H₋` to the
orbit `z` of `H₊`: an orbit `y` of `H` in `B`, a continuation cylinder of `(J₁, H₁)` from `x` to `y`
and a continuation cylinder of `(J₂, H₂)` from `y` to `z`. -/
abbrev CylinderPairSpace (ω : SymplecticForm V) (J₁ J₂ : ℝ × ℝ → V → AlmostComplexStructure V)
    (H₁ H₂ : ℝ × ℝ → V → ℝ) {Hm : ℝ → V → ℝ} (H : ℝ → V → ℝ) {Hp : ℝ → V → ℝ} {B : Set V}
    (x : ω.periodicOrbitsIn Hm B) (z : ω.periodicOrbitsIn Hp B) : Type _ :=
  Σ y : ω.periodicOrbitsIn H B, ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y ×
    ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z

end Defs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B B₀ : Set F} {J₁ J₂ : ℝ × ℝ → F → AlmostComplexStructure F}
  {H₁ H₂ : ℝ × ℝ → F → ℝ} {Jm J Jp : ℝ → F → AlmostComplexStructure F} {Hm H Hp : ℝ → F → ℝ}
  {S : ℝ} {w₁ w₂ : ℝ × ℝ → F}

attribute [local instance] InnerProductSpace.complexToReal

variable (hω : ∀ v w, ω v w = (inner ℂ v w).im)
  (hcyl₁ : IsCylindricalNearEnds J₁ (fun _ _ ↦ 0) H₁ Jm J Hm H S w₁)
  (hcyl₂ : IsCylindricalNearEnds J₂ (fun _ _ ↦ 0) H₂ J Jp H Hp S w₂)
  (hH₁ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₁)) (hH₂ : ContDiff ℝ (⊤ : ℕ∞) (uncurry H₂))
  (hJ₁ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJ₂ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × F ↦ (J₂ p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hH₁per : ∀ s t, H₁ (s, t + 1) = H₁ (s, t)) (hH₂per : ∀ s t, H₂ (s, t + 1) = H₂ (s, t))
  (hJ₁per : ∀ s t, J₁ (s, t + 1) = J₁ (s, t)) (hJ₂per : ∀ s t, J₂ (s, t + 1) = J₂ (s, t))
  (hB : IsCompact B) (hJ₁c : ∀ z x, ω.Compatible (J₁ z x)) (hJ₂c : ∀ z x, ω.Compatible (J₂ z x))
  {Lm L Lp : ℝ≥0} (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
  (hndm : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hndp : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
  (hreg₁ : ∀ E, ∀ u ∈ ω.floerCylinderSet J₁ (fun _ _ ↦ 0) H₁ B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J₁ w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₁ u))
  (hreg₂ : ∀ E, ∀ u ∈ ω.floerCylinderSet J₂ (fun _ _ ↦ 0) H₂ B E,
    Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J₂ w y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) H₂ u))
  (hregm : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hm Jm B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jm w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hm w.2) v))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  (hregp : ∀ y₀ y₁ v, ω.IsConnectingTrajectory Hp Jp B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (Jp w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ Hp w.2) v))
  {hHm : ContDiff ℝ 2 (uncurry Hm)} {hH : ContDiff ℝ 2 (uncurry H)}
  {hHp : ContDiff ℝ 2 (uncurry Hp)} {x : ω.periodicOrbitsIn Hm B} {z : ω.periodicOrbitsIn Hp B}

include hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁c hJ₂c hLm hLp hndm hnd hndp hreg₁
  hreg₂

/-- If the orbits `x` and `z` have the same degree, so has the orbit `y` between the two cylinders
of a pair, since regular cylinders do not lower the degree. -/
private theorem floerDegree_eq_of_nonempty (h : floerDegree hHm x = floerDegree hHp z)
    {y : ω.periodicOrbitsIn H B}
    (hu : (ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y).Nonempty)
    (hv : (ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z).Nonempty) :
    floerDegree hHm x = floerDegree hH y ∧ floerDegree hH y = floerDegree hHp z := by
  have hy := hnd _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
    (periodicOrbitsIn.apply_mem y)
  have h₁ : floerDegree hHm x ≤ floerDegree hH y :=
    floerDegree_le_of_nonempty_connectingCylinderSet hω hcyl₁ contDiff_const hH₁
      hJ₁ (fun _ _ ↦ rfl) hH₁per hB hJ₁c hLm hL hreg₁ (hndm _ (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)) hy hu
  have h₂ : floerDegree hH y ≤ floerDegree hHp z :=
    floerDegree_le_of_nonempty_connectingCylinderSet hω hcyl₂ contDiff_const hH₂
      hJ₂ (fun _ _ ↦ rfl) hH₂per hB hJ₂c hL hLp hreg₂ hy (hndp _ (periodicOrbitsIn.periodic z)
      (periodicOrbitsIn.hasDerivAt z) (periodicOrbitsIn.apply_mem z)) hv
  omega

section Count

include hJ₁per hJ₂per hregm hreg hregp

/-- The pairs of cylinders over a fixed orbit `y` are finite in number and counted by the product of
the entries of the two continuation matrices. -/
private theorem finite_prod_and_continuationMatrix_mul (hH : ContDiff ℝ 2 (uncurry H))
    (h : floerDegree hHm x = floerDegree hHp z) (y : ω.periodicOrbitsIn H B) :
    Finite (ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y ×
        ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z) ∧
      ω.continuationMatrix J₁ (fun _ _ ↦ 0) H₁ hHm hH B x y *
          ω.continuationMatrix J₂ (fun _ _ ↦ 0) H₂ hH hHp B y z =
        (Nat.card (ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y ×
          ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z) : ZMod 2) := by
  have hy := hnd _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
    (periodicOrbitsIn.apply_mem y)
  by_cases hdeg : floerDegree hHm x = floerDegree hH y
  · have hdeg' := hdeg.symm.trans h
    have := (finite_connectingCylinderSet_of_floerDegree_eq hω hcyl₁ hH₁ hJ₁ hH₁per hJ₁per hHm hH hB
      hJ₁c hLm hL hndm hnd hreg₁ hregm hreg hdeg).to_subtype
    have := (finite_connectingCylinderSet_of_floerDegree_eq hω hcyl₂ hH₂ hJ₂ hH₂per hJ₂per hH hHp hB
      hJ₂c hL hLp hnd hndp hreg₂ hreg hregp hdeg').to_subtype
    refine ⟨inferInstance, ?_⟩
    rw [continuationMatrix_apply_of_floerDegree_eq hLm hL (hndm _ (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)) hy hdeg,
      continuationMatrix_apply_of_floerDegree_eq hL hLp hy (hndp _ (periodicOrbitsIn.periodic z)
      (periodicOrbitsIn.hasDerivAt z) (periodicOrbitsIn.apply_mem z)) hdeg', Nat.card_prod,
      Nat.cast_mul]
  · -- There is no pair over `y`, and the first factor is zero.
    have : IsEmpty (ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y ×
        ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z) := ⟨fun p ↦
      hdeg (floerDegree_eq_of_nonempty hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hB hJ₁c hJ₂c hLm
        hL hLp hndm hnd hndp hreg₁ hreg₂ h ⟨_, p.1.property⟩
        ⟨_, p.2.property⟩).1⟩
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, show ω.continuationMatrix J₁ (fun _ _ ↦ 0) H₁ hHm hH B x
      y = 0 from not_imp_comm.1 floerDegree_eq_of_continuationMatrix_ne_zero hdeg, zero_mul]

/-- **Finiteness of the pairs of continuation cylinders of index zero.** Let `ω = Im ⟪·, ·⟫`, and
let `(J₁, H₁)` and `(J₂, H₂)` be smooth data, compatible with `ω`, of period one in `t` and
cylindrical near the ends, from `(J₋, H₋)` to `(J, H)` and from `(J, H)` to `(J₊, H₊)`. Let the
suspended vector fields of `H₋`, `H` and `H₊` be globally Lipschitz, and let their one-periodic
orbits in the compact set `B` be nondegenerate. Suppose that the data are regular: the linearized
operators on `W^{1,2}` of the finite-energy continuation cylinders in `B` of both homotopies, and of
the nonstationary connecting trajectories in `B` for the data of the three ends, are surjective. If
the orbits `x` of `H₋` and `z` of `H₊` in `B` have the same degree, there are only finitely many
pairs of a continuation cylinder of `(J₁, H₁)` from `x` to some orbit `y` of `H` and one of
`(J₂, H₂)` from `y` to `z`, with values in `B`. -/
theorem finite_cylinderPairSpace (h : floerDegree hHm x = floerDegree hHp z) :
    Finite (ω.CylinderPairSpace J₁ J₂ H₁ H₂ H x z) := by
  have := (ω.finite_periodicOrbitsIn hL hB hnd).to_subtype
  have hH := (hcyl₁.contDiff_endData_pos hJ₁ hH₁).2
  have := fun y ↦ (finite_prod_and_continuationMatrix_mul hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per
    hH₂per hJ₁per hJ₂per hB hJ₁c hJ₂c hLm hL hLp hndm hnd hndp hreg₁ hreg₂ hregm hreg hregp
    (hH.of_le (by simp)) h y).1
  infer_instance

/-- **The product of two continuation matrices counts pairs of continuation cylinders.** Under the
hypotheses of `TauCeti.SymplecticForm.finite_cylinderPairSpace`, for orbits `x` of `H₋` and `z` of
`H₊` of the same degree, the entry at `(x, z)` of the product of the continuation matrices of
`(J₁, H₁)` and `(J₂, H₂)` is the number modulo two of the pairs of cylinders from `x` to `z`. -/
theorem continuationMatrix_mul_apply_eq_card [Fintype (ω.periodicOrbitsIn H B)]
    (h : floerDegree hHm x = floerDegree hHp z) :
    (ω.continuationMatrix J₁ (fun _ _ ↦ 0) H₁ hHm hH B *
        ω.continuationMatrix J₂ (fun _ _ ↦ 0) H₂ hH hHp B) x z =
      (Nat.card (ω.CylinderPairSpace J₁ J₂ H₁ H₂ H x z) : ZMod 2) := by
  have hy := finite_prod_and_continuationMatrix_mul hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per
    hJ₁per hJ₂per hB hJ₁c hJ₂c hLm hL hLp hndm hnd hndp hreg₁ hreg₂ hregm hreg hregp hH h
  have := fun y ↦ (hy y).1
  rw [Matrix.mul_apply, Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ ↦ (hy y).2

end Count

section Glue

variable (hB₀ : IsCompact B₀) (hB₀B : B ∈ 𝓝ˢ B₀)
  (hB₀₁ : ∀ y : ω.periodicOrbitsIn H B, ∀ u ∈ ω.connectingCylinderSet J₁ (fun _ _ ↦ 0) H₁ B x y,
    ∀ w, u w ∈ B₀)
  (hB₀₂ : ∀ y : ω.periodicOrbitsIn H B, ∀ v ∈ ω.connectingCylinderSet J₂ (fun _ _ ↦ 0) H₂ B y z,
    ∀ w, v w ∈ B₀)
include hJ₁per hJ₂per hB₀ hB₀B hB₀₁ hB₀₂

/-- A pair of cylinders between orbits of the same degree is a limit of continuation cylinders of
the concatenated data. -/
private theorem exists_tendstoLocallyUniformly_of_cylinderPairSpace
    (h : floerDegree hHm x = floerDegree hHp z) (p : ω.CylinderPairSpace J₁ J₂ H₁ H₂ H x z) :
    ∃ G : ℝ → ℝ × ℝ → F,
      (∀ᶠ R in atTop, G R ∈ ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0)
        (concatHomotopy H₁ H₂ R) B x z) ∧
      TendstoLocallyUniformly (fun (R : ℝ) (w : ℝ × ℝ) ↦ G R (w - (R, 0))) p.2.1 atTop ∧
      TendstoLocallyUniformly (fun (R : ℝ) (w : ℝ × ℝ) ↦ G R (w + (R, 0))) p.2.2 atTop := by
  obtain ⟨y, ⟨u, hu⟩, v, hv⟩ := p
  have hH := ((hcyl₁.contDiff_endData_pos hJ₁ hH₁).2.of_le (by simp) : ContDiff ℝ 2 _)
  have hx' := hndm _ (periodicOrbitsIn.periodic x) (periodicOrbitsIn.hasDerivAt x)
    (periodicOrbitsIn.apply_mem x)
  have hy' := hnd _ (periodicOrbitsIn.periodic y) (periodicOrbitsIn.hasDerivAt y)
    (periodicOrbitsIn.apply_mem y)
  have hz' := hndp _ (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z)
    (periodicOrbitsIn.apply_mem z)
  obtain ⟨hdu, hdv⟩ := floerDegree_eq_of_nonempty (hH := hH) hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per
    hH₂per hB hJ₁c hJ₂c hLm hL hLp hndm hnd hndp hreg₁ hreg₂ h ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨⟨E, huE⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨⟨E', hvE⟩, hvm, hvp⟩ := mem_connectingCylinderSet.1 hv
  -- Both cylinders are rigid, on `W^{1,3}` as well.
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h23 : (2 : ℝ≥0∞) < 3 := by norm_num
  have hbu := bijective_floerSobolevOperator_of_mem_floerCylinderSet_of_two_le hω hcyl₁
    contDiff_const hH₁ hJ₁ (fun _ _ ↦ rfl) hH₁per hJ₁per hHm hH hB hJ₁c hLm hL
    (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.hasDerivAt y) hx' hy' huE hum hup
    (hreg₁ E u huE) ((floerDegree_eq_floerDegree_iff hHm hH hLm hL hx' hy').1 hdu) h23.le
    ENNReal.ofNat_ne_top
  have hbv := bijective_floerSobolevOperator_of_mem_floerCylinderSet_of_two_le hω hcyl₂
    contDiff_const hH₂ hJ₂ (fun _ _ ↦ rfl) hH₂per hJ₂per hH hHp hB hJ₂c hL hLp
    (periodicOrbitsIn.hasDerivAt y) (periodicOrbitsIn.hasDerivAt z) hy' hz' hvE hvm hvp
    (hreg₂ E' v hvE) ((floerDegree_eq_floerDegree_iff hH hHp hL hLp hy' hz').1 hdv) h23.le
    ENNReal.ofNat_ne_top
  have hmem {J' : ℝ × ℝ → F → AlmostComplexStructure F} {H' : ℝ × ℝ → F → ℝ} {w : ℝ × ℝ → F}
      {E : ℝ} (hw : w ∈ ω.floerCylinderSet J' (fun _ _ ↦ 0) H' B E) (hw₀ : ∀ z, w z ∈ B₀) :
      w ∈ ω.floerCylinderSet J' (fun _ _ ↦ 0) H' B₀ E := by
    obtain ⟨h₁, h₂, -, h₃, h₄⟩ := mem_floerCylinderSet.1 hw
    exact mem_floerCylinderSet.2 ⟨h₁, h₂, hw₀, h₃, h₄⟩
  exact exists_eventually_mem_connectingCylinderSet_concatHomotopy_and_tendstoLocallyUniformly hcyl₁
    hcyl₂ hH₁ hH₂ hH₁per hH₂per hJ₁ hJ₂ hJ₁per hJ₂per hLm hL hLp (periodicOrbitsIn.hasDerivAt x) hx'
    (periodicOrbitsIn.hasDerivAt y) hy' (periodicOrbitsIn.hasDerivAt z) hz' hB₀
    (mem_connectingCylinderSet.2 ⟨⟨E, hmem huE (hB₀₁ y u hu)⟩, hum, hup⟩)
    (mem_connectingCylinderSet.2 ⟨⟨E', hmem hvE (hB₀₂ y v hv)⟩, hvm, hvp⟩) h23 ENNReal.ofNat_ne_top
    hB hB₀B (fun z y _ ↦ (hJ₁c z y).tames) (fun z y _ ↦ (hJ₂c z y).tames) hbu hbv

include hregm hreg hregp

/-- **Pairs of continuation cylinders of index zero glue injectively.** Under the hypotheses of
`TauCeti.SymplecticForm.finite_cylinderPairSpace`, let `x` and `z` be orbits of the same degree, and
suppose that the continuation cylinders of `(J₁, H₁)` in `B` from `x` to orbits of `H`, and those of
`(J₂, H₂)` in `B` from orbits of `H` to `z`, have their values in a compact set `B₀` of which `B` is
a neighbourhood. Then there are maps `G_R(u, v)`, for `R ∈ ℝ` and pairs `(u, v)`, such
that, as `R → ∞`, the maps `(s, t) ↦ G_R(u, v)(s - R, t)` converge to `u` and
`(s, t) ↦ G_R(u, v)(s + R, t)` to `v`, locally uniformly, and such that for large `R` the maps
`G_R(u, v)` are pairwise distinct continuation cylinders in `B` from `x` to `z` for the concatenated
data `(H₁ #_R H₂, J₁ #_R J₂)`. -/
theorem exists_tendstoLocallyUniformly_eventually_injective_cylinderPairSpace
    (h : floerDegree hHm x = floerDegree hHp z) :
    ∃ G : ℝ → ω.CylinderPairSpace J₁ J₂ H₁ H₂ H x z → ℝ × ℝ → F,
      (∀ p, TendstoLocallyUniformly (fun (R : ℝ) (w : ℝ × ℝ) ↦ G R p (w - (R, 0))) p.2.1 atTop ∧
        TendstoLocallyUniformly (fun (R : ℝ) (w : ℝ × ℝ) ↦ G R p (w + (R, 0))) p.2.2 atTop) ∧
      ∀ᶠ R in atTop, Injective (G R) ∧ ∀ p, G R p ∈ ω.connectingCylinderSet
        (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R) B x z := by
  have := finite_cylinderPairSpace hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per hJ₂per hB
    hJ₁c hJ₂c hLm hL hLp hndm hnd hndp hreg₁ hreg₂ hregm hreg hregp h
  choose G hG hGu hGv using exists_tendstoLocallyUniformly_of_cylinderPairSpace hω hcyl₁ hcyl₂ hH₁
    hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per hJ₂per hB hJ₁c hJ₂c hLm hL hLp hndm hnd hndp hreg₁ hreg₂ hB₀
    hB₀B hB₀₁ hB₀₂ h
  refine ⟨fun R p ↦ G p R, fun p ↦ ⟨hGu p, hGv p⟩, .and ?_ (eventually_all.2 hG)⟩
  -- Two pairs glued to the same cylinder for arbitrarily large `R` have the same limits.
  have hne (p p') (hpp' : p ≠ p') : ∀ᶠ R in atTop, G p R ≠ G p' R := by
    by_contra hcon
    have hfr : ∃ᶠ R in atTop, G p R = G p' R := by simpa [Filter.Frequently] using hcon
    have hu : (p.2.1 : ℝ × ℝ → F) = p'.2.1 := funext fun w ↦ tendsto_nhds_unique_of_frequently_eq
      (TendstoLocallyUniformly.tendsto_at (hGu p) w)
      (TendstoLocallyUniformly.tendsto_at (hGu p') w) (hfr.mono fun R hR ↦ congrFun hR _)
    have hv : (p.2.2 : ℝ × ℝ → F) = p'.2.2 := funext fun w ↦ tendsto_nhds_unique_of_frequently_eq
      (TendstoLocallyUniformly.tendsto_at (hGv p) w)
      (TendstoLocallyUniformly.tendsto_at (hGv p') w) (hfr.mono fun R hR ↦ congrFun hR _)
    obtain ⟨y, ⟨u, hu₁⟩, v, hv₁⟩ := p
    obtain ⟨y', ⟨u', hu₁'⟩, v', hv₁'⟩ := p'
    dsimp only at hu hv
    subst hu hv
    obtain rfl : y = y' := Subtype.ext (eq_and_eq_of_mem_connectingCylinderSet hu₁ hu₁').2
    exact hpp' rfl
  filter_upwards [eventually_all.2 fun p ↦ eventually_all.2 fun p' ↦
    eventually_imp_distrib_left.2 (hne p p')] with R hR p p' hpp'
  by_contra hp
  exact hR p p' hp hpp'

/-- **The continuation matrix of a long concatenation.** Under the hypotheses of
`TauCeti.SymplecticForm.`
`exists_tendstoLocallyUniformly_eventually_injective_cylinderPairSpace`, there are maps `G_R(u, v)`
glued from the pairs `(u, v)` of cylinders from `x` to `z`, whose translates by `R` and by `-R`
converge to `u` and to `v` as `R → ∞`, locally uniformly, such that for large `R` the maps `G_R` are
pairwise distinct continuation cylinders in `B` from `x` to `z` for the concatenated data
`(H₁ #_R H₂, J₁ #_R J₂)`. If moreover the set of all continuation cylinders in `B` from `x` to `z`
for the concatenated data is finite, which is not proved here, the entry at `(x, z)` of the
continuation matrix of these data is that of the product of the continuation matrices of `(J₁, H₁)`
and `(J₂, H₂)`, plus the number modulo two of the cylinders in this set that are not glued, those
outside the range of `G_R`. -/
theorem exists_tendstoLocallyUniformly_and_continuationMatrix_concatHomotopy_apply_eq_add
    [Fintype (ω.periodicOrbitsIn H B)] (h : floerDegree hHm x = floerDegree hHp z) :
    ∃ G : ℝ → ω.CylinderPairSpace J₁ J₂ H₁ H₂ H x z → ℝ × ℝ → F,
      (∀ p, TendstoLocallyUniformly (fun (R : ℝ) (w : ℝ × ℝ) ↦ G R p (w - (R, 0))) p.2.1 atTop ∧
        TendstoLocallyUniformly (fun (R : ℝ) (w : ℝ × ℝ) ↦ G R p (w + (R, 0))) p.2.2 atTop) ∧
      ∀ᶠ R in atTop, Injective (G R) ∧ (∀ p, G R p ∈ ω.connectingCylinderSet
          (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R) B x z) ∧
        (Finite (ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0)
            (concatHomotopy H₁ H₂ R) B x z) →
          ω.continuationMatrix (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0) (concatHomotopy H₁ H₂ R)
              hHm hHp B x z =
            (ω.continuationMatrix J₁ (fun _ _ ↦ 0) H₁ hHm hH B *
              ω.continuationMatrix J₂ (fun _ _ ↦ 0) H₂ hH hHp B) x z +
              ((ω.connectingCylinderSet (concatHomotopy J₁ J₂ R) (fun _ _ ↦ 0)
                (concatHomotopy H₁ H₂ R) B x z \ range (G R)).ncard : ZMod 2)) := by
  obtain ⟨G, hGlim, hG⟩ := exists_tendstoLocallyUniformly_eventually_injective_cylinderPairSpace hω
    hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per hJ₂per hB hJ₁c hJ₂c hLm hL hLp hndm hnd hndp
    hreg₁ hreg₂ hregm hreg hregp hB₀ hB₀B hB₀₁ hB₀₂ h
  refine ⟨G, hGlim, hG.mono fun R ⟨hinj, hmem⟩ ↦ ⟨hinj, hmem, fun hfin ↦ ?_⟩⟩
  -- The cylinders of the concatenation are the glued ones and the others.
  rw [continuationMatrix_mul_apply_eq_card hω hcyl₁ hcyl₂ hH₁ hH₂ hJ₁ hJ₂ hH₁per hH₂per hJ₁per
    hJ₂per hB hJ₁c hJ₂c hLm hL hLp hndm hnd hndp hreg₁ hreg₂ hregm hreg hregp h,
    continuationMatrix_apply_of_floerDegree_eq hLm hLp (hndm _ (periodicOrbitsIn.periodic x)
      (periodicOrbitsIn.hasDerivAt x) (periodicOrbitsIn.apply_mem x)) (hndp _
      (periodicOrbitsIn.periodic z) (periodicOrbitsIn.hasDerivAt z) (periodicOrbitsIn.apply_mem z))
      h, Nat.card_coe_set_eq, ← ncard_sdiff_add_ncard_of_subset (range_subset_iff.2 hmem)
      (toFinite _), ncard_range_of_injective hinj, Nat.cast_add, add_comm]

end Glue

end TauCeti.SymplecticForm
