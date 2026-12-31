/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation.Matrix
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Differential
import TauCeti.Geometry.Symplectic.Floer.Action.Orbit

/-!
# The continuation matrix from `H` to `H + c(t)`

The homotopies `H_{(s, t)} = H_t + e(s, t)`, for `e` a function on the cylinder, have the
Hamiltonian vector fields of `H`. So their continuation cylinders are the connecting trajectories of
`H`. For regular data that do not otherwise depend on `s`, the only ones between orbits of the same
index are the stationary ones, as for a constant homotopy
(`TauCeti.SymplecticForm.continuationMatrix_comp_snd_eq_one`).

* **From `H` to `H + c(t)`.** Let `e` interpolate between `0` and a function `c` of time. The
  continuation matrix is the identity on the orbits, which are the same for `H` and `H + c(t)`
  (`TauCeti.SymplecticForm.continuationMatrix_add_const_eq_submatrix_one`). It commutes with the
  Floer matrices (`TauCeti.SymplecticForm.floerMatrix_mul_continuationMatrix_add_const`). On
  vectors of coefficients of the orbits it relabels the orbits by the bijection
  `TauCeti.SymplecticForm.periodicOrbitsIn.addConst`, which keeps every loop
  (`TauCeti.SymplecticForm.vecMul_continuationMatrix_add_const`). This is the bijection that
  defines the isomorphism `TauCeti.SymplecticForm.floerComplexAddConstIso` of the Floer complexes,
  in `TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Complex.AddConst`.
* **The action shift is attained.** The action `𝒜 = -A` changes along the continuation map by
  exactly `-∫₀¹ c`
  (`hamiltonianAction_eq_add_integral_of_continuationMatrix_add_const_ne_zero`, in the namespace
  `TauCeti.SymplecticForm`). This needs no regularity of the data. For `H₋ = H` and
  `H₊ = H + c(t)` one has `H₋ - H₊ = -c`, so this is the general bound `∫₀¹ max (H₋ - H₊) dt` for
  the shift of the action by a continuation map
  (`hamiltonianAction_le_add_integral_of_continuationMatrix_continuationHomotopy_ne_zero`, in the
  namespace `TauCeti.SymplecticForm`). The bound is attained for `c` of either sign: `c = δ > 0`
  lowers every action by exactly `δ`, and `c = -δ` raises every action by exactly `δ`. In the second
  case `∫₀¹ max (H₊ - H₋) dt = -δ`, so the bound is false with the two ends exchanged.
* **Bumps.** If both ends are `H`, the matrix is the identity
  (`TauCeti.SymplecticForm.continuationMatrix_comp_snd_add_eq_one`), so no action changes, whatever
  the integral of `e` is.

The functions `e` and `c` are not required to be related in the statements: the matrix is defined
for all data, and its entries depend only on the Hamiltonian vector fields.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 3.22 and Corollary 3.25, on the
  action shift.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.4, on continuation maps.
-/

public section

open Function Matrix MeasureTheory Set
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Action

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {B : Set V}

/-- **The action shift of the continuation map from `H` to `H + c(t)` is exactly `-∫₀¹ c`.** If the
entry at `(x, y)` of the continuation matrix of the data `(J_t, 0, H_t + e(s, t))` is not zero, the
action `𝒜 = -A` of `y` is that of `x` minus `∫₀¹ c`. The data need not be regular: a nonzero entry
joins orbits with the same loop
(`TauCeti.SymplecticForm.coe_eq_coe_of_continuationMatrix_comp_snd_ne_zero`). -/
theorem hamiltonianAction_eq_add_integral_of_continuationMatrix_add_const_ne_zero
    {J : ℝ → V → AlmostComplexStructure V} {H : ℝ → V → ℝ} {c : ℝ → ℝ} {e : ℝ × ℝ → ℝ}
    {hH : ContDiff ℝ 2 (uncurry H)} {hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)} {x y}
    (h : ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z x ↦ H z.2 x + e z) hH hHc B
      x y ≠ 0) :
    ω.hamiltonianAction (fun t x ↦ H t x + c t) y =
      ω.hamiltonianAction H x + ∫ t in (0 : ℝ)..1, c t := by
  rw [continuationMatrix_apply_eq_of_hamiltonianVectorField_eq hH hHc (fun _ ↦ rfl)
    (fun z ↦ ω.hamiltonianVectorField_add_const (H z.2) (e z)) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    rfl] at h
  obtain rfl : periodicOrbitsIn.addConst c x = y :=
    Subtype.ext ((periodicOrbitsIn.coe_addConst c x).trans
      (coe_eq_coe_of_continuationMatrix_comp_snd_ne_zero h))
  exact hamiltonianAction_addConst_of_continuous hH.continuous hHc.continuous x

end Action

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {ω : SymplecticForm F} {B : Set F}

attribute [local instance] InnerProductSpace.complexToReal

variable {J : ℝ → F → AlmostComplexStructure F} {H : ℝ → F → ℝ} {c : ℝ → ℝ} (e : ℝ × ℝ → ℝ)
  (hω : ∀ v w, ω v w = (inner ℂ v w).im) (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hHper : Periodic H 1)
  (hJ : ContDiff ℝ 2 fun p : ℝ × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hJper : Periodic J 1) (hJc : ∀ t x, ω.Compatible (J t x)) {L : ℝ≥0}
  (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
  (hnd : ∀ y : ℝ → F, Periodic y 1 →
    (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ B) →
    IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
  (hreg : ∀ y₀ y₁ v, ω.IsConnectingTrajectory H J B y₀ y₁ v →
    (∃ s t, v (s, t) ≠ v (0, t)) → Surjective (ω.floerSobolevOperator 2
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) v))
  {hH₂ : ContDiff ℝ 2 (uncurry H)} {hHc : ContDiff ℝ 2 (uncurry fun t x ↦ H t x + c t)}

include hω hH hHper hJ hJper hJc hL hnd hreg

/-- **A homotopy `H + e(s, t)` from `H` to itself has the identity matrix**, whatever `e` is. Under
the hypotheses of `TauCeti.SymplecticForm.continuationMatrix_comp_snd_eq_one`, the continuation
matrix of the data `(J_t, 0, H_t + e(s, t))` from `H` to `H` is the identity matrix. So a bump `e`,
which vanishes near both ends, changes no action, whatever its integral is. -/
theorem continuationMatrix_comp_snd_add_eq_one [DecidableEq (ω.periodicOrbitsIn H B)]
    {hH₃ : ContDiff ℝ 2 (uncurry H)} :
    ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z x ↦ H z.2 x + e z) hH₂ hH₃ B = 1 := by
  rw [← continuationMatrix_comp_snd_eq_one hω hH hHper hJ hJper hJc hL hnd hreg (hH₀ := hH₂)
    (hH₁ := hH₂)]
  exact Matrix.ext fun x y ↦ continuationMatrix_apply_eq_of_hamiltonianVectorField_eq hH₂ hH₂
    (fun _ ↦ rfl) (fun z ↦ ω.hamiltonianVectorField_add_const (H z.2) (e z)) (fun _ ↦ rfl)
    (fun _ ↦ rfl) rfl rfl

/-- **The continuation matrix from `H` to `H + c(t)` is the identity on the orbits.** Under the
hypotheses of `TauCeti.SymplecticForm.continuationMatrix_comp_snd_eq_one`, the continuation matrix
of the data `(J_t, 0, H_t + e(s, t))` from `H` to `H + c(t)` is the matrix of the bijection
`TauCeti.SymplecticForm.periodicOrbitsIn.addConst`, which keeps every loop. -/
theorem continuationMatrix_add_const_eq_submatrix_one [DecidableEq (ω.periodicOrbitsIn H B)] :
    ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z x ↦ H z.2 x + e z) hH₂ hHc B =
      (1 : Matrix (ω.periodicOrbitsIn H B) (ω.periodicOrbitsIn H B) (ZMod 2)).submatrix
        (Equiv.refl _) (periodicOrbitsIn.addConst c).symm := by
  rw [← continuationMatrix_comp_snd_eq_one hω hH hHper hJ hJper hJc hL hnd hreg (hH₀ := hH₂)
    (hH₁ := hH₂)]
  ext x y
  obtain ⟨y, rfl⟩ := (periodicOrbitsIn.addConst c).surjective y
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  exact continuationMatrix_apply_eq_of_hamiltonianVectorField_eq hH₂ hH₂ (fun _ ↦ rfl)
    (fun z ↦ ω.hamiltonianVectorField_add_const (H z.2) (e z)) (fun _ ↦ rfl)
    (fun t ↦ ω.hamiltonianVectorField_add_const (H t) (c t)) rfl (periodicOrbitsIn.coe_addConst ..)

/-- **The continuation map from `H` to `H + c(t)` keeps every loop.** On vectors of coefficients of
the orbits, the continuation map `f ↦ f ᵥ* M` of the data `(J_t, 0, H_t + e(s, t))` from `H` to
`H + c(t)` only relabels the orbits by `TauCeti.SymplecticForm.periodicOrbitsIn.addConst`. -/
theorem vecMul_continuationMatrix_add_const [Fintype (ω.periodicOrbitsIn H B)]
    (f : ω.periodicOrbitsIn H B → ZMod 2) :
    f ᵥ* ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z x ↦ H z.2 x + e z) hH₂ hHc B =
      f ∘ (periodicOrbitsIn.addConst c).symm := by
  classical
  rw [continuationMatrix_add_const_eq_submatrix_one e hω hH hHper hJ hJper hJc hL hnd hreg,
    submatrix_vecMul_equiv, vecMul_one, Equiv.refl_symm, Equiv.coe_refl, comp_id]

variable [Fintype (ω.periodicOrbitsIn H B)] [Fintype (ω.periodicOrbitsIn (fun t x ↦ H t x + c t) B)]

/-- The continuation matrix of the data `(J_t, 0, H_t + e(s, t))` from `H` to `H + c(t)` commutes
with the Floer matrices of the two ends. -/
theorem floerMatrix_mul_continuationMatrix_add_const :
    ω.floerMatrix J B hH₂ * ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0)
        (fun z x ↦ H z.2 x + e z) hH₂ hHc B =
      ω.continuationMatrix (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z x ↦ H z.2 x + e z) hH₂ hHc B *
        ω.floerMatrix J B hHc := by
  classical
  rw [continuationMatrix_add_const_eq_submatrix_one e hω hH hHper hJ hJper hJc hL hnd hreg,
    mul_submatrix_one, one_submatrix_mul, ← floerMatrix_submatrix_addConst hH₂ hHc]
  ext x y
  simp

end TauCeti.SymplecticForm
