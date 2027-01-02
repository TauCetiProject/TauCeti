/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Basic
public import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.Trajectory
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Smul
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Symplectic.Floer.TimeIndependent.ClosedManifold.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
import TauCeti.Geometry.Symplectic.Hamiltonian.Gradient

/-!
# Small multiples of a Morse function with an adapted field `J₀ X_H`

Let `(M, ω)` be a closed weakly exact symplectic manifold, `J₀` a smooth almost complex structure
tamed by `ω`, and `H : M → ℝ` a Morse function such that `J₀ X_H` is a pseudo-gradient adapted to
`-H`. For small `ε > 0`, the autonomous Hamiltonian `ε H` has the properties used to compare its
Floer trajectories with the Morse trajectories of `-H`: all its Floer trajectories are
time-independent, its contractible one-periodic orbits are nondegenerate, and `J₀ X_{ε H}` is the
multiple `ε J₀ X_H` of a field adapted to the Morse function `-ε H`.

## Main results

* `Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul_and_isAdaptedPseudoGradient`, in
  the namespace `TauCeti.SmoothTwoForm`: these properties hold for all small `ε > 0`.

## References

* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

open Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm 𝓘(ℝ, E) M} {H : M → ℝ}
  {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}

/-- **The hypotheses of the comparison hold for small multiples of a Morse function `H` with adapted
`J₀ X_H`.** Let `H` be a Morse function on a closed weakly exact symplectic manifold, and let
`J₀ X_H` be a pseudo-gradient adapted to `-H`, where `ω` tames `J₀`. For small `ε > 0` the Floer
trajectories of `ε H` are time-independent and its contractible one-periodic orbits are
nondegenerate. Moreover `-ε H` is a Morse function, to which the field `J₀ X_H` is adapted, and
`J₀ X_{ε H} = ε J₀ X_H`.

The adaptedness of `J₀ X_H` is a condition on `H`, which a generic Morse function does not satisfy
for any `J₀`: it forces the Hessian of `H` at every critical point to have determinant `±1` in a
symplectic basis. -/
theorem Tames.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul_and_isAdaptedPseudoGradient
    (hJ : ω.Tames J₀) (hωe : IsWeaklyExact ω.val) (hf : IsMorse 𝓘(ℝ, E) (-H))
    (hX : IsAdaptedPseudoGradient (-H) fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ω.HasTimeIndependentFloerTrajectories (ε • H) J₀ ∧
      (∀ x ∈ contractiblePeriodicSolutions (fun _ ↦ ω.hamiltonianVectorField (ε • H)) 1,
        IsNondegenerateFixedPt 𝓘(ℝ, E)
          (timeDependentFlowOf (fun _ ↦ ω.hamiltonianVectorField (ε • H)) 0 1) (x 0)) ∧
      IsMorse 𝓘(ℝ, E) (-(ε • H)) ∧
      (IsAdaptedPseudoGradient (-(ε • H)) fun x ↦ J₀ x (ω.hamiltonianVectorField H x)) ∧
      ∀ x, J₀ x (ω.hamiltonianVectorField (ε • H) x) =
        ε • J₀ x (ω.hamiltonianVectorField H x) := by
  have hH : IsMorse 𝓘(ℝ, E) H := isMorse_neg_iff.1 hf
  obtain ⟨ε₁, hε₁, hti⟩ :=
    hJ.exists_pos_forall_hasTimeIndependentFloerTrajectories_smul hωe hH.contMDiff
  obtain ⟨ε₂, hε₂, hnd⟩ :=
    hJ.isNondegenerate.exists_pos_forall_isNondegenerateFixedPt_timeDependentFlowOf_smul hH
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle ↦ ⟨hti ε hε (hεle.trans (min_le_left _ _)),
    fun x hx ↦ hnd ε hε (hεle.trans (min_le_right _ _)) x
      (contractiblePeriodicSolutions_subset hx), ?_, ?_,
    congrFun (apply_hamiltonianVectorField_const_smul ε)⟩⟩
  · rw [← smul_neg]
    exact hf.const_smul hε.ne'
  · rw [← smul_neg]
    exact hX.smul hε

end TauCeti.SmoothTwoForm
