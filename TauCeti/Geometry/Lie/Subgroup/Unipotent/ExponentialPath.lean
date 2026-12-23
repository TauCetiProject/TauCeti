/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Units.Nilpotent
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
public import TauCeti.Topology.Algebra.Group.Connected
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Polynomial.UnipotentFlow

/-!
# Unipotent elements of a real algebraic subgroup

Each unipotent element of a real algebraic subgroup of the general linear group
is the time-one value of a continuous unipotent one-parameter subgroup in its
identity component. Thus it lies in a connected unipotent subgroup of that
component.

The exponential of the finite logarithm interpolates the nonnegative
integer powers by a polynomial path. All equations of the subgroup
therefore hold along this path.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), Lemmas 3.1 and 3.3
  and Proposition 3.2, pp. 356–358.
-/

public section

open TauCeti
open Matrix (GeneralLinearGroup)
open Set Polynomial
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : Subgroup (GeneralLinearGroup ι ℝ)} {g : GeneralLinearGroup ι ℝ}

/-- A unipotent element `g` of a real algebraic subgroup `H` is the time-one value
of a continuous unipotent one-parameter subgroup in the identity component of `H`. -/
theorem exists_unipotent_path_of_algebraic
    (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ))) (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) :
    ∃ φ : ContinuousMonoidHom (Multiplicative ℝ) (GeneralLinearGroup ι ℝ),
      φ (Multiplicative.ofAdd 1) = g ∧ (∀ t, IsNilpotent ((φ t).val - 1)) ∧
      φ.toMonoidHom.range ≤ H.ambientConnectedComponentOfOne := by
  obtain ⟨X, hX, hu⟩ := exists_unipotent_exp_path hn
  let φ := expUnitHom X
  let f : ℝ → GeneralLinearGroup ι ℝ := φ ∘ Multiplicative.ofAdd
  have hf : Continuous f := φ.continuous.comp continuous_ofAdd
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ : f 1 = g := by simp [f, φ, hX]
  have heval (t : ℝ) : f t = expUnit (t • X) := by
    simp only [f, φ, Function.comp_apply, expUnitHom_apply]
  have hm (s t : ℝ) : f (s + t) = f s * f t := by
    rw [heval, heval, heval, expUnit_add_smul]
  have hn' (n : ℕ) : f n = g ^ n := by
    rw [heval, expUnit_natCast_smul, hX]
  have hsub : range f ⊆ (H : Set (GeneralLinearGroup ι ℝ)) := by
    rintro _ ⟨t, rfl⟩
    have he : matrixCoordinates (MonoidHom.id (GeneralLinearGroup ι ℝ)) =
        fun a ↦ Function.uncurry a.val := by
      funext a
      rw [matrixCoordinates_def, MonoidHom.id_apply]
    rw [he] at hH
    refine hH.mem_of_unipotent_flow (ρ := fun g ↦ g.val) (u := f)
      (Units.continuous_val.comp hf) ?_ (fun t ↦ by rw [heval]; exact hu t) ?_ t
    · intro a b
      rw [hm, Units.val_mul]
    · apply (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
      rintro _ ⟨n, rfl⟩
      exact Set.mem_preimage.mpr ((hn' n).symm ▸ H.pow_mem hg n)
  have hcc : range f ⊆ (H.ambientConnectedComponentOfOne : Set (GeneralLinearGroup ι ℝ)) := by
    rw [Subgroup.coe_ambientConnectedComponentOfOne]
    exact (isPreconnected_range hf).subset_connectedComponentIn ⟨0, hf₀⟩ hsub
  have hφ (t : Multiplicative ℝ) : IsNilpotent ((φ t).val - 1) := by
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective t
    rw [show φ (Multiplicative.ofAdd s) = expUnit (s • X) by simp only [φ, expUnitHom_apply]]
    exact hu s
  refine ⟨φ, hf₁, hφ, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact hcc ⟨s.toAdd, by simp [f]⟩

/-- A unipotent element of a real algebraic matrix subgroup belongs to
a connected unipotent subgroup of its identity component. -/
theorem exists_connected_unipotent_subgroup_of_algebraic
    (hH : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _))
      (H : Set (GeneralLinearGroup ι ℝ))) (hg : g ∈ H) (hn : IsNilpotent (g.val - 1)) :
    ∃ X : Subgroup (GeneralLinearGroup ι ℝ), g ∈ X ∧ X ≤ H.ambientConnectedComponentOfOne ∧
      ConnectedSpace X ∧ ∀ x ∈ X, IsNilpotent (x.val - 1) := by
  obtain ⟨φ, hφ, hu, hsub⟩ := exists_unipotent_path_of_algebraic hH hg hn
  have : ConnectedSpace (Multiplicative ℝ) :=
    Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd
  refine ⟨φ.toMonoidHom.range, ⟨_, hφ⟩, hsub,
    isConnected_iff_connectedSpace.mp (isConnected_range φ.continuous), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact hu s

end TauCeti
