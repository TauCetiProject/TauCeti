/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Matrix.Flow
import TauCeti.Analysis.Polynomial.UnipotentFlow
import TauCeti.Geometry.Lie.Subgroup.Unipotent.Logarithm
import Mathlib.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Polynomial paths in a connected unipotent subgroup

Near the identity the exponential gives polynomial paths in the subgroup.
The endpoints of products of such paths form a submonoid. Connectedness
makes this submonoid the entire group.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §5, pp. 359–362.
-/

public section

open TauCeti TauCeti.Polynomial
open Filter Set Topology MvPolynomial Polynomial
open scoped Matrix.Norms.Operator

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Subgroup (Matrix.GeneralLinearGroup ι ℝ)}

/-- In a connected closed unipotent group, every element is the endpoint
of a polynomial path in the group that starts at the identity. -/
theorem exists_polynomial_path_of_isClosed_unipotent
    (K : Subgroup (Matrix.GeneralLinearGroup ι ℝ)) [ConnectedSpace K]
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) (u : K) :
    ∃ (f : ℝ → K) (d : ℕ), Continuous f ∧ f 0 = 1 ∧ f 1 = u ∧
      IsPolynomialPath d (fun t ↦ matrixCoordinates K.subtype (f t)) := by
  let S : Submonoid K := {
    carrier := {a | ∃ (f : ℝ → K) (d : ℕ), Continuous f ∧ f 0 = 1 ∧ f 1 = a ∧
      IsPolynomialPath d (fun t ↦ matrixCoordinates K.subtype (f t))}
    one_mem' := ⟨fun _ ↦ 1, 0, continuous_const, rfl, rfl, IsPolynomialPath.const _⟩
    mul_mem' := by
      rintro _ _ ⟨f, d, hf, hf₀, hf₁, hp⟩ ⟨g, e, hg, hg₀, hg₁, hq⟩
      simp only [TauCeti.matrixCoordinates_def] at hp hq ⊢
      exact ⟨fun t ↦ f t * g t, d + e, hf.mul hg, by simp only [hf₀, hg₀, one_mul],
        by simp only [hf₁, hg₁], IsPolynomialPath.matrix_mul
          (M := fun t ↦ (f t).val.val) (N := fun t ↦ (g t).val.val) hp hq⟩ }
  -- The carrier of S is the set of endpoints of polynomial paths from the identity.
  suffices S = ⊤ from show u ∈ S by rw [this]; exact Submonoid.mem_top _
  apply Submonoid.eq_top_of_mem_nhds_one
  filter_upwards [K.eventually_exists_expUnit_of_isClosed hK] with a ha
  obtain ⟨X, hx, he⟩ := ha
  let f : ℝ → K := fun t ↦ ⟨TauCeti.expUnit (t • X), Subgroup.mem_linearLieAlgebra_iff.mp hx t⟩
  have hf : Continuous f :=
    (TauCeti.continuous_expUnit.comp (continuous_id.smul continuous_const)).subtype_mk _
  have hf₀ : f 0 = 1 := by
    apply Subtype.ext
    simp only [f, OneMemClass.coe_one]
    rw [zero_smul, TauCeti.expUnit_zero]
  have hf₁ : f 1 = a := by
    apply Subtype.ext
    simp only [f]
    rw [one_smul, he]
  have hm (s t : ℝ) : f (s + t) = f s * f t := by
    apply Subtype.ext
    simp only [f, Subgroup.coe_mul]
    exact expUnit_add_smul X s t
  exact ⟨f, _, hf, hf₀, hf₁, isPolynomialPath_matrixCoordinates_of_unipotent_flow (ρ := K.subtype)
    (continuous_subtypeVal.comp hf) hm (fun t ↦ hn _ (f t).property)⟩

/-- An algebraic set containing a neighborhood of the identity in a
connected closed unipotent subgroup contains the entire subgroup. -/
theorem _root_.TauCeti.IsAlgebraicSet.subset_of_eventually_mem_unipotent [ConnectedSpace K]
    (hK : IsClosed (K : Set (Matrix.GeneralLinearGroup ι ℝ)))
    (hn : ∀ u ∈ K, IsNilpotent (u.val - 1)) {S : Set (Matrix.GeneralLinearGroup ι ℝ)}
    (hS : IsAlgebraicSet (matrixCoordinates (MonoidHom.id _)) S)
    (hs : ∀ᶠ u : K in 𝓝 1, u.val ∈ S) : (K : Set (Matrix.GeneralLinearGroup ι ℝ)) ⊆ S := by
  intro u hu
  obtain ⟨f, _, hf, hf₀, hf₁, hp⟩ :=
    K.exists_polynomial_path_of_isClosed_unipotent hK hn ⟨u, hu⟩
  have ht : Tendsto f (𝓝 0) (𝓝 1) := hf₀ ▸ hf.continuousAt
  have he : (f 1).val ∈ S := by
    refine hS.mem_of_polynomial_path (f := fun t ↦ (f t).val) ?_ ?_ 1
    · intro i
      obtain ⟨p, -, he⟩ := hp.exists_polynomial i
      refine ⟨p, ?_⟩
      simpa only [TauCeti.matrixCoordinates_def, Subgroup.subtype_apply, MonoidHom.id_apply]
        using he
    · exact infinite_of_mem_nhds (0 : ℝ) (ht.eventually hs)
  rwa [hf₁] at he

end Subgroup
