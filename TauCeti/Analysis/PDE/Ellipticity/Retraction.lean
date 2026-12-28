/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.Normed.Module.FiniteDimension.ConvexRetraction

/-!
# Making a coefficient field elliptic everywhere

Estimates for elliptic operators on the whole space ask for a coefficient field `A` that is
elliptic and bounded everywhere, while the coefficients of a boundary value problem on `Ω` are only
elliptic and bounded on `Ω`, often only almost everywhere. The endomorphisms `M` of a
finite-dimensional real inner product space with `‖M‖ ≤ Λ` and `λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for all `ξ` form
a closed convex set, so there is a Lipschitz retraction `P` onto it
(`TauCeti.PDE.exists_forall_lipschitzWith_retraction_elliptic`). The field `P ∘ A` is elliptic with
constant `λ` and bounded by `Λ` everywhere, and equals `A` at every point where `A` already is.

Unlike a blend of `A` with a multiple of the identity by a cutoff function, this needs no
neighbourhood of `Ω` on which `A` is elliptic. Any regularity of `A` that survives composition with
a Lipschitz map is kept, in particular bounded and vanishing mean oscillation
(`TauCeti.MemVMO.comp_lipschitz`, `LipschitzWith.vmoModulus_comp_le`), with constants depending
only on the space, since the Lipschitz constant of `P` depends on neither `λ` nor `Λ`.
-/

public section

open scoped InnerProductSpace NNReal

namespace TauCeti

namespace PDE

/-- **Lipschitz retraction onto the elliptic endomorphisms.** On a finite-dimensional real inner
product space `V` there is a constant `L`, depending only on `V`, such that for all `0 ≤ λ ≤ Λ` some
`L`-Lipschitz self-map `P` of the endomorphisms of `V` takes only values `M` with `‖M‖ ≤ Λ` and
`λ ‖ξ‖² ≤ ⟪M ξ, ξ⟫` for all `ξ`, and fixes every such `M`. -/
theorem exists_forall_lipschitzWith_retraction_elliptic (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ L : ℝ≥0, ∀ {lam Λ : ℝ}, 0 ≤ lam → lam ≤ Λ →
      ∃ P : (V →L[ℝ] V) → V →L[ℝ] V, LipschitzWith L P ∧ (∀ M, ‖P M‖ ≤ Λ) ∧
        (∀ M ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪P M ξ, ξ⟫_ℝ) ∧
        ∀ M, ‖M‖ ≤ Λ → (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ) → P M = M := by
  obtain ⟨L, hL⟩ := exists_forall_lipschitzWith_retraction_of_convex (V →L[ℝ] V)
  refine ⟨L, fun {lam Λ} hlam hle => ?_⟩
  set S : Set (V →L[ℝ] V) := {M | ‖M‖ ≤ Λ} ∩ ⋂ ξ, {M | lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ}
  have hmem (M : V →L[ℝ] V) : M ∈ S ↔ ‖M‖ ≤ Λ ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪M ξ, ξ⟫_ℝ := by
    simp [S]
  have hne : S.Nonempty := by
    refine ⟨lam • ContinuousLinearMap.id ℝ V, (hmem _).2 ⟨?_, fun ξ => ?_⟩⟩
    · rw [norm_smul, Real.norm_of_nonneg hlam]
      exact (mul_le_of_le_one_right hlam ContinuousLinearMap.norm_id_le).trans hle
    · simp [real_inner_smul_left]
  have hclosed : IsClosed S :=
    (isClosed_le continuous_norm continuous_const).inter <| isClosed_iInter fun ξ =>
      isClosed_le continuous_const
        ((continuous_id.clm_apply continuous_const).inner continuous_const)
  have hconv : Convex ℝ S := by
    refine Convex.inter (by simpa using (convexOn_univ_norm (E := V →L[ℝ] V)).convex_le Λ)
      (convex_iInter fun ξ => ?_)
    exact convex_halfSpace_ge (f := fun M : V →L[ℝ] V => ⟪M ξ, ξ⟫_ℝ)
      ⟨fun M N => by simp [inner_add_left], fun c M => by simp [real_inner_smul_left]⟩ _
  obtain ⟨P, hP, hPS, hPeq⟩ := hL hne hclosed hconv
  exact ⟨P, hP, fun M => ((hmem _).1 (hPS M)).1, fun M => ((hmem _).1 (hPS M)).2,
    fun M hM hMell => hPeq M ((hmem M).2 ⟨hM, hMell⟩)⟩

end PDE

end TauCeti
