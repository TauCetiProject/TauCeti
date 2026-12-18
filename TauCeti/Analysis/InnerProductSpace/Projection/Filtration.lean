/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Spectral orthogonality along a filtration

For a symmetric endomorphism preserving an increasing sequence of subspaces,
a lower bound on each successive orthogonal layer propagates orthogonality of
eigenvectors whose real eigenvalues lie below the thresholds.
-/

public section

namespace Submodule

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An eigenvector orthogonal to the smaller submodule but not to the larger one projects
to a nonzero eigenvector in the intervening orthogonal layer. -/
theorem exists_eigenvector_mem_inf_orthogonal {T : Module.End 𝕜 H} {a : H} {c : 𝕜}
    {U M : Submodule 𝕜 H}
    [M.HasOrthogonalProjection] (hUM : U ≤ M) (hT : T.IsSymmetric)
    (hstable : Set.MapsTo T M M) (ha : T a = c • a)
    (hperp : a ∈ Uᗮ) (hhit : a ∉ Mᗮ) :
    ∃ b ∈ M ⊓ Uᗮ, b ≠ 0 ∧ T b = c • b := by
  have hperp' := orthogonal_le hUM (M.sub_starProjection_mem_orthogonal a)
  have hbperp : M.starProjection a ∈ Uᗮ := by
    simpa only [sub_sub_cancel] using sub_mem hperp hperp'
  refine ⟨M.starProjection a, ⟨M.starProjection_apply_mem a, hbperp⟩,
    fun h ↦ hhit (M.starProjection_apply_eq_zero_iff.mp h), ?_⟩
  rw [← hT.starProjection_apply_comm ((Module.End.mem_invtSubmodule T).mpr hstable), ha, map_smul]

/-- For a symmetric endomorphism preserving a filtration `F`, an eigenvector with
real eigenvalue below the threshold at step `s` is orthogonal to every step if
it is orthogonal to `F s` and the successive layer bounds are monotone. -/
theorem mem_orthogonal_of_layer_bound {T : Module.End 𝕜 H} {F : ℕ → Submodule 𝕜 H}
    {a : H} {θ : ℝ} {s : ℕ} {threshold : ℕ → ℝ}
    (hF : Monotone F) (hT : T.IsSymmetric) (hstable : ∀ j, Set.MapsTo T (F j) (F j))
    (hproj : ∀ j, (F (j + 1)).HasOrthogonalProjection) (hmono : Monotone threshold)
    (hlayer : ∀ j b, b ∈ F (j + 1) ⊓ (F j)ᗮ →
      b ≠ 0 → T b = RCLike.ofReal (K := 𝕜) θ • b → threshold j ≤ θ)
    (ha : T a = RCLike.ofReal (K := 𝕜) θ • a) (hθ : θ < threshold s)
    (hperp : a ∈ (F s)ᗮ) (t : ℕ) : a ∈ (F t)ᗮ := by
  induction t with
  | zero => exact orthogonal_le (hF (Nat.zero_le s)) hperp
  | succ j ih =>
    by_cases hj : j + 1 ≤ s
    · exact orthogonal_le (hF hj) hperp
    by_contra hhit
    let _ := hproj j
    obtain ⟨b, hb, hne, heig⟩ := exists_eigenvector_mem_inf_orthogonal
      (hF (Nat.le_succ j)) hT (hstable (j + 1)) ha ih hhit
    have hsj : s ≤ j := by omega
    exact (hθ.trans_le (hmono hsj)).not_ge (hlayer j b hb hne heig)

end Submodule
