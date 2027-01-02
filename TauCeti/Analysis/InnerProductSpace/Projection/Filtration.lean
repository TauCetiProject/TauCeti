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

Let a symmetric endomorphism preserve every step of an increasing sequence of subspaces. If an
eigenvalue does not occur in the successive orthogonal layers from step `s` on, then an eigenvector
for it that is orthogonal to step `s` is orthogonal to every step.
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

/-- Let a symmetric endomorphism preserve a filtration `F`, and let `c` be a scalar that is not an
eigenvalue on any layer `F (j + 1) ⊓ (F j)ᗮ` with `s ≤ j`. Then a `c`-eigenvector orthogonal to
`F s` is orthogonal to every step. -/
theorem mem_orthogonal_of_layer_eigenvector_eq_zero {T : Module.End 𝕜 H} {F : ℕ → Submodule 𝕜 H}
    {a : H} {c : 𝕜} {s : ℕ}
    (hF : Monotone F) (hT : T.IsSymmetric) (hstable : ∀ j, Set.MapsTo T (F j) (F j))
    (hproj : ∀ j, (F (j + 1)).HasOrthogonalProjection)
    (hlayer : ∀ j ≥ s, ∀ b ∈ F (j + 1) ⊓ (F j)ᗮ, T b = c • b → b = 0)
    (ha : T a = c • a) (hperp : a ∈ (F s)ᗮ) (t : ℕ) : a ∈ (F t)ᗮ := by
  rcases le_total t s with hts | hst
  · exact orthogonal_le (hF hts) hperp
  induction t, hst using Nat.le_induction with
  | base => exact hperp
  | succ j hsj ih =>
    by_contra hhit
    let _ := hproj j
    obtain ⟨b, hb, hne, heig⟩ := exists_eigenvector_mem_inf_orthogonal
      (hF (Nat.le_succ j)) hT (hstable (j + 1)) ha ih hhit
    exact hne (hlayer j hsj b hb heig)

end Submodule
