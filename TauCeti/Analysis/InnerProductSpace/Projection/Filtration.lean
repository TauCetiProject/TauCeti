/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Analysis.InnerProductSpace.Semisimple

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

private theorem eigenvector_in_layer {T : Module.End 𝕜 H} {a : H} {c : 𝕜} {U M : Submodule 𝕜 H}
    [M.HasOrthogonalProjection] (hUM : U ≤ M) (hT : T.IsSymmetric)
    (hstable : Set.MapsTo T M M) (ha : T a = c • a)
    (hperp : a ∈ Uᗮ) (hhit : a ∉ Mᗮ) :
    ∃ b ∈ M ⊓ Uᗮ, b ≠ 0 ∧ T b = c • b := by
  obtain ⟨b, hb, d, hd, hab⟩ := M.exists_add_mem_mem_orthogonal a
  have hdperp : d ∈ Uᗮ := orthogonal_le hUM hd
  have hbperp : b ∈ Uᗮ := by
    rw [hab, add_mem_cancel_right hdperp] at hperp
    exact hperp
  have hbne : b ≠ 0 := by
    intro hzero
    apply hhit
    simpa only [hab, hzero, zero_add] using hd
  have hdT : T d ∈ Mᗮ := hT.orthogonalComplement_mem_invtSubmodule hstable hd
  have hmem : T b - c • b ∈ M := sub_mem (hstable hb) (smul_mem M _ hb)
  have hsub : T b - c • b = c • d - T d := by
    rw [hab, map_add, smul_add] at ha
    calc
      _ = (T b + T d) - c • b - T d := by abel
      _ = _ := by rw [ha]; abel
  have hsubperp : T b - c • b ∈ Mᗮ := by
    rw [hsub]
    exact sub_mem (smul_mem _ _ hd) hdT
  exact ⟨b, ⟨hb, hbperp⟩, hbne, sub_eq_zero.mp
    (inner_self_eq_zero.mp (hsubperp _ hmem))⟩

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
    obtain ⟨b, hb, hne, heig⟩ := eigenvector_in_layer
      (hF (Nat.le_succ j)) hT (hstable (j + 1)) ha ih hhit
    have hsj : s ≤ j := by omega
    exact (hθ.trans_le (hmono hsj)).not_ge (hlayer j b hb hne heig)

end Submodule
