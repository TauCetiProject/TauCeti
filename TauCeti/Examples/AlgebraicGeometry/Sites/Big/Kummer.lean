/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Kummer

/-!
# Examples: the Kummer sequence for `n = 1`

For `n = 1` the Kummer sequence `0 → μ_n → 𝔾_m → 𝔾_m → 0` of a scheme `S`
(`AlgebraicGeometry.Scheme.kummerSequence`) reads `0 → 0 → 𝔾_m = 𝔾_m → 0`: the sheaf `μ_1` of
first roots of unity is zero (`isZero_kummerSequence_one_X₁`) and the first power map is the
identity (`kummerSequence_one_g`). So for `n = 1` the sequence is short exact for every topology
(`kummerSequence_one_shortExact`), with no invertibility or fppf hypothesis.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry.KummerSequenceExamples

universe u

variable (S : Scheme.{u})

/-- The first power map of `𝔾_m` is the identity. -/
theorem powHom_one : Scheme.powHom S 1 = 𝟙 (Scheme.Gm S) := by
  ext T u
  exact (Scheme.powHom_app_apply S 1 T.unop u).trans (congrArg Additive.ofMul (pow_one _))

/-- The sheaf `μ_1` of first roots of unity is zero: its only section is `1`. -/
theorem isZero_mu_one : IsZero (Scheme.mu S 1) := by
  rw [IsZero.iff_id_eq_zero]
  ext T u
  exact Subsingleton.elim (α := Additive (rootsOfUnity 1 Γ(T.unop.left, ⊤))) _ _

variable (J : GrothendieckTopology Scheme.{u})
  [(𝟭 (Over S)).IsContinuous (J.over S) (Scheme.fpqcTopology.over S)]

/-- **For `n = 1` the Kummer sequence starts with `0`**: its first term `μ_1` is zero. -/
theorem isZero_kummerSequence_one_X₁ : IsZero (Scheme.kummerSequence S J 1).X₁ := by
  rw [IsZero.iff_id_eq_zero]
  ext T u
  exact Subsingleton.elim (α := Additive (rootsOfUnity 1 Γ(T.unop.left, ⊤))) _ _

/-- **For `n = 1` the Kummer sequence reads `𝔾_m = 𝔾_m`**: its second map is the identity. -/
theorem kummerSequence_one_g : (Scheme.kummerSequence S J 1).g = 𝟙 _ := by
  rw [Scheme.kummerSequence_g, powHom_one]
  exact CategoryTheory.Functor.map_id _ _

/-- **For `n = 1` the Kummer sequence is short exact on every site**, with no hypothesis on the
topology: it is `0 → 0 → 𝔾_m = 𝔾_m → 0`. -/
theorem kummerSequence_one_shortExact : (Scheme.kummerSequence S J 1).ShortExact := by
  have h₁ := isZero_kummerSequence_one_X₁ S J
  have hg : IsIso (Scheme.kummerSequence S J 1).g := by
    rw [kummerSequence_one_g]
    exact IsIso.id _
  have : Sheaf.IsLocallySurjective (Scheme.kummerSequence S J 1).g := inferInstance
  refine ShortComplex.shortExact_of_isLocallySurjective
    (KernelFork.IsLimit.ofι _ _ (fun _ _ ↦ 0) (fun k hk ↦ ?_) (fun _ _ _ _ ↦ h₁.eq_of_tgt _ _))
  rw [zero_comp]
  exact ((cancel_mono (Scheme.kummerSequence S J 1).g).1 (hk.trans zero_comp.symm)).symm

end TauCeti.AlgebraicGeometry.KummerSequenceExamples
