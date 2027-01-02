/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Absolute
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Norm

/-!
# The local Weil maps preserve the norm

Let `K` be a number field and `v` a finite place of `K`. The Weil group `W_{K_v}` of the completion
and the global Weil group `W_K` both have a norm with values in the positive real numbers. The first
sends Frobenius lifts to the cardinality of the residue field, and the second restricts to the
inverse of the idele norm. This file shows that the local Weil maps `W_{K_v} → W_{L/K}` and
`W_{K_v} → W_K` preserve the norm. So the restriction to `W_{K_v}` of a homomorphism that is defined
by the norm of `W_K`, such as `‖·‖ ^ s` or `log ‖·‖`, is the one defined by the norm of `W_{K_v}`.

## Main results

* `TauCeti.ClassFieldTheory.IsLocalWeilMap.coe_relativeGlobalWeilAbsNorm_apply`: the statement for
  the relative Weil groups.
* `AlgHom.coe_globalWeilAbsNorm_localWeilMap`: the statement for the global Weil group.

## References

* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension NNReal

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

/-- **Local Weil maps to relative Weil groups preserve the norm.** -/
theorem IsLocalWeilMap.coe_relativeGlobalWeilAbsNorm_apply {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {w : HeightOneSpectrum (𝓞 L)} [w.asIdeal.LiesOver v.asIdeal]
    {κ : w.adicCompletion L →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K)}
    {φ : WeilGroup (v.adicCompletion K) →* RelativeGlobalWeilGroup K L} (h : IsLocalWeilMap κ φ)
    (g : WeilGroup (v.adicCompletion K)) :
    ((relativeGlobalWeilAbsNorm K L (φ g) : ℝ≥0) : ℝ) =
      ((weilAbsNorm (v.adicCompletion K) g : ℝˣ) : ℝ) := by
  obtain ⟨x, hx⟩ := surjective_weilArtinMap (v.adicCompletion K)
    (g : TopologicalAbelianization (WeilGroup (v.adicCompletion K)))
  -- Both norms are the inverse of the absolute value of `x`.
  have htransfer : (relativeGlobalWeilExtension K L).transfer (φ g) =
      ideleClassExtension K L (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) := by
    rw [← h.relativeGlobalWeilToIdeleClass_apply hx.symm,
      ideleClassExtension_relativeGlobalWeilToIdeleClass]
  have hglobal : ((relativeGlobalWeilAbsNorm K L (φ g) : ℝ≥0) : ℝ) =
      ‖(x : v.adicCompletion K)‖⁻¹ := by
    simp [relativeGlobalWeilAbsNorm_of_transfer_eq htransfer,
      IdeleClassGroup.ofAdicCompletion_apply, coe_ideleNorm_ofAdicCompletion]
  have hlocal : ((weilAbsNorm (v.adicCompletion K) g : ℝˣ) : ℝ) =
      ((normalizedAbsoluteValue (v.adicCompletion K) (x : v.adicCompletion K) : ℚ≥0) : ℝ)⁻¹ := by
    rw [← weilAbsNormAbelianization_mk, ← hx, coe_weilAbsNormAbelianization_weilArtinMap]
  rw [hglobal, hlocal, ← coe_nnNorm, ← v.normalizedAbsoluteValue_adicCompletion_eq_nnnorm]
  norm_cast

/-- **The local Weil maps `W_{K_v} → W_K` preserve the norm.** -/
@[simp]
theorem _root_.AlgHom.coe_globalWeilAbsNorm_localWeilMap
    (j : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (g : WeilGroup (v.adicCompletion K)) :
    ((globalWeilAbsNorm K (j.localWeilMap g) : ℝ≥0) : ℝ) =
      ((weilAbsNorm (v.adicCompletion K) g : ℝˣ) : ℝ) := by
  -- Any finite Galois extension of `K` in `Kˢ` will do.
  obtain ⟨L⟩ := (inferInstance : Nonempty (FiniteGaloisIntermediateField K (SeparableClosure K)))
  let ι := L.toIntermediateField.val
  obtain ⟨w, _, κ, hκ⟩ := exists_algHom_adicCompletion_eq L v (j.comp ι)
  have h := AlgHom.isLocalWeilMap_globalWeilToRelative_comp_localWeilMap j ι fun x ↦ (hκ x).symm
  rw [← ι.relativeGlobalWeilAbsNorm_globalWeilToRelative]
  exact h.coe_relativeGlobalWeilAbsNorm_apply g

end TauCeti.ClassFieldTheory
