/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.RegularEval

/-!
# Rescaling holomorphic germs at zero

Dilation by a complex unit preserves the holomorphic subring of the meromorphic germ field.
The resulting automorphism of the holomorphic stalk agrees with meromorphic rescaling after
passing to the fraction field.
-/

public noncomputable section

open Filter
open scoped Manifold Topology

namespace TauCeti.holomorphicStructureSheaf

/-- Dilation of a meromorphic germ is holomorphic exactly when the original germ is. -/
@[simp↓] -- Apply before `RingHom.mem_range` expands the membership.
theorem rescale_mem_range_toMeromorphicGerms_iff (q : ℂˣ) (φ : meromorphicGerms ℂ 0) :
    meromorphicGerms.rescale q φ ∈ (toMeromorphicGerms 0).range ↔
      φ ∈ (toMeromorphicGerms 0).range := by
  simp only [mem_range_toMeromorphicGerms_iff_order_nonneg, meromorphicGerms.order_rescale]

/-- The ring equivalence induced by dilation on the holomorphic stalk at zero. -/
private def rescaleRingEquiv (q : ℂˣ) :
    (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ) ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ) :=
  let e := rangeToMeromorphicGermsEquiv 0
  let s := (toMeromorphicGerms 0).range
  let r := (meromorphicGerms.rescale q).toRingEquiv.restrict s s fun φ ↦
    (rescale_mem_range_toMeromorphicGerms_iff q φ).symm
  e.trans (r.trans e.symm)

private theorem toMeromorphicGerms_rescaleRingEquiv (q : ℂˣ)
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)) :
    toMeromorphicGerms 0 (rescaleRingEquiv q s) =
      meromorphicGerms.rescale q (toMeromorphicGerms 0 s) := by
  simp [rescaleRingEquiv]

/-- The action of complex units on the holomorphic stalk at zero by pullback along `z ↦ q * z`. -/
def rescale : ℂˣ →*
    ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ) ≃ₐ[ℂ]
      (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)) where
  toFun q := AlgEquiv.ofCommutes (rescaleRingEquiv q) fun c ↦ by
    exact toMeromorphicGerms_injective 0 (by
      rw [toMeromorphicGerms_rescaleRingEquiv, toMeromorphicGerms_algebraMap, AlgEquiv.commutes])
  map_one' := AlgEquiv.ext fun s ↦ toMeromorphicGerms_injective 0 (by
    simp only [AlgEquiv.ofCommutes_apply, toMeromorphicGerms_rescaleRingEquiv, map_one,
      AlgEquiv.one_apply])
  map_mul' q r := AlgEquiv.ext fun s ↦ toMeromorphicGerms_injective 0 (by
    simp only [AlgEquiv.mul_apply, AlgEquiv.ofCommutes_apply, toMeromorphicGerms_rescaleRingEquiv,
      map_mul])

/-- Restriction to the punctured germ commutes with rescaling. -/
@[simp]
theorem toMeromorphicGerms_rescale (q : ℂˣ)
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)) :
    toMeromorphicGerms 0 (rescale q s) = meromorphicGerms.rescale q (toMeromorphicGerms 0 s) :=
  toMeromorphicGerms_rescaleRingEquiv q s

/-- On a punctured neighbourhood of zero, a representative of a rescaled holomorphic germ is
obtained by precomposing a representative of the original germ with dilation. -/
theorem toFilterGerm_nhdsNE_rescale (q : ℂˣ)
    {s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)} {f : ℂ → ℂ}
    (hs : toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝[≠] 0) nhdsWithin_le_nhds s = f) :
    toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝[≠] 0) nhdsWithin_le_nhds (rescale q s) =
      (f ∘ fun z : ℂ ↦ (q : ℂ) * z : ℂ → ℂ) := by
  rw [← coe_toMeromorphicGerms]
  simp only [toMeromorphicGerms_rescale, meromorphicGerms.coe_rescale, coe_toMeromorphicGerms,
    hs, Germ.coe_compTendsto]

/-- On the ordinary neighbourhood filter at zero, rescaling a holomorphic germ is composition
with dilation. -/
theorem toFilterGerm_nhds_rescale (q : ℂˣ)
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)) :
    toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl (rescale q s) =
      (toFilterGerm 𝓘(ℂ) ℂ 0 (𝓝 0) le_rfl s).compTendsto (fun z : ℂ ↦ (q : ℂ) * z)
        ((continuous_const_mul (q : ℂ)).tendsto' 0 0 (mul_zero _)) := by
  obtain ⟨f, hf, hfs⟩ := exists_toFilterGerm_eq_analyticAt 0 s
  obtain ⟨g, hg, hgs⟩ := exists_toFilterGerm_eq_analyticAt 0 (rescale q s)
  have hc : ContinuousAt (f ∘ fun z : ℂ ↦ (q : ℂ) * z) 0 :=
    hf.continuousAt.comp_of_eq (continuous_const_mul (q : ℂ)).continuousAt (mul_zero _)
  rw [hfs, hgs, Germ.coe_compTendsto, Germ.coe_eq]
  apply (hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hc).1
  exact Germ.coe_eq.mp ((hgs _ nhdsWithin_le_nhds).symm.trans
    (toFilterGerm_nhdsNE_rescale q (hfs _ nhdsWithin_le_nhds)))

/-- Rescaling a holomorphic germ preserves its value at zero. -/
@[simp]
theorem eval_rescale (q : ℂˣ)
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)) :
    eval 𝓘(ℂ) ℂ 0 (rescale q s) = eval 𝓘(ℂ) ℂ 0 s := by
  obtain ⟨f, -, hfs⟩ := exists_toFilterGerm_eq_analyticAt 0 s
  have h := toFilterGerm_nhds_rescale q s
  rw [hfs, Germ.coe_compTendsto] at h
  rw [eval_eq_of_toFilterGerm_eq h, eval_eq_of_toFilterGerm_eq (hfs _ le_rfl),
    Function.comp_apply, mul_zero]

end TauCeti.holomorphicStructureSheaf
