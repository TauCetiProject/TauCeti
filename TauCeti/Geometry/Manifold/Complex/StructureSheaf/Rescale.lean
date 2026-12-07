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

open scoped Manifold

namespace TauCeti.holomorphicStructureSheaf

/-- Dilation of a meromorphic germ is holomorphic exactly when the original germ is. -/
theorem rescale_mem_range_toMeromorphicGerms_iff (q : ℂˣ) (φ : meromorphicGerms ℂ 0) :
    meromorphicGerms.rescale q φ ∈ (toMeromorphicGerms 0).range ↔
      φ ∈ (toMeromorphicGerms 0).range := by
  have hregular (ψ : meromorphicGerms ℂ 0) :
      ψ ∈ (toMeromorphicGerms 0).range ↔ 0 ≤ meromorphicGerms.order ψ := by
    obtain ⟨f, hf, rfl⟩ := meromorphicGerms.exists_mk ψ
    rw [meromorphicGerms.order_mk, ← exists_toMeromorphicGerms_eq_iff hf, RingHom.mem_range]
    exact exists_congr fun _ ↦ Subtype.ext_iff.trans (by rw [meromorphicGerms.coe_mk])
  rw [hregular, hregular, meromorphicGerms.order_rescale]

/-- Pullback by `z ↦ q * z` on the holomorphic stalk at zero. -/
def rescale (q : ℂˣ) :
    (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ) ≃+*
      (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ) :=
  let e := rangeToMeromorphicGermsEquiv 0
  let s := (toMeromorphicGerms 0).range
  let r := (meromorphicGerms.rescale q).toRingEquiv.restrict s s fun φ ↦
    (rescale_mem_range_toMeromorphicGerms_iff q φ).symm
  e.trans (r.trans e.symm)

/-- Restriction to the punctured germ commutes with rescaling. -/
@[simp]
theorem toMeromorphicGerms_rescale (q : ℂˣ)
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk (0 : ℂ)) :
    toMeromorphicGerms 0 (rescale q s) = meromorphicGerms.rescale q (toMeromorphicGerms 0 s) := by
  simp [rescale]

end TauCeti.holomorphicStructureSheaf
