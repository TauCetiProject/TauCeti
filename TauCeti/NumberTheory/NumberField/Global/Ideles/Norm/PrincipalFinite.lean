/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# The rational multiple of a finite idele of `ℚ` that is a unit

Let `K` be a number field. A finite idele `a` of `ℚ`, read in `𝔸ᶠ[K]`, becomes the image of a
unit of `Ô_ℚ` after multiplication by some rational `c > 0`
(`NumberField.exists_pos_algebraMap_mul_finiteAdeleExtension_eq`). This `c` is the idele norm of
`a` (`TauCeti.GlobalNumberFields.ratCast_eq_coe_ideleNorm_ofFiniteIdele`), so it is unique and can
be computed place by place. The proof uses the product formula for the principal finite idele `c`
(`NumberField.FiniteAdeleRing.unitEmbedding_norm_eq_inv_abs_norm`).

## Main results

* `TauCeti.GlobalNumberFields.ratCast_eq_coe_ideleNorm_ofFiniteIdele`: if `c > 0` is rational and
  `c a` is the image of a unit of `Ô_ℚ`, then `c` is the idele norm of `a`.

## Attribution

Compare the use of `New.finIdeleAbs` in the proof of `New.Variety.isScalarFrame_invHeckeIsogeny` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- **The rational multiple of a finite idele of `ℚ` that is a unit.** Let `a` be a finite idele of
`ℚ` and `c > 0` a rational number. If `c a`, read in `𝔸ᶠ[K]` for a number field `K`, is the image of
a unit of `Ô_ℚ`, then `c` is the idele norm of `a`. -/
theorem ratCast_eq_coe_ideleNorm_ofFiniteIdele {c : ℚ} (hc : 0 < c) {ε : (integralAdeles ℤ ℚ)ˣ}
    {a : (𝔸ᶠ[ℚ])ˣ}
    (h : algebraMap K 𝔸ᶠ[K] c * finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 K) K a = zhatUnitsMap K ε) :
    (c : ℝ) = ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ a) : ℝ≥0) : ℝ) := by
  set u : (𝔸ᶠ[ℚ])ˣ := unitEmbedding (𝓞 ℚ) ℚ (Units.mk0 c hc.ne') * a
  let f : 𝔸ᶠ[ℚ] →+* 𝔸ᶠ[K] := finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 K) K
  -- the image of `u = c a` in `𝔸ᶠ[K]` is that of `ε`, so `u` and `u⁻¹` are integral
  have hu : Units.map (f : 𝔸ᶠ[ℚ] →* 𝔸ᶠ[K]) u = zhatUnitsMap K ε := by
    refine Units.ext ?_
    rw [← h, Units.coe_map]
    simp [u, f]
  have hf : f u = zhatUnitsMap K ε := by rw [← hu, Units.coe_map, MonoidHom.coe_ofClass]
  have hf' : f ↑u⁻¹ = ((zhatUnitsMap K ε⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) := by
    rw [map_inv, ← hu, ← map_inv, Units.coe_map, MonoidHom.coe_ofClass]
  have hmem : u ∈ integralUnits (𝓞 ℚ) ℚ := by
    refine mem_integralUnits_iff_val_mem_and_inv_mem.2
      ⟨finiteAdeleExtension_mem_integralAdeles_iff.1 (?_ : f u ∈ _),
        finiteAdeleExtension_mem_integralAdeles_iff.1 (?_ : f ↑u⁻¹ ∈ _)⟩
    · rw [hf]
      exact zhatUnitsMap_mem_integralAdeles ε
    · rw [hf']
      exact zhatUnitsMap_mem_integralAdeles ε⁻¹
  -- so the idele norm of `u` is `1`, and that of `c` is `c⁻¹` by the product formula
  have hc' : ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 ℚ) ℚ
      (unitEmbedding (𝓞 ℚ) ℚ (Units.mk0 c hc.ne'))) : ℝ≥0) : ℝ) =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
    rw [coe_ideleNorm_ofFiniteIdele, FiniteAdeleRing.unitEmbedding_norm_eq_inv_abs_norm,
      Units.val_mk0, Rat.cast_inv, Rat.cast_abs]
  have h₁ := congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ))
    (ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hmem)
  simp only [u, map_mul, Units.val_mul, NNReal.coe_mul, hc', Units.val_one, NNReal.coe_one] at h₁
  rw [Algebra.norm_self, MonoidHom.id_apply, abs_of_pos (by exact_mod_cast hc)] at h₁
  exact eq_of_inv_mul_eq_one h₁

end TauCeti.GlobalNumberFields
