/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.ZhatUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# The rational multiple of a finite idele of `ℚ` that is a unit

Let `K` be a number field. The finite idele of `K` with components `x ∈ Kˣ` at all finite places
has idele norm `|N_{K/ℚ}(x)|⁻¹`, by the product formula
(`TauCeti.GlobalNumberFields.coe_ideleNorm_ofFiniteIdele_unitEmbedding`).

A finite idele `a` of `ℚ`, read in `𝔸ᶠ[K]`, becomes the image of a unit of `Ô_ℚ` after
multiplication by some rational `c > 0`
(`NumberField.exists_pos_algebraMap_mul_finiteAdeleExtension_eq`). This `c` is the idele norm of
`a` (`TauCeti.GlobalNumberFields.cast_eq_coe_ideleNorm_ofFiniteIdele`), so it is unique and can be
computed place by place.

## Main results

* `TauCeti.GlobalNumberFields.coe_ideleNorm_ofFiniteIdele_unitEmbedding`: the idele norm of a
  principal finite idele.
* `TauCeti.GlobalNumberFields.cast_eq_coe_ideleNorm_ofFiniteIdele`: if `c > 0` is rational and `c a`
  is the image of a unit of `Ô_ℚ`, then `c` is the idele norm of `a`.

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

/-- **The idele norm of a principal finite idele**: the finite idele with components `x ∈ Kˣ` has
idele norm `|N_{K/ℚ}(x)|⁻¹`, by the product formula. -/
theorem coe_ideleNorm_ofFiniteIdele_unitEmbedding (x : Kˣ) :
    ((ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K (unitEmbedding (𝓞 K) K x)) : ℝ≥0) : ℝ) =
      |(Algebra.norm ℚ (x : K) : ℝ)|⁻¹ := by
  have h := coe_ideleNorm_eq_mixedEmbedding_norm_mul (IdeleGroup.unitEmbedding (𝓞 K) K x)
  have h₁ : InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((IdeleGroup.unitEmbedding (𝓞 K) K x : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 =
        mixedEmbedding K (x : K) :=
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp (x := (x : K))).symm
  rw [ideleNorm_unitEmbedding, h₁, mixedEmbedding.norm_eq_norm, Units.val_one, NNReal.coe_one]
    at h
  rw [coe_ideleNorm]
  simp only [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, Units.val_one, map_one,
    Finset.prod_const_one, one_mul, HeightOneSpectrum.ideleFiniteCoord_ofFiniteIdele_unitEmbedding]
  simp only [HeightOneSpectrum.ideleFiniteCoord_unitEmbedding] at h
  exact eq_inv_of_mul_eq_one_right (by exact_mod_cast h.symm)

/-- **The rational multiple of a finite idele of `ℚ` that is a unit.** Let `a` be a finite idele of
`ℚ` and `c > 0` a rational number. If `c a`, read in `𝔸ᶠ[K]` for a number field `K`, is the image of
a unit of `Ô_ℚ`, then `c` is the idele norm of `a`. -/
theorem cast_eq_coe_ideleNorm_ofFiniteIdele {c : ℚ} (hc : 0 < c) {ε : (integralAdeles ℤ ℚ)ˣ}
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
  -- so the idele norm of `u` is `1`, and that of `c` is `c⁻¹`
  have h₁ := congrArg (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ))
    (ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hmem)
  simp only [u, map_mul, Units.val_mul, NNReal.coe_mul,
    coe_ideleNorm_ofFiniteIdele_unitEmbedding, Units.val_mk0, Units.val_one, NNReal.coe_one] at h₁
  rw [Algebra.norm_self, MonoidHom.id_apply, abs_of_pos (by exact_mod_cast hc)] at h₁
  exact eq_of_inv_mul_eq_one h₁

end TauCeti.GlobalNumberFields
