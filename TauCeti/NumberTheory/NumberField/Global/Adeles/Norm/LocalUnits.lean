/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# The norm of a finite idele concentrated at one place

Let `L / K` be an extension of number fields, `w` a finite place of `L` and `π` a unit of `L_w`.
The finite idele `x_w` of `L` with component `π` at `w` and `1` elsewhere
(`IsDedekindDomain.FiniteAdeleRing.unitsOfAdicCompletion`) has norm
`N_{L/K}(x_w)` (`TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion`) concentrated at the place
`u` of `K` below `w`, where its component is the local norm `N_{L_w/K_u}(π)`.

## Main definitions

* `TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion`: the norm `N_{L/K}(x_w)`.

## Main results

* `TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_apply_under`: the component at the place
  below `w` is `N_{L_w/K_u}(π)`.
* `TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_apply_of_ne`: the component at every other
  place is `1`.
* `TauCeti.GlobalNumberFields.unitsMap_finiteAdeleNorm_unitsOfAdicCompletion_mem_range`: the norm
  of a finite idele concentrated at a place is concentrated at the place below.
* `TauCeti.GlobalNumberFields.normUnitsOfAdicCompletion_mem_integralAdeles`: for integral `π`,
  `N_{L/K}(x_w)` is integral.
* `TauCeti.GlobalNumberFields.valued_finiteAdeleExtension_normUnitsOfAdicCompletion_le`: for
  integral `π`, the component at `w` of `N_{L/K}(x_w)`, read in `𝔸_{L,f}`, has valuation at most
  that of `π`, because `π` divides `N_{L_w/K_u}(π)`.

## Attribution

Adapted from `New.Variety.uniformizerNorm` in `src/Lib/Shimura/HeckeTower/HeckeData.lean` of the
Riemann Hypothesis project of the Lean community
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit `bc0e48a9c6`),
which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing AdicCompletionExtension

namespace TauCeti.GlobalNumberFields

variable (K : Type*) {L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- The norm `N_{L/K}(x_w)` of the finite idele `x_w` of `L` with component `π` at the finite
place `w` and `1` elsewhere. -/
def normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 L)) (π : (w.adicCompletion L)ˣ) :
    (𝔸ᶠ[K])ˣ :=
  Units.map (finiteAdeleNorm K L) (unitsOfAdicCompletion L w π)

variable {K}

/-- The underlying finite adele of `N_{L/K}(x_w)` is the finite adele norm of `x_w`. -/
@[simp]
theorem coe_normUnitsOfAdicCompletion (w : HeightOneSpectrum (𝓞 L))
    (π : (w.adicCompletion L)ˣ) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) =
      finiteAdeleNorm K L (ofAdicCompletion L w (π : w.adicCompletion L)) := by
  rw [normUnitsOfAdicCompletion, Units.coe_map, coe_unitsOfAdicCompletion_apply]

/-- `N_{L/K}(x_w)` is multiplicative in the component `π` of `x_w` at `w`. -/
theorem normUnitsOfAdicCompletion_mul (w : HeightOneSpectrum (𝓞 L))
    (π π' : (w.adicCompletion L)ˣ) :
    normUnitsOfAdicCompletion K w (π * π') =
      normUnitsOfAdicCompletion K w π * normUnitsOfAdicCompletion K w π' := by
  simp only [normUnitsOfAdicCompletion, map_mul]

/-- The component of `N_{L/K}(x_w)` at the place `u` of `K` below `w` is the local norm
`N_{L_w/K_u}(π)`. -/
theorem normUnitsOfAdicCompletion_apply_under (w : HeightOneSpectrum (𝓞 L))
    (π : (w.adicCompletion L)ˣ) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) (w.under (𝓞 K)) =
      Algebra.norm ((w.under (𝓞 K)).adicCompletion K) (π : w.adicCompletion L) := by
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply,
    finprod_eq_single _ ⟨w, inferInstance⟩ fun w' hw' ↦ by
      rw [ofAdicCompletion_apply_of_ne L (fun h ↦ hw' (Subtype.ext h)), map_one],
    ofAdicCompletion_apply_self]

/-- The component of `N_{L/K}(x_w)` at a place `u` of `K` other than the place below `w` is
`1`. -/
theorem normUnitsOfAdicCompletion_apply_of_ne {w : HeightOneSpectrum (𝓞 L)}
    {u : HeightOneSpectrum (𝓞 K)} (hu : u ≠ w.under (𝓞 K)) (π : (w.adicCompletion L)ˣ) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) u = 1 := by
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply]
  refine finprod_eq_one_of_forall_eq_one fun w' ↦ ?_
  -- no place above `u` is `w`, since `w` lies over the place below it
  have hw' : w'.val ≠ w := fun h ↦
    hu (HeightOneSpectrum.under_eq_iff_liesOver.2 (h ▸ w'.property)).symm
  rw [ofAdicCompletion_apply_of_ne L hw', map_one]

/-- The norm of a finite idele of `L` concentrated at the place `u` is concentrated at the place of
`K` below `u`. -/
theorem unitsMap_finiteAdeleNorm_unitsOfAdicCompletion_mem_range (u : HeightOneSpectrum (𝓞 L))
    (x : (u.adicCompletion L)ˣ) :
    Units.map (finiteAdeleNorm K L) (unitsOfAdicCompletion L u x) ∈
      (unitsOfAdicCompletion K (u.under (𝓞 K))).range :=
  mem_range_unitsOfAdicCompletion_iff.2 fun w hw ↦ Units.ext <| by
    rw [coe_unitsProj_apply, Units.val_one]
    exact normUnitsOfAdicCompletion_apply_of_ne hw x

/-- For integral `π`, the norm `N_{L/K}(x_w)` is integral. -/
theorem normUnitsOfAdicCompletion_mem_integralAdeles {w : HeightOneSpectrum (𝓞 L)}
    {π : (w.adicCompletion L)ˣ} (hπ : (π : w.adicCompletion L) ∈ w.adicCompletionIntegers L) :
    (normUnitsOfAdicCompletion K w π : 𝔸ᶠ[K]) ∈ integralAdeles (𝓞 K) K := by
  rw [mem_integralAdeles]
  intro u
  rw [coe_normUnitsOfAdicCompletion, finiteAdeleNorm_apply]
  refine finprod_norm_mem_adicCompletionIntegers K L _ u fun w' _ ↦ ?_
  rcases eq_or_ne w' w with rfl | hw'
  · rwa [ofAdicCompletion_apply_self]
  · rw [ofAdicCompletion_apply_of_ne L hw']
    exact one_mem _

/-- For integral `π`, the component at `w` of `N_{L/K}(x_w)`, read in `𝔸_{L,f}`, has valuation at
most that of `π`. -/
theorem valued_finiteAdeleExtension_normUnitsOfAdicCompletion_le {w : HeightOneSpectrum (𝓞 L)}
    {π : (w.adicCompletion L)ˣ} (hπ : (π : w.adicCompletion L) ∈ w.adicCompletionIntegers L) :
    Valued.v (finiteAdeleExtension (𝓞 K) K (𝓞 L) L (normUnitsOfAdicCompletion K w π) w) ≤
      Valued.v (π : w.adicCompletion L) := by
  obtain ⟨t, ht, h⟩ := HeightOneSpectrum.exists_adicCompletionExtension_norm_eq_mul
    (K := K) (w.under (𝓞 K)) w hπ
  rw [finiteAdeleExtension_apply, normUnitsOfAdicCompletion_apply_under, h, map_mul]
  exact mul_le_of_le_one_right' ((HeightOneSpectrum.mem_adicCompletionIntegers ..).1 ht)

end TauCeti.GlobalNumberFields
