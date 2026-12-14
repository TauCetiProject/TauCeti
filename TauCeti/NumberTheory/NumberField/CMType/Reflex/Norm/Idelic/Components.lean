/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# The infinite and finite components of the idelic reflex norm

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The idelic reflex norm `𝔸_kˣ → 𝔸_Eˣ` (`TauCeti.CMType.idelicReflexNorm`) is the product of
the reflex norm on infinite ideles (`TauCeti.CMType.infiniteIdelicReflexNorm`) and the reflex norm
on finite ideles (`TauCeti.CMType.finiteIdelicReflexNorm`) along `𝔸_L = 𝔸_{L,∞} × 𝔸_{L,f}`,
because the transported reflex norm is natural in `R` (`TauCeti.CMType.reflexNormUnitsCongr_map`)
and the base change of adeles is the product of the base changes of infinite and finite adeles
(`TauCeti.GlobalNumberFields.fst_adeleBaseChangeAlgEquiv_ofCommRight`,
`TauCeti.GlobalNumberFields.snd_adeleBaseChangeAlgEquiv_ofCommRight`).

## Main results

* `TauCeti.CMType.fst_idelicReflexNorm`: the infinite component of the idelic reflex norm is the
  reflex norm on infinite ideles of the infinite component.
* `TauCeti.CMType.toFiniteIdele_idelicReflexNorm`: the finite component of the idelic reflex norm
  is the reflex norm on finite ideles of the finite component.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension InfiniteAdeleExtension FiniteAdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The infinite component of the idelic reflex norm.** The infinite component of
`N_{k,Φ}(a)` for an idele `a` of `k` is the reflex norm on infinite ideles of the infinite
component of `a`. -/
@[simp]
theorem fst_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E).1 =
      Φ.infiniteIdelicReflexNorm hk
        (Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) a) := by
  have h := reflexNormUnitsCongr_map Φ hk (R := AdeleRing (𝓞 ℚ) ℚ)
    (fK := MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))
    (fE := MonoidHom.fst (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E))
    (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))
    (fst_adeleBaseChangeAlgEquiv_ofCommRight ℚ k) (fst_adeleBaseChangeAlgEquiv_ofCommRight ℚ E) a
  rw [coe_reflexNormUnitsCongr_apply, coe_reflexNormUnitsCongr_apply, MonoidHom.coe_fst] at h
  rw [coe_idelicReflexNorm_apply, coe_infiniteIdelicReflexNorm_apply, h]

/-- **The finite component of the idelic reflex norm.** The finite component of `N_{k,Φ}(a)` for
an idele `a` of `k` is the reflex norm on finite ideles of the finite component of `a`. -/
@[simp]
theorem toFiniteIdele_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (Φ.idelicReflexNorm hk a) =
      Φ.finiteIdelicReflexNorm hk (IdeleGroup.toFiniteIdele (𝓞 k) k a) := by
  have h := reflexNormUnitsCongr_map Φ hk (R := AdeleRing (𝓞 ℚ) ℚ)
    (fK := MonoidHom.snd (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))
    (fE := MonoidHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E))
    (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))
    (snd_adeleBaseChangeAlgEquiv_ofCommRight ℚ k) (snd_adeleBaseChangeAlgEquiv_ofCommRight ℚ E) a
  rw [coe_reflexNormUnitsCongr_apply, coe_reflexNormUnitsCongr_apply, MonoidHom.coe_snd,
    Units.coe_map, MonoidHom.coe_snd] at h
  ext1
  rw [IdeleGroup.coe_toFiniteIdele, coe_idelicReflexNorm_apply, coe_finiteIdelicReflexNorm_apply,
    IdeleGroup.coe_toFiniteIdele, h]

end CMType

end TauCeti
