/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Components
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent

/-!
# The idelic reflex norm of the complementary CM type

Let `Φ` be a CM type on a CM field `E`, `ιΦ` its complementary type, and `k ⊆ ℂ` a number field
containing the reflex field `E* = (ιΦ)*`. The idelic reflex norms satisfy

`N_{k,ιΦ}(a) = ι_E(N_{k,Φ}(a))` for `a ∈ 𝔸_kˣ`,

where `ι_E` acts on `𝔸_E` through the action of `Aut(E/ℚ)` on the adeles
(`TauCeti.GlobalNumberFields.adeleGaloisAction`). This is the idelic form of the identity
`N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` in Milne's identity (b) (*Complex Multiplication*, Remark 1.24(b),
p.16): on `𝔸_ℚ`-points it is `TauCeti.CMType.reflexNormBaseChange_star_apply_complexConj`, and the
base change of adeles `𝔸_ℚ ⊗_ℚ E ≃ 𝔸_E` carries `id ⊗ ι_E` to the action of `ι_E`
(`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv_lTensor`).

Taking components (`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`,
`TauCeti.CMType.fst_idelicReflexNorm`), the identity holds separately on finite and on infinite
ideles, with `ι_E` acting on `𝔸_{E,f}` by `TauCeti.GlobalNumberFields.finiteAdeleGaloisAction`
and on `𝔸_{E,∞}` by `TauCeti.GlobalNumberFields.infiniteAdeleGaloisAction`.

## Main results

* `TauCeti.CMType.coe_idelicReflexNorm_star_apply`: `N_{k,ιΦ}(a) = ι_E(N_{k,Φ}(a))` on ideles.
* `TauCeti.CMType.idelicReflexNorm_star`: the same as an identity of homomorphisms
  `𝔸_kˣ → 𝔸_Eˣ`.
* `TauCeti.CMType.coe_finiteIdelicReflexNorm_star_apply`,
  `TauCeti.CMType.finiteIdelicReflexNorm_star`: `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` on finite ideles.
* `TauCeti.CMType.coe_infiniteIdelicReflexNorm_star_apply`,
  `TauCeti.CMType.infiniteIdelicReflexNorm_star`: `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` on infinite ideles.

## References

* J. S. Milne, *Complex Multiplication*, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {k : IntermediateField ℚ ℂ}
  [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The idelic reflex norm of the complementary type.** For an idele `a ∈ 𝔸_kˣ`,
`N_{k,ιΦ}(a)` is the image of `N_{k,Φ}(a)` under complex conjugation `ι_E` acting on `𝔸_E`. -/
theorem coe_idelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    ((star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) a : AdeleRing (𝓞 E) E) =
      adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.idelicReflexNorm hk a) := by
  rw [coe_idelicReflexNorm_apply, coe_idelicReflexNorm_apply,
    reflexNormBaseChange_star_apply_complexConj Φ hk, AlgEquiv.ofCommRight_apply,
    AlgEquiv.ofCommRight_apply, ← adeleBaseChangeAlgEquiv_lTensor]
  congr 1
  induction Φ.reflexNormBaseChange hk (AdeleRing (𝓞 ℚ) ℚ) _ using TensorProduct.inductionOn with
  | tmul x r => simp [complexConjBaseChange_def]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **The idelic reflex norm of the complementary type**, as homomorphisms `𝔸_kˣ → 𝔸_Eˣ`:
`N_{k,ιΦ} = ι_E ∘ N_{k,Φ}`. -/
theorem idelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (adeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.idelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_idelicReflexNorm_star_apply Φ hk a)

/-- **The finite idelic reflex norm of the complementary type.** For a finite idele
`a ∈ 𝔸_{k,f}ˣ`, `N_{k,ιΦ}(a)` is the image of `N_{k,Φ}(a)` under complex conjugation `ι_E`
acting on `𝔸_{E,f}`. -/
theorem coe_finiteIdelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    ((star Φ).finiteIdelicReflexNorm (reflexField_star Φ ▸ hk) a : FiniteAdeleRing (𝓞 E) E) =
      finiteAdeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.finiteIdelicReflexNorm hk a) := by
  set b := IdeleGroup.ofFiniteIdele (𝓞 k) k a
  have hb : IdeleGroup.toFiniteIdele (𝓞 k) k b = a := IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ a
  have h₁ := toFiniteIdele_idelicReflexNorm Φ hk b
  have h₂ := toFiniteIdele_idelicReflexNorm (star Φ) (reflexField_star Φ ▸ hk) b
  rw [hb] at h₁ h₂
  rw [← h₁, ← h₂, IdeleGroup.coe_toFiniteIdele, IdeleGroup.coe_toFiniteIdele,
    ← adeleGaloisAction_snd]
  -- The finite component of the idelic identity at `b = (1, a)`.
  exact congrArg Prod.snd (coe_idelicReflexNorm_star_apply Φ hk b)

/-- **The finite idelic reflex norm of the complementary type**, as homomorphisms
`𝔸_{k,f}ˣ → 𝔸_{E,f}ˣ`: `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}`. -/
theorem finiteIdelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).finiteIdelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (finiteAdeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.finiteIdelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_finiteIdelicReflexNorm_star_apply Φ hk a)

/-- **The infinite idelic reflex norm of the complementary type.** For an infinite idele
`a ∈ 𝔸_{k,∞}ˣ`, `N_{k,ιΦ}(a)` is the image of `N_{k,Φ}(a)` under complex conjugation `ι_E`
acting on `𝔸_{E,∞}`. -/
theorem coe_infiniteIdelicReflexNorm_star_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (InfiniteAdeleRing k)ˣ) :
    ((star Φ).infiniteIdelicReflexNorm (reflexField_star Φ ▸ hk) a : InfiniteAdeleRing E) =
      infiniteAdeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        (Φ.infiniteIdelicReflexNorm hk a) := by
  set b := IdeleGroup.ofInfiniteIdele (𝓞 k) k a
  have hb : Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) b = a :=
    Units.ext (by simp [b])
  have h := congrArg (fun x : AdeleRing (𝓞 E) E ↦ x.1)
    (coe_idelicReflexNorm_star_apply Φ hk b)
  rw [adeleGaloisAction_fst, fst_idelicReflexNorm, fst_idelicReflexNorm, hb] at h
  exact h

/-- **The infinite idelic reflex norm of the complementary type**, as homomorphisms
`𝔸_{k,∞}ˣ → 𝔸_{E,∞}ˣ`: `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}`. -/
theorem infiniteIdelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (star Φ).infiniteIdelicReflexNorm (reflexField_star Φ ▸ hk) =
      (Units.map (infiniteAdeleGaloisAction ℚ E
        ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom).comp
        (Φ.infiniteIdelicReflexNorm hk) :=
  MonoidHom.ext fun a ↦ Units.ext (coe_infiniteIdelicReflexNorm_star_apply Φ hk a)

end CMType

end TauCeti
