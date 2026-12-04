/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.ComplexConj
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Components

/-!
# The finite and infinite idelic reflex norms of the complementary CM type

Let `Φ` be a CM type on a CM field `E`, `ιΦ` its complementary type, and `k ⊆ ℂ` a number field
containing the reflex field. The identity `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` on ideles
(`TauCeti.CMType.idelicReflexNorm_star`) holds separately on finite and on infinite ideles, with
`ι_E` acting on `𝔸_{E,f}` by `TauCeti.GlobalNumberFields.finiteAdeleGaloisAction` and on
`𝔸_{E,∞}` by `TauCeti.GlobalNumberFields.infiniteAdeleGaloisAction`. Both follow from the
idelic identity by taking components (`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`,
`TauCeti.CMType.fst_idelicReflexNorm`). This is the identity `N_{k,ιΦ} = ι_E ∘ N_{k,Φ}` of
Milne's identity (b) (*Complex Multiplication*, Remark 1.24(b), p.16) on finite and on infinite
ideles.

## Main results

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

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {k : IntermediateField ℚ ℂ}
  [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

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
