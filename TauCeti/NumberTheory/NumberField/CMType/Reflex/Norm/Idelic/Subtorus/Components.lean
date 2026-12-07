/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Components
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Subtorus

/-!
# Milne's identity (b) on finite and on infinite ideles

Let `Φ` be a CM type on a CM field `E` with complex conjugation `ι_E`, and `k ⊆ ℂ` a number field
containing the reflex field. The identity `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = N_{k/ℚ}(a)` on ideles
(`TauCeti.CMType.coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm`) holds separately on finite
and on infinite ideles: for `a ∈ 𝔸_{k,f}ˣ`,

`N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = N_{k/ℚ}(a)`,

with `ι_E` acting on `𝔸_{E,f}` by `TauCeti.GlobalNumberFields.finiteAdeleGaloisAction` and the
finite adele norm `𝔸_{k,f} → 𝔸_{ℚ,f}` (`TauCeti.GlobalNumberFields.finiteAdeleNorm`) on the right,
read in `𝔸_{E,f}`; and the same on `𝔸_{k,∞}ˣ` with the infinite adele norm. Both follow from the
idelic identity by taking components (`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`,
`TauCeti.CMType.fst_idelicReflexNorm`). This is Milne's identity (b) (*Complex Multiplication*,
Remark 1.24(b), p.16) on the finite ideles, which carry the reflex norm of the reciprocity laws,
and on the infinite ideles.

## Main results

* `TauCeti.CMType.coe_finiteIdelicReflexNorm_mul_complexConj_finiteIdelicReflexNorm`:
  `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = N_{k/ℚ}(a)` on finite ideles.
* `TauCeti.CMType.coe_infiniteIdelicReflexNorm_mul_complexConj_infiniteIdelicReflexNorm`:
  `N_{k,Φ}(a) · ι_E(N_{k,Φ}(a)) = N_{k/ℚ}(a)` on infinite ideles.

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

/-- **Milne's identity (b) on finite ideles.** For a finite idele `a ∈ 𝔸_{k,f}ˣ`,
`N_{k,Φ}(a) · ι_E(N_{k,Φ}(a))` is the finite adele norm `N_{k/ℚ}(a) ∈ 𝔸_{ℚ,f}`, extended to
`𝔸_{E,f}`. -/
theorem coe_finiteIdelicReflexNorm_mul_complexConj_finiteIdelicReflexNorm (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    (Φ.finiteIdelicReflexNorm hk a : FiniteAdeleRing (𝓞 E) E) *
        finiteAdeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
          (Φ.finiteIdelicReflexNorm hk a) =
      finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E (finiteAdeleNorm ℚ k a) := by
  set b := IdeleGroup.ofFiniteIdele (𝓞 k) k a
  have hb : IdeleGroup.toFiniteIdele (𝓞 k) k b = a := IdeleGroup.toFiniteIdele_ofFiniteIdele _ _ a
  have h := toFiniteIdele_idelicReflexNorm Φ hk b
  rw [hb] at h
  rw [← h, IdeleGroup.coe_toFiniteIdele, ← adeleGaloisAction_snd, ← Prod.snd_mul]
  -- The finite component of the idelic identity at `b = (1, a)`.
  refine (congrArg Prod.snd
    (coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm Φ hk b)).trans ?_
  simp [b, coe_ideleNormMap, adeleNorm_snd]

/-- **Milne's identity (b) on infinite ideles.** For an infinite idele `a ∈ 𝔸_{k,∞}ˣ`,
`N_{k,Φ}(a) · ι_E(N_{k,Φ}(a))` is the infinite adele norm `N_{k/ℚ}(a) ∈ 𝔸_{ℚ,∞}`, extended to
`𝔸_{E,∞}`. -/
theorem coe_infiniteIdelicReflexNorm_mul_complexConj_infiniteIdelicReflexNorm (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : (InfiniteAdeleRing k)ˣ) :
    (Φ.infiniteIdelicReflexNorm hk a : InfiniteAdeleRing E) *
        infiniteAdeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
          (Φ.infiniteIdelicReflexNorm hk a) =
      infiniteAdeleExtension ℚ E (infiniteAdeleNorm ℚ k a) := by
  set b := IdeleGroup.ofInfiniteIdele (𝓞 k) k a
  have hb : Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) b = a :=
    Units.ext (by simp [b])
  have h := fst_idelicReflexNorm Φ hk b
  rw [hb] at h
  rw [← h, ← adeleGaloisAction_fst, ← Prod.fst_mul]
  -- The infinite component of the idelic identity at `b = (a, 1)`.
  refine (congrArg Prod.fst
    (coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm Φ hk b)).trans ?_
  simp [b, coe_ideleNormMap, adeleNorm_fst]

end CMType

end TauCeti
