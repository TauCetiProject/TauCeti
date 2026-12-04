/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Finite
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Infinite
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Components
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Star.Basic

/-!
# The finite and infinite idelic reflex norms of a CM type and of its complementary type

Let `Φ` be a CM type on a number field `E`, `ιΦ` its complementary type, and `k ⊆ ℂ` a number
field containing the reflex field. The identity `N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)` on
ideles (`TauCeti.CMType.idelicReflexNorm_mul_idelicReflexNorm_star`) holds separately on finite
and on infinite ideles: for `a ∈ 𝔸_{k,f}ˣ`,

`N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)`,

with the finite adele norm `𝔸_{k,f} → 𝔸_{ℚ,f}` (`TauCeti.GlobalNumberFields.finiteAdeleNorm`)
on the right, read in `𝔸_{E,f}` through `𝔸_{ℚ,f} → 𝔸_{E,f}`; and the same on `𝔸_{k,∞}ˣ` with
the infinite adele norm. Both follow from the idelic identity by taking components
(`TauCeti.CMType.toFiniteIdele_idelicReflexNorm`, `TauCeti.CMType.fst_idelicReflexNorm`).
This is identity (b) of Milne (*Complex Multiplication*, Remark 1.24(b), p.16) on the finite
ideles, which carry the reflex norm of the reciprocity laws, and on the infinite ideles.

## Main results

* `TauCeti.CMType.finiteIdelicReflexNorm_mul_finiteIdelicReflexNorm_star`:
  `N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)` on finite ideles.
* `TauCeti.CMType.infiniteIdelicReflexNorm_mul_infiniteIdelicReflexNorm_star`:
  `N_{k,Φ}(a) · N_{k,ιΦ}(a) = N_{k/ℚ}(a)` on infinite ideles.

## References

* J. S. Milne, *Complex Multiplication*, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The finite idelic reflex norms of `Φ` and `ιΦ` multiply to the norm.** For a finite idele
`a ∈ 𝔸_{k,f}ˣ`, `N_{k,Φ}(a) · N_{k,ιΦ}(a)` is the finite adele norm `N_{k/ℚ}(a) ∈ 𝔸_{ℚ,f}ˣ`,
extended to `𝔸_{E,f}ˣ`. -/
theorem finiteIdelicReflexNorm_mul_finiteIdelicReflexNorm_star (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : (FiniteAdeleRing (𝓞 k) k)ˣ) :
    Φ.finiteIdelicReflexNorm hk a * (star Φ).finiteIdelicReflexNorm (reflexField_star Φ ▸ hk) a =
      Units.map (finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 E) E).toMonoidHom
        (Units.map (finiteAdeleNorm ℚ k) a) := by
  have h := congrArg (IdeleGroup.toFiniteIdele (𝓞 E) E)
    (idelicReflexNorm_mul_idelicReflexNorm_star Φ hk (IdeleGroup.ofFiniteIdele (𝓞 k) k a))
  rw [map_mul, toFiniteIdele_idelicReflexNorm, toFiniteIdele_idelicReflexNorm,
    IdeleGroup.toFiniteIdele_ofFiniteIdele, toFiniteIdele_ideleExtension] at h
  rw [h]
  ext1
  simp [IdeleGroup.coe_toFiniteIdele]

/-- **The infinite idelic reflex norms of `Φ` and `ιΦ` multiply to the norm.** For an infinite
idele `a ∈ 𝔸_{k,∞}ˣ`, `N_{k,Φ}(a) · N_{k,ιΦ}(a)` is the infinite adele norm
`N_{k/ℚ}(a) ∈ 𝔸_{ℚ,∞}ˣ`, extended to `𝔸_{E,∞}ˣ`. -/
theorem infiniteIdelicReflexNorm_mul_infiniteIdelicReflexNorm_star (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : (InfiniteAdeleRing k)ˣ) :
    Φ.infiniteIdelicReflexNorm hk a *
        (star Φ).infiniteIdelicReflexNorm (reflexField_star Φ ▸ hk) a =
      Units.map (infiniteAdeleExtension ℚ E).toMonoidHom
        (Units.map (infiniteAdeleNorm ℚ k) a) := by
  set b := IdeleGroup.ofInfiniteIdele (𝓞 k) k a
  have hb : Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) b = a :=
    Units.ext (by simp [b])
  have h₁ := fst_idelicReflexNorm Φ hk b
  have h₂ := fst_idelicReflexNorm (star Φ) (reflexField_star Φ ▸ hk) b
  rw [hb] at h₁ h₂
  ext1
  rw [Units.val_mul, ← h₁, ← h₂]
  -- The infinite component of the idelic identity at `b = (a, 1)`.
  refine (congrArg (fun x : IdeleGroup (𝓞 E) E ↦ (x : AdeleRing (𝓞 E) E).1)
    (idelicReflexNorm_mul_idelicReflexNorm_star Φ hk b)).trans ?_
  simp [b]

end CMType

end TauCeti
