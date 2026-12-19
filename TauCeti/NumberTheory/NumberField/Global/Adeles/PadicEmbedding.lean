/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# The extension of a `p`-adic embedding to the finite adeles

Let `E` be a number field, `p` a prime and `σ : E →+* F` a ring homomorphism into a normed
division ring `F` which is a normed algebra over `ℚ_[p]`, not necessarily complete. The extension
`σ.adicCompletionExtension p : E_v →+* F` of `σ` to the completion of `E` at its prime
`v = σ.padicPrime p`, composed with the projection of the finite adeles onto their component at
`v`, is a continuous ring homomorphism `σ.finiteAdeleRingExtension p : 𝔸ᶠ[E] →+* F` extending `σ`,
and by strong approximation it is the only one. Its norm is at most `1` on the integral finite
adeles, and two finite adeles have images of equal norm exactly when their components at `v` have
equal valuations.

This is how a finite idele is read at a `p`-adic embedding: the extension reads the local
component of the idele at the prime of `σ`, and supplies the local factors used in formulas for
the `p`-adic absolute values of the values of algebraic Hecke characters.

## Main definitions

* `RingHom.finiteAdeleRingExtension`: the continuous extension `𝔸ᶠ[E] →+* F` of `σ`.

## Main results

* `RingHom.continuous_finiteAdeleRingExtension`,
  `RingHom.eq_finiteAdeleRingExtension_of_continuous`: the extension to the finite adeles is
  continuous, and by strong approximation it is the only continuous ring homomorphism extending
  `σ`.
* `RingHom.norm_finiteAdeleRingExtension_le_one_iff`,
  `RingHom.norm_finiteAdeleRingExtension_le_one_of_mem_integralAdeles`,
  `RingHom.norm_finiteAdeleRingExtension_eq_iff`,
  `RingHom.norm_finiteAdeleRingExtension_eq_one_iff`: its norm is at most `1` exactly when the
  component at the prime of `σ` is integral, in particular on the integral finite adeles, and it
  detects the valuation at the prime of `σ`.
* `RingHom.map_finiteAdeleRingExtension_mem_range_iff`: an invertible matrix over the finite adeles
  is read in invertible matrices over the closed unit ball of `F` exactly when its component at the
  prime of `σ` is integral.
* `RingHom.finiteAdeleRingExtension_comp_algebraMap`: for an extension `E / E'`, the extension of
  `σ ∘ algebraMap E' E` is the extension of `σ` after the extension map of finite adeles.
* `RingHom.finiteAdeleRingExtension_comp_ringEquiv`: for a field isomorphism `g : E' ≃+* E`, the
  extension of `σ ∘ g` to the finite adeles is the extension of `σ` after transporting finite adeles
  along `TauCeti.GlobalNumberFields.finiteAdeleEquiv E' E g`.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/ClassField/Places/ValuationSubrings.lean` (declarations `New.adeleExtension`,
  `New.norm_adeleExtension_le_one`, `New.norm_adeleExtension_eq_iff`); Apache 2.0, Copyright 2026
  Anthropic, PBC.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedDivisionRing F] (σ : E →+* F)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- **The extension of a `p`-adic embedding to the finite adeles.** The continuous ring
homomorphism `𝔸ᶠ[E] →+* F` extending `σ`: the extension of `σ` to the completion at the prime of
`σ`, applied to the component of a finite adele at that prime. -/
noncomputable def finiteAdeleRingExtension : FiniteAdeleRing (𝓞 E) E →+* F :=
  (σ.adicCompletionExtension p).comp
    (FiniteAdeleRing.proj E (σ.padicPrime p) : FiniteAdeleRing (𝓞 E) E →+* _)

/-- The extension of `σ` to the finite adeles is the extension to the completion, applied to the
component at the prime of `σ`. -/
@[simp]
theorem finiteAdeleRingExtension_apply (x : FiniteAdeleRing (𝓞 E) E) :
    σ.finiteAdeleRingExtension p x = σ.adicCompletionExtension p (x (σ.padicPrime p)) := by
  simp [finiteAdeleRingExtension]

/-- The extension of `σ` to the finite adeles extends `σ` on the diagonal. Not `@[simp]`: `simp`
already proves it from `finiteAdeleRingExtension_apply`. -/
theorem finiteAdeleRingExtension_algebraMap (x : E) :
    σ.finiteAdeleRingExtension p (algebraMap E (FiniteAdeleRing (𝓞 E) E) x) = σ x := by
  rw [finiteAdeleRingExtension_apply, FiniteAdeleRing.algebraMap_apply,
    adicCompletionExtension_coe]

/-- The extension of `σ` to the finite adeles is continuous. -/
theorem continuous_finiteAdeleRingExtension : Continuous (σ.finiteAdeleRingExtension p) :=
  (σ.continuous_adicCompletionExtension p).comp (FiniteAdeleRing.proj E _).continuous

/-- By strong approximation, the extension of `σ` to the finite adeles is the only continuous ring
homomorphism `𝔸ᶠ[E] →+* F` extending `σ`. -/
theorem eq_finiteAdeleRingExtension_of_continuous {f : FiniteAdeleRing (𝓞 E) E →+* F}
    (hf : Continuous f) (hσ : ∀ x : E, f (algebraMap E (FiniteAdeleRing (𝓞 E) E) x) = σ x) :
    f = σ.finiteAdeleRingExtension p :=
  DFunLike.coe_injective <| (FiniteAdeleRing.denseRange_algebraMap (𝓞 E) E).equalizer hf
    (σ.continuous_finiteAdeleRingExtension p)
    (funext fun x ↦ by simp only [Function.comp_apply, hσ, finiteAdeleRingExtension_algebraMap])

/-- **The adelic extension of an embedding restricted along a field embedding.** For an extension
`E / E'` of number fields, the extension of `σ ∘ algebraMap E' E` to the finite adeles of `E'` is
the extension of `σ` after the extension map `𝔸_{E', f} → 𝔸_{E, f}` of finite adeles. -/
theorem finiteAdeleRingExtension_comp_algebraMap {E' : Type*} [Field E'] [NumberField E']
    [Algebra E' E] :
    (σ.comp (algebraMap E' E)).finiteAdeleRingExtension p =
      (σ.finiteAdeleRingExtension p).comp (finiteAdeleExtension (𝓞 E') E' (𝓞 E) E) := by
  -- Both sides are continuous ring homomorphisms extending `σ ∘ algebraMap E' E`.
  refine ((σ.comp (algebraMap E' E)).eq_finiteAdeleRingExtension_of_continuous p ?_
    fun x ↦ ?_).symm
  · exact (σ.continuous_finiteAdeleRingExtension p).comp
      (continuous_finiteAdeleExtension (𝓞 E') E' (𝓞 E) E)
  · rw [RingHom.comp_apply, finiteAdeleExtension_algebraMap, finiteAdeleRingExtension_algebraMap,
      RingHom.comp_apply]

/-- **The adelic extension of an embedding precomposed with a field isomorphism.** For a ring
isomorphism `g : E' ≃+* E`, the extension of `σ ∘ g` to the finite adeles is the extension of `σ`
after transporting finite adeles along `g`. -/
theorem finiteAdeleRingExtension_comp_ringEquiv {E' : Type*} [Field E'] [NumberField E']
    (g : E' ≃+* E) :
    (σ.comp (g : E' →+* E)).finiteAdeleRingExtension p =
      (σ.finiteAdeleRingExtension p).comp
        (TauCeti.GlobalNumberFields.finiteAdeleEquiv E' E g : _ →+* _) := by
  -- With `g` as the algebra map, transport along `g` is the adelic extension along `E'/E`.
  let := (g : E' →+* E).toAlgebra
  rw [TauCeti.GlobalNumberFields.finiteAdeleEquiv_toRingHom_eq_finiteAdeleExtension,
    ← finiteAdeleRingExtension_comp_algebraMap, RingHom.algebraMap_toAlgebra,
    RingEquiv.toRingHom_eq_coe]

/-- A finite adele has image of norm at most `1` under the extension of `σ` exactly when its
component at the prime of `σ` is integral. -/
theorem norm_finiteAdeleRingExtension_le_one_iff (x : FiniteAdeleRing (𝓞 E) E) :
    ‖σ.finiteAdeleRingExtension p x‖ ≤ 1 ↔
      x (σ.padicPrime p) ∈ (σ.padicPrime p).adicCompletionIntegers E := by
  rw [finiteAdeleRingExtension_apply, norm_adicCompletionExtension_le_one_iff]

/-- The extension of `σ` has norm at most `1` on the integral finite adeles. -/
theorem norm_finiteAdeleRingExtension_le_one_of_mem_integralAdeles {x : FiniteAdeleRing (𝓞 E) E}
    (hx : x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) : ‖σ.finiteAdeleRingExtension p x‖ ≤ 1 :=
  (σ.norm_finiteAdeleRingExtension_le_one_iff p x).mpr (FiniteAdeleRing.mem_integralAdeles.mp hx _)

/-- If `B * N` clears a finite adele and `N` is coprime to `p`, then `B` alone clears its
image under the `p`-adic extension of `σ`. -/
theorem norm_natCast_mul_finiteAdeleRingExtension_le_one_of_coprime
    {x : FiniteAdeleRing (𝓞 E) E} {B N : ℕ} (hp : p.Coprime N)
    (hx : (B : FiniteAdeleRing (𝓞 E) E) * N * x ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    ‖(B : F) * σ.finiteAdeleRingExtension p x‖ ≤ 1 := by
  have hN : ‖(N : F)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr hp
  simpa only [map_mul, map_natCast, norm_mul, hN, mul_one] using
    σ.norm_finiteAdeleRingExtension_le_one_of_mem_integralAdeles p hx

/-- If `B * N` clears an idele and its inverse and `N` is coprime to `p`, then `B ^ |k|`
clears the image of its `k`-th power under the `p`-adic extension of `σ`. -/
theorem norm_pow_mul_finiteAdeleRingExtension_zpow_le_one
    {u : (FiniteAdeleRing (𝓞 E) E)ˣ} {B N : ℕ} (hp : p.Coprime N)
    (hu : (B : FiniteAdeleRing (𝓞 E) E) * N * ↑u ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hi : (B : FiniteAdeleRing (𝓞 E) E) * N * ↑u⁻¹ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (k : ℤ) : ‖(B : F) ^ k.natAbs * σ.finiteAdeleRingExtension p ↑(u ^ k)‖ ≤ 1 := by
  have bound (v : (FiniteAdeleRing (𝓞 E) E)ˣ) (n : ℕ)
      (hv : (B : FiniteAdeleRing (𝓞 E) E) * N * ↑v ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
      ‖(B : F) ^ n * σ.finiteAdeleRingExtension p ↑(v ^ n)‖ ≤ 1 := by
    have hbase := σ.norm_natCast_mul_finiteAdeleRingExtension_le_one_of_coprime p hp hv
    simpa only [Units.val_pow_eq_pow_val, map_pow, norm_mul, norm_pow, mul_pow] using
      pow_le_one₀ (norm_nonneg _) hbase (n := n)
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa only [Int.natAbs_natCast, zpow_natCast] using bound u n hu
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, inv_pow] using
      bound u⁻¹ n hi

/-- Two finite adeles have images of equal norm under the extension of `σ` exactly when their
components at the prime of `σ` have equal valuations. -/
theorem norm_finiteAdeleRingExtension_eq_iff (x y : FiniteAdeleRing (𝓞 E) E) :
    ‖σ.finiteAdeleRingExtension p x‖ = ‖σ.finiteAdeleRingExtension p y‖ ↔
      Valued.v (x (σ.padicPrime p)) = Valued.v (y (σ.padicPrime p)) := by
  rw [finiteAdeleRingExtension_apply, finiteAdeleRingExtension_apply,
    norm_adicCompletionExtension_eq_iff]

/-- A finite adele has image of norm `1` under the extension of `σ` exactly when its component at
the prime of `σ` has valuation `1`. -/
theorem norm_finiteAdeleRingExtension_eq_one_iff (x : FiniteAdeleRing (𝓞 E) E) :
    ‖σ.finiteAdeleRingExtension p x‖ = 1 ↔ Valued.v (x (σ.padicPrime p)) = 1 := by
  simpa using σ.norm_finiteAdeleRingExtension_eq_iff p x 1

/-- An invertible matrix over the finite adeles is read under the extension of `σ` in the
invertible matrices over the closed unit ball of `F` exactly when its component at the prime of `σ`
is an invertible matrix over the integers of the completion. -/
theorem map_finiteAdeleRingExtension_mem_range_iff {F : Type*} [NormedField F]
    [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] (σ : E →+* F) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : Matrix.GeneralLinearGroup ι (FiniteAdeleRing (𝓞 E) E)) :
    Matrix.GeneralLinearGroup.map (σ.finiteAdeleRingExtension p) g ∈
        (Matrix.GeneralLinearGroup.map (n := ι) (Subring.unitClosedBall F).subtype).range ↔
      Matrix.GeneralLinearGroup.map
          (FiniteAdeleRing.proj E (σ.padicPrime p) : FiniteAdeleRing (𝓞 E) E →+* _) g ∈
        (Matrix.GeneralLinearGroup.map (n := ι)
          ((σ.padicPrime p).adicCompletionIntegers E).subtype).range := by
  rw [finiteAdeleRingExtension, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply]
  exact Matrix.GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := ((σ.padicPrime p).adicCompletionIntegers E).toSubring) fun x ↦ by
      rw [Subring.mem_unitClosedBall, norm_adicCompletionExtension_le_one_iff,
        ValuationSubring.mem_toSubring]

end RingHom
