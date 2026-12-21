/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Dedekind.RelNorm
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Green
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.RelNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

/-!
# Push-forward of arithmetic divisors along `Spec 𝓞 L → Spec 𝓞 K`

Let `L / K` be an extension of number fields and `π : Spec 𝓞 L → Spec 𝓞 K`. In Weil and Green
coordinates an arithmetic divisor on `Spec 𝓞 L` is a pair `(Z, g)` of a Weil divisor and a Green
function, one real number per infinite place. Gillet–Soulé's proper push-forward is
`π_* (Z, g) = (π_* Z, π_* g)`:

* on cycles, `π_* [w] = f(w | v) [v]` for a height-one prime `w` of `𝓞 L` over `v`
  (`TauCeti.AlgebraicGeometry.WeilDivisor.relNorm`);
* on Green functions, the sum over the fibres of `π(ℂ)`: the value at an embedding `σ` of `K` is
  the sum of the values at the embeddings of `L` above `σ`. A place `w ∣ v` of `L` has
  `mult(w) / mult(v)` embeddings above a given embedding inducing `v`, so in place coordinates
  `(π_* g)(v) = Σ_{w ∣ v} (mult(w) / mult(v)) g(w)`.

The push-forward of the arithmetic principal divisor of `f ∈ Lˣ` is the arithmetic principal
divisor of `N_{L/K}(f)`, so `π_*` descends to the arithmetic Chow groups
`\widehat{CH}¹(Spec 𝓞 L) → \widehat{CH}¹(Spec 𝓞 K)`. Under the identifications
`TauCeti.ArakelovPicardGroup.arithmeticChowEquiv` it is the norm
`TauCeti.ArakelovPicardGroup.relNorm` of compactified Picard groups.

## Main definitions

* `TauCeti.ArakelovDivisor.arithmeticPushforward K`: the push-forward of arithmetic divisors in
  Weil and Green coordinates.
* `TauCeti.RingOfIntegersArithmeticChowGroup.pushforward K`: the proper push-forward
  `\widehat{CH}¹(Spec 𝓞 L) → \widehat{CH}¹(Spec 𝓞 K)`.

## Main results

* `TauCeti.ArakelovDivisor.greenEquiv_relNorm`: in Weil and Green coordinates, the norm of an
  Arakelov divisor is the push-forward of the arithmetic divisor.
* `TauCeti.ArakelovDivisor.arithmeticPushforward_arithmeticPrincipal`:
  `π_* \widehat{div}(f) = \widehat{div}(N_{L/K} f)`.
* `TauCeti.ArakelovPicardGroup.arithmeticChowEquiv_relNorm`: the norm `Pic^(𝓞 L) → Pic^(𝓞 K)`
  agrees with the push-forward on `\widehat{CH}¹`.
* `TauCeti.RingOfIntegersArithmeticChowGroup.pushforward_pushforward`: functoriality in a tower.

## References

* H. Gillet, C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS 72 (1990), §3.6,
  Theorem 3.6.1.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), §1.2.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace IsDedekindDomain
open scoped nonZeroDivisors

namespace TauCeti

open AlgebraicGeometry

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

namespace ArakelovDivisor

variable (K) in
open Classical in
/-- The **push-forward of arithmetic divisors** along `Spec 𝓞 L → Spec 𝓞 K`, in Weil and Green
coordinates: the norm `[w] ↦ f(w | v) [v]` of Weil divisors, and on Green functions
`g ↦ (v ↦ Σ_{w ∣ v} (mult(w) / mult(v)) g(w))`, the sum of `g` over the embeddings of `L` above an
embedding of `K` inducing `v`. -/
def arithmeticPushforward :
    WeilDivisor (HeightOneSpectrum (𝓞 L)) × (InfinitePlace L → ℝ) →+
      WeilDivisor (HeightOneSpectrum (𝓞 K)) × (InfinitePlace K → ℝ) :=
  (WeilDivisor.relNorm (𝓞 K)).prodMap <| AddMonoidHom.mk'
    (fun g v ↦ ∑ w with w.comap (algebraMap K L) = v, ((w.mult : ℝ) / v.mult) * g w)
    fun g g' ↦ by
      ext v
      simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem arithmeticPushforward_apply [DecidableEq (InfinitePlace K)]
    (P : WeilDivisor (HeightOneSpectrum (𝓞 L)) × (InfinitePlace L → ℝ)) :
    arithmeticPushforward K P = (WeilDivisor.relNorm (𝓞 K) P.1,
      fun v ↦ ∑ w with w.comap (algebraMap K L) = v, ((w.mult : ℝ) / v.mult) * P.2 w) := by
  refine Prod.ext (rfl) (funext fun v ↦ ?_)
  simp only [arithmeticPushforward, AddMonoidHom.coe_prodMap, Prod.map_snd,
    AddMonoidHom.mk'_apply]
  -- The two sides differ only in the decidability instance of the filter.
  convert rfl

attribute [local instance] FractionRing.liftAlgebra in
/-- **The norm of an Arakelov divisor is the push-forward of the arithmetic divisor**: in Weil and
Green coordinates, `N_{L/K} D` corresponds to `π_*` of the arithmetic divisor of `D`. -/
theorem greenEquiv_relNorm (D : ArakelovDivisor L) :
    greenEquiv K (relNorm K D) = arithmeticPushforward K (greenEquiv L D) := by
  classical
  rw [greenEquiv_apply, greenEquiv_apply, arithmeticPushforward_apply, finitePart_relNorm,
    WeilDivisor.fractionalIdealDivisor_relNorm]
  refine Prod.ext rfl (funext fun v ↦ ?_)
  simp only [infinitePart_relNorm, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hv : (v.mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hw : (w.mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

/-- **The push-forward of an arithmetic principal divisor is principal**:
`π_* \widehat{div}(f) = \widehat{div}(N_{L/K} f)` for `f ∈ Lˣ`. -/
theorem arithmeticPushforward_arithmeticPrincipal (f : Additive Lˣ) :
    arithmeticPushforward K (arithmeticPrincipal L f) =
      arithmeticPrincipal K (Additive.ofMul (Units.map (Algebra.norm K : L →* K) f.toMul)) := by
  rw [← greenEquiv_principal, ← greenEquiv_relNorm, relNorm_principal, greenEquiv_principal]

end ArakelovDivisor

open ArakelovDivisor

namespace RingOfIntegersArithmeticChowGroup

variable (K) in
/-- The **proper push-forward** `\widehat{CH}¹(Spec 𝓞 L) → \widehat{CH}¹(Spec 𝓞 K)` of arithmetic
Chow groups along `Spec 𝓞 L → Spec 𝓞 K`, induced by `TauCeti.ArakelovDivisor.arithmeticPushforward`,
which sends arithmetic principal divisors to arithmetic principal divisors. -/
def pushforward : RingOfIntegersArithmeticChowGroup L →+ RingOfIntegersArithmeticChowGroup K :=
  QuotientAddGroup.map _ _ (arithmeticPushforward K) <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (arithmeticPushforward_arithmeticPrincipal f).symm⟩

@[simp] theorem pushforward_mk
    (P : WeilDivisor (HeightOneSpectrum (𝓞 L)) × (InfinitePlace L → ℝ)) :
    pushforward K (QuotientAddGroup.mk P : RingOfIntegersArithmeticChowGroup L) =
      QuotientAddGroup.mk (arithmeticPushforward K P) :=
  QuotientAddGroup.map_mk _ _ _ _ P

end RingOfIntegersArithmeticChowGroup

namespace ArakelovPicardGroup

/-- **The norm of compactified Picard groups is the push-forward on arithmetic Chow groups**:
under `Pic^(𝓞 L) ≅ \widehat{CH}¹(Spec 𝓞 L)` and `Pic^(𝓞 K) ≅ \widehat{CH}¹(Spec 𝓞 K)`, the norm
`N_{L/K}` corresponds to Gillet–Soulé's proper push-forward. -/
@[simp] theorem arithmeticChowEquiv_relNorm (P : ArakelovPicardGroup L) :
    arithmeticChowEquiv K (relNorm K P) =
      RingOfIntegersArithmeticChowGroup.pushforward K (arithmeticChowEquiv L P) := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, arithmeticChowEquiv_mk, arithmeticChowEquiv_mk,
    RingOfIntegersArithmeticChowGroup.pushforward_mk, greenEquiv_relNorm]

end ArakelovPicardGroup

namespace RingOfIntegersArithmeticChowGroup

/-- **Functoriality of the push-forward** in a tower of number fields `M / L / K`:
`π_{L/K,*} ∘ π_{M/L,*} = π_{M/K,*}`. -/
@[simp] theorem pushforward_pushforward {M : Type*} [Field M] [NumberField M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] (P : RingOfIntegersArithmeticChowGroup M) :
    pushforward K (pushforward L P) = pushforward K P := by
  obtain ⟨Q, rfl⟩ := (ArakelovPicardGroup.arithmeticChowEquiv M).surjective P
  rw [← ArakelovPicardGroup.arithmeticChowEquiv_relNorm,
    ← ArakelovPicardGroup.arithmeticChowEquiv_relNorm,
    ← ArakelovPicardGroup.arithmeticChowEquiv_relNorm, ArakelovPicardGroup.relNorm_relNorm]

end RingOfIntegersArithmeticChowGroup

end TauCeti
