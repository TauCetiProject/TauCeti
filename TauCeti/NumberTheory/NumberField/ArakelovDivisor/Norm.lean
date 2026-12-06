/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
public import TauCeti.RingTheory.FractionalIdeal.RelNorm

/-!
# Norm and base change of Arakelov divisors along a finite extension

Let `L / K` be an extension of number fields. The **norm**, or push-forward along
`Spec 𝓞 L → Spec 𝓞 K`, of an Arakelov divisor `(𝔞, λ)` of `L` is the Arakelov divisor
`N_{L/K}(𝔞, λ) = (N_{L/K} 𝔞, v ↦ Σ_{w ∣ v} λ_w)`
of `K`: the finite part is the relative norm of fractional ideals
(`FractionalIdeal.relNorm`), and the coefficient at an infinite place `v` of `K` is the sum of the
coefficients at the infinite places `w` of `L` above `v`. The **base change**, or pull-back, of an
Arakelov divisor `(𝔞, λ)` of `K` is `(𝔞 𝓞 L, w ↦ (m_w / m_v) λ_v)` with `v = w|_K`.

These are Gillet and Soulé's push-forward and pull-back on `\widehat{CH}¹`. For the hermitian line
`O(D)` they correspond to the norm of an invertible `𝓞 L`-module with the metrics
`‖N(m)‖_σ = ∏_{τ ∣ σ} ‖m‖_τ`, and to base change of a hermitian line; that correspondence is
motivation only and is not formalized here.

The norm preserves the Arakelov degree, since `N_{K/ℚ} ∘ N_{L/K} = N_{L/ℚ}` on ideals and every
infinite place of `L` lies over exactly one place of `K`. It sends the principal divisor of
`f ∈ Lˣ` to the principal divisor of `N_{L/K}(f)`: on finite parts this is the norm of a principal
ideal, and at an infinite place `v` it is `∏_{w ∣ v} |f|_w ^ m_w = |N_{L/K} f|_v ^ m_v`
(`NumberField.InfinitePlace.prod_pow_mult_eq_apply_norm`). Base change sends `(f)` to `(f)`.
So both descend to the compactified Picard groups, the norm `Pic^(𝓞 L) → Pic^(𝓞 K)` induces
`ClassGroup.relNorm` on ideal classes, and the norm of a base change is `[L : K]` times the class.
Consequently base change multiplies the degree by `[L : K]`, and the normalized degree
`deg^ / [K : ℚ]` is invariant.

## Main definitions

* `TauCeti.ArakelovDivisor.norm`, `TauCeti.ArakelovPicardGroup.norm`: the norm
  `Div^(𝓞 L) → Div^(𝓞 K)` and the induced norm `Pic^(𝓞 L) → Pic^(𝓞 K)`.
* `TauCeti.ArakelovDivisor.baseChange`, `TauCeti.ArakelovPicardGroup.baseChange`: the base change
  `Div^(𝓞 K) → Div^(𝓞 L)` and the induced `Pic^(𝓞 K) → Pic^(𝓞 L)`.

## Main results

* `TauCeti.ArakelovDivisor.degree_norm`: `deg^(N_{L/K} D) = deg^(D)`.
* `TauCeti.ArakelovDivisor.norm_principal`: `N_{L/K}((f)) = (N_{L/K} f)`.
* `TauCeti.ArakelovDivisor.baseChange_principal`: the base change of `(f)` is `(f)`.
* `TauCeti.ArakelovDivisor.norm_baseChange`: `N_{L/K}(D_{𝓞 L}) = [L : K] • D`.
* `TauCeti.ArakelovDivisor.degree_baseChange`: `deg^(D_{𝓞 L}) = [L : K] deg^(D)`.
* `TauCeti.ArakelovPicardGroup.degree_norm`, `TauCeti.ArakelovPicardGroup.norm_baseChange`,
  `TauCeti.ArakelovPicardGroup.degree_baseChange`: the same on `Pic^`.
* `TauCeti.ArakelovPicardGroup.toClassGroup_norm`: the norm on `Pic^` lifts `ClassGroup.relNorm`.

## References

* H. Gillet, C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS 72 (1990), §3.6,
  Theorem 3.6.1.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), §1.2, Corollaire.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K]
  [NumberField L]

namespace ArakelovDivisor

open scoped Classical in
/-- The **norm** `N_{L/K}(𝔞, λ) = (N_{L/K} 𝔞, v ↦ Σ_{w ∣ v} λ_w)` of an Arakelov divisor of `L`
to `K`: the relative norm of the finite part, and at an infinite place `v` of `K` the sum of the
archimedean coefficients at the infinite places of `L` above `v`. This is the push-forward of
Arakelov divisors along `Spec 𝓞 L → Spec 𝓞 K`. -/
def norm : ArakelovDivisor L →+ ArakelovDivisor K where
  toFun D := ⟨relNorm (𝓞 K) K D.finitePart,
    fun v ↦ ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, D.infinitePart w⟩
  map_zero' := by
    ext1
    · simp
    · ext v
      simp
  map_add' D D' := by
    ext1
    · simp
    · ext v
      simp [Finset.sum_add_distrib]

variable {K}

@[simp] theorem finitePart_norm (D : ArakelovDivisor L) :
    (norm K D).finitePart = relNorm (𝓞 K) K D.finitePart := (rfl)

open scoped Classical in
@[simp] theorem infinitePart_norm (D : ArakelovDivisor L) (v : InfinitePlace K) :
    (norm K D).infinitePart v =
      ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, D.infinitePart w := (rfl)

/-- **The norm preserves the Arakelov degree**: `deg^(N_{L/K} D) = deg^(D)`. The finite parts have
the same absolute norm (`FractionalIdeal.absNorm_relNorm`), and the infinite places of `L` are
partitioned by the places of `K` below them. -/
@[simp] theorem degree_norm (D : ArakelovDivisor L) : degree K (norm K D) = degree L D := by
  classical
  rw [degree_apply, degree_apply, finitePart_norm, absNorm_relNorm]
  simp only [infinitePart_norm]
  congr 1
  exact Finset.sum_fiberwise _ _ _

/-- **The norm of a principal divisor is principal**: `N_{L/K}((f)) = (N_{L/K} f)` for
`f ∈ Lˣ`. -/
@[simp] theorem norm_principal (f : Additive Lˣ) :
    norm K (principal L f) =
      principal K (Additive.ofMul (Units.map (Algebra.norm K : L →* K) f.toMul)) := by
  classical
  ext1
  · simp
  · ext v
    have hf : (f.toMul : L) ≠ 0 := f.toMul.ne_zero
    -- the logarithm of `∏_{w ∣ v} |f|_w ^ m_w = |N_{L/K} f|_v ^ m_v`
    have hlog := congrArg Real.log (prod_pow_mult_eq_apply_norm v (f.toMul : L))
    rw [Real.log_prod fun w _ ↦ pow_ne_zero _ (pos_iff.mpr hf).ne', Real.log_pow] at hlog
    simp only [Real.log_pow] at hlog
    simp only [infinitePart_norm, infinitePart_principal, Finset.sum_neg_distrib, hlog,
      toMul_ofMul, Units.coe_map]

variable (L) in
/-- The **base change** `D_{𝓞 L} = (𝔞 𝓞 L, w ↦ (m_w / m_v) λ_v)` of an Arakelov divisor
`D = (𝔞, λ)` of `K` to `L`, where `v = w|_K`: the pull-back of Arakelov divisors along
`Spec 𝓞 L → Spec 𝓞 K`. On the hermitian line `O(D)` it is base change of the line, which keeps
the norm `e^{-λ_v / m_v} |·|` at every place `w ∣ v`. -/
def baseChange : ArakelovDivisor K →+ ArakelovDivisor L where
  toFun D := ⟨Units.map
      (extendedHom (A := 𝓞 K) (K := K) L (𝓞 L) :
        FractionalIdeal (𝓞 K)⁰ K →* FractionalIdeal (𝓞 L)⁰ L) D.finitePart,
    fun w ↦ w.mult / (w.comap (algebraMap K L)).mult * D.infinitePart (w.comap (algebraMap K L))⟩
  map_zero' := by
    ext1
    · simp
    · ext w
      simp
  map_add' D D' := by
    ext1
    · simp
    · ext w
      simp [mul_add]

@[simp] theorem finitePart_baseChange (D : ArakelovDivisor K) :
    (baseChange L D).finitePart = Units.map
      (extendedHom (A := 𝓞 K) (K := K) L (𝓞 L) :
        FractionalIdeal (𝓞 K)⁰ K →* FractionalIdeal (𝓞 L)⁰ L) D.finitePart :=
  (rfl)

@[simp] theorem infinitePart_baseChange (D : ArakelovDivisor K) (w : InfinitePlace L) :
    (baseChange L D).infinitePart w =
      w.mult / (w.comap (algebraMap K L)).mult * D.infinitePart (w.comap (algebraMap K L)) :=
  (rfl)

/-- **The norm of a base change is a multiple**: `N_{L/K}(D_{𝓞 L}) = [L : K] • D`. This is the
divisor form of the isometry between the norm of the base change of a hermitian line and its
`[L : K]`-th tensor power. -/
@[simp] theorem norm_baseChange (D : ArakelovDivisor K) :
    norm K (baseChange L D) = Module.finrank K L • D := by
  classical
  ext1
  · rw [finitePart_norm, finitePart_baseChange, relNorm_map_extendedHom, finitePart_nsmul,
      IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  · ext v
    -- the multiplicities of the places of `L` above `v` add up to `m_v [L : K]`
    have hmult : ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, (w.mult : ℝ) =
        v.mult * Module.finrank K L := by
      rw [← Nat.cast_mul, ← sum_mult_eq_mult_mul_finrank L v, Nat.cast_sum]
      exact Finset.sum_congr (by ext; simp [liesOver_iff_comap_eq]) fun _ _ ↦ rfl
    rw [infinitePart_norm, infinitePart_nsmul, Pi.smul_apply, nsmul_eq_mul,
      Finset.sum_congr rfl fun w hw ↦ by
        rw [infinitePart_baseChange, (Finset.mem_filter.mp hw).2],
      ← Finset.sum_mul, ← Finset.sum_div, hmult,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr mult_ne_zero)]

/-- **The degree of a base change**: `deg^(D_{𝓞 L}) = [L : K] deg^(D)`, so the normalized degree
`deg^ / [K : ℚ]` does not change under base change. -/
@[simp] theorem degree_baseChange (D : ArakelovDivisor K) :
    degree L (baseChange L D) = Module.finrank K L * degree K D := by
  rw [← degree_norm (K := K), norm_baseChange, map_nsmul, nsmul_eq_mul]

/-- **The base change of a principal divisor is principal**: `(f)_{𝓞 L} = (f)` for `f ∈ Kˣ`. -/
@[simp] theorem baseChange_principal (f : Additive Kˣ) :
    baseChange L (principal K f) =
      principal L (Additive.ofMul (Units.map (algebraMap K L : K →* L) f.toMul)) := by
  ext1
  · ext1
    -- the localization of `𝓞 K → 𝓞 L` is `algebraMap K L`, as both agree on `𝓞 K`
    have hmap (hf : (𝓞 K)⁰ ≤ Submonoid.comap (algebraMap (𝓞 K) (𝓞 L)) (𝓞 L)⁰) :
        IsLocalization.map L (algebraMap (𝓞 K) (𝓞 L)) hf = algebraMap K L :=
      IsLocalization.ringHom_ext (𝓞 K)⁰ <| RingHom.ext fun a ↦ by
        simp [← IsScalarTower.algebraMap_apply]
    simp [extended_spanSingleton, hmap]
  · ext w
    rw [infinitePart_baseChange, infinitePart_principal, infinitePart_principal, toMul_ofMul,
      Units.coe_map, MonoidHom.coe_ofClass, comap_apply]
    field_simp

end ArakelovDivisor

namespace ArakelovPicardGroup

open ArakelovDivisor

/-- The **norm** `N_{L/K} : Pic^(𝓞 L) → Pic^(𝓞 K)` of compactified Picard groups, induced by the
norm of Arakelov divisors, which sends principal divisors to principal divisors
(`TauCeti.ArakelovDivisor.norm_principal`). -/
def norm : ArakelovPicardGroup L →+ ArakelovPicardGroup K :=
  QuotientAddGroup.map _ _ (ArakelovDivisor.norm K) <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (norm_principal f).symm⟩

variable {K}

@[simp] theorem norm_mk (D : ArakelovDivisor L) :
    norm K (mk L D) = mk K (ArakelovDivisor.norm K D) := by
  rw [← coe_eq_mk, ← coe_eq_mk]
  exact QuotientAddGroup.map_mk _ _ _ _ D

/-- **The norm on `Pic^` preserves the Arakelov degree.** -/
@[simp] theorem degree_norm (P : ArakelovPicardGroup L) : degree K (norm K P) = degree L P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [norm_mk, degree_mk, degree_mk, ArakelovDivisor.degree_norm]

/-- The ideal class of the norm of a class of Arakelov divisors is the relative norm
`ClassGroup.relNorm` of its ideal class. -/
@[simp] theorem toClassGroup_norm (P : ArakelovPicardGroup L) :
    toClassGroup K (norm K P) = (ClassGroup.relNorm (𝓞 K)).toAdditive (toClassGroup L P) := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  simp [ClassGroup.mk_relNorm]

variable (L) in
/-- The **base change** `Pic^(𝓞 K) → Pic^(𝓞 L)` of compactified Picard groups, induced by the
base change of Arakelov divisors, which sends principal divisors to principal divisors
(`TauCeti.ArakelovDivisor.baseChange_principal`). -/
def baseChange : ArakelovPicardGroup K →+ ArakelovPicardGroup L :=
  QuotientAddGroup.map _ _ (ArakelovDivisor.baseChange L) <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (baseChange_principal f).symm⟩

@[simp] theorem baseChange_mk (D : ArakelovDivisor K) :
    baseChange L (mk K D) = mk L (ArakelovDivisor.baseChange L D) := by
  rw [← coe_eq_mk, ← coe_eq_mk]
  exact QuotientAddGroup.map_mk _ _ _ _ D

/-- **The norm of a base change is a multiple** on `Pic^`:
`N_{L/K}(P_{𝓞 L}) = [L : K] • P`. -/
@[simp] theorem norm_baseChange (P : ArakelovPicardGroup K) :
    norm K (baseChange L P) = Module.finrank K L • P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, norm_mk, ArakelovDivisor.norm_baseChange, map_nsmul]

/-- **The degree of a base change** on `Pic^`: `deg^(P_{𝓞 L}) = [L : K] deg^(P)`. -/
@[simp] theorem degree_baseChange (P : ArakelovPicardGroup K) :
    degree L (baseChange L P) = Module.finrank K L * degree K P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, degree_mk, degree_mk, ArakelovDivisor.degree_baseChange]

end ArakelovPicardGroup

end TauCeti
