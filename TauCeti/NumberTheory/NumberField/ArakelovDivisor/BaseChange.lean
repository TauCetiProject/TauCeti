/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.RelNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.RingTheory.ClassGroup.Extension

/-!
# Base change of Arakelov divisors along an extension of number fields

Let `L / K` be an extension of number fields. The **base change** (or pull-back along
`Spec 𝓞 L → Spec 𝓞 K`) of an Arakelov divisor `D = (𝔞, λ)` of `K` is the Arakelov divisor
`D_L = (𝔞 𝓞 L, w ↦ mult(w) λ_v / mult(v))` of `L`, where `v = w|_K` is the place of `K` below `w`:
its finite part is the extension of the fractional ideal `𝔞` to `𝓞 L`, and its archimedean
coefficients keep the normalized coefficient `λ_v / mult(v)`. On the hermitian line `O(D)`, whose
metric at `v` is `e^{-λ_v / mult(v)} |·|_v`, this is the base change `O(D) ⊗ 𝓞 L` with the metric
at each embedding of `L` given by the metric at its restriction to `K`.

Base change sends the principal divisor `(f)` to the principal divisor of the image of `f` in `L`,
so it descends to a homomorphism `Pic^(𝓞 K) → Pic^(𝓞 L)`, lying over the extension of ideal
classes. Followed by the norm `N_{L/K}` it is multiplication by `[L : K]`, as the norm of the
extension of a fractional ideal is its `[L : K]`-th power and the multiplicities of the places of
`L` above `v` add up to `[L : K] mult(v)`. Since the norm preserves the degree, base change
multiplies the Arakelov degree by `[L : K]`.

## Main definitions

* `TauCeti.ArakelovDivisor.baseChange L`: the base change `Div^(𝓞 K) → Div^(𝓞 L)`.
* `TauCeti.ArakelovPicardGroup.baseChange L`: the base change `Pic^(𝓞 K) → Pic^(𝓞 L)`.

## Main results

* `TauCeti.ArakelovDivisor.baseChange_principal`: `(f)_L = (f)` in `L`.
* `TauCeti.ArakelovDivisor.baseChange_baseChange`,
  `TauCeti.ArakelovPicardGroup.baseChange_baseChange`: `(D_L)_M = D_M` for a tower `M / L / K`.
* `TauCeti.ArakelovDivisor.relNorm_baseChange`, `TauCeti.ArakelovPicardGroup.relNorm_baseChange`:
  `N_{L/K} (D_L) = [L : K] D`.
* `TauCeti.ArakelovDivisor.degree_baseChange`, `TauCeti.ArakelovPicardGroup.degree_baseChange`:
  `deg^(D_L) = [L : K] deg^(D)`.
* `TauCeti.ArakelovPicardGroup.toClassGroup_baseChange`: base change on `Pic^` lies over the
  extension `ClassGroup.extendedHom` of ideal classes.

## References

* H. Gillet, C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS 72 (1990), §3.6.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), §1.2, Corollaire.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

namespace ArakelovDivisor

variable (L) in
/-- The **base change** `D_L = (𝔞 𝓞 L, w ↦ mult(w) λ_{w|_K} / mult(w|_K))` of an Arakelov divisor
`D = (𝔞, λ)` of `K` along the extension of number fields `L / K`: the extension of the finite part
to `𝓞 L`, and at each infinite place `w` of `L` the coefficient whose normalized value
`λ_w / mult(w)` is that of `D` at the place of `K` below `w`. It is the pull-back of Arakelov
divisors along `Spec 𝓞 L → Spec 𝓞 K`. -/
def baseChange : ArakelovDivisor K →+ ArakelovDivisor L where
  toFun D := ⟨Units.map (extendedHom L (𝓞 L) :
      FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom D.finitePart,
    fun w ↦ w.mult * (D.infinitePart (w.comap (algebraMap K L)) / (w.comap (algebraMap K L)).mult)⟩
  map_zero' := by
    ext1
    · simp
    · ext w
      simp
  map_add' D D' := by
    ext1
    · simp
    · ext w
      simp only [infinitePart_add, Pi.add_apply]
      ring

@[simp] theorem finitePart_baseChange (D : ArakelovDivisor K) :
    (baseChange L D).finitePart = Units.map (extendedHom L (𝓞 L) :
      FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom D.finitePart :=
  (rfl)

/-- The fractional ideal underlying the finite part of `D_L` is the extension to `𝓞 L` of that of
`D`. -/
theorem coe_finitePart_baseChange (D : ArakelovDivisor K) :
    ((baseChange L D).finitePart : FractionalIdeal (𝓞 L)⁰ L) =
      extendedHom L (𝓞 L) (D.finitePart : FractionalIdeal (𝓞 K)⁰ K) :=
  (rfl)

@[simp] theorem infinitePart_baseChange (D : ArakelovDivisor K) (w : InfinitePlace L) :
    (baseChange L D).infinitePart w =
      w.mult * (D.infinitePart (w.comap (algebraMap K L)) / (w.comap (algebraMap K L)).mult) :=
  (rfl)

/-- The base change of a divisor `(𝔞, 0)` with no archimedean part is `(𝔞 𝓞 L, 0)`. -/
@[simp] theorem baseChange_ofFinitePart (𝔞 : Additive (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    baseChange L (ofFinitePart K 𝔞) = ofFinitePart L (Additive.ofMul (Units.map
      (extendedHom L (𝓞 L) : FractionalIdeal (𝓞 K)⁰ K →+* FractionalIdeal (𝓞 L)⁰ L).toMonoidHom
        𝔞.toMul)) := by
  ext1
  · simp
  · ext w
    simp

/-- The base change of a divisor `(𝓞 K, λ)` supported at infinity is
`(𝓞 L, w ↦ mult(w) λ_{w|_K} / mult(w|_K))`. -/
@[simp] theorem baseChange_ofInfinitePart (l : InfinitePlace K → ℝ) :
    baseChange L (ofInfinitePart K l) = ofInfinitePart L fun w ↦
      w.mult * (l (w.comap (algebraMap K L)) / (w.comap (algebraMap K L)).mult) := by
  ext1
  · simp
  · ext w
    simp

/-- **Base change of a principal divisor is principal**: `(f)_L` is the principal divisor of the
image of `f ∈ Kˣ` in `L`. The extension of `f 𝓞 K` is `f 𝓞 L`, and `|f|_w = |f|_{w|_K}`. -/
@[simp] theorem baseChange_principal (f : Additive Kˣ) :
    baseChange L (principal K f) =
      principal L (Additive.ofMul (Units.map (algebraMap K L : K →* L) f.toMul)) := by
  ext1
  · refine Units.ext ?_
    -- The map of fraction fields induced by `𝓞 K → 𝓞 L` is `algebraMap K L`.
    have hmap : IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) =
        algebraMap K L :=
      IsLocalization.ringHom_ext (𝓞 K)⁰ <| RingHom.ext fun a ↦ by
        simp [IsFractionRing.map, ← IsScalarTower.algebraMap_apply]
    rw [coe_finitePart_baseChange, finitePart_principal, finitePart_principal,
      coe_toPrincipalIdeal, coe_toPrincipalIdeal, extendedHom_spanSingleton, hmap]
    simp
  · ext w
    rw [infinitePart_baseChange, infinitePart_principal_div_mult, infinitePart_principal,
      toMul_ofMul, Units.coe_map, MonoidHom.coe_ofClass, ← comap_apply]
    ring

/-- **Norm after base change is multiplication by the degree**: `N_{L/K} (D_L) = [L : K] D`. The
norm of the extension of a fractional ideal is its `[L : K]`-th power, and the multiplicities of the
infinite places of `L` above a place `v` of `K` add up to `[L : K] mult(v)`. -/
@[simp] theorem relNorm_baseChange (D : ArakelovDivisor K) :
    relNorm K (baseChange L D) = Module.finrank K L • D := by
  classical
  ext1
  · simp only [finitePart_relNorm, finitePart_baseChange, finitePart_nsmul]
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
    exact FractionalIdeal.relNorm_extendedHom _
  · ext v
    have hplaces : (v.placesOver L).toFinset =
        Finset.univ.filter fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v := by
      ext w
      simp [liesOver_iff_comap_eq]
    have hsum : ∑ w : InfinitePlace L with w.comap (algebraMap K L) = v, (w.mult : ℝ) =
        v.mult * Module.finrank K L := by
      rw [← hplaces]
      exact_mod_cast sum_mult_eq_mult_mul_finrank L v
    have hv : (v.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr v.mult_ne_zero
    rw [infinitePart_relNorm, infinitePart_nsmul, Pi.smul_apply, nsmul_eq_mul,
      Finset.sum_congr rfl fun w hw ↦ by
        rw [infinitePart_baseChange, (Finset.mem_filter.mp hw).2],
      ← Finset.sum_mul, hsum]
    field_simp

/-- **Base change multiplies the Arakelov degree by the degree of the extension**:
`deg^(D_L) = [L : K] deg^(D)`. -/
@[simp] theorem degree_baseChange (D : ArakelovDivisor K) :
    degree L (baseChange L D) = Module.finrank K L * degree K D := by
  rw [← degree_relNorm (K := K), relNorm_baseChange, map_nsmul, nsmul_eq_mul]

/-- **Transitivity of base change** in a tower of number fields `M / L / K`: `(D_L)_M = D_M`. On
finite parts this is the transitivity of the extension of fractional ideals, and at an infinite
place `w` of `M` both sides keep the normalized coefficient of `D` at the place of `K` below `w`. -/
@[simp] theorem baseChange_baseChange {M : Type*} [Field M] [NumberField M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] (D : ArakelovDivisor K) :
    baseChange M (baseChange L D) = baseChange M D := by
  ext1
  · refine Units.ext ?_
    rw [coe_finitePart_baseChange, coe_finitePart_baseChange, coe_finitePart_baseChange,
      extendedHom'_apply, extendedHom'_apply, extendedHom'_apply, extended_extended]
    -- The two extensions are along `𝓞 K → 𝓞 L → 𝓞 M` and `𝓞 K → 𝓞 M`.
    congr 1
    exact (IsScalarTower.algebraMap_eq _ _ _).symm
  · ext w
    have hu := (w.comap (algebraMap L M)).mult_ne_zero
    rw [infinitePart_baseChange, infinitePart_baseChange, infinitePart_baseChange,
      ← comap_comp, ← IsScalarTower.algebraMap_eq K L M]
    field_simp

/-- Base change along the trivial extension `K / K` is the identity. -/
@[simp] theorem baseChange_self (D : ArakelovDivisor K) : baseChange K D = D := by
  ext1
  · refine Units.ext ?_
    rw [coe_finitePart_baseChange, ← coeToSubmodule_inj, coeToSubmodule_extendedHom_eq_span,
      Algebra.algebraMap_self, RingHom.coe_id, Set.image_id]
    -- `span_eq` applies once the `𝓞 K`-module structure that `K / K` puts on `K` is unfolded.
    exact Submodule.span_eq _
  · ext w
    have hw := w.mult_ne_zero
    rw [infinitePart_baseChange, Algebra.algebraMap_self, comap_id]
    field_simp

end ArakelovDivisor

namespace ArakelovPicardGroup

open ArakelovDivisor

variable (L) in
/-- The **base change** `Pic^(𝓞 K) → Pic^(𝓞 L)` of classes of Arakelov divisors along the
extension of number fields `L / K`, induced by `TauCeti.ArakelovDivisor.baseChange`, which sends
principal divisors to principal divisors (`TauCeti.ArakelovDivisor.baseChange_principal`). -/
def baseChange : ArakelovPicardGroup K →+ ArakelovPicardGroup L :=
  QuotientAddGroup.map _ _ (ArakelovDivisor.baseChange L) <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (baseChange_principal f).symm⟩

@[simp] theorem baseChange_mk (D : ArakelovDivisor K) :
    baseChange L (mk K D) = mk L (ArakelovDivisor.baseChange L D) := by
  rw [← coe_eq_mk, ← coe_eq_mk]
  exact QuotientAddGroup.map_mk _ _ (ArakelovDivisor.baseChange L) _ D

/-- **Norm after base change is multiplication by the degree** on classes of Arakelov divisors:
`N_{L/K} (P_L) = [L : K] P`. -/
@[simp] theorem relNorm_baseChange (P : ArakelovPicardGroup K) :
    relNorm K (baseChange L P) = Module.finrank K L • P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, relNorm_mk, ArakelovDivisor.relNorm_baseChange, map_nsmul]

/-- **Base change multiplies the Arakelov degree by the degree of the extension** on classes of
Arakelov divisors. -/
@[simp] theorem degree_baseChange (P : ArakelovPicardGroup K) :
    degree L (baseChange L P) = Module.finrank K L * degree K P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, degree_mk, degree_mk, ArakelovDivisor.degree_baseChange]

/-- **Transitivity of base change** of classes of Arakelov divisors in a tower of number fields
`M / L / K`. -/
@[simp] theorem baseChange_baseChange {M : Type*} [Field M] [NumberField M] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] (P : ArakelovPicardGroup K) :
    baseChange M (baseChange L P) = baseChange M P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, baseChange_mk, baseChange_mk, ArakelovDivisor.baseChange_baseChange]

/-- Base change of classes of Arakelov divisors along the trivial extension `K / K` is the
identity. -/
@[simp] theorem baseChange_self (P : ArakelovPicardGroup K) : baseChange K P = P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, ArakelovDivisor.baseChange_self]

/-- Base change of a class of Arakelov divisors lies over the extension of ideal classes: the
ideal class of `D_L` is the extension to `𝓞 L` of the ideal class of `D`. -/
@[simp] theorem toClassGroup_baseChange (P : ArakelovPicardGroup K) :
    toClassGroup L (baseChange L P) =
      Additive.ofMul (ClassGroup.extendedHom (𝓞 K) (𝓞 L) (toClassGroup K P).toMul) := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [baseChange_mk, toClassGroup_mk, toClassGroup_mk, toMul_ofMul,
    ClassGroup.extendedHom_mk_of_isFractionRing (L := L), finitePart_baseChange]

end ArakelovPicardGroup

end TauCeti
