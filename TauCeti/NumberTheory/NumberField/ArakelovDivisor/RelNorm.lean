/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic
public import TauCeti.RingTheory.ClassGroup.RelNorm
public import TauCeti.RingTheory.FractionalIdeal.RelNorm
import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult

/-!
# The norm of Arakelov divisors along an extension of number fields

Let `L / K` be an extension of number fields. The **norm** (or push-forward along
`Spec 𝓞 L → Spec 𝓞 K`) of an Arakelov divisor `D = (𝔞, λ)` of `L` is the Arakelov divisor
`N_{L/K} D = (N_{L/K} 𝔞, v ↦ Σ_{w ∣ v} λ_w)` of `K`: its finite part is the relative norm of the
fractional ideal `𝔞` (`FractionalIdeal.relNorm`), and its archimedean coefficient at an infinite
place `v` of `K` is the sum of the coefficients of `D` at the infinite places `w` of `L` above `v`.
On the hermitian line `O(D)`, whose metric at `w` is `e^{-λ_w / mult(w)} |·|_w`, this is the norm
of hermitian lines, whose metric at an embedding `σ` of `K` is the product of the metrics at the
embeddings of `L` above `σ`: a place `w ∣ v` contributes `mult(w) / mult(v)` such embeddings.

The norm sends the principal divisor `(f)` of `f ∈ Lˣ` to the principal divisor `(N_{L/K} f)`.
At the finite places this is `N_{L/K}((f)) = (N_{L/K} f)`, and at an infinite place `v` it is the
local norm formula `∏_{w ∣ v} |f|_w ^ mult(w) = |N_{L/K} f|_v ^ mult(v)`
(`NumberField.InfinitePlace.prod_placesOver_pow_mult_eq_apply_norm`). So the norm descends to a
homomorphism of compactified Picard groups `Pic^(𝓞 L) → Pic^(𝓞 K)`, Gillet–Soulé's proper
push-forward on `\widehat{CH}¹`. It preserves the Arakelov degree, because the relative ideal norm
preserves the absolute norm and every infinite place of `L` lies over exactly one place of `K`, and
it is compatible with the relative norm of ideal classes.

## Main definitions

* `TauCeti.ArakelovDivisor.relNorm K`: the norm `Div^(𝓞 L) → Div^(𝓞 K)`.
* `TauCeti.ArakelovPicardGroup.relNorm K`: the norm `Pic^(𝓞 L) → Pic^(𝓞 K)`.

## Main results

* `TauCeti.ArakelovDivisor.relNorm_principal`: `N_{L/K} (f) = (N_{L/K} f)`.
* `TauCeti.ArakelovDivisor.degree_relNorm`, `TauCeti.ArakelovPicardGroup.degree_relNorm`:
  `deg^(N_{L/K} D) = deg^(D)`.
* `TauCeti.ArakelovPicardGroup.toClassGroup_relNorm`: the norm on `Pic^` lies over the relative
  norm `ClassGroup.relNorm` of ideal classes.
* `TauCeti.ArakelovDivisor.relNorm_relNorm`, `TauCeti.ArakelovPicardGroup.relNorm_relNorm`:
  transitivity `N_{L/K} ∘ N_{M/L} = N_{M/K}` in a tower of number fields `M / L / K`.

## References

* H. Gillet, C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS 72 (1990), §3.6,
  Theorem 3.6.1.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), §1.2, Corollaire.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

namespace ArakelovDivisor

variable (K) in
open Classical in
/-- The **norm** `N_{L/K} (𝔞, λ) = (N_{L/K} 𝔞, v ↦ Σ_{w ∣ v} λ_w)` of an Arakelov divisor of `L`
along the extension of number fields `L / K`: the relative norm of the finite part, and at each
infinite place `v` of `K` the sum of the archimedean coefficients at the places of `L` above `v`.
It is the push-forward of Arakelov divisors along `Spec 𝓞 L → Spec 𝓞 K`. -/
def relNorm : ArakelovDivisor L →+ ArakelovDivisor K where
  toFun D := ⟨FractionalIdeal.relNorm (𝓞 K) K D.finitePart,
    fun v ↦ ∑ w with w.comap (algebraMap K L) = v, D.infinitePart w⟩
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

@[simp] theorem finitePart_relNorm (D : ArakelovDivisor L) :
    (relNorm K D).finitePart =
      FractionalIdeal.relNorm (𝓞 K) K D.finitePart :=
  (rfl)

@[simp] theorem infinitePart_relNorm [DecidableEq (InfinitePlace K)] (D : ArakelovDivisor L)
    (v : InfinitePlace K) :
    (relNorm K D).infinitePart v = ∑ w with w.comap (algebraMap K L) = v, D.infinitePart w := by
  simp only [relNorm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  -- The two sides differ only in the decidability instance of the filter.
  convert rfl

/-- The norm of a divisor `(𝔞, 0)` with no archimedean part is `(N_{L/K} 𝔞, 0)`. -/
@[simp] theorem relNorm_ofFinitePart (𝔞 : Additive (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
    relNorm K (ofFinitePart L 𝔞) = ofFinitePart K
      (Additive.ofMul (FractionalIdeal.relNorm (𝓞 K) K 𝔞.toMul)) := by
  classical
  ext1
  · simp
  · ext v
    simp

/-- The norm of a divisor `(𝓞 L, λ)` supported at infinity is `(𝓞 K, v ↦ Σ_{w ∣ v} λ_w)`. -/
@[simp] theorem relNorm_ofInfinitePart [DecidableEq (InfinitePlace K)]
    (l : InfinitePlace L → ℝ) :
    relNorm K (ofInfinitePart L l) =
      ofInfinitePart K fun v ↦ ∑ w with w.comap (algebraMap K L) = v, l w := by
  ext1
  · simp
  · ext v
    simp

/-- **The norm preserves the Arakelov degree**: `deg^(N_{L/K} D) = deg^(D)`. The relative norm
of a fractional ideal has the same absolute norm, and grouping the infinite places of `L` by the
place of `K` below them leaves the sum of the archimedean coefficients unchanged. -/
@[simp] theorem degree_relNorm (D : ArakelovDivisor L) :
    degree K (relNorm K D) = degree L D := by
  classical
  rw [degree_apply, degree_apply, finitePart_relNorm, absNorm_relNorm]
  simp only [infinitePart_relNorm]
  exact congrArg _ (Finset.sum_fiberwise _ _ _)

/-- **The norm of a principal divisor is principal**: `N_{L/K} (f) = (N_{L/K} f)` for `f ∈ Lˣ`.
At the finite places this is the relative norm of a principal fractional ideal, and at an infinite
place `v` of `K` it is the local norm formula `∏_{w ∣ v} |f|_w ^ mult(w) = |N_{L/K} f|_v ^ mult(v)`.
-/
@[simp] theorem relNorm_principal (f : Additive Lˣ) :
    relNorm K (principal L f) =
      principal K (Additive.ofMul (Units.map (Algebra.norm K : L →* K) f.toMul)) := by
  classical
  ext1
  · simp
  · ext v
    have hf : (f.toMul : L) ≠ 0 := f.toMul.ne_zero
    have hplaces : (v.placesOver L).toFinset =
        Finset.univ.filter fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v := by
      ext w
      simp [liesOver_iff_comap_eq]
    -- Take logarithms in the local norm formula `∏_{w ∣ v} |f|_w ^ mult(w) = |N f|_v ^ mult(v)`.
    have h := congrArg Real.log (prod_placesOver_pow_mult_eq_apply_norm v (f.toMul : L))
    rw [Real.log_prod fun w _ ↦ pow_ne_zero _ (pos_iff.mpr hf).ne', Real.log_pow, hplaces] at h
    simp only [Real.log_pow] at h
    simp [infinitePart_relNorm, Finset.sum_neg_distrib, h]

/-- **Transitivity of the norm** in a tower of number fields `M / L / K`:
`N_{L/K} (N_{M/L} D) = N_{M/K} D`. On finite parts this is the transitivity of the relative norm of
fractional ideals, and at an infinite place `v` of `K` both sides sum the coefficients of `D` over
the places of `M` above `v`, grouped on the left by the place of `L` below them. -/
@[simp] theorem relNorm_relNorm {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (D : ArakelovDivisor M) :
    relNorm K (relNorm L D) = relNorm K D := by
  classical
  ext1
  · simp only [finitePart_relNorm]
    exact FractionalIdeal.relNorm_relNorm _
  · ext v
    simp only [infinitePart_relNorm]
    -- Group the places `w` of `M` over `v` by the place `w|_L` of `L` below them.
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : InfinitePlace M ↦ w.comap (algebraMap L M))
      (t := Finset.univ.filter fun u : InfinitePlace L ↦ u.comap (algebraMap K L) = v)]
    · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      rw [Finset.mem_filter] at hu
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
      rw [IsScalarTower.algebraMap_eq K L M, comap_comp, h, hu.2]
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, by rw [← comap_comp, ← IsScalarTower.algebraMap_eq K L M, hw.2]⟩

end ArakelovDivisor

namespace ArakelovPicardGroup

open ArakelovDivisor

variable (K) in
/-- The **norm** `Pic^(𝓞 L) → Pic^(𝓞 K)` of classes of Arakelov divisors along the extension of
number fields `L / K`, induced by `TauCeti.ArakelovDivisor.relNorm`, which sends principal divisors
to principal divisors (`TauCeti.ArakelovDivisor.relNorm_principal`). In Gillet–Soulé's language it
is the proper push-forward `\widehat{CH}¹(Spec 𝓞 L) → \widehat{CH}¹(Spec 𝓞 K)`. -/
def relNorm : ArakelovPicardGroup L →+ ArakelovPicardGroup K :=
  QuotientAddGroup.map _ _ (ArakelovDivisor.relNorm K) <| by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (relNorm_principal f).symm⟩

@[simp] theorem relNorm_mk (D : ArakelovDivisor L) :
    relNorm K (mk L D) = mk K (ArakelovDivisor.relNorm K D) := by
  rw [← coe_eq_mk, ← coe_eq_mk]
  exact QuotientAddGroup.map_mk _ _ (ArakelovDivisor.relNorm K) _ D

/-- **The norm preserves the Arakelov degree** of classes of Arakelov divisors. -/
@[simp] theorem degree_relNorm (P : ArakelovPicardGroup L) :
    degree K (relNorm K P) = degree L P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, degree_mk, degree_mk, ArakelovDivisor.degree_relNorm]

/-- **Transitivity of the norm** of classes of Arakelov divisors in a tower of number fields
`M / L / K`. -/
@[simp] theorem relNorm_relNorm {M : Type*} [Field M] [NumberField M] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] (P : ArakelovPicardGroup M) :
    relNorm K (relNorm L P) = relNorm K P := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, relNorm_mk, relNorm_mk, ArakelovDivisor.relNorm_relNorm]

/-- The norm of a class of Arakelov divisors lies over the relative norm of ideal classes: the
ideal class of `N_{L/K} D` is the relative norm of the ideal class of `D`. -/
@[simp] theorem toClassGroup_relNorm (P : ArakelovPicardGroup L) :
    toClassGroup K (relNorm K P) =
      Additive.ofMul (ClassGroup.relNorm (𝓞 K) (toClassGroup L P).toMul) := by
  obtain ⟨D, rfl⟩ := mk_surjective P
  rw [relNorm_mk, toClassGroup_mk, toClassGroup_mk, toMul_ofMul, ClassGroup.relNorm_mk (K := K),
    finitePart_relNorm]

end ArakelovPicardGroup

end TauCeti
