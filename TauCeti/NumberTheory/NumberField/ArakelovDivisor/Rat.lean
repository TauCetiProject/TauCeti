/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.NumberTheory.NumberField.ArakelovDivisor.Basic

import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Hermitian `ℚ`-lines: the rational compactified Picard group

The *hermitian `ℚ`-lines* over the ring of integers `𝓞 K` of a number field `K` are the elements
of the rationalization `Pic^(𝓞 K)_ℚ = ℚ ⊗[ℤ] Pic^(𝓞 K)` of the compactified Picard group, which in
Gillet–Soulé's language is `\widehat{CH}¹(Spec 𝓞 K)_ℚ`. The Arakelov degree extends to a
`ℚ`-linear map `deg^ : Pic^(𝓞 K)_ℚ → ℝ`, with `deg^(q ⊗ [D]) = q · deg^(D)`; on the classes
`1 ⊗ [D]` it is the degree of `Pic^(𝓞 K)`. Rational coefficients allow division: half the class
of a hermitian line is a hermitian `ℚ`-line of half its degree.

Rationalization is not injective: the class `1 ⊗ P` of `P ∈ Pic^(𝓞 K)` vanishes exactly when `P`
has finite order (`TauCeti.one_tmul_eq_zero_iff_isOfFinAddOrder`). In particular it forgets the
ideal class group: since `Cl(K)` is finite, every hermitian `ℚ`-line is represented by a divisor
`(𝓞 K, λ)` supported at the infinite places, and such a divisor gives the zero `ℚ`-line exactly
when `λ` lies in the `ℚ`-span of the weighted logarithms `(mult(v) log |u|_v)_v` of the units. This
is the isomorphism
`Pic^(𝓞 K)_ℚ ≃ ℝ^{InfinitePlace K} / ℚ · log |(𝓞 K)ˣ|`,
the rationalization of the exact sequence `0 → ℝ^{InfinitePlace K} / log |(𝓞 K)ˣ| → Pic^(𝓞 K) →
Cl(K) → 0`.

## Main definitions

* `TauCeti.RatArakelovPicardGroup K`: the rational compactified Picard group
  `ℚ ⊗[ℤ] Pic^(𝓞 K)`, the group of hermitian `ℚ`-lines over `𝓞 K`.
* `TauCeti.RatArakelovPicardGroup.degree`: the `ℚ`-linear Arakelov degree on it.
* `TauCeti.RatArakelovPicardGroup.ofInfinitePart`: the `ℚ`-linear map
  `λ ↦ 1 ⊗ [(𝓞 K, λ)]` from `ℝ^{InfinitePlace K}`.
* `TauCeti.RatArakelovPicardGroup.ofInfinitePartQuotientEquiv`: the isomorphism
  `ℝ^{InfinitePlace K} / ℚ · log |(𝓞 K)ˣ| ≃ₗ[ℚ] Pic^(𝓞 K)_ℚ`.

## Main results

* `TauCeti.RatArakelovPicardGroup.degree_tmul`: `deg^(q ⊗ P) = q · deg^(P)`; in particular
  `TauCeti.RatArakelovPicardGroup.degree_one_tmul`: the `ℚ`-linear degree restricts to the degree
  of `Pic^(𝓞 K)`.
* `TauCeti.RatArakelovPicardGroup.ofInfinitePart_surjective`: every hermitian `ℚ`-line is the
  class of a divisor supported at the infinite places.
* `TauCeti.RatArakelovPicardGroup.ker_ofInfinitePart`: such a divisor `(𝓞 K, λ)` gives the zero
  `ℚ`-line exactly when `λ` lies in the `ℚ`-span of the unit lattice; pointwise,
  `TauCeti.RatArakelovPicardGroup.ofInfinitePart_eq_zero_iff`.

## References

* H. Gillet, C. Soulé, *Arithmetic intersection theory*, Publ. Math. IHÉS 72 (1990), §3.4.3.
* L. Szpiro, *Degrés, intersections, hauteurs*, Astérisque 127 (1985), §1.1–1.2.
-/

public noncomputable section

open NumberField NumberField.InfinitePlace
open scoped TensorProduct

namespace TauCeti

variable (K : Type*) [Field K] [NumberField K]

/-- The **rational compactified Picard group** `Pic^(𝓞 K)_ℚ = ℚ ⊗[ℤ] Pic^(𝓞 K)` of a number
field `K`, the group of *hermitian `ℚ`-lines* over `𝓞 K`. In Gillet–Soulé's language this is
`\widehat{CH}¹(Spec 𝓞 K)_ℚ`. -/
abbrev RatArakelovPicardGroup : Type _ := ℚ ⊗[ℤ] ArakelovPicardGroup K

namespace RatArakelovPicardGroup

/-- The **`ℚ`-linear Arakelov degree** `deg^ : Pic^(𝓞 K)_ℚ → ℝ`, the `ℚ`-linear extension
`q ⊗ P ↦ q · deg^(P)` of the Arakelov degree of `Pic^(𝓞 K)`. -/
def degree : RatArakelovPicardGroup K →ₗ[ℚ] ℝ :=
  (ArakelovPicardGroup.degree K).toIntLinearMap.liftBaseChange ℚ

variable {K}

/-- The `ℚ`-linear degree of `q ⊗ P` is `q · deg^(P)`. -/
@[simp]
theorem degree_tmul (q : ℚ) (P : ArakelovPicardGroup K) :
    degree K (q ⊗ₜ P) = q * ArakelovPicardGroup.degree K P := by
  simp [degree, Rat.smul_def]

/-- **The `ℚ`-linear degree restricts to the Arakelov degree**: `deg^(1 ⊗ P) = deg^(P)` for
`P ∈ Pic^(𝓞 K)`. -/
theorem degree_one_tmul (P : ArakelovPicardGroup K) :
    degree K (1 ⊗ₜ P) = ArakelovPicardGroup.degree K P := by
  simp

variable (K)

/-- The `ℚ`-linear map `ℝ^{InfinitePlace K} → Pic^(𝓞 K)_ℚ`, `λ ↦ 1 ⊗ [(𝓞 K, λ)]`, sending an
archimedean coefficient vector to the hermitian `ℚ`-line of the divisor supported at infinity. -/
def ofInfinitePart : (InfinitePlace K → ℝ) →ₗ[ℚ] RatArakelovPicardGroup K :=
  ((TensorProduct.mk ℤ ℚ (ArakelovPicardGroup K) 1).toAddMonoidHom.comp
    (ArakelovPicardGroup.ofInfinitePart K)).toRatLinearMap

variable {K}

/-- The hermitian `ℚ`-line of the archimedean vector `λ` is `1 ⊗ [(𝓞 K, λ)]`. -/
@[simp]
theorem ofInfinitePart_apply (l : InfinitePlace K → ℝ) :
    ofInfinitePart K l = 1 ⊗ₜ ArakelovPicardGroup.ofInfinitePart K l := (rfl)

/-- The hermitian `ℚ`-line of `(𝓞 K, λ)` has degree `Σ_v λ_v`. -/
theorem degree_ofInfinitePart (l : InfinitePlace K → ℝ) :
    degree K (ofInfinitePart K l) = ∑ v, l v := by
  simp

/-- The class `1 ⊗ P` of any `P ∈ Pic^(𝓞 K)` is the class of a divisor supported at infinity: a
multiple `n • P` has trivial ideal class, since the class group is finite. -/
private theorem one_tmul_mem_range_ofInfinitePart (P : ArakelovPicardGroup K) :
    1 ⊗ₜ P ∈ LinearMap.range (ofInfinitePart K) := by
  obtain ⟨n, hn, hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (ArakelovPicardGroup.toClassGroup K P))
  rw [← map_nsmul] at hP
  obtain ⟨l, hl⟩ := (ArakelovPicardGroup.exact_ofInfinitePart_toClassGroup (n • P)).mp hP
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine (Submodule.smul_mem_iff _ hn').mp ⟨l, ?_⟩
  simp [hl, Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]

/-- **Every hermitian `ℚ`-line is the class of a divisor supported at the infinite places.**
Rationalization kills the ideal class group, which is finite. -/
theorem ofInfinitePart_surjective : Function.Surjective (ofInfinitePart K) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | tmul q P =>
    rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact Submodule.smul_mem _ q (one_tmul_mem_range_ofInfinitePart P)
  | add x y hx hy => exact add_mem hx hy

/-- **The kernel at infinity is the rational unit lattice.** The divisor `(𝓞 K, λ)` supported at
infinity gives the zero hermitian `ℚ`-line exactly when `λ` lies in the `ℚ`-span of the weighted
logarithms `(mult(v) log |u|_v)_v` of the units `u` of `𝓞 K`. -/
theorem ker_ofInfinitePart :
    LinearMap.ker (ofInfinitePart K) =
      Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ)) := by
  refine le_antisymm (fun l hl ↦ ?_) (Submodule.span_le.mpr fun l hl ↦ ?_)
  · rw [LinearMap.mem_ker, ofInfinitePart_apply, one_tmul_eq_zero_iff_isOfFinAddOrder,
      isOfFinAddOrder_iff_nsmul_eq_zero] at hl
    obtain ⟨n, hn, hl⟩ := hl
    rw [← map_nsmul, ArakelovPicardGroup.ofInfinitePart_eq_zero_iff] at hl
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    exact (Submodule.smul_mem_iff _ hn').mp
      (by simpa [Nat.cast_smul_eq_nsmul] using Submodule.subset_span hl)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, ofInfinitePart_apply,
      ArakelovPicardGroup.ofInfinitePart_eq_zero_iff.mpr hl, TensorProduct.tmul_zero]

/-- The hermitian `ℚ`-line of `(𝓞 K, λ)` vanishes exactly when `λ` lies in the `ℚ`-span of the
unit lattice. -/
theorem ofInfinitePart_eq_zero_iff {l : InfinitePlace K → ℝ} :
    ofInfinitePart K l = 0 ↔
      l ∈ Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ)) := by
  rw [← LinearMap.mem_ker, ker_ofInfinitePart]

/-- The class `1 ⊗ [(𝓞 K, λ)]` vanishes in `Pic^(𝓞 K)_ℚ` exactly when `λ` lies in the `ℚ`-span
of the unit lattice; the simp normal form of
`TauCeti.RatArakelovPicardGroup.ofInfinitePart_eq_zero_iff`. -/
@[simp]
theorem one_tmul_ofInfinitePart_eq_zero_iff {l : InfinitePlace K → ℝ} :
    (1 : ℚ) ⊗ₜ[ℤ] ArakelovPicardGroup.ofInfinitePart K l = 0 ↔
      l ∈ Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ)) := by
  rw [← ofInfinitePart_apply, ofInfinitePart_eq_zero_iff]

variable (K)

/-- The isomorphism `ℝ^{InfinitePlace K} / ℚ · log |(𝓞 K)ˣ| ≃ₗ[ℚ] Pic^(𝓞 K)_ℚ` induced by
`TauCeti.RatArakelovPicardGroup.ofInfinitePart`: the hermitian `ℚ`-lines are the archimedean
coefficient vectors modulo the `ℚ`-span of the unit lattice. -/
def ofInfinitePartQuotientEquiv :
    ((InfinitePlace K → ℝ) ⧸ Submodule.span ℚ (unitLogSubgroup K : Set (InfinitePlace K → ℝ))) ≃ₗ[ℚ]
      RatArakelovPicardGroup K :=
  (Submodule.quotEquivOfEq _ _ ker_ofInfinitePart.symm).trans
    ((ofInfinitePart K).quotKerEquivOfSurjective ofInfinitePart_surjective)

variable {K}

/-- The isomorphism `TauCeti.RatArakelovPicardGroup.ofInfinitePartQuotientEquiv` sends the class
of `λ` to the hermitian `ℚ`-line of `(𝓞 K, λ)`. -/
@[simp]
theorem ofInfinitePartQuotientEquiv_mk (l : InfinitePlace K → ℝ) :
    ofInfinitePartQuotientEquiv K (Submodule.Quotient.mk l) = ofInfinitePart K l := by
  rw [ofInfinitePartQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end RatArakelovPicardGroup

end TauCeti
