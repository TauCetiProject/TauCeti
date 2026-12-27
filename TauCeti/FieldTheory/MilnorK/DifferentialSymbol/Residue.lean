/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.Kaehler.DeRham.Localization

/-!
# The differential symbol and residues

Let `F` be a field with a normalized discrete valuation `v`, valuation ring `𝒪_v` and residue field
`κ`, and let `t` be a uniformizer. This file proves that the differential symbol
`dlog : K_*ᴹ(F) → ⋀ Ω[F⁄A]` is compatible with the residue `∂_v : K_*ᴹ(F) → K_*ᴹ(κ)` of Milnor
K-theory (`Valuation.milnorResidue`).

Every class of `K_*ᴹ(F)` is `a + b {t}` with `a` and `b` classes of `𝒪_v`, so its differential
symbol is a form with a logarithmic pole

`dlog x = α + β ∧ dt/t`, with `α` and `β` forms on `𝒪_v`.

The residue of such a form is the restriction of `β` to `κ`, and the theorem is that it equals
`dlog (∂_v x)`. The content is that the residue does not depend on the choice of `α` and `β`. If
`α + β ∧ dt/t = 0` over `F`, then `t α + β ∧ dt = 0` over `𝒪_v`, because forms on `𝒪_v` embed in
forms on `F` when `Ω[𝒪_v⁄A]` is projective. When `κ` is formally smooth over `A` some linear form
`φ` on `Ω[𝒪_v⁄A]` takes a unit value at `dt`; contracting the relation with `φ` and restricting to
`κ`, where `t` and `dt` vanish, gives `β = 0` on `κ`.

Both conditions hold when `𝒪_v` is a localization of a smooth algebra over a perfect field `A`. The
condition on `κ` cannot be dropped: if `A` contains `t`, then `dt = 0` and there is no residue.

## Main results

* `Valuation.exists_dlog_eq_and_map_eq_dlog_milnorResidue`: `dlog x = α + β ∧ dt/t` for some forms
  `α` and `β` on `𝒪_v` such that `β` restricts to `dlog (∂_v x)` on `κ`.
* `Valuation.map_eq_zero_of_map_add_map_mul_dlog_eq_zero`: the residue of a form with a logarithmic
  pole is well defined.
* `Valuation.map_eq_dlog_milnorResidue`: the residue of `dlog x` is `dlog (∂_v x)`.
* `Valuation.dlog_milnorResidue_eq_zero`: if `dlog x = 0`, then `dlog (∂_v x) = 0`.

## References

* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §2, for the
  differential symbol.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Section III.7, for the differential symbol and the residue.
-/

public section

open KaehlerDifferential IsLocalRing
open scoped WithZero

namespace TauCeti.KaehlerDeRham

/-- Let `q : O → C` be a homomorphism of `A`-algebras with `q t = 0`, and suppose that some linear
form `φ` on `Ω[O⁄A]` takes at `dt` a value that is a unit in `C`. If `t α + β ∧ dt = 0`, then the
pullback of `β` along `q` vanishes. -/
private theorem map_eq_zero_of_smul_add_mul_ι_D_eq_zero {A O C : Type*} [CommRing A] [CommRing O]
    [CommRing C] [Algebra A O] [Algebra A C] (q : O →ₐ[A] C) {t : O} (ht : q t = 0)
    {φ : Ω[O⁄A] →ₗ[O] O} (hφ : IsUnit (q (φ (D A O t)))) {α β : ExteriorAlgebra O Ω[O⁄A]}
    (h : t • α + β * ExteriorAlgebra.ι O (D A O t) = 0) : map q β = 0 := by
  -- Contract the relation with `φ`, then reduce along `q`, which kills `t` and `dt`.
  have hβ : CliffordAlgebra.contractRight (β * ExteriorAlgebra.ι O (D A O t)) φ =
      φ (D A O t) • β - CliffordAlgebra.contractRight β φ * ExteriorAlgebra.ι O (D A O t) :=
    CliffordAlgebra.contractRight_mul_ι _ _ _
  have h' := congrArg (fun x : ExteriorAlgebra O Ω[O⁄A] ↦
    map q (CliffordAlgebra.contractRight x φ)) h
  simp only [_root_.map_add, _root_.map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, hβ, map_smul, ht, zero_smul, zero_add, map_sub, map_mul, map_ι,
    mapSemilinear_D, mul_zero, sub_zero] at h'
  exact hφ.smul_eq_zero.1 h'

end TauCeti.KaehlerDeRham

namespace Valuation

open TauCeti MilnorK

variable {A F : Type*} [CommRing A] [Field F] (v : Valuation F ℤᵐ⁰) [Algebra A v.valuationSubring]
  [Algebra A F] [IsScalarTower A v.valuationSubring F] (t : Fˣ) (ht : v.ord (t : F) = 1)

/-- **The differential symbol has logarithmic poles**: for every class `x` of `K_*ᴹ(F)` there are
forms `α` and `β` on the valuation ring with `dlog x = α + β ∧ dt/t`, such that `β` restricts to the
differential symbol of the residue `∂_v x` on the residue field. -/
theorem exists_dlog_eq_and_map_eq_dlog_milnorResidue (x : MilnorK F) :
    ∃ α β : ExteriorAlgebra v.valuationSubring Ω[v.valuationSubring⁄A],
      dlog A x = KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F) α +
        KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F) β *
          dlog A (ofUnit t) ∧
      KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring (ResidueField _)) β =
        dlog A (v.milnorResidue t ht x) := by
  obtain ⟨a, b, rfl⟩ := v.exists_eq_map_algebraMap_valuationSubring_add_mul_ofUnit t ht x
  refine ⟨dlog A a, dlog A b, ?_, ?_⟩
  · simp only [map_dlog, _root_.map_add, _root_.map_mul]
    rfl
  · rw [map_dlog, _root_.map_add, milnorResidue_map_algebraMap_valuationSubring,
      milnorResidue_map_algebraMap_valuationSubring_mul_ofUnit, zero_add]
    rfl

variable [Algebra.FormallySmooth A (ResidueField v.valuationSubring)]
  [Module.Projective v.valuationSubring Ω[v.valuationSubring⁄A]]

include ht in
/-- **The residue of a form with a logarithmic pole is well defined**: if `α + β ∧ dt/t = 0` over
`F` for forms `α` and `β` on the valuation ring, then `β` restricts to zero on the residue field. -/
theorem map_eq_zero_of_map_add_map_mul_dlog_eq_zero
    {α β : ExteriorAlgebra v.valuationSubring Ω[v.valuationSubring⁄A]}
    (h : KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F) α +
      KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F) β *
        dlog A (ofUnit t) = 0) :
    KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring
      (ResidueField v.valuationSubring)) β = 0 := by
  let t₀ : v.valuationSubring := ⟨t, v.mem_valuationSubring_iff_ord_nonneg.2 (by simp [ht])⟩
  have ht₀ : t₀ ∈ maximalIdeal v.valuationSubring :=
    (v.mem_maximalIdeal_iff_ord_pos t.ne_zero).2 (by simp [t₀, ht])
  have ht₀' : t₀ ∉ maximalIdeal v.valuationSubring ^ 2 := by
    -- `t` generates the maximal ideal, so `t = t ^ 2 * c` would make `t` a unit.
    have hv : v (t₀ : F) = WithZero.exp (-1) :=
      (v.ord_eq_iff_valuation_eq_exp_neg (by simp [t₀])).1 ht
    rw [v.maximalIdeal_eq_span_of_map_eq_exp_neg_one hv, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h0 : t₀ ≠ 0 := fun h0 ↦ t.ne_zero (congrArg Subtype.val h0)
    exact (mem_maximalIdeal _).1 ht₀
      (IsUnit.of_mul_eq_one c (mul_left_cancel₀ h0 (by rw [← mul_assoc, ← sq, ← hc, mul_one])))
  obtain ⟨φ, hφ⟩ := exists_linearMap_isUnit_apply_D (k := A) ht₀ ht₀'
  refine KaehlerDeRham.map_eq_zero_of_smul_add_mul_ι_D_eq_zero _ (t := t₀) (φ := φ) (α := α)
    ((residue_eq_zero_iff _).2 ht₀) (hφ.map _) ?_
  -- The relation over `F`, multiplied by `t`, is the image of the relation over `𝒪_v`.
  refine KaehlerDeRham.map_injective_of_isFractionRing (R := A) (K := F) ?_
  have hD : KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F)
      (ExteriorAlgebra.ι _ (D A v.valuationSubring t₀)) = (t : F) • dlog A (ofUnit t) := by
    rw [KaehlerDeRham.map_ι, mapSemilinear_D]
    simp [t₀]
  rw [map_zero, _root_.map_add, _root_.map_mul, KaehlerDeRham.map_smul, hD, mul_smul_comm]
  have h' := congrArg ((t : F) • ·) h
  simpa [smul_add] using h'

/-- **The differential symbol is compatible with residues**: if `dlog x = α + β ∧ dt/t` for forms
`α` and `β` on the valuation ring, then the restriction of `β` to the residue field is the
differential symbol of the residue `∂_v x`. -/
theorem map_eq_dlog_milnorResidue {x : MilnorK F}
    {α β : ExteriorAlgebra v.valuationSubring Ω[v.valuationSubring⁄A]}
    (h : dlog A x = KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F) α +
      KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring F) β * dlog A (ofUnit t)) :
    KaehlerDeRham.map (IsScalarTower.toAlgHom A v.valuationSubring (ResidueField _)) β =
      dlog A (v.milnorResidue t ht x) := by
  obtain ⟨α', β', h', hβ'⟩ := v.exists_dlog_eq_and_map_eq_dlog_milnorResidue (A := A) t ht x
  rw [← hβ', ← sub_eq_zero, ← _root_.map_sub]
  refine v.map_eq_zero_of_map_add_map_mul_dlog_eq_zero t ht (α := α - α') ?_
  rw [_root_.map_sub, _root_.map_sub, sub_mul, sub_add_sub_comm, ← h, ← h', sub_self]

/-- If the differential symbol of a class of `K_*ᴹ(F)` vanishes, so does that of its residue. -/
theorem dlog_milnorResidue_eq_zero {x : MilnorK F} (hx : dlog A x = 0) :
    dlog A (v.milnorResidue t ht x) = 0 := by
  rw [← v.map_eq_dlog_milnorResidue t ht (α := 0) (β := 0) (by simp [hx]), map_zero]

end Valuation
