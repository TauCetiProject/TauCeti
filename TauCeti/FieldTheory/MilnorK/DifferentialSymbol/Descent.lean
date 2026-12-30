/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Kaehler.DeRham.FormallySmooth

/-!
# Descent of differential symbols

Let `ω` be a differential form of a ring `F` over a base ring `A`. To show that `ω` is a
differential symbol one may first pass to an extension `K` of `F` with many roots. This file has two
general steps of the way back:

* if the pullback of `ω` to `K` is the differential symbol of a class that is defined over a
  subfield `E` over which `K` is separable, then the pullback of `ω` to `E` is its differential
  symbol, since the forms on `E` embed in those on `K`;
* in characteristic `p`, if a multiple `m ω` with `m` prime to `p` is a differential symbol, then so
  is `ω`, since `p ω = 0`.

## Main results

* `TauCeti.MilnorK.dlog_eq_map_of_dlog_map_eq_map`: descent along a separable extension.
* `TauCeti.MilnorK.exists_dlog_zsmul_eq_of_coprime`: division by integers prime to `p`.
-/

public section

open KaehlerDifferential

namespace TauCeti.MilnorK

/-- **Descent of differential symbols along a separable extension.** Let `K / E` be a separable
field extension of `F`-algebras, and let `ω` be a form on `F`. If the differential symbol of the
image of `y ∈ K_*ᴹ(E)` over `K` is the pullback of `ω` to `K`, then the differential symbol of `y`
is the pullback of `ω` to `E`. -/
theorem dlog_eq_map_of_dlog_map_eq_map {A F E K : Type*} [CommRing A] [CommRing F] [Field E]
    [Field K] [Algebra A F] [Algebra A E] [Algebra A K] [Algebra F E] [Algebra F K] [Algebra E K]
    [IsScalarTower A F E] [IsScalarTower A F K] [IsScalarTower A E K] [IsScalarTower F E K]
    [Algebra.IsSeparable E K] {ω : ExteriorAlgebra F Ω[F⁄A]} {y : MilnorK E}
    (h : dlog A (map (algebraMap E K) y) = KaehlerDeRham.map (IsScalarTower.toAlgHom A F K) ω) :
    dlog A y = KaehlerDeRham.map (IsScalarTower.toAlgHom A F E) ω := by
  have : Algebra.FormallyEtale E K := .of_isSeparable E K
  have : FaithfulSMul E K :=
    (faithfulSMul_iff_algebraMap_injective E K).2 (algebraMap E K).injective
  apply KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth (R := A) (A := E) (B := K)
  have hc : IsScalarTower.toAlgHom A E K = (IsScalarTower.toAlgHom F E K).restrictScalars A := by
    ext; simp
  rw [map_dlog, IsScalarTower.coe_toAlgHom, h, hc, KaehlerDeRham.map_restrictScalars_map_toAlgHom]

/-- In characteristic `p`, if `m ω` is a differential symbol for some `m` prime to `p`, then so is
`ω`: the integer `m` is invertible modulo `p`, and `p` kills all forms. -/
theorem exists_dlog_zsmul_eq_of_coprime {A F : Type*} [CommRing A] [CommRing F] [Algebra A F]
    (p : ℕ) [CharP F p] {m : ℕ} (hm : m.Coprime p) {ω : ExteriorAlgebra F Ω[F⁄A]} {z : MilnorK F}
    (hz : dlog A z = m • ω) : ∃ c : ℤ, dlog A (c • z) = ω := by
  obtain ⟨c, d, hcd⟩ := Nat.isCoprime_iff_coprime.2 hm
  have hpω : p • ω = 0 := by rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  refine ⟨c, ?_⟩
  calc dlog A (c • z) = c • (m : ℤ) • ω + d • (p : ℤ) • ω := by
        rw [map_zsmul, hz, natCast_zsmul, natCast_zsmul, hpω, smul_zero, add_zero]
    _ = ω := by rw [smul_smul, smul_smul, ← add_smul, hcd, one_smul]

end TauCeti.MilnorK
