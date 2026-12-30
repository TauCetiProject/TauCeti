/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.Transfer.Tower
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Kaehler.DeRham.FormallySmooth

/-!
# Descent of differential symbols

Let `ω` be a differential form of a ring `F` over a base ring `A`. To show that `ω` is a
differential symbol one may first pass to an extension `K` of `F` with many roots. This file has
three general steps of the way back:

* if the pullback of `ω` to `K` is the differential symbol of a class that is defined over a
  subring `E` over which `K` is faithful and formally smooth, for instance a subfield over which `K`
  is separable, then the pullback of `ω` to `E` is its differential symbol, since the forms on `E`
  embed in those on `K`;
* if `L / F` is a finite separable extension of fields and the pullback of `ω` to `L` is the
  differential symbol of `x`, then `[L : F] ω` is that of the transfer of `x`, since the image of
  the transfer in a splitting field is the sum of the conjugates of `x`;
* in characteristic `p`, if a multiple `m ω` with `m` prime to `p` is a differential symbol, then so
  is `ω`, since `p ω = 0`.

## Main results

* `TauCeti.MilnorK.dlog_eq_map_of_dlog_map_eq_map`: descent along a formally smooth extension.
* `TauCeti.MilnorK.dlog_eq_finrank_nsmul_of_map_eq_sum`: the differential symbol of a class that
  becomes a sum of conjugates in a splitting field.
* `TauCeti.MilnorK.dlog_towerTransfer`: the differential symbol of a transfer.
* `TauCeti.MilnorK.exists_dlog_zsmul_eq_of_coprime`: division by integers prime to `p`.
-/

public section

open KaehlerDifferential

namespace TauCeti.MilnorK

/-- **Descent of differential symbols along a formally smooth extension.** Let `K` be a faithful
formally smooth `E`-algebra over `F`, for instance a separable extension of fields, let `Ω[E⁄A]` be
projective, and let `ω` be a form on `F`. If the differential symbol of the
image of `y ∈ K_*ᴹ(E)` over `K` is the pullback of `ω` to `K`, then the differential symbol of `y`
is the pullback of `ω` to `E`. -/
theorem dlog_eq_map_of_dlog_map_eq_map {A F E K : Type*} [CommRing A] [CommRing F] [CommRing E]
    [CommRing K] [Algebra A F] [Algebra A E] [Algebra A K] [Algebra F E] [Algebra F K] [Algebra E K]
    [IsScalarTower A F E] [IsScalarTower A F K] [IsScalarTower A E K] [IsScalarTower F E K]
    [Algebra.FormallySmooth E K] [FaithfulSMul E K] [Module.Projective E Ω[E⁄A]]
    {ω : ExteriorAlgebra F Ω[F⁄A]} {y : MilnorK E}
    (h : dlog A (map (algebraMap E K) y) = KaehlerDeRham.map (IsScalarTower.toAlgHom A F K) ω) :
    dlog A y = KaehlerDeRham.map (IsScalarTower.toAlgHom A F E) ω := by
  apply KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth (R := A) (A := E) (B := K)
  have hc : IsScalarTower.toAlgHom A E K = (IsScalarTower.toAlgHom F E K).restrictScalars A := by
    ext; simp
  rw [map_dlog, IsScalarTower.coe_toAlgHom, h, hc, KaehlerDeRham.map_restrictScalars_map_toAlgHom]

section Norm

variable {A : Type*} [CommRing A]

/-- **The norm argument for differential symbols.** Let `L / F` be a finite extension and `M / F` a
separable extension that splits the minimal polynomials of the elements of `L`, so that `L / F` is
separable too. Suppose that the pullback of `ω` to `L` is the differential symbol of `x`. If the
image of `z` over `M` is the sum of the conjugates of `x`, then the differential symbol of `z` is
`[L : F] ω`. -/
theorem dlog_eq_finrank_nsmul_of_map_eq_sum {F L M : Type*} [Field F] [Field L] [Field M]
    [Algebra A F] [Algebra A L] [Algebra A M] [Algebra F L] [Algebra F M] [IsScalarTower A F L]
    [IsScalarTower A F M] [FiniteDimensional F L] [Algebra.IsSeparable F M]
    (hM : ∀ y : L, ((minpoly F y).map (algebraMap F M)).Splits)
    {ω : ExteriorAlgebra F Ω[F⁄A]} {x : MilnorK L} {z : MilnorK F}
    (hx : dlog A x = KaehlerDeRham.map (IsScalarTower.toAlgHom A F L) ω)
    (hz : map (algebraMap F M) z = ∑ σ : L →ₐ[F] M, map (σ : L →+* M) x) :
    dlog A z = Module.finrank F L • ω := by
  have : Algebra.IsSeparable F L := ⟨fun y ↦ by
    have hy : IsIntegral F y := .of_finite F y
    -- The minimal polynomial of `y` is that of a root in `M`.
    obtain ⟨r, hr⟩ := (hM y).exists_eval_eq_zero (by
      rw [Polynomial.degree_map]
      exact (minpoly.degree_pos hy).ne')
    rw [Polynomial.eval_map_algebraMap] at hr
    rw [IsSeparable, minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hy) hr
      (minpoly.monic hy)]
    exact Algebra.IsSeparable.isSeparable F r⟩
  have : Algebra.FormallyEtale F M := .of_isSeparable F M
  apply KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth (R := A) (A := F) (B := M)
  have hσ (σ : L →ₐ[F] M) : dlog A (map (σ : L →+* M) x) =
      KaehlerDeRham.map (IsScalarTower.toAlgHom A F M) ω := by
    rw [← AlgHom.coe_restrictScalars A σ, ← map_dlog, hx,
      KaehlerDeRham.map_restrictScalars_map_toAlgHom]
  rw [map_dlog, IsScalarTower.coe_toAlgHom, hz, map_sum, Finset.sum_congr rfl fun σ _ ↦ hσ σ,
    Finset.sum_const, Finset.card_univ, AlgHom.card_of_splits F L M hM, map_nsmul]

universe u

/-- **The differential symbol of a transfer.** If the pullback of `ω` to a finite separable
extension `L / E` is the differential symbol of `y`, then the differential symbol of the transfer of
`y` is `[L : E] ω`. -/
theorem dlog_towerTransfer {E L : Type u} [Field E] [Field L] [Algebra A E] [Algebra E L]
    [Algebra A L] [IsScalarTower A E L] [FiniteDimensional E L] [Algebra.IsSeparable E L]
    {l : List L} (h : IntermediateField.adjoin E {b | b ∈ l} = ⊤) {n : ℕ} (y : degree L n)
    {ω : ExteriorAlgebra E Ω[E⁄A]}
    (hy : dlog A (y : MilnorK L) = KaehlerDeRham.map (IsScalarTower.toAlgHom A E L) ω) :
    dlog A (towerTransfer h n y : MilnorK E) = Module.finrank E L • ω := by
  let M := SeparableClosure E
  let : Algebra A M := ((algebraMap E M).comp (algebraMap A E)).toAlgebra
  have : IsScalarTower A E M := .of_algebraMap_eq fun _ ↦ rfl
  have hM (y : L) : ((minpoly E y).map (algebraMap E M)).Splits :=
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable E y)
  refine dlog_eq_finrank_nsmul_of_map_eq_sum hM hy ?_
  have key := congrArg Subtype.val (degreeMap_algebraMap_towerTransfer_of_splits h hM y)
  simpa only [Algebra.IsSeparable.finInsepDegree_eq, one_smul, AddSubmonoidClass.coe_finsetSum,
    coe_degreeMap] using key

end Norm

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
