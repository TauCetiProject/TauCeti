/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.MapSemilinear
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import Mathlib.RingTheory.Etale.Field
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.DeRham.Coordinates
import TauCeti.RingTheory.Kaehler.DeRham.FormallySmooth
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.MilnorK.Transfer.Galois
import TauCeti.RingTheory.MilnorK.Transfer.Splits

/-!
# Differential symbols and transfers

Let `E / k` be a finite normal extension of fields over a ring `A`, and let `B` be a basis of
`Ω[k⁄A]` whose image in `Ω[E⁄A]` is a basis `B'`. So `Ω[E⁄k] = 0`, and `E / k` is Galois. The
transfer `N_{E/k} : K_nᴹ(E) → K_nᴹ(k)` followed by the restriction to `E` is the sum over the
Galois group, which acts on the forms of `E` through their coefficients in the basis given by `B'`.
Hence the coefficients of `dlog (N_{E/k} y)` are the traces of those of `dlog y`.

If a differential form of `F` becomes a differential symbol over a finite extension `L`, a norm
argument shows that its multiple by `[L : F]` is a differential symbol over `F`. This holds in every
characteristic (`TauCeti.MilnorK.exists_dlog_eq_finrank_nsmul`).

## Main results

* `TauCeti.MilnorK.algebraMap_repr_dlog_transfer`: the coefficients of the differential symbol of a
  transfer are the sums of the conjugates of those of the differential symbol.
* `TauCeti.MilnorK.exists_dlog_eq_finrank_nsmul`: if a form `ω` of `F` becomes a differential symbol
  over an extension `L`, then `[L : F] ω` is a differential symbol.
-/

public section

open KaehlerDifferential

universe u

namespace TauCeti.MilnorK

section Coordinates

variable {A ι : Type*} {k E : Type u} [CommRing A] [Field k] [Field E] [Algebra A k] [Algebra A E]
  [Algebra k E] [IsScalarTower A k E] {B : Module.Basis ι k Ω[k⁄A]} {B' : Module.Basis ι E Ω[E⁄A]}

/-- **The differential symbol of a transfer.** Let `E / k` be a finite normal extension, and let `B`
be a basis of `Ω[k⁄A]` whose image is a basis `B'` of `Ω[E⁄A]`. The coefficients of the differential
symbol of `N_{E/k}(y)` are the traces of those of the differential symbol of `y`. -/
theorem algebraMap_repr_dlog_transfer [LinearOrder ι] [FiniteDimensional k E] [Normal k E]
    (h : ∀ i, mapSemilinear (IsScalarTower.toAlgHom A k E) (B i) = B' i) {n : ℕ} (y : degree E n)
    (t : Finset ι) :
    algebraMap k E (B.ExteriorAlgebra.repr (dlog A (transfer k E n y : MilnorK k)) t) =
      ∑ σ : E ≃ₐ[k] E, σ (B'.ExteriorAlgebra.repr (dlog A (y : MilnorK E)) t) := by
  -- `Ω[E⁄k] = 0`, as `E ⊗[k] Ω[k⁄A] → Ω[E⁄A]` carries a basis to a basis.
  have hbij := bijective_mapBaseChange_of_basis B B' fun i ↦ by
    rw [← mapSemilinear_toAlgHom_apply, h]
  have : Algebra.FormallyUnramified k E :=
    ⟨(subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top A k E).2
      (LinearMap.range_eq_top.2 hbij.2)⟩
  have : Algebra.IsSeparable k E := Algebra.FormallyUnramified.isSeparable k E
  have : IsGalois k E := ⟨⟩
  obtain ⟨l, hl⟩ := IntermediateField.exists_adjoin_list_eq_top k E
  have hσ (σ : E ≃ₐ[k] E) (i : ι) :
      mapSemilinear (σ.toAlgHom.restrictScalars A) (B' i) = B' i := by
    have hcomp : (σ.toAlgHom.restrictScalars A).comp (IsScalarTower.toAlgHom A k E) =
        IsScalarTower.toAlgHom A k E := by
      ext
      simp
    rw [← h, ← mapSemilinear_comp_apply, hcomp]
  have hres := congrArg (fun z : degree E n ↦ B'.ExteriorAlgebra.repr (dlog A (z : MilnorK E)) t)
    (degreeMap_algebraMap_towerTransfer_eq_sum hl n y)
  simp only [← transfer_eq_towerTransfer hl, coe_degreeMap, Submodule.coe_sum,
    map_sum, sum_apply] at hres
  rw [← IsScalarTower.toAlgHom_apply A, ← KaehlerDeRham.repr_map h, map_dlog,
    IsScalarTower.coe_toAlgHom, hres]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hmap := KaehlerDeRham.repr_map (hσ σ) (dlog A (y : MilnorK E)) t
  rw [map_dlog] at hmap
  -- Restricting the scalars of `σ` does not change the underlying ring homomorphism.
  exact hmap

end Coordinates

section Norm

open IntermediateField Module

variable {A F L : Type*} [CommRing A] [Field F] [Algebra A F] [Field L] [Algebra F L]
  [Algebra A L] [IsScalarTower A F L]

/-- The norm argument for a finite separable extension `L / F`; see
`exists_dlog_eq_finrank_nsmul`. -/
private theorem exists_dlog_eq_finrank_nsmul_of_isSeparable [FiniteDimensional F L]
    [Algebra.IsSeparable F L] {n : ℕ} {ω : ExteriorAlgebra F Ω[F⁄A]} {x : MilnorK L}
    (hx : x ∈ degree L n) (h : dlog A x = KaehlerDeRham.map (IsScalarTower.toAlgHom A F L) ω) :
    ∃ y ∈ degree F n, dlog A y = finrank F L • ω := by
  classical
  obtain ⟨a, ha⟩ := Field.exists_primitive_element F L
  have hint : IsIntegral F a := .of_finite F a
  -- Transport `x` to the simple extension `F⟮a⟯ = L`, and take its norm.
  let e : L ≃ₐ[F] F⟮a⟯ := topEquiv.symm.trans (equivOfEq ha.symm)
  have hx' : map (e.toAlgHom.restrictScalars A : L →+* F⟮a⟯) x ∈ degree F⟮a⟯ n :=
    map_mem_degree _ hx
  have h' : dlog A (map (e.toAlgHom.restrictScalars A : L →+* F⟮a⟯) x) =
      KaehlerDeRham.map (IsScalarTower.toAlgHom A F F⟮a⟯) ω := by
    rw [← map_dlog, h, KaehlerDeRham.map_restrictScalars_map_toAlgHom]
  refine ⟨simpleTransfer hint n ⟨_, hx'⟩, (simpleTransfer hint n ⟨_, hx'⟩).property, ?_⟩
  -- Compare both sides over a separable closure `M`, where the norm is the sum of the conjugates.
  let M := SeparableClosure F
  let : Algebra A M := ((algebraMap F M).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F M := .of_algebraMap_eq fun _ ↦ rfl
  have hsplits (y : F⟮a⟯) : ((minpoly F y).map (algebraMap F M)).Splits :=
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable F y)
  have key := congrArg Subtype.val (degreeMap_algebraMap_simpleTransfer_of_splits hint
    (L := M) (IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable F a)) ⟨_, hx'⟩)
  simp only [Algebra.IsSeparable.finInsepDegree_eq, one_smul, finsum_eq_sum_of_fintype,
    AddSubmonoidClass.coe_finsetSum, coe_degreeMap] at key
  have : Algebra.FormallyEtale F M := .of_isSeparable F M
  apply KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth (R := A) (A := F) (B := M)
  have hσ (σ : F⟮a⟯ →ₐ[F] M) : dlog A (map (σ : F⟮a⟯ →+* M)
      (map (e.toAlgHom.restrictScalars A : L →+* F⟮a⟯) x)) =
      KaehlerDeRham.map (IsScalarTower.toAlgHom A F M) ω := by
    rw [← AlgHom.coe_restrictScalars A σ, ← map_dlog, h',
      KaehlerDeRham.map_restrictScalars_map_toAlgHom]
  have hsum : dlog A (map (algebraMap F M) (simpleTransfer hint n ⟨_, hx'⟩ : MilnorK F)) =
      Fintype.card (F⟮a⟯ →ₐ[F] M) • KaehlerDeRham.map (IsScalarTower.toAlgHom A F M) ω := by
    simp only [key, map_sum, hσ, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card (F⟮a⟯ →ₐ[F] M) = finrank F L :=
    (AlgHom.card_of_splits F F⟮a⟯ M hsplits).trans e.toLinearEquiv.finrank_eq.symm
  rw [map_dlog, IsScalarTower.coe_toAlgHom, hsum, hcard, map_nsmul]

/-- **The norm argument for differential symbols.** Let `L / F` be a field extension and let `ω` be
a differential form of `F` over `A`. If the pullback of `ω` to `L` is the differential symbol of a
class of `K_nᴹ(L)`, then `[L : F] ω` is the differential symbol of a class of `K_nᴹ(F)`. Here
`[L : F]` is `finrank F L`, which is `0` for an infinite extension. The statement has content only
when `L / F` is finite separable, since otherwise `[L : F]` vanishes in `F`. -/
theorem exists_dlog_eq_finrank_nsmul {n : ℕ} {ω : ExteriorAlgebra F Ω[F⁄A]} {x : MilnorK L}
    (hx : x ∈ degree L n) (h : dlog A x = KaehlerDeRham.map (IsScalarTower.toAlgHom A F L) ω) :
    ∃ y ∈ degree F n, dlog A y = finrank F L • ω := by
  by_cases hfin : FiniteDimensional F L
  swap
  · exact ⟨0, zero_mem _, by rw [map_zero, finrank_of_not_finite hfin, zero_smul]⟩
  by_cases hsep : Algebra.IsSeparable F L
  · exact exists_dlog_eq_finrank_nsmul_of_isSeparable hx h
  · have h0 : (finrank F L : F) = 0 := by
      have h1 := Algebra.trace_algebraMap (S := L) (1 : F)
      rwa [Algebra.trace_eq_zero_of_not_isSeparable hsep, LinearMap.zero_apply, eq_comm,
        nsmul_one] at h1
    exact ⟨0, zero_mem _, by rw [map_zero, ← Nat.cast_smul_eq_nsmul F, h0, zero_smul]⟩

end Norm

end TauCeti.MilnorK
