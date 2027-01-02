/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.MapSemilinear
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import Mathlib.RingTheory.Unramified.Field
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.Kaehler.DeRham.Coordinates
import TauCeti.RingTheory.MilnorK.Transfer.Galois

/-!
# The differential symbol of a transfer

Let `E / k` be a finite normal extension of fields over a ring `A`, and let `B` be a basis of
`Ω[k⁄A]` whose image in `Ω[E⁄A]` is a basis `B'`. So `Ω[E⁄k] = 0`, and `E / k` is Galois. The
transfer `N_{E/k} : K_nᴹ(E) → K_nᴹ(k)` followed by the restriction to `E` is the sum over the
Galois group, which acts on the forms of `E` through their coefficients in the basis given by `B'`.
Hence the coefficients of `dlog (N_{E/k} y)` are the traces of those of `dlog y`.

## Main results

* `TauCeti.MilnorK.algebraMap_repr_dlog_transfer`: the coefficients of the differential symbol of a
  transfer are the sums of the conjugates of those of the differential symbol.
-/

public section

open KaehlerDifferential

universe u

namespace TauCeti.MilnorK

variable {A ι : Type*} {k E : Type u} [CommRing A] [Field k] [Field E] [Algebra A k] [Algebra A E]
  [Algebra k E] [IsScalarTower A k E] {B : Module.Basis ι k Ω[k⁄A]} {B' : Module.Basis ι E Ω[E⁄A]}

/-- If a basis of `Ω[k⁄A]` maps to a basis of `Ω[E⁄A]`, then the algebraic extension `E / k` is
separable, as `Ω[E⁄k] = 0`. -/
private theorem isSeparable_of_mapSemilinear_basis_eq [FiniteDimensional k E]
    (h : ∀ i, mapSemilinear (IsScalarTower.toAlgHom A k E) (B i) = B' i) :
    Algebra.IsSeparable k E := by
  have h0 : KaehlerDifferential.map A k E E = 0 := B'.ext fun i ↦ by
    rw [← h, mapSemilinear_toAlgHom_apply, LinearMap.zero_apply,
      ← one_smul E (KaehlerDifferential.map A A k E (B i)), ← mapBaseChange_tmul]
    exact (exact_mapBaseChange_map A k E).apply_apply_eq_zero _
  have : Subsingleton Ω[E⁄k] := subsingleton_of_forall_eq 0 fun ω ↦ by
    obtain ⟨η, rfl⟩ := map_surjective A k E ω
    rw [h0, LinearMap.zero_apply]
  exact (Algebra.FormallyUnramified.iff_isSeparable k E).1 ⟨this⟩

/-- **The differential symbol of a transfer.** Let `E / k` be a finite normal extension, and let `B`
be a basis of `Ω[k⁄A]` whose image is a basis `B'` of `Ω[E⁄A]`. The coefficients of the differential
symbol of `N_{E/k}(y)` are the traces of those of the differential symbol of `y`. -/
theorem algebraMap_repr_dlog_transfer [LinearOrder ι] [FiniteDimensional k E] [Normal k E]
    (h : ∀ i, mapSemilinear (IsScalarTower.toAlgHom A k E) (B i) = B' i) {n : ℕ} (y : degree E n)
    (t : Finset ι) :
    algebraMap k E (B.ExteriorAlgebra.repr (dlog A (transfer k E n y : MilnorK k)) t) =
      ∑ σ : E ≃ₐ[k] E, σ (B'.ExteriorAlgebra.repr (dlog A (y : MilnorK E)) t) := by
  have := isSeparable_of_mapSemilinear_basis_eq h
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

end TauCeti.MilnorK
