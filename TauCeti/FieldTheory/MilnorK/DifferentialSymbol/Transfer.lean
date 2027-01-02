/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
public import TauCeti.RingTheory.MilnorK.Transfer.Finite
import Mathlib.Algebra.Field.Shrink
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.RingTheory.Kaehler.FormallyEtale
import TauCeti.RingTheory.Trace.NormalClosure

/-!
# Differential symbols and transfers

Let `E / k` be a finite extension of fields over a ring `A`, and let `B` be a basis of `Ω[k⁄A]`
whose image in `Ω[E⁄A]` is a basis `B'`. So `Ω[E⁄k] = 0`, and `E / k` is separable. Over a normal
closure `M` of `E / k`, the transfer `N_{E/k} : K_nᴹ(E) → K_nᴹ(k)` is the sum over the embeddings
`E → M`, and these act on forms through their coefficients in the bases given by `B`. Hence the
coefficients of `dlog (N_{E/k} y)` are the traces of those of `dlog y`.

If a differential form of `F` becomes a differential symbol over a finite extension `L`, it follows
that its multiple by `[L : F]` is a differential symbol over `F`. This holds in every characteristic
(`TauCeti.MilnorK.exists_dlog_eq_finrank_nsmul`).

## Main results

* `TauCeti.MilnorK.repr_dlog_transfer`: the coefficients of the differential symbol of a transfer
  are the traces of those of the differential symbol.
* `TauCeti.MilnorK.exists_dlog_eq_finrank_nsmul`: if a form `ω` of `F` becomes a differential symbol
  over an extension `L`, then `[L : F] ω` is a differential symbol.
-/

public section

open KaehlerDifferential Module

universe u

namespace TauCeti.MilnorK

section Coordinates

variable {A ι : Type*} {k E : Type u} [CommRing A] [Field k] [Field E] [Algebra A k] [Algebra A E]
  [Algebra k E] [IsScalarTower A k E] {B : Basis ι k Ω[k⁄A]} {B' : Basis ι E Ω[E⁄A]}

/-- **The differential symbol of a transfer.** Let `E / k` be a field extension, and let `B` be a
basis of `Ω[k⁄A]` whose image is a basis `B'` of `Ω[E⁄A]`. The coefficients of the differential
symbol of `N_{E/k}(y)` are the traces of those of the differential symbol of `y`. If `E / k` is
infinite, both the transfer and the trace are zero by definition. -/
theorem repr_dlog_transfer [LinearOrder ι]
    (h : ∀ i, mapSemilinear (IsScalarTower.toAlgHom A k E) (B i) = B' i) {n : ℕ} (y : degree E n)
    (t : Finset ι) :
    B.ExteriorAlgebra.repr (dlog A (transfer k E n y : MilnorK k)) t =
      Algebra.trace k E (B'.ExteriorAlgebra.repr (dlog A (y : MilnorK E)) t) := by
  by_cases hfin : FiniteDimensional k E
  swap
  · simp [transfer_of_not_finiteDimensional hfin, Algebra.trace_eq_zero_of_not_exists_basis _
      fun ⟨_, ⟨b⟩⟩ ↦ hfin (.of_basis b)]
  -- `Ω[E⁄k] = 0`, as `E ⊗[k] Ω[k⁄A] → Ω[E⁄A]` carries a basis to a basis.
  have hbij := bijective_mapBaseChange_of_basis B B' fun i ↦ by
    rw [← mapSemilinear_toAlgHom_apply, h]
  have : Algebra.FormallyUnramified k E :=
    ⟨(subsingleton_kaehlerDifferential_iff_range_mapBaseChange_eq_top A k E).2
      (LinearMap.range_eq_top.2 hbij.2)⟩
  have : Algebra.IsSeparable k E := Algebra.FormallyUnramified.isSeparable k E
  -- Compare both sides over a normal closure `M`, where both are sums over the embeddings of `E`.
  let M := IntermediateField.normalClosure k E (AlgebraicClosure k)
  have hM (y : E) : ((minpoly k y).map (algebraMap k M)).Splits := by
    let σ : E →ₐ[k] M := (normalClosure.algHomEquiv k E _).symm (IsAlgClosed.lift)
    rw [← minpoly.algHom_eq σ σ.injective]
    exact Normal.splits inferInstance _
  have := Algebra.FormallyEtale.of_isSeparable k M
  let B'' := kaehlerBasisOfFormallyEtale A k M B
  have hB'' (i : ι) : mapSemilinear (IsScalarTower.toAlgHom A k M) (B i) = B'' i := by
    rw [mapSemilinear_toAlgHom_apply, kaehlerBasisOfFormallyEtale_apply]
  have hσ (σ : E →ₐ[k] M) (i : ι) : mapSemilinear (σ.restrictScalars A) (B' i) = B'' i := by
    have hcomp : (σ.restrictScalars A).comp (IsScalarTower.toAlgHom A k E) =
        IsScalarTower.toAlgHom A k M := by
      ext
      simp
    rw [← h, ← mapSemilinear_comp_apply, hcomp, hB'']
  have hres := congrArg (fun z : degree M n ↦ B''.ExteriorAlgebra.repr (dlog A (z : MilnorK M)) t)
    (degreeMap_algebraMap_transfer_of_splits hM y)
  simp only [Algebra.IsSeparable.finInsepDegree_eq, one_smul, coe_degreeMap, Submodule.coe_sum,
    map_sum, sum_apply] at hres
  have hrepr {K : Type u} [Field K] [Algebra A K] {C : Basis ι K Ω[K⁄A]} {f : K →ₐ[A] M}
      (hf : ∀ i, mapSemilinear f (C i) = B'' i) (z : MilnorK K) :
      B''.ExteriorAlgebra.repr (dlog A (map (f : K →+* M) z)) t =
        f (C.ExteriorAlgebra.repr (dlog A z) t) := by
    rw [← map_dlog, KaehlerDeRham.map_eq_semilinearMap,
      ExteriorAlgebra.repr_semilinearMap_apply _ C B'' hf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine (algebraMap k M).injective ?_
  rw [normalClosure.algebraMap_trace_eq_sum, ← IsScalarTower.toAlgHom_apply A, ← hrepr hB'',
    IsScalarTower.coe_toAlgHom, hres]
  exact Finset.sum_congr rfl fun σ _ ↦ hrepr (hσ σ) y

end Coordinates

section Norm

variable {A L : Type*} {F : Type u} [CommRing A] [Field F] [Algebra A F] [Field L] [Algebra F L]
  [Algebra A L] [IsScalarTower A F L]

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
  swap
  · have h0 : (finrank F L : F) = 0 := by
      have h1 := Algebra.trace_algebraMap (S := L) (1 : F)
      rwa [Algebra.trace_eq_zero_of_not_isSeparable hsep, LinearMap.zero_apply, eq_comm,
        nsmul_one] at h1
    exact ⟨0, zero_mem _, by rw [map_zero, ← Nat.cast_smul_eq_nsmul F, h0, zero_smul]⟩
  -- Replace `L` by an isomorphic field `E` in the universe of `F`, over which the transfer exists.
  have : Small.{u} L := Module.Finite.small F L
  let E := Shrink.{u} L
  let e : L ≃ₐ[F] E := (Shrink.algEquiv F L).symm
  have : IsScalarTower A F E := .of_algebraMap_eq fun a ↦ by
    rw [← e.commutes, ← IsScalarTower.algebraMap_apply]
    exact ((Shrink.algEquiv A L).symm.commutes a).symm
  have : Algebra.IsSeparable F E := AlgEquiv.Algebra.isSeparable e
  have := Algebra.FormallyEtale.of_isSeparable F E
  have hx' : map (e.toAlgHom.restrictScalars A : L →+* E) x ∈ degree E n := map_mem_degree _ hx
  have h' : dlog A (map (e.toAlgHom.restrictScalars A : L →+* E) x) =
      KaehlerDeRham.map (IsScalarTower.toAlgHom A F E) ω := by
    rw [← map_dlog, h, KaehlerDeRham.map_restrictScalars_map_toAlgHom]
  obtain ⟨ι, B, -, -⟩ := KaehlerDifferential.exists_basis_D A F
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have hB (i) : mapSemilinear (IsScalarTower.toAlgHom A F E) (B i) =
      kaehlerBasisOfFormallyEtale A F E B i := by
    rw [mapSemilinear_toAlgHom_apply, kaehlerBasisOfFormallyEtale_apply]
  refine ⟨transfer F E n ⟨_, hx'⟩, SetLike.coe_mem _, B.ExteriorAlgebra.ext_elem fun t ↦ ?_⟩
  rw [repr_dlog_transfer hB, h', KaehlerDeRham.map_eq_semilinearMap,
    ExteriorAlgebra.repr_semilinearMap_apply _ B _ hB, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    IsScalarTower.toAlgHom_apply, Algebra.trace_algebraMap, map_nsmul, smul_apply,
    e.toLinearEquiv.finrank_eq]

end Norm

end TauCeti.MilnorK
