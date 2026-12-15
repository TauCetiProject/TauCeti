/-
Copyright (c) 2026 The Tau Ceti contributors and the QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.FixedPart
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Base ideals of systems of effective Weil divisors

Let `X` be a Noetherian integral scheme whose local rings are unique factorization domains, and
let `S` be a set of effective Weil divisors on `X`. The **base ideal** `baseIdeal S hS` is the sum
of the ideal sheaves of the members of `S`; it cuts out the **base scheme** of the system, whose
underlying set is the set of points lying on every member (`mem_support_baseIdeal_iff`). Its order
at a point is the infimum of the orders of the members there (`stalkOrder_baseIdeal`). For a
nonempty system, this order is finite and attained (`exists_stalkOrder_eq_stalkOrder_baseIdeal`),
so the least order of a member gives the multiplicity at a base point. For the empty system the
order is `⊤`.

The fixed part `F` of the system contributes the invertible factor `𝒪(-F)`: the base ideal is the
product of the ideal sheaf of `F` and the base ideal of the moving part
(`baseIdeal_eq_mul_baseIdeal_movingPart`). For a nonempty system, the base locus of the moving
part contains no prime divisor (`notMem_support_baseIdeal_movingPart`), so on a scheme of
dimension at most two it is a finite set of closed points (`finite_support_baseIdeal_movingPart`).
On an open subscheme the base ideal is an effective Cartier divisor exactly when the open misses
the base locus of the moving part (`isEffectiveCartier_comap_baseIdeal_iff`).
When every member of `S` has the same line-bundle class `a`, every member of the moving part has
class `a / [F]` (`weilToLineBundleClassHom_toMul_of_mem_movingPart`).
The blowup that resolves the rational map of a linear system is taken along the
scheme-theoretic base ideal of its moving part.

The systems here are sets of divisors, such as the complete linear systems
`TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.completeLinearSystem`. The base ideal of a
family of sections of a line bundle, defined from their zero ideal sheaves, is
`TauCeti.AlgebraicGeometry.InvertibleSheaf.baseIdeal`.

## References

* P. Hacking, *583C Lecture notes*, §7.2 and Proposition 7.3.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, §7 and Chapter V, §1.

The definitions and proofs adapt `QPainleve/AlgebraicGeometry/WeilDivisor/LinearSystem/BaseIdeal`
and `QPainleve/AlgebraicGeometry/WeilDivisor/LinearSystem/CartierLocus`
from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
-/

public section

open AlgebraicGeometry TopologicalSpace Order

universe u

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  {S : Set (SchemeWeilDivisor X)} (hS : ∀ D ∈ S, 0 ≤ D)

/-- The **base ideal** of a system of effective Weil divisors: the sum of the ideal sheaves of its
members. It cuts out the base scheme of the system. -/
def baseIdeal (S : Set (SchemeWeilDivisor X)) (hS : ∀ D ∈ S, 0 ≤ D) : X.IdealSheafData :=
  ⨆ D : S, D.val.idealSheaf (hS D D.property)

/-- The base ideal is the supremum of the ideal sheaves of the members. -/
theorem baseIdeal_eq_iSup :
    baseIdeal S hS = ⨆ D : S, D.val.idealSheaf (hS D D.property) :=
  (rfl)

/-- The base ideal is contained in an ideal sheaf exactly when the ideal sheaf of every member is.
-/
theorem baseIdeal_le_iff {I : X.IdealSheafData} :
    baseIdeal S hS ≤ I ↔ ∀ D (hD : D ∈ S), D.idealSheaf (hS D hD) ≤ I := by
  rw [baseIdeal, iSup_le_iff, Subtype.forall]

/-- The ideal sheaf of each member is contained in the base ideal. -/
theorem idealSheaf_le_baseIdeal {D : SchemeWeilDivisor X} (hD : D ∈ S) :
    D.idealSheaf (hS D hD) ≤ baseIdeal S hS :=
  (baseIdeal_le_iff hS).mp le_rfl D hD

/-- The empty system has the zero base ideal: its base scheme is all of `X`. -/
@[simp]
theorem baseIdeal_empty (hS : ∀ D ∈ (∅ : Set (SchemeWeilDivisor X)), 0 ≤ D) :
    baseIdeal ∅ hS = ⊥ :=
  le_bot_iff.mp ((baseIdeal_le_iff hS).mpr fun _ hD ↦ hD.elim)

/-- The base ideal of a single effective divisor is its ideal sheaf. -/
@[simp]
theorem baseIdeal_singleton {D : SchemeWeilDivisor X}
    (hS : ∀ E ∈ ({D} : Set (SchemeWeilDivisor X)), 0 ≤ E) :
    baseIdeal {D} hS = D.idealSheaf (hS D rfl) :=
  le_antisymm ((baseIdeal_le_iff hS).mpr fun _ hE ↦ by subst hE; exact le_rfl)
    (idealSheaf_le_baseIdeal hS rfl)

/-- The base locus consists of the points lying on every member of the system. -/
@[simp]
theorem mem_support_baseIdeal_iff {x : X} :
    x ∈ (baseIdeal S hS).support ↔ ∀ D (hD : D ∈ S), x ∈ (D.idealSheaf (hS D hD)).support := by
  rw [baseIdeal, Scheme.IdealSheafData.support_iSup, Closeds.mem_iInf, Subtype.forall]

/-- The generic point of a prime divisor lies outside the base locus exactly when the prime
divisor has coefficient zero in some member. -/
theorem notMem_support_baseIdeal_iff {x : CodimensionOnePoint X} :
    (x : X) ∉ (baseIdeal S hS).support ↔ ∃ D ∈ S, WeilDivisor.coeff D x = 0 := by
  rw [mem_support_baseIdeal_iff]
  push Not
  exact exists_congr fun D ↦
    ⟨fun ⟨hD, hx⟩ ↦ ⟨hD, (coeff_eq_zero_iff_notMem_support D (hS D hD) x).mpr hx⟩,
      fun ⟨hD, hx⟩ ↦ ⟨hD, (coeff_eq_zero_iff_notMem_support D (hS D hD) x).mp hx⟩⟩

/-- The order of the base ideal at a point is the infimum of the orders of the ideal sheaves of
the members. -/
theorem stalkOrder_baseIdeal (x : X) :
    (baseIdeal S hS).stalkOrder x = ⨅ D : S, (D.val.idealSheaf (hS D D.property)).stalkOrder x :=
  Scheme.IdealSheafData.stalkOrder_iSup _ x

/-- In a nonempty system, some member attains the order of the base ideal at a given point. -/
theorem exists_stalkOrder_eq_stalkOrder_baseIdeal (hne : S.Nonempty) (x : X) :
    ∃ D, ∃ hD : D ∈ S, (D.idealSheaf (hS D hD)).stalkOrder x = (baseIdeal S hS).stalkOrder x := by
  have : Nonempty S := hne.to_subtype
  obtain ⟨D, hD⟩ :=
    ENat.exists_eq_iInf fun D : S ↦ (D.val.idealSheaf (hS D D.property)).stalkOrder x
  exact ⟨D, D.property, hD.trans (stalkOrder_baseIdeal hS x).symm⟩

/-- The order of the base ideal of a nonempty system is finite at every point. -/
theorem stalkOrder_baseIdeal_lt_top (hne : S.Nonempty) (x : X) :
    (baseIdeal S hS).stalkOrder x < ⊤ := by
  obtain ⟨D, hD, h⟩ := exists_stalkOrder_eq_stalkOrder_baseIdeal hS hne x
  exact h ▸ (D.isEffectiveCartier_idealSheaf (hS D hD)).stalkOrder_lt_top x

/-- The base ideal of a system is the product of the ideal sheaf of its fixed part and the base
ideal of its moving part. -/
theorem baseIdeal_eq_mul_baseIdeal_movingPart :
    baseIdeal S hS = idealSheaf (WeilDivisor.fixedPart S hS) (WeilDivisor.fixedPart_nonneg hS) *
      baseIdeal (WeilDivisor.movingPart S hS)
        (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS) := by
  set F : SchemeWeilDivisor X := WeilDivisor.fixedPart S hS
  have hF : 0 ≤ F := WeilDivisor.fixedPart_nonneg hS
  have hM {E : SchemeWeilDivisor X} (hE : E ∈ WeilDivisor.movingPart S hS) : 0 ≤ E :=
    WeilDivisor.nonneg_of_mem_movingPart hS hE
  -- Both sides are least upper bounds: compare the ideal sheaves above each of them, using that
  -- the ideal sheaf of a member `E + F` is the product of those of `E` and `F`.
  refine eq_of_forall_ge_iff fun I ↦ ?_
  rw [mul_comm, ← Scheme.IdealSheafData.le_colon_iff, baseIdeal_le_iff, baseIdeal_le_iff]
  simp only [Scheme.IdealSheafData.le_colon_iff, WeilDivisor.mem_movingPart_iff]
  refine ⟨fun h E hE ↦ ?_, fun h D hD ↦ ?_⟩
  · rw [← idealSheaf_add E F (hM ((WeilDivisor.mem_movingPart_iff hS).mpr hE)) hF]
    exact h _ hE
  · obtain ⟨E, hE, rfl⟩ : D ∈ (· + F) '' WeilDivisor.movingPart S hS := by
      rwa [WeilDivisor.image_add_fixedPart_movingPart]
    exact (idealSheaf_add E F (hM hE) hF).trans_le (h E ((WeilDivisor.mem_movingPart_iff hS).mp hE))

/-- The base locus of the moving part of a nonempty system contains no codimension-one point. -/
theorem notMem_support_baseIdeal_movingPart (hne : S.Nonempty) (x : CodimensionOnePoint X) :
    (x : X) ∉ (baseIdeal (WeilDivisor.movingPart S hS)
      (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS)).support :=
  (notMem_support_baseIdeal_iff _).mpr (WeilDivisor.exists_mem_movingPart_coeff_eq_zero hne hS x)

/-- On a scheme of dimension at most two, the base locus of the moving part of a nonempty system
consists of closed points. -/
theorem support_baseIdeal_movingPart_subset_closedPoints (hne : S.Nonempty)
    (hX : topologicalKrullDim X ≤ 2) :
    ↑(baseIdeal (WeilDivisor.movingPart S hS)
      (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS)).support ⊆ closedPoints X := by
  intro x hx
  have hdim (y : X) : coheight y ≤ (2 : ℕ) :=
    WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim y).trans hX)
  -- The point lies on a member of the moving part, an effective Cartier divisor, so it is not the
  -- generic point; it is not a prime divisor either, so its codimension is exactly two.
  obtain ⟨D, hD⟩ := (WeilDivisor.movingPart_nonempty_iff hS).mpr hne
  have hxD := (mem_support_baseIdeal_iff _).mp hx D hD
  have hxgen : x ≠ genericPoint X := fun h ↦
    (isEffectiveCartier_idealSheaf D
      (WeilDivisor.nonneg_of_mem_movingPart hS hD)).genericPoint_notMem_support (h ▸ hxD)
  have hne₁ : coheight x ≠ 1 := fun h ↦ notMem_support_baseIdeal_movingPart hS hne ⟨x, h⟩ hx
  have hge₁ : 1 ≤ coheight x :=
    one_le_iff_pos.mpr (coheight_pos.mpr (hxgen ∘ Scheme.eq_genericPoint_of_isMax))
  have hge₂ : 2 ≤ coheight x :=
    (ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr (lt_of_le_of_ne hge₁ (Ne.symm hne₁))
  exact isClosed_singleton_of_forall_coheight_le_of_coheight_eq hdim (le_antisymm (hdim x) hge₂)

/-- On a scheme of dimension at most two, the base locus of the moving part of a nonempty system
is finite. -/
theorem finite_support_baseIdeal_movingPart (hne : S.Nonempty) (hX : topologicalKrullDim X ≤ 2) :
    (↑(baseIdeal (WeilDivisor.movingPart S hS)
      (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS)).support : Set X).Finite :=
  (Closeds.isClosed _).finite_of_subset_closedPoints
    (support_baseIdeal_movingPart_subset_closedPoints hS hne hX)

/-- **The Cartier locus of a base ideal.** For a nonempty system, the restriction of the base
ideal to an open subscheme `U` is an effective Cartier divisor exactly when `U` misses the base
locus of the moving part. -/
theorem isEffectiveCartier_comap_baseIdeal_iff (hne : S.Nonempty) (U : X.Opens) :
    ((baseIdeal S hS).comap U.ι).IsEffectiveCartier ↔
      Disjoint (U : Set X) (baseIdeal (WeilDivisor.movingPart S hS)
        (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS)).support := by
  set M := baseIdeal (WeilDivisor.movingPart S hS) (fun _ ↦ WeilDivisor.nonneg_of_mem_movingPart hS)
  set F := idealSheaf (WeilDivisor.fixedPart S hS) (WeilDivisor.fixedPart_nonneg hS)
  have hF : (F.comap U.ι).IsEffectiveCartier := (isEffectiveCartier_idealSheaf _ _).comap U.ι
  rw [baseIdeal_eq_mul_baseIdeal_movingPart hS, Scheme.IdealSheafData.comap_mul]
  refine ⟨fun h ↦ Set.disjoint_left.mpr fun x hxU hxM ↦ ?_, fun h ↦ ?_⟩
  · -- Cancelling the Cartier factor `F` leaves an effective Cartier divisor `M|_U`, whose
    -- support would contain a prime divisor through `x`.
    have hM := h.colon hF.locallyPrincipal fun _ ↦ Ideal.mul_le_left
    rw [hF.mul_colon_cancel_left] at hM
    have hx : (⟨x, hxU⟩ : U.toScheme) ∈ ((M.comap U.ι).support : Set U.toScheme) := by
      rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
      exact hxM
    obtain ⟨p, hp, -⟩ := hM.mem_support_iff_exists_codimensionOnePoint.mp hx
    apply notMem_support_baseIdeal_movingPart hS hne (p.mapOfIsOpenImmersion U.ι)
    rw [CodimensionOnePoint.coe_mapOfIsOpenImmersion]
    rwa [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
      Set.mem_preimage] at hp
  · have hM : M.comap U.ι = ⊤ := (Scheme.IdealSheafData.comap_eq_top_iff _ _).mpr <|
      top_unique fun x _ ↦ Set.disjoint_left.mp h x.property
    rwa [hM, ← Scheme.IdealSheafData.one_eq_top, mul_one]

/-- The members of the moving part of a system whose members all have line-bundle class `a` have
class `a / [F]`, where `F` is the fixed part. -/
theorem weilToLineBundleClassHom_toMul_of_mem_movingPart {a : LineBundleClass X}
    (hclass : ∀ D ∈ S, (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a)
    {E : SchemeWeilDivisor X} (hE : E ∈ WeilDivisor.movingPart S hS) :
    (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul = a /
      (Scheme.CartierDivisor.weilToLineBundleClassHom X (WeilDivisor.fixedPart S hS)).toMul := by
  have h := hclass _ ((WeilDivisor.mem_movingPart_iff hS).mp hE)
  rw [map_add, toMul_add] at h
  exact eq_div_iff_mul_eq'.mpr h

end

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
