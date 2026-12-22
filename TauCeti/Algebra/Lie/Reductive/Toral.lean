/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Reductive.Basic
public import Mathlib.Algebra.Lie.Weights.RootSystem
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.Killing.JordanDecomposition.Representation

/-!
# Toral subalgebras of a reductive Lie algebra

Let `L` be a finite-dimensional reductive Lie algebra over an algebraically closed field of
characteristic zero, so that `L = z(L) ⊕ [L, L]` with `[L, L]` semisimple. The subalgebras
`z(L) ⊕ H` with `H` a Cartan subalgebra of `[L, L]` are written here as
`H.comap (derivedSeriesProj K L)`.

This file recognizes such a subalgebra from a faithful representation `ρ` in which the centre acts
semisimply: an abelian subalgebra `S` has this form as soon as it contains every `ρ`-semisimple
element commuting with one fixed `ad`-semisimple `t`. The Lie algebra of a maximal torus of a
reductive group has this property. The one-dimensionality of the root spaces of `[L, L]` then
bounds the joint eigenspaces of `z(L) ⊕ H` in `L`.

## Main declarations

* `TauCeti.exists_isCartanSubalgebra_eq_comap`: the criterion for an abelian subalgebra to be
  `z(L) ⊕ H`.
* `TauCeti.finrank_le_one_of_forall_exists_lie_eq_smul`: a nonzero joint weight space of `z(L) ⊕ H`
  has dimension at most one.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§6.4, 8.1–8.4
  and 15.3.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open _root_.LieAlgebra LieModule Module

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L]

omit [IsAlgClosed K] in
private theorem ad_derivedSeriesProj_isSemisimple {t : L} (ht : (ad K L t).IsSemisimple) :
    (ad K (derivedSeries K L 1) (derivedSeriesProj K L t)).IsSemisimple := by
  have hD : ∀ d ∈ (derivedSeries K L 1).toSubmodule,
      ad K L t d ∈ (derivedSeries K L 1).toSubmodule := fun d hd ↦ (derivedSeries K L 1).lie_mem hd
  convert ht.restrict hD using 1
  ext d
  have h := derivedSeriesProj_derivedSeries K L ⟨⁅t, (d : L)⁆, hD d d.property⟩
  rw [LieHom.map_lie, derivedSeriesProj_derivedSeries] at h
  exact congrArg Subtype.val h

omit [IsAlgClosed K] in
/-- Elements of `z(L) ⊕ H` commute. -/
private theorem lie_eq_zero_of_mem_comap (H : LieSubalgebra K (derivedSeries K L 1))
    [H.IsCartanSubalgebra] {x y : L} (hx : x ∈ H.comap (derivedSeriesProj K L))
    (hy : y ∈ H.comap (derivedSeriesProj K L)) : ⁅x, y⁆ = 0 := by
  have h : ⁅(⟨_, hx⟩ : H), (⟨_, hy⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
  have h' : derivedSeriesProj K L ⁅x, y⁆ = 0 := by
    rw [LieHom.map_lie]
    exact congrArg Subtype.val h
  have hD : ⁅x, y⁆ ∈ derivedSeries K L 1 := lie_mem_derivedSeries_one x y
  have h2 := derivedSeriesProj_derivedSeries K L ⟨_, hD⟩
  rw [h'] at h2
  exact (congrArg Subtype.val h2).symm

/-- **An abelian subalgebra containing the semisimple centralizer of a semisimple element is
`z(L) ⊕ H` for a Cartan subalgebra `H` of `[L, L]`.** Here `ρ` is a faithful representation of the
reductive Lie algebra `L` in which the centre acts semisimply, `t` is `ad`-semisimple, and `S`
contains every `x` which commutes with `t` and acts semisimply in `ρ`. -/
theorem exists_isCartanSubalgebra_eq_comap {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ End K V) (hρ : Function.Injective ρ)
    (hz : ∀ z ∈ center K L, (ρ z).IsSemisimple)
    (S : LieSubalgebra K L) [IsLieAbelian S] {t : L} (ht : (ad K L t).IsSemisimple)
    (hS : ∀ x, ⁅t, x⁆ = 0 → (ρ x).IsSemisimple → x ∈ S) :
    ∃ H : LieSubalgebra K (derivedSeries K L 1), H.IsCartanSubalgebra ∧
      S = H.comap (derivedSeriesProj K L) := by
  obtain ⟨H, hH, htH⟩ := exists_isCartanSubalgebra_mem_of_isSemisimple_ad
    (ad_derivedSeriesProj_isSemisimple ht)
  refine ⟨H, hH, ?_⟩
  have hle : H.comap (derivedSeriesProj K L) ≤ S := by
    intro x hx
    refine hS x (lie_eq_zero_of_mem_comap H htH hx) ?_
    rw [← centerDerivedEquiv_fst_add_derivedSeriesProj K L x, map_add]
    have hs : (ρ (derivedSeriesProj K L x)).IsSemisimple :=
      ((ρ.comp (derivedSeries K L 1).incl).isSemisimple_apply_iff_isSemisimple_ad
        (hρ.comp Subtype.val_injective) (derivedSeriesProj K L x)).mpr
        (IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra hx)
    refine (hz _ (centerDerivedEquiv K L x).1.property).add_of_commute ?_ hs
    rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew,
      (LieModule.mem_maxTrivSubmodule K L L _).1 (centerDerivedEquiv K L x).1.property, neg_zero,
      map_zero]
  refine le_antisymm (fun y hy ↦ ?_) hle
  rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H.comap (derivedSeriesProj K L)),
    LieSubalgebra.mem_normalizer_iff]
  intro x hx
  have h : ⁅(⟨y, hy⟩ : S), (⟨x, hle hx⟩ : S)⁆ = 0 := trivial_lie_zero _ _ _ _
  rw [show ⁅y, x⁆ = 0 from congrArg Subtype.val h]
  exact zero_mem _

/-- **A nonzero joint weight space of `z(L) ⊕ H` has dimension at most one**, for `H` a Cartan
subalgebra of the derived algebra of a reductive Lie algebra `L`. Here `W` is a space of joint
eigenvectors for `z(L) ⊕ H` on which some element `t` has a nonzero eigenvalue. -/
theorem finrank_le_one_of_forall_exists_lie_eq_smul (H : LieSubalgebra K (derivedSeries K L 1))
    [H.IsCartanSubalgebra] (W : Submodule K L)
    (hW : ∀ x ∈ H.comap (derivedSeriesProj K L), ∃ a : K, ∀ w ∈ W, ⁅x, w⁆ = a • w)
    {t : L} (ht : t ∈ H.comap (derivedSeriesProj K L))
    {a : K} (ha : a ≠ 0) (hta : ∀ w ∈ W, ⁅t, w⁆ = a • w) :
    finrank K W ≤ 1 := by
  let p : W →ₗ[K] derivedSeries K L 1 := (derivedSeriesProj K L : L →ₗ[K] _) ∘ₗ W.subtype
  have hp : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hwc : (w : L) ∈ center K L := by
      rw [← ker_derivedSeriesProj, LieHom.mem_ker]
      exact hw
    have h := hta w w.property
    rw [(LieModule.mem_maxTrivSubmodule K L L _).1 hwc] at h
    exact Subtype.ext ((smul_eq_zero.mp h.symm).resolve_left ha)
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · rw [finrank_zero_of_subsingleton]
    exact zero_le_one
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  choose μ hμ using fun h : H ↦ hW h (coe_mem_comap_derivedSeriesProj_iff.mpr h.property)
  have hmem (w : W) : p w ∈ rootSpace H μ := by
    rw [rootSpace, LieModule.mem_genWeightSpace]
    refine fun h ↦ ⟨1, ?_⟩
    have := congrArg (derivedSeriesProj K L) (hμ h w w.property)
    rw [LieHom.map_lie, derivedSeriesProj_derivedSeries, map_smul] at this
    rw [pow_one, LinearMap.sub_apply, sub_eq_zero]
    exact this
  let α : Weight K H (derivedSeries K L 1) := ⟨μ, fun h ↦ hw <| hp <| by
    have := hmem w
    rw [rootSpace, h] at this
    rw [map_zero]
    exact this⟩
  have hα : α.IsNonZero := by
    intro h0
    have h1 : μ ⟨derivedSeriesProj K L t, ht⟩ = 0 := congrFun h0 _
    have h2 := hμ ⟨derivedSeriesProj K L t, ht⟩ w w.property
    have h3 : ⁅t, (w : L)⁆ = ⁅((derivedSeriesProj K L t : derivedSeries K L 1) : L), (w : L)⁆ := by
      conv_lhs => rw [← centerDerivedEquiv_fst_add_derivedSeriesProj K L t]
      rw [add_lie, ← lie_skew, (LieModule.mem_maxTrivSubmodule K L L _).1
        (centerDerivedEquiv K L t).1.property, neg_zero, zero_add]
    rw [hta w w.property] at h3
    replace h3 := h3.trans (h2.trans (by rw [h1, zero_smul]))
    exact (smul_ne_zero ha fun h ↦ hw (Subtype.ext h)) h3
  rw [← IsKilling.finrank_rootSpace_eq_one α hα]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := p.codRestrict (rootSpace H α).toSubmodule hmem)
    fun a b hab ↦ hp (congrArg Subtype.val hab)

end TauCeti
