/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Reductive.Basic
public import Mathlib.Algebra.Lie.Weights.RootSystem
import TauCeti.Algebra.Lie.Basic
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

Over any field of characteristic zero, the subalgebras `z(L) ⊕ H` are exactly the Cartan subalgebras
of `L`: a Cartan subalgebra `C` of `L` is the preimage of its image in `[L, L]`, and this image is a
Cartan subalgebra.

## Main declarations

* `TauCeti.comap_map_derivedSeriesProj` and `TauCeti.isCartanSubalgebra_map_derivedSeriesProj`: a
  Cartan subalgebra of `L` is the preimage of its image in `[L, L]`, which is a Cartan subalgebra.
* `LieHom.exists_isCartanSubalgebra_eq_comap`: the criterion for an abelian subalgebra to be
  `z(L) ⊕ H`.
* `LieSubalgebra.finrank_le_one_of_forall_exists_lie_eq_smul`: a nonzero joint weight space of
  `z(L) ⊕ H` has dimension at most one.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory* (1972), §§6.4, 8.1–8.4
  and 15.3.
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open _root_.LieAlgebra LieModule Module

section Cartan

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L]

/-- A Cartan subalgebra of `L` is the preimage of its image under the projection
`L → [L, L]` along the centre, because it contains the centre. -/
theorem comap_map_derivedSeriesProj (C : LieSubalgebra K L) [C.IsCartanSubalgebra] :
    (C.map (derivedSeriesProj K L)).comap (derivedSeriesProj K L) = C := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, hcx⟩ := hx
  have hz : x - c ∈ center K L := by
    rw [← ker_derivedSeriesProj, LieHom.mem_ker, map_sub, sub_eq_zero]
    exact hcx.symm
  have hzC : x - c ∈ C := by
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := C),
      LieSubalgebra.mem_normalizer_iff]
    intro y _
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule K L L _).1 hz y, neg_zero]
    exact zero_mem C
  simpa using add_mem hzC hc

/-- **The Cartan subalgebras of `L` come from those of `[L, L]`**: the image of a Cartan
subalgebra `C` of `L` under the projection `L → [L, L]` along the centre is a Cartan subalgebra. By
`TauCeti.comap_map_derivedSeriesProj`, `C` is its preimage. -/
instance isCartanSubalgebra_map_derivedSeriesProj (C : LieSubalgebra K L) [C.IsCartanSubalgebra] :
    (C.map (derivedSeriesProj K L)).IsCartanSubalgebra where
  nilpotent := by
    have h : C.map (derivedSeriesProj K L) = ((derivedSeriesProj K L).comp C.incl).range := by
      ext x
      simp
    rw [h]
    exact LieHom.isNilpotent_range _
  self_normalizing := by
    refine le_antisymm (fun d hd ↦ ?_) (LieSubalgebra.le_normalizer _)
    rw [← coe_mem_comap_derivedSeriesProj_iff, comap_map_derivedSeriesProj,
      ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := C),
      LieSubalgebra.mem_normalizer_iff]
    intro y hy
    have h := (LieSubalgebra.mem_normalizer_iff _ d).1 hd _ ⟨y, hy, rfl⟩
    rw [← comap_map_derivedSeriesProj C, LieSubalgebra.mem_comap, LieHom.map_lie,
      derivedSeriesProj_derivedSeries]
    exact h

end Cartan

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L]

/-- **An abelian subalgebra containing the semisimple centralizer of a semisimple element is
`z(L) ⊕ H` for a Cartan subalgebra `H` of `[L, L]`.** Here `ρ` is a faithful representation of the
reductive Lie algebra `L` in which the centre acts semisimply, `t` is `ad`-semisimple, and `S`
contains every `x` which commutes with `t` and acts semisimply in `ρ`. -/
theorem _root_.LieHom.exists_isCartanSubalgebra_eq_comap {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ End K V) (hρ : Function.Injective ρ)
    (hz : ∀ z ∈ center K L, (ρ z).IsSemisimple)
    (S : LieSubalgebra K L) [IsLieAbelian S] {t : L} (ht : (ad K L t).IsSemisimple)
    (hS : ∀ x, ⁅t, x⁆ = 0 → (ρ x).IsSemisimple → x ∈ S) :
    ∃ H : LieSubalgebra K (derivedSeries K L 1), H.IsCartanSubalgebra ∧
      S = H.comap (derivedSeriesProj K L) := by
  obtain ⟨H, hH, htH⟩ := exists_isCartanSubalgebra_mem_of_isSemisimple_ad
    (isSemisimple_ad_derivedSeriesProj K L ht)
  refine ⟨H, hH, ?_⟩
  have hle : H.comap (derivedSeriesProj K L) ≤ S := by
    intro x hx
    refine hS x
      (LieSubalgebra.lie_eq_zero_of_mem (H := H.comap (derivedSeriesProj K L)) htH hx) ?_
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
  rw [LieSubalgebra.lie_eq_zero_of_mem hy (hle hx)]
  exact zero_mem _

/-- **A nonzero joint weight space of `z(L) ⊕ H` has dimension at most one**, for `H` a Cartan
subalgebra of the derived algebra of a reductive Lie algebra `L`. Here `W` is a space of joint
eigenvectors for `z(L) ⊕ H` on which some element `t` has a nonzero eigenvalue. -/
theorem _root_.LieSubalgebra.finrank_le_one_of_forall_exists_lie_eq_smul
    (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] (W : Submodule K L)
    (hW : ∀ x ∈ H.comap (derivedSeriesProj K L), ∃ a : K, ∀ w ∈ W, ⁅x, w⁆ = a • w)
    {t : L} (ht : t ∈ H.comap (derivedSeriesProj K L))
    {a : K} (ha : a ≠ 0) (hta : ∀ w ∈ W, ⁅t, w⁆ = a • w) :
    finrank K W ≤ 1 := by
  let p : W →ₗ[K] derivedSeries K L 1 := (derivedSeriesProj K L : L →ₗ[K] _) ∘ₗ W.subtype
  have hp : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hwc : (w : L) ∈ center K L := by
      rwa [← ker_derivedSeriesProj, LieHom.mem_ker, ← LieHom.coe_toLinearMap, ← W.subtype_apply,
        ← LinearMap.comp_apply]
    have h := hta w w.property
    rw [(LieModule.mem_maxTrivSubmodule K L L _).1 hwc] at h
    exact Subtype.ext ((smul_eq_zero.mp h.symm).resolve_left ha)
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · rw [finrank_zero_of_subsingleton]
    exact zero_le_one
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  choose μ hμ using fun h : H ↦ hW h (coe_mem_comap_derivedSeriesProj_iff.mpr h.property)
  have hmem (w : W) : p w ∈ rootSpace H μ := by
    refine weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun h ↦ ?_)
    have := congrArg (derivedSeriesProj K L) (hμ h w w.property)
    rwa [LieHom.map_lie, derivedSeriesProj_derivedSeries, map_smul] at this
  let α : Weight K H (derivedSeries K L 1) := ⟨μ, fun h ↦ hw <| hp <| by
    rw [map_zero, ← LieSubmodule.mem_bot (R := K) (L := H), ← h]
    exact hmem w⟩
  have hα : α.IsNonZero := by
    intro h0
    have h1 : μ ⟨derivedSeriesProj K L t, ht⟩ = 0 := congrFun h0.eq _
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
    ((LinearMap.injective_codRestrict_iff _).mpr hp)

end TauCeti
