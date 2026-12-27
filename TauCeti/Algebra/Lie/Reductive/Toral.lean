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
bounds the joint eigenspaces of `z(L) ⊕ H` in `L`, and since the roots of `[L, L]` form a reduced
root system, twice a nonzero weight of `z(L) ⊕ H` is not a weight.

## Main declarations

* `LieHom.exists_isCartanSubalgebra_eq_comap`: the criterion for an abelian subalgebra to be
  `z(L) ⊕ H`.
* `LieSubalgebra.finrank_le_one_of_forall_exists_lie_eq_smul`: a nonzero joint weight space of
  `z(L) ⊕ H` has dimension at most one.
* `LieSubalgebra.eq_zero_of_forall_exists_lie_eq_two_mul_smul`: twice a nonzero weight of
  `z(L) ⊕ H` is not a weight.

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

omit [IsAlgClosed K] in
/-- A nonzero joint eigenvector `w` of `z(L) ⊕ H` with eigenvalues `μ` on `H`, on which some element
has a nonzero eigenvalue, projects to a nonzero root vector of `[L, L]` of weight `μ`. -/
private theorem exists_isNonZero_weight_of_forall_lie_eq_smul
    (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] {w : L} (hw : w ≠ 0)
    {μ : H → K} (hμ : ∀ h : H, ⁅((h : derivedSeries K L 1) : L), w⁆ = μ h • w)
    {t : L} (ht : t ∈ H.comap (derivedSeriesProj K L))
    {a : K} (ha : a ≠ 0) (hta : ⁅t, w⁆ = a • w) :
    derivedSeriesProj K L w ≠ 0 ∧ ∃ α : Weight K H (derivedSeries K L 1),
      α.IsNonZero ∧ α = μ ∧ derivedSeriesProj K L w ∈ rootSpace H α := by
  have hp : derivedSeriesProj K L w ≠ 0 := by
    intro h
    have hwc : w ∈ center K L := by rwa [← ker_derivedSeriesProj, LieHom.mem_ker]
    rw [(LieModule.mem_maxTrivSubmodule K L L _).1 hwc] at hta
    exact hw ((smul_eq_zero.mp hta.symm).resolve_left ha)
  have hmem : derivedSeriesProj K L w ∈ rootSpace H μ := by
    refine weightSpace_le_genWeightSpace _ _ ((mem_weightSpace _ _).mpr fun h ↦ ?_)
    have := congrArg (derivedSeriesProj K L) (hμ h)
    rwa [LieHom.map_lie, derivedSeriesProj_derivedSeries, map_smul] at this
  refine ⟨hp, ⟨μ, fun h ↦ hp ?_⟩, fun h0 ↦ ?_, rfl, hmem⟩
  · rwa [← LieSubmodule.mem_bot (R := K) (L := H), ← h]
  · have h1 : μ ⟨derivedSeriesProj K L t, ht⟩ = 0 := congrFun h0.eq _
    have h2 := hμ ⟨derivedSeriesProj K L t, ht⟩
    have h3 : ⁅t, w⁆ = ⁅((derivedSeriesProj K L t : derivedSeries K L 1) : L), w⁆ := by
      conv_lhs => rw [← centerDerivedEquiv_fst_add_derivedSeriesProj K L t]
      rw [add_lie, ← lie_skew, (LieModule.mem_maxTrivSubmodule K L L _).1
        (centerDerivedEquiv K L t).1.property, neg_zero, zero_add]
    rw [hta] at h3
    exact smul_ne_zero ha hw (h3.trans (h2.trans (by rw [h1, zero_smul])))

/-- **A nonzero joint weight space of `z(L) ⊕ H` has dimension at most one**, for `H` a Cartan
subalgebra of the derived algebra of a reductive Lie algebra `L`. Here `W` is a space of joint
eigenvectors for `z(L) ⊕ H` on which some element `t` has a nonzero eigenvalue. -/
theorem _root_.LieSubalgebra.finrank_le_one_of_forall_exists_lie_eq_smul
    (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] (W : Submodule K L)
    (hW : ∀ x ∈ H.comap (derivedSeriesProj K L), ∃ a : K, ∀ w ∈ W, ⁅x, w⁆ = a • w)
    {t : L} (ht : t ∈ H.comap (derivedSeriesProj K L))
    {a : K} (ha : a ≠ 0) (hta : ∀ w ∈ W, ⁅t, w⁆ = a • w) :
    finrank K W ≤ 1 := by
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · rw [finrank_zero_of_subsingleton]
    exact zero_le_one
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  choose μ hμ using fun h : H ↦ hW h (coe_mem_comap_derivedSeriesProj_iff.mpr h.property)
  have key (w : W) (hw : w ≠ 0) := exists_isNonZero_weight_of_forall_lie_eq_smul H
    (fun h ↦ hw (Subtype.ext h)) (fun h ↦ hμ h w w.property) ht ha (hta w w.property)
  let p : W →ₗ[K] derivedSeries K L 1 := (derivedSeriesProj K L : L →ₗ[K] _) ∘ₗ W.subtype
  have hp : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hpw ↦ by_contra fun hw ↦ (key w hw).1 hpw
  obtain ⟨-, α, hα, rfl, -⟩ := key w hw
  rw [← IsKilling.finrank_rootSpace_eq_one α hα]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := p.codRestrict (rootSpace H α).toSubmodule fun v ↦ ?_)
    ((LinearMap.injective_codRestrict_iff _).mpr hp)
  by_cases hv : v = 0
  · rw [hv, map_zero]
    exact zero_mem _
  · obtain ⟨-, β, -, hβ, hmem⟩ := key v hv
    exact hβ ▸ hmem

/-- **Twice a weight of `z(L) ⊕ H` is not a weight**, for `H` a Cartan subalgebra of the derived
algebra of a reductive Lie algebra `L`: if `x` is a nonzero joint eigenvector for `z(L) ⊕ H` on
which some element `t` has a nonzero eigenvalue, then no nonzero `y` has twice the eigenvalues
of `x`. -/
theorem _root_.LieSubalgebra.eq_zero_of_forall_exists_lie_eq_two_mul_smul
    (H : LieSubalgebra K (derivedSeries K L 1)) [H.IsCartanSubalgebra] {x y : L} (hx : x ≠ 0)
    (hxy : ∀ z ∈ H.comap (derivedSeriesProj K L), ∃ a : K, ⁅z, x⁆ = a • x ∧ ⁅z, y⁆ = (2 * a) • y)
    {t : L} (ht : t ∈ H.comap (derivedSeriesProj K L)) (htx : ⁅t, x⁆ ≠ 0) : y = 0 := by
  by_contra hy
  obtain ⟨a, hax, hay⟩ := hxy t ht
  have ha : a ≠ 0 := by
    rintro rfl
    exact htx (by rw [hax, zero_smul])
  choose μ hμx hμy using fun h : H ↦ hxy h (coe_mem_comap_derivedSeriesProj_iff.mpr h.property)
  obtain ⟨-, α, hα, hαμ, -⟩ := exists_isNonZero_weight_of_forall_lie_eq_smul H hx hμx ht ha hax
  obtain ⟨-, β, -, hβμ, -⟩ := exists_isNonZero_weight_of_forall_lie_eq_smul H hy hμy ht
    (mul_ne_zero two_ne_zero ha) hay
  have h : (β : H → K) = (2 : K) • (α : H → K) := by
    rw [hαμ, hβμ]
    rfl
  rcases IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul α β hα 2 h with h | h | h <;>
    norm_num at h

end TauCeti
