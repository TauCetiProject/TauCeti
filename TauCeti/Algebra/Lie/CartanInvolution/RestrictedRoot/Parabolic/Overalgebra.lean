/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.RootPairing
import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Bracket
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Subalgebras containing the minimal parabolic subalgebra

Let `θ` be a Cartan involution of a real Lie algebra `𝔤₀`, let `𝔞` be a maximal abelian subspace of
its `-1`-eigenspace, and let `b` be a base of the indivisible restricted roots, with simple roots
`Π` and positive restricted roots `Σ⁺`. The minimal parabolic subalgebra of `b` is
`𝔤_0 ⊕ ⨁_{μ ∈ Σ⁺} 𝔤_μ`, where `𝔤_0 = 𝔪 ⊕ 𝔞` is the centralizer of `𝔞`.

This file shows that a Lie subalgebra `𝔰` containing it is determined by the set
`J = {α ∈ Π | 𝔤_{-α} ⊆ 𝔰}`: it is `𝔤_0 ⊕ ⨁_{μ ∈ Σ⁺ ∪ (Σ ∩ span J)} 𝔤_μ`. So every subalgebra
containing the minimal parabolic subalgebra is one of the finitely many standard parabolic
subalgebras `𝔮_J`, `J ⊆ Π`.

A subalgebra containing `𝔤_0` is a sum of restricted root spaces whose roots are closed under
addition (`LieEquiv.IsCartanInvolution.restrictedRootSpace_add_le`). The proof writes a positive
indivisible root as a sum of simple roots all of whose partial sums are roots. The divisible roots
are twice an indivisible one.

## Main results

* `LieEquiv.IsCartanInvolution.restrictedRootSpace_le_iff_mem_closure_or_mem_span`: the restricted
  roots of `𝔰` are those of `Σ⁺ ∪ (Σ ∩ span J)`.
* `LieEquiv.IsCartanInvolution.toSubmodule_eq_sup_iSup_mem_closure_or_mem_span`:
  `𝔰 = 𝔤_0 ⊕ ⨁_{μ ∈ Σ⁺ ∪ (Σ ∩ span J)} 𝔤_μ`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §7.
-/

public section

open LieAlgebra Module Set

namespace RootPairing.Base

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- If the sum of a nonnegative integer combination `x` of simple roots and a simple root `α` lies
in the span of a set `J` of simple roots, then `α ∈ J` and `x` lies in the span of `J`. -/
theorem mem_and_mem_span_of_add_root_mem_span (b : P.Base) {J : Set b.support} {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' b.support)) {j : b.support}
    (h : x + P.root j ∈ Submodule.span R ((fun j : b.support ↦ P.root j) '' J)) :
    j ∈ J ∧ x ∈ Submodule.span R ((fun j : b.support ↦ P.root j) '' J) := by
  classical
  have hj : j ∈ J := by
    -- Otherwise the coordinate of `α` vanishes on the span of `J`, but is at least `1` at `x + α`.
    by_contra hj
    obtain ⟨f, hf⟩ : ∃ f : Dual R M, ∀ k : b.support, f (P.root k) = if k = j then 1 else 0 := by
      have hli := b.linearIndepOn_root.linearIndependent
      obtain ⟨f, hf⟩ := ((Basis.span hli).constr R
        fun k ↦ if k = j then (1 : R) else 0).exists_extend
      refine ⟨f, fun k ↦ ?_⟩
      have := LinearMap.congr_fun hf (Basis.span hli k)
      rwa [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
        Basis.span_apply] at this
    have hJ : Submodule.span R ((fun j : b.support ↦ P.root j) '' J) ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact (hf k).trans (ite_eq_right fun h : k = j ↦ hj (h ▸ hk))
    have hx' : 0 ≤ f x := by
      clear h
      induction hx using AddSubmonoid.closure_induction with
      | mem _ hk =>
        obtain ⟨k, hk, rfl⟩ := hk
        rw [hf ⟨k, hk⟩]
        split_ifs <;> simp
      | zero => simp
      | add x y _ _ hx hy => exact map_add f x y ▸ add_nonneg hx hy
    have := LinearMap.mem_ker.mp (hJ h)
    rw [map_add, hf, ite_eq_left rfl] at this
    linarith
  have hj' : P.root j ∈ Submodule.span R ((fun j : b.support ↦ P.root j) '' J) :=
    Submodule.subset_span ⟨j, hj, rfl⟩
  exact ⟨hj, (Submodule.add_mem_iff_left _ hj').mp h⟩

end RootPairing.Base

namespace LieEquiv.IsCartanInvolution

open Submodule

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}
  {hθ : θ.IsCartanInvolution} {h𝔞 : θ.IsMaximalAbelianInP 𝔞}
  (b : (hθ.restrictedRootPairing h𝔞).indivisible.Base) {𝔰 : LieSubalgebra ℝ L}
  (h0 : 𝔞.restrictedRootSpace 0 ≤ 𝔰.toSubmodule)
  (hpos : ∀ μ ∈ 𝔞.restrictedRoots,
    μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) →
      𝔞.restrictedRootSpace μ ≤ 𝔰.toSubmodule)

include h0 hpos

/-- For a positive indivisible restricted root `μ`, the subalgebra `𝔰` contains `𝔤_{-μ}` exactly
when `μ` lies in the span of the simple roots `α` with `𝔤_{-α} ⊆ 𝔰`. -/
private theorem restrictedRootSpace_neg_root_le_iff
    {i : {i // (hθ.restrictedRootPairing h𝔞).IsIndivisible i}} (hi : b.IsPos i) :
    𝔞.restrictedRootSpace (-(hθ.restrictedRootPairing h𝔞).indivisible.root i) ≤ 𝔰.toSubmodule ↔
      (hθ.restrictedRootPairing h𝔞).indivisible.root i ∈
        span ℝ ((fun j : b.support ↦ (hθ.restrictedRootPairing h𝔞).indivisible.root j) ''
          {j | 𝔞.restrictedRootSpace (-(hθ.restrictedRootPairing h𝔞).indivisible.root j) ≤
            𝔰.toSubmodule}) := by
  have : Finite 𝔞.restrictedRoots := (hθ.finite_restrictedRoots 𝔞).to_subtype
  let Q := (hθ.restrictedRootPairing h𝔞).indivisible
  have hroot (i) : Q.root i ∈ 𝔞.restrictedRoots := by
    rw [RootPairing.indivisible_root, restrictedRootPairing_root]
    exact i.val.property
  have hneg (i) : -Q.root i ∈ 𝔞.restrictedRoots :=
    (neg_mem_restrictedRoots_iff h𝔞.le_cartanP).mpr (hroot i)
  have hposs {i} (hi : b.IsPos i) : 𝔞.restrictedRootSpace (Q.root i) ≤ 𝔰.toSubmodule :=
    hpos _ (hroot i) (b.isPos_iff_root_mem_closure.mp hi)
  let p (i : {i // (hθ.restrictedRootPairing h𝔞).IsIndivisible i}) : Prop :=
    𝔞.restrictedRootSpace (-Q.root i) ≤ 𝔰.toSubmodule ↔
      Q.root i ∈ span ℝ ((fun j : b.support ↦ Q.root j) ''
        {j | 𝔞.restrictedRootSpace (-Q.root j) ≤ 𝔰.toSubmodule})
  suffices b.IsPos i ∧ p i from this.2
  refine hi.induction_on_add (p := fun i ↦ b.IsPos i ∧ p i) (fun i hi ↦ ?_)
    fun i j k hk ih hj ↦ ?_
  · refine ⟨b.isPos_of_mem_support hi, fun h ↦ subset_span ⟨⟨i, hi⟩, h, rfl⟩, fun h ↦ ?_⟩
    rw [← zero_add (Q.root i)] at h
    exact (b.mem_and_mem_span_of_add_root_mem_span (zero_mem _) (j := ⟨i, hi⟩) h).1
  · obtain ⟨hi, ih⟩ := ih
    have hj' := b.isPos_of_mem_support hj
    have hkpos := hi.add hj' hk
    refine ⟨hkpos, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hi' : 𝔞.restrictedRootSpace (-Q.root i) ≤ 𝔰.toSubmodule := by
        have := hθ.restrictedRootSpace_add_le h𝔞 h0 (hneg k) (hroot j) h (hposs hj')
        rwa [hk, show -(Q.root i + Q.root j) + Q.root j = -Q.root i by abel] at this
      have hj'' : 𝔞.restrictedRootSpace (-Q.root j) ≤ 𝔰.toSubmodule := by
        have := hθ.restrictedRootSpace_add_le h𝔞 h0 (hneg k) (hroot i) h (hposs hi)
        rwa [hk, show -(Q.root i + Q.root j) + Q.root i = -Q.root j by abel] at this
      rw [hk]
      exact add_mem (ih.mp hi') (subset_span ⟨⟨j, hj⟩, hj'', rfl⟩)
    · rw [hk] at h ⊢
      obtain ⟨h₁, h₂⟩ := b.mem_and_mem_span_of_add_root_mem_span
        (b.isPos_iff_root_mem_closure.mp hi) (j := ⟨j, hj⟩) h
      rw [neg_add]
      exact hθ.restrictedRootSpace_add_le h𝔞 h0 (hneg i) (hneg j) (ih.mpr h₂) h₁

/-- **The restricted roots of a subalgebra containing the minimal parabolic subalgebra.** Let `𝔰` be
a subalgebra containing `𝔤_0` and the restricted root spaces of the positive restricted roots. A
restricted root `μ` satisfies `𝔤_μ ⊆ 𝔰` exactly when it is positive or lies in the span of the
simple roots `α` with `𝔤_{-α} ⊆ 𝔰`. -/
theorem restrictedRootSpace_le_iff_mem_closure_or_mem_span {μ : Dual ℝ 𝔞}
    (hμ : μ ∈ 𝔞.restrictedRoots) :
    𝔞.restrictedRootSpace μ ≤ 𝔰.toSubmodule ↔
      μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) ∨
        μ ∈ span ℝ ((fun j : b.support ↦ (hθ.restrictedRootPairing h𝔞).indivisible.root j) ''
          {j | 𝔞.restrictedRootSpace (-(hθ.restrictedRootPairing h𝔞).indivisible.root j) ≤
            𝔰.toSubmodule}) := by
  have : Finite 𝔞.restrictedRoots := (hθ.finite_restrictedRoots 𝔞).to_subtype
  let Q := (hθ.restrictedRootPairing h𝔞).indivisible
  have key {i} (hi : b.IsPos i) := restrictedRootSpace_neg_root_le_iff b h0 hpos hi
  let V := span ℝ ((fun j : b.support ↦ Q.root j) ''
    {j | 𝔞.restrictedRootSpace (-Q.root j) ≤ 𝔰.toSubmodule})
  by_cases hμpos : μ ∈ AddSubmonoid.closure (Q.root '' b.support)
  · exact iff_of_true (hpos μ hμ hμpos) (.inl hμpos)
  refine Iff.trans ?_ (or_iff_right hμpos).symm
  change _ ↔ μ ∈ V
  have hnμ := (neg_mem_restrictedRoots_iff h𝔞.le_cartanP).mpr hμ
  obtain ⟨H₀, hH₀, hH⟩ := hθ.exists_forall_restrictedRoots_apply_pos_iff_mem_closure h𝔞 b
  have hμH : 0 < (-μ) H₀ := by
    rw [LinearMap.neg_apply, neg_pos]
    exact lt_of_le_of_ne (not_lt.mp ((hH μ hμ).not.mpr hμpos)) (hH₀ μ hμ)
  -- `-μ` is a positive indivisible root `β` or twice one.
  obtain ⟨i, hi⟩ :=
    (hθ.restrictedRootPairing h𝔞).exists_isIndivisible_root_eq_or_eq_two_smul ⟨-μ, hnμ⟩
  rw [← RootPairing.indivisible_root, restrictedRootPairing_root] at hi
  change -μ = Q.root i ∨ -μ = (2 : ℝ) • Q.root i at hi
  have hβ : Q.root i ∈ 𝔞.restrictedRoots := by
    rw [RootPairing.indivisible_root, restrictedRootPairing_root]
    exact i.val.property
  have hipos : b.IsPos i := by
    refine b.isPos_iff_root_mem_closure.mpr ((hH _ hβ).mp ?_)
    rcases hi with hi | hi
    · rwa [← hi]
    · rw [hi, LinearMap.smul_apply, smul_eq_mul] at hμH
      linarith
  rw [← neg_mem_iff (x := μ)]
  rcases hi with hi | hi
  · rw [hi, ← key hipos, ← hi, neg_neg]
  · rw [hi, V.smul_mem_iff two_ne_zero, ← key hipos]
    have hβ' := (neg_mem_restrictedRoots_iff h𝔞.le_cartanP).mpr hβ
    rw [two_smul] at hi
    have hμβ : μ = -Q.root i + -Q.root i := by rw [← neg_add, ← hi, neg_neg]
    refine ⟨fun h ↦ ?_, fun h ↦ hμβ ▸ hθ.restrictedRootSpace_add_le h𝔞 h0 hβ' hβ' h h⟩
    have := hθ.restrictedRootSpace_add_le h𝔞 h0 hμ hβ h
      (hpos _ hβ (b.isPos_iff_root_mem_closure.mp hipos))
    rwa [hμβ, neg_add_cancel_right] at this

/-- **Every subalgebra containing the minimal parabolic subalgebra is a standard parabolic
subalgebra.** Let `𝔰` be a subalgebra containing `𝔤_0` and the restricted root spaces of the
positive restricted roots, and let `J` be the set of simple roots `α` with `𝔤_{-α} ⊆ 𝔰`. Then
`𝔰 = 𝔤_0 ⊕ ⨁_{μ ∈ Σ⁺ ∪ (Σ ∩ span J)} 𝔤_μ`. -/
theorem toSubmodule_eq_sup_iSup_mem_closure_or_mem_span :
    𝔰.toSubmodule = 𝔞.restrictedRootSpace 0 ⊔ ⨆ μ ∈ {μ ∈ 𝔞.restrictedRoots |
      μ ∈ AddSubmonoid.closure ((hθ.restrictedRootPairing h𝔞).indivisible.root '' b.support) ∨
        μ ∈ span ℝ ((fun j : b.support ↦ (hθ.restrictedRootPairing h𝔞).indivisible.root j) ''
          {j | 𝔞.restrictedRootSpace (-(hθ.restrictedRootPairing h𝔞).indivisible.root j) ≤
            𝔰.toSubmodule})}, 𝔞.restrictedRootSpace μ := by
  refine le_antisymm ?_ (sup_le h0 (iSup₂_le fun μ hμ ↦
    (restrictedRootSpace_le_iff_mem_closure_or_mem_span b h0 hpos hμ.1).mpr hμ.2))
  refine (hθ.toSubmodule_eq_iSup_restrictedRootSpace h𝔞 h0).le.trans (iSup₂_le fun μ hμ ↦ ?_)
  by_cases hμ0 : μ = 0
  · exact hμ0 ▸ le_sup_left
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  have hμ' := mem_restrictedRoots.mpr ⟨hμ0, hbot⟩
  exact le_sup_of_le_right (le_iSup₂_of_le μ ⟨hμ',
    (restrictedRootSpace_le_iff_mem_closure_or_mem_span b h0 hpos hμ').mp hμ⟩ le_rfl)

end LieEquiv.IsCartanInvolution
