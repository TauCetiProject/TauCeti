/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DemazureProduct
public import TauCeti.GroupTheory.TitsSystem.Coxeter
public import TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.Basic

import TauCeti.GroupTheory.TitsSystem.Bruhat.Demazure
import TauCeti.NumberTheory.HeckeStacks.ADLV.Chain.Comparison

/-!
# He's comparison of affine Deligne–Lusztig points for a Tits system

Let `(I, N)` be a Tits system in a group `G` with Weyl group `W`, let `σ` be an automorphism of `G`
preserving `I` and `N`, and let `φ` be the induced automorphism of `W`. For elements of `W` the
hypotheses of He's comparison of affine Deligne–Lusztig points through chains of flags become
conditions on lengths and on the Demazure product `⋆`. If `w₁AB`, `AB` and `cd` are products along
which lengths add, `Bφ(w₁) = φ(cd)`, and `a = φ⁻¹(A) ⋆ c`, then the existence of a point of the
locus `X_{ad}(b)` implies that of a point of `X_{w₁AB}(b)`.

## Main declarations

* `TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_of_demazureMul`: He's comparison.

## References

* X. He, *Cordial elements and dimensions of affine Deligne–Lusztig varieties*, Forum Math. Pi 9
  (2021), e9, §5.4.
-/

public section

open DoubleCoset

open scoped Pointwise

namespace TauCeti.TitsSystem

variable {G : Type*} [Group G] (T : TitsSystem G) (σ : G ≃* G)
  (hB : T.subgroupB.map (σ : G →* G) = T.subgroupB)
  (hN : T.subgroupN.map (σ : G →* G) = T.subgroupN) (b : G)

local prefix:100 "ℓ " => T.simpleGenerators.wordLength

local notation "φ" => T.weylEquiv T σ hB hN

/-- **He's comparison for a Tits system.** Let `w₁, A, B, c, d` be elements of the Weyl group such
that lengths add along `w₁(AB)`, `AB` and `cd`, and such that `Bφ(w₁) = φ(cd)`, and let `a` be the
Demazure product `φ⁻¹(A) ⋆ c`. If `X_{ad}(b)` has a point, then so has `X_{w₁AB}(b)`. -/
theorem affineDeligneLusztigPoints_nonempty_of_demazureMul {w₁ A B c d : T.WeylGroup}
    (hAB : ℓ (A * B) = ℓ A + ℓ B) (hw : ℓ (w₁ * (A * B)) = ℓ w₁ + ℓ (A * B))
    (hcd : ℓ (c * d) = ℓ c + ℓ d) (hBw : B * φ w₁ = φ (c * d))
    (h : (T.affineDeligneLusztigPoints (σ : G →* G) b
      (T.coxeterSystem.demazureMul ((φ).symm A) c * d)).Nonempty) :
    (T.affineDeligneLusztigPoints (σ : G →* G) b (w₁ * (A * B))).Nonempty := by
  have hc (g : G) (w : T.WeylGroup) : σ g ∈ T.bruhatCell (φ w) ↔ g ∈ T.bruhatCell w :=
    T.apply_mem_bruhatCell_weylEquiv_iff T σ hB hN
  have ha := T.bruhatCell_demazureMul_subset ((φ).symm A) c
  generalize T.coxeterSystem.demazureMul ((φ).symm A) c = a at h ha
  obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective w₁
  obtain ⟨nA, rfl⟩ := QuotientGroup.mk_surjective A
  obtain ⟨nB, rfl⟩ := QuotientGroup.mk_surjective B
  obtain ⟨nc, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨nd, rfl⟩ := QuotientGroup.mk_surjective d
  obtain ⟨na, rfl⟩ := QuotientGroup.mk_surjective a
  simp only [← QuotientGroup.mk_mul, affineDeligneLusztigPoints_mk, Subgroup.coe_mul] at h ⊢
  have hw' := (T.isExactMul_of_wordLength_mul (n := n₁) (m := nA * nB) hw).mul_subset
  rw [Subgroup.coe_mul] at hw'
  refine ADLV.affineDeligneLusztigPoints_nonempty_of_nonempty hB
    (T.isExactMul_of_wordLength_mul hAB).mul_subset hw'
    (T.isExactMul_of_wordLength_mul hcd).mul_subset ?_ ?_ h
  · -- The cell of `φ(cd) = Bφ(w₁)` occurs in the product of those of `B` and `φ(w₁)`.
    have hcd' : σ (nc * nd) ∈ T.bruhatCell (φ (QuotientGroup.mk nc * QuotientGroup.mk nd)) :=
      (hc _ _).mpr (T.bruhatCell_mk (nc * nd) ▸ mem_doubleCoset_self _ _ _)
    rw [← hBw] at hcd'
    have := T.subset_bruhatCell_mul_right _ _ hcd'
    rwa [weylEquiv_mk, bruhatCell_mk, bruhatCell_mk] at this
  · -- Apply `σ` to a factorization of a representative of the Demazure product.
    obtain ⟨x, hx, y, hy, hxy⟩ := ha (T.bruhatCell_mk na ▸ mem_doubleCoset_self _ _ _)
    rw [← hc, MulEquiv.apply_symm_apply] at hx
    rw [← hc, weylEquiv_mk] at hy
    rw [bruhatCell_mk] at hx hy
    rw [← hxy, map_mul]
    exact Set.mul_mem_mul hx hy

end TauCeti.TitsSystem
