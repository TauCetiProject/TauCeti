/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.ReductionPolynomial
public import TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.LengthZero

/-!
# Reduction polynomials detect nonempty affine Deligne–Lusztig loci

Let `(I, N)` be a Tits system in a group `G` with Weyl group `W`, and let `σ` be an automorphism of
`G` preserving `I` and `N`. It acts on `W`. Let `f` be a family of reduction polynomials of `w ∈ W`
with respect to this action, in the sense of `CoxeterSystem.HasReductionPolynomials`. This file
proves that for every `b ∈ G` the affine Deligne–Lusztig point locus `X_w(b)` is nonempty exactly
when `X_x(b)` is nonempty for some `x ∈ W` with `f_x ≠ 0`. Such elements `x` are terminal: no
sequence of conjugations `x ↦ s x σ(s)` that do not increase the length makes `x` shorter.

This reduces the nonemptiness of all loci to that of the loci of terminal elements. The polynomials
`f` do not depend on `b`, and they are computed in `W` alone. They exist for every `w` by
`CoxeterSystem.exists_hasReductionPolynomials`, whose hypothesis is
`TauCeti.TitsSystem.exists_weylEquiv_coxeterSystem_simple_eq`.

The second main result is the same statement for elements `ι(n) τ` of a larger group, with `τ` of
length zero, as in `TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.LengthZero`.

## Main results

* `TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_iff_exists_mem_support`: the criterion
  for a Tits system.
* `TauCeti.TitsSystem.affineDeligneLusztigPoints_mul_nonempty_iff_exists_mem_support`: the
  criterion with elements of length zero.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404, Theorem 6.1 and Corollary 6.2.
* U. Görtz and X. He, *Dimensions of affine Deligne–Lusztig varieties in affine flag varieties*,
  Doc. Math. 15 (2010), 1009–1028, Corollary 2.5.3.
-/

public section

namespace TauCeti.TitsSystem

section

variable {G : Type*} [Group G] (T : TitsSystem G) (σ : G ≃* G)
  (hB : T.subgroupB.map (σ : G →* G) = T.subgroupB)
  (hN : T.subgroupN.map (σ : G →* G) = T.subgroupN)

/-- **Reduction polynomials detect nonempty loci.** If `f` consists of reduction polynomials of `w`,
then `X_w(b)` is nonempty exactly when `X_x(b)` is nonempty for some `x` with `f_x ≠ 0`. -/
theorem affineDeligneLusztigPoints_nonempty_iff_exists_mem_support {w : T.WeylGroup}
    {f : T.WeylGroup →₀ Polynomial ℕ}
    (hf : T.coxeterSystem.HasReductionPolynomials (T.weylEquiv T σ hB hN : _ →* _) w f) (b : G) :
    (T.affineDeligneLusztigPoints (σ : G →* G) b w).Nonempty ↔
      ∃ x ∈ f.support, (T.affineDeligneLusztigPoints (σ : G →* G) b x).Nonempty := by
  refine hf.iff_exists_mem_support
    (P := fun x ↦ (T.affineDeligneLusztigPoints (σ : G →* G) b x).Nonempty)
    (fun s v hv ↦ ?_) (fun s v hv hv' ↦ ?_) <;>
    simp only [MonoidHom.coe_ofClass, T.coxeterSystem_simple, T.coxeterSystem_length] at *
  · exact T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_eq σ hB hN b s.property hv
  · exact T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_add_two σ hB hN b s.property
      (by omega)

end

/-- **Reduction polynomials detect nonempty loci, with elements of length zero.** Let `τ ∈ H`
normalize `ι(I)`, and suppose that `Ad(τ) ∘ σ` restricts to the automorphism `σ'` of `G`. If `f`
consists of reduction polynomials of the class of `n ∈ N` with respect to `σ'`, then the locus of
`ι(n) τ` is nonempty exactly when the locus of `ι(m) τ` is nonempty for some `m ∈ N` whose class `x`
satisfies `f_x ≠ 0`. -/
theorem affineDeligneLusztigPoints_mul_nonempty_iff_exists_mem_support
    {G H : Type*} [Group G] [Group H] (T : TitsSystem G) {ι : G →* H} {σ : H →* H}
    (σ' : G ≃* G) (hB : T.subgroupB.map (σ' : G →* G) = T.subgroupB)
    (hN : T.subgroupN.map (σ' : G →* G) = T.subgroupN) {τ : H}
    (hσ : ∀ g, ι (σ' g) = τ * σ (ι g) * τ⁻¹)
    (hτ : τ ∈ Subgroup.normalizer (T.subgroupB.map ι : Set H)) (b : H) {n : T.subgroupN}
    {f : T.WeylGroup →₀ Polynomial ℕ}
    (hf : T.coxeterSystem.HasReductionPolynomials (T.weylEquiv T σ' hB hN : _ →* _)
      (QuotientGroup.mk n) f) :
    (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι n * τ)).Nonempty ↔
      ∃ m : T.subgroupN, (QuotientGroup.mk m : T.WeylGroup) ∈ f.support ∧
        (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι m * τ)).Nonempty := by
  simp_rw [ADLV.affineDeligneLusztigPoints_mul_nonempty_iff (σ' := (σ' : G →* G)) hσ hτ,
    ← affineDeligneLusztigPoints_mk,
    T.affineDeligneLusztigPoints_nonempty_iff_exists_mem_support σ' hB hN hf,
    (QuotientGroup.mk_surjective (s := T.intersection)).exists]
  tauto

end TauCeti.TitsSystem
