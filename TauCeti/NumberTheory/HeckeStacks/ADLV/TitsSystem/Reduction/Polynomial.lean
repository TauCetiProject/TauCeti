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

For one implication a single reduction path is enough: if `MonoidHom.HasReductionPath` relates `w`
to an element `x`, terminal or not, and `X_x(b)` is nonempty, then so is `X_w(b)`. This constructs
points of `X_w(b)` without computing the polynomials.

Both statements also hold for elements `ι(n) τ` of a larger group, with `τ` of length zero, as in
`TauCeti.NumberTheory.HeckeStacks.ADLV.TitsSystem.LengthZero`.

## Main results

* `TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_iff_exists_mem_support`: the criterion
  for a Tits system.
* `TauCeti.TitsSystem.affineDeligneLusztigPoints_mul_nonempty_iff_exists_mem_support`: the
  criterion with elements of length zero.
* `TauCeti.TitsSystem.affineDeligneLusztigPoints_nonempty_of_hasReductionPath` and
  `TauCeti.TitsSystem.affineDeligneLusztigPoints_mul_nonempty_of_hasReductionPath`: nonemptiness
  propagates backwards along a reduction path, for a Tits system and with elements of length zero.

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

/-- **Nonemptiness propagates backwards along reduction paths.** If there is a reduction path from
`w` to `x` and `X_x(b)` is nonempty, then `X_w(b)` is nonempty. -/
theorem affineDeligneLusztigPoints_nonempty_of_hasReductionPath {n : ℕ} {w x : T.WeylGroup}
    (h : (T.weylEquiv T σ hB hN : _ →* _).HasReductionPath T.coxeterSystem.length
      T.coxeterSystem.simple n w x) {b : G}
    (hx : (T.affineDeligneLusztigPoints (σ : G →* G) b x).Nonempty) :
    (T.affineDeligneLusztigPoints (σ : G →* G) b w).Nonempty := by
  have hinv (s : T.simple) :
      (T.weylEquiv T σ hB hN (s : T.WeylGroup))⁻¹ = T.weylEquiv T σ hB hN s := by
    rw [← map_inv, ← T.coxeterSystem_simple, CoxeterSystem.inv_simple]
  induction h with
  | refl => exact hx
  | conj s hw _ ih =>
    simp only [MonoidHom.coe_ofClass, T.coxeterSystem_simple, T.coxeterSystem_length, hinv]
      at hw ih
    exact (T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_eq σ hB hN b s.property hw).mpr
      (ih hx)
  | mul s hw hw' _ ih =>
    simp only [MonoidHom.coe_ofClass, T.coxeterSystem_simple, T.coxeterSystem_length, hinv]
      at hw hw' ih
    exact (T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_add_two σ hB hN b s.property
      (by omega)).mpr (.inl (ih hx))
  | conj_of_lt s hw hw' _ ih =>
    simp only [MonoidHom.coe_ofClass, T.coxeterSystem_simple, T.coxeterSystem_length, hinv]
      at hw hw' ih
    exact (T.affineDeligneLusztigPoints_nonempty_iff_of_wordLength_add_two σ hB hN b s.property
      (by omega)).mpr (.inr (ih hx))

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

/-- **Nonemptiness propagates backwards along reduction paths, with elements of length zero.** Let
`τ ∈ H` normalize `ι(I)`, and suppose that `Ad(τ) ∘ σ` restricts to the automorphism `σ'` of `G`. If
there is a reduction path for `σ'` from the class of `n ∈ N` to that of `m ∈ N`, and the locus of
`ι(m) τ` is nonempty, then so is the locus of `ι(n) τ`. -/
theorem affineDeligneLusztigPoints_mul_nonempty_of_hasReductionPath
    {G H : Type*} [Group G] [Group H] (T : TitsSystem G) {ι : G →* H} {σ : H →* H}
    (σ' : G ≃* G) (hB : T.subgroupB.map (σ' : G →* G) = T.subgroupB)
    (hN : T.subgroupN.map (σ' : G →* G) = T.subgroupN) {τ : H}
    (hσ : ∀ g, ι (σ' g) = τ * σ (ι g) * τ⁻¹)
    (hτ : τ ∈ Subgroup.normalizer (T.subgroupB.map ι : Set H)) {b : H} {k : ℕ}
    {n m : T.subgroupN}
    (h : (T.weylEquiv T σ' hB hN : _ →* _).HasReductionPath T.coxeterSystem.length
      T.coxeterSystem.simple k (QuotientGroup.mk n) (QuotientGroup.mk m))
    (hm : (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι m * τ)).Nonempty) :
    (ADLV.affineDeligneLusztigPoints σ (T.subgroupB.map ι) b (ι n * τ)).Nonempty := by
  simp_rw [ADLV.affineDeligneLusztigPoints_mul_nonempty_iff (σ' := (σ' : G →* G)) hσ hτ,
    ← affineDeligneLusztigPoints_mk] at hm ⊢
  exact hm.imp fun _ ⟨g, hg, hne⟩ ↦
    ⟨g, hg, T.affineDeligneLusztigPoints_nonempty_of_hasReductionPath σ' hB hN h hne⟩

end TauCeti.TitsSystem
