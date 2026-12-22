/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
import Mathlib.Algebra.MonoidAlgebra.Grading
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Hom

/-!
# Weyl characters under a morphism of root data

Let `f : P.Hom Q` be a morphism of finite reduced root data sending simple roots to simple roots,
for instance the one from a root datum to that of its derived subgroup, or to that of a cover. Its
weight map `M → M'` need be neither injective nor surjective. The induced ring homomorphism
`ℤ[M] → ℤ[M']`, `e^x ↦ e^{f x}`, carries the Weyl denominator, the dot alternatization `J` and the
Weyl characters `χ(λ)` of `P` to those of `Q`.

Consequently the coefficients of `J(χ(λ) χ(μ))`, which at the dominant weights are the
multiplicities of the Weyl characters in `χ(λ) χ(μ)`, can be computed for `Q`: the coefficient at
`ν` vanishes unless `λ + μ - ν` is a sum of roots, and it is then the coefficient for `Q` at `f ν`.
The condition on `ν` cannot be dropped, since `f` may identify `ν` with a weight in another coset of
the root lattice.

## Main results

* `RootPairing.Hom.mapDomain_weylDenominator`, `RootPairing.Hom.mapDomain_dotAlternatization` and
  `RootPairing.Hom.mapDomain_weylCharacter`: the weight map carries the Weyl denominator, the dot
  alternatization and the Weyl characters of `P` to those of `Q`.
* `RootPairing.sub_mem_rootSpan_of_coeff_weylCharacter_ne_zero`: the weights of `χ(λ)` lie in
  `λ + ℤΦ`.
* `RootPairing.coeff_dotAlternatization_weylCharacter_mul_eq_zero`: the coefficient of
  `J(χ(λ) χ(μ))` at `ν` vanishes unless `λ + μ - ν ∈ ℤΦ`.
* `RootPairing.Hom.coeff_dotAlternatization_weylCharacter_mul`: for `λ + μ - ν ∈ ℤΦ` it is the
  coefficient of `J(χ(f λ) χ(f μ))` at `f ν`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part II, §§1, 5.
* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 7–9, Ch. VIII, §9.
-/

public section

noncomputable section

namespace RootPairing

open AddMonoidAlgebra TauCeti

variable {ι ι₂ M N M₂ N₂ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂} [Finite ι]

/-! ### Support in a coset of the root lattice -/

section Support

variable (P) (b : P.Base)

/-- The elements of `ℤ[M]` supported in the coset `q` of the root lattice. -/
private abbrev cosetPart (q : M ⧸ P.rootSpan ℤ) : Submodule ℤ (AddMonoidAlgebra ℤ M) :=
  gradeBy ℤ (P.rootSpan ℤ).mkQ.toAddMonoidHom q

omit [Finite ι] in
private lemma single_mem_cosetPart {q : M ⧸ P.rootSpan ℤ} {x : M}
    (hx : (P.rootSpan ℤ).mkQ x = q) : single x (1 : ℤ) ∈ cosetPart P q :=
  hx ▸ single_mem_gradeBy (P.rootSpan ℤ).mkQ.toAddMonoidHom x 1

private lemma weylDenominator_mem_cosetPart : weylDenominator P b ∈ cosetPart P 0 := by
  rw [weylDenominator_def]
  refine Finset.prod_induction _ (· ∈ cosetPart P 0) (fun x y hx hy ↦ ?_)
    (SetLike.one_mem_graded _) fun i _ ↦ ?_
  · simpa using SetLike.mul_mem_graded hx hy
  · refine sub_mem (SetLike.one_mem_graded _) (single_mem_cosetPart P ?_)
    rw [map_neg, neg_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, rfl⟩

variable [P.IsReduced] [Fintype P.weylGroup]

private lemma dotAlternatization_mem_cosetPart {q : M ⧸ P.rootSpan ℤ} {g : AddMonoidAlgebra ℤ M}
    (hg : g ∈ cosetPart P q) : dotAlternatization P b g ∈ cosetPart P q := by
  classical
  rw [dotAlternatization_apply]
  refine sum_mem fun w _ ↦ Submodule.smul_mem _ _ ?_
  rw [← zero_add q]
  refine SetLike.mul_mem_graded (single_mem_cosetPart P ?_) fun y hy ↦ ?_
  · rw [map_neg, neg_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact sum_mem fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
    exact ((Submodule.Quotient.eq _).mpr (weylGroup.smul_sub_mem_rootSpan w x)).trans (hg x hx)

omit [Fintype P.weylGroup] in
/-- The Weyl character lies in the coset of its highest weight: the component of `χ(λ)` in the coset
`λ + ℤΦ` satisfies the character formula, because `Δ` is supported in `ℤΦ`. -/
private lemma weylCharacter_mem_cosetPart (lam : M) :
    weylCharacter P b lam ∈ cosetPart P ((P.rootSpan ℤ).mkQ lam) := by
  classical
  have := P.finite_weylGroup_of_base b
  let _ := Fintype.ofFinite P.weylGroup
  suffices h : (DirectSum.decompose (cosetPart P) (weylCharacter P b lam)
      ((P.rootSpan ℤ).mkQ lam) : AddMonoidAlgebra ℤ M) = weylCharacter P b lam from
    h ▸ SetLike.coe_mem _
  rw [eq_weylCharacter_iff, ← DirectSum.coe_decompose_mul_of_left_mem_zero (cosetPart P)
    (weylDenominator_mem_cosetPart P b), weylDenominator_mul_weylCharacter]
  exact DirectSum.decompose_of_mem_same _
    (dotAlternatization_mem_cosetPart P b (single_mem_cosetPart P rfl))

omit [Fintype P.weylGroup] in
/-- **The weights of the Weyl character `χ(λ)` lie in `λ + ℤΦ`**, for every weight `λ` of a root
datum, dominant or not. -/
theorem sub_mem_rootSpan_of_coeff_weylCharacter_ne_zero {lam x : M}
    (h : (weylCharacter P b lam).coeff x ≠ 0) : lam - x ∈ P.rootSpan ℤ :=
  (Submodule.Quotient.eq _).mp (weylCharacter_mem_cosetPart P b lam x
    (Finsupp.mem_support_iff.mpr h)).symm

/-- **The coefficient of `J(χ(λ) χ(μ))` at `ν` vanishes unless `λ + μ - ν` is a sum of roots.** At a
dominant weight `ν` this coefficient is the multiplicity of `χ(ν)` in `χ(λ) χ(μ)`. -/
theorem coeff_dotAlternatization_weylCharacter_mul_eq_zero {lam mu nu : M}
    (h : lam + mu - nu ∉ P.rootSpan ℤ) :
    (dotAlternatization P b (weylCharacter P b lam * weylCharacter P b mu)).coeff nu = 0 := by
  by_contra hne
  have hmem := dotAlternatization_mem_cosetPart P b (SetLike.mul_mem_graded
    (weylCharacter_mem_cosetPart P b lam) (weylCharacter_mem_cosetPart P b mu))
  rw [← map_add] at hmem
  exact h ((Submodule.Quotient.eq _).mp (hmem nu (Finsupp.mem_support_iff.mpr hne)).symm)

end Support

/-! ### Change of root datum -/

namespace Hom

omit [Finite ι] in
/-- The map `e^x ↦ e^{f x}` as a ring homomorphism. -/
private lemma mapDomain_weightMap (f : P.Hom Q) (g : AddMonoidAlgebra ℤ M) :
    mapDomain f.weightMap g = mapDomainRingHom ℤ f.weightMap.toAddMonoidHom g :=
  (mapDomainRingHom_apply ℤ f.weightMap.toAddMonoidHom g).symm

variable [Finite ι₂] {b : P.Base} {b' : Q.Base} (f : P.Hom Q)
  (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support)

include hb

/-- **A morphism of root data carries the Weyl denominator to the Weyl denominator**, if it sends
simple roots to simple roots. -/
theorem mapDomain_weylDenominator :
    mapDomain f.weightMap (weylDenominator P b) = weylDenominator Q b' := by
  rw [mapDomain_weightMap, weylDenominator_def, weylDenominator_def, map_prod]
  refine Finset.prod_equiv f.indexEquiv (fun i ↦ ?_) fun i _ ↦ ?_
  · simp only [mem_posRootsFinset, mem_posRoots, f.isPos_indexEquiv_iff hb]
  · rw [map_sub, map_one, ← mapDomain_weightMap, mapDomain_single, map_neg,
      f.root_weightMap_apply]

variable [P.IsReduced] [Q.IsReduced]

/-- **A morphism of root data carries the dot alternatization to the dot alternatization**, if it
sends simple roots to simple roots. -/
theorem mapDomain_dotAlternatization [Fintype P.weylGroup] [Fintype Q.weylGroup]
    (g : AddMonoidAlgebra ℤ M) :
    mapDomain f.weightMap (dotAlternatization P b g) =
      dotAlternatization Q b' (mapDomain f.weightMap g) := by
  have hshift (w : P.weylGroup) : f.weightMap (∑ i ∈ inversionsFinset P b w⁻¹, P.root i) =
      ∑ i ∈ inversionsFinset Q b' (f.weylGroupEquiv w)⁻¹, Q.root i := by
    rw [map_sum, ← map_inv]
    refine Finset.sum_equiv f.indexEquiv (fun i ↦ ?_) fun i _ ↦ f.root_weightMap_apply P Q i
    rw [mem_inversionsFinset, mem_inversionsFinset, f.mem_inversions_weylGroupEquiv_iff hb]
  rw [mapDomain_weightMap, dotAlternatization_apply, dotAlternatization_apply, map_sum]
  rw [← f.weylGroupEquiv.bijective.sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcomp : mapDomain f.weightMap (mapDomain (w • ·) g) =
      mapDomain (f.weylGroupEquiv w • ·) (mapDomain f.weightMap g) := by
    refine AddMonoidAlgebra.ext ?_
    simp only [coeff_mapDomain, ← Finsupp.mapDomain_comp, Function.comp_def,
      f.weylGroupEquiv_smul_weightMap]
  rw [map_zsmul, map_mul, ← mapDomain_weightMap, ← mapDomain_weightMap, mapDomain_single,
    map_neg, hshift, hcomp, f.weylSign_weylGroupEquiv b b']

/-- **A morphism of root data carries Weyl characters to Weyl characters**, if it sends simple roots
to simple roots: the image of `χ(λ)` under `e^x ↦ e^{f x}` is `χ(f λ)`. -/
theorem mapDomain_weylCharacter (lam : M) :
    mapDomain f.weightMap (weylCharacter P b lam) = weylCharacter Q b' (f.weightMap lam) := by
  have := P.finite_weylGroup_of_base b
  have := Q.finite_weylGroup_of_base b'
  let _ := Fintype.ofFinite P.weylGroup
  let _ := Fintype.ofFinite Q.weylGroup
  rw [eq_weylCharacter_iff, ← f.mapDomain_weylDenominator hb, ← mapDomain_mul,
    weylDenominator_mul_weylCharacter, f.mapDomain_dotAlternatization hb, mapDomain_single]

/-- **The multiplicities in a product of Weyl characters do not change along a morphism of root
data** sending simple roots to simple roots: if `λ + μ - ν` is a sum of roots, then the coefficient
of `J(χ(λ) χ(μ))` at `ν` is the coefficient of `J(χ(f λ) χ(f μ))` at `f ν`. If `λ + μ - ν` is not a
sum of roots, the first coefficient is zero
(`RootPairing.coeff_dotAlternatization_weylCharacter_mul_eq_zero`). -/
theorem coeff_dotAlternatization_weylCharacter_mul [Fintype P.weylGroup] [Fintype Q.weylGroup]
    {lam mu nu : M} (h : lam + mu - nu ∈ P.rootSpan ℤ) :
    (dotAlternatization Q b' (weylCharacter Q b' (f.weightMap lam) *
        weylCharacter Q b' (f.weightMap mu))).coeff (f.weightMap nu) =
      (dotAlternatization P b (weylCharacter P b lam * weylCharacter P b mu)).coeff nu := by
  rw [← f.mapDomain_weylCharacter hb, ← f.mapDomain_weylCharacter hb, ← mapDomain_mul,
    ← f.mapDomain_dotAlternatization hb]
  refine Finsupp.mapDomain_apply' {x | lam + mu - x ∈ P.rootSpan ℤ} _ (fun x hx ↦ ?_)
    (fun x (hx : lam + mu - x ∈ P.rootSpan ℤ) y (hy : lam + mu - y ∈ P.rootSpan ℤ) hxy ↦ ?_) h
  · by_contra hx'
    exact Finsupp.mem_support_iff.mp hx
      (coeff_dotAlternatization_weylCharacter_mul_eq_zero P b hx')
  · refine sub_eq_zero.mp (P.eq_zero_of_mem_rootSpan_of_forall_coroot'_eq_zero ?_ fun i ↦ ?_)
    · exact sub_sub_sub_cancel_left y x (lam + mu) ▸ sub_mem hy hx
    · rw [← f.coroot'_weightMap, map_sub, hxy, sub_self, map_zero]

end Hom

end RootPairing
