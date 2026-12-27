/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance

/-!
# Weyl characters under a morphism of root data

Let `f : P.Hom Q` be a morphism of finite reduced root data sending simple roots to simple roots,
for instance the one from a root datum to that of its derived subgroup, or to that of a cover. Its
weight map `M → M'` need be neither injective nor surjective. The induced ring homomorphism
`ℤ[M] → ℤ[M']`, `e^x ↦ e^{f x}`, carries the Weyl denominator and the dot alternatization `J` of `P`
to those of `Q` (`RootPairing.Hom.mapDomain_weylDenominator`,
`RootPairing.Hom.mapDomain_dotAlternatization`). Hence it carries the Weyl characters `χ(λ)` of `P`
to those of `Q`.

Consequently the coefficients of `J(χ(λ) χ(μ))` can be computed for `Q`: the coefficient at `ν`
vanishes unless `λ + μ - ν ∈ ℤΦ`
(`RootPairing.coeff_dotAlternatization_weylCharacter_mul_eq_zero`), and it is then the coefficient
for `Q` at `f ν`. At the dominant weights these coefficients are the multiplicities of the Weyl
characters in `χ(λ) χ(μ)`; this is not proved here. The condition on `ν` cannot be dropped, since
`f` may identify `ν` with a weight in another coset of the root lattice.

## Main results

* `RootPairing.Hom.mapDomain_weylCharacter`: the weight map carries the Weyl characters of `P` to
  those of `Q`.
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

namespace Hom

variable [Finite ι₂] {b : P.Base} {b' : Q.Base} (f : P.Hom Q)
  (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support)

include hb

variable [P.IsReduced] [Q.IsReduced]

/-- **A morphism of root data carries Weyl characters to Weyl characters**, if it sends simple roots
to simple roots: the image of `χ(λ)` under `e^x ↦ e^{f x}` is `χ(f λ)`. -/
theorem mapDomain_weylCharacter (lam : M) :
    mapDomain f.weightMap (weylCharacter P b lam) = weylCharacter Q b' (f.weightMap lam) := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite ι₂
  have := P.finite_weylGroup_of_isAnisotropic
  have := Q.finite_weylGroup_of_isAnisotropic
  let _ := Fintype.ofFinite P.weylGroup
  let _ := Fintype.ofFinite Q.weylGroup
  rw [eq_weylCharacter_iff, ← f.mapDomain_weylDenominator hb, ← mapDomain_mul,
    weylDenominator_mul_weylCharacter, f.mapDomain_dotAlternatization hb, mapDomain_single]

/-- **The coefficients of `J(χ(λ) χ(μ))` along a morphism of root data** sending simple roots to
simple roots: if `λ + μ - ν` lies in the root lattice `ℤΦ`, then the coefficient of `J(χ(λ) χ(μ))`
at `ν` is the coefficient of `J(χ(f λ) χ(f μ))` at `f ν`. If `λ + μ - ν` does not lie in `ℤΦ`, the
first coefficient is zero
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
