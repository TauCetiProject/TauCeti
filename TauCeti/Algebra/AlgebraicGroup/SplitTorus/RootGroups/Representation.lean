/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential

/-!
# Root vectors in representations with short root strings

Let `T` be a split maximal torus of an affine group `G`, let `P` be a root datum on the character
lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root groups. On a representation `V` of `G`
the root group `x_i` acts through its divided-power operators `E_i⁽ⁿ⁾`, and `E_i = E_i⁽¹⁾` is the
action of the root vector.

Suppose that `|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of `V`, for instance that all weights of `V` are
minuscule. This file shows that `E_i v ≠ 0` for every nonzero vector `v` whose weight `x` satisfies
`⟨x, α_i^∨⟩ = -1`. The base ring is arbitrary. In particular there is no condition on its
characteristic, although `V` may then have proper subrepresentations.

The proof has two steps. If all operators `E_i⁽ⁿ⁾` and `E_{-i}⁽ⁿ⁾` with `n ≥ 1` kill a vector `v`,
then `v` is fixed by the root groups of `α_i` and `-α_i`, hence by the coroot `α_i^∨`, because of
the relation `x_i(a) x_{-i}(b) = x_{-i}(b/c) α_i^∨(c) x_i(a/c)` with `c = 1 + ab`. So a nonzero
vector `v` of weight `x` with this property satisfies `⟨x, α_i^∨⟩ = 0`. If `⟨x, α_i^∨⟩ = -1`, then
all these operators except `E_i` map `v` into weight spaces which are zero.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.coroot'_eq_zero_of_forall_dividedPower_eq_zero`: the first
  step.
* `TauCeti.SplitMaximalTorus.RootGroups.dividedPower_one_ne_zero`: the operator `E_i` does not kill
  `v`.
* `TauCeti.SplitMaximalTorus.RootGroups.differential_ne_zero_of_mem_adjointWeightSpace`: over a
  domain, no nonzero element of the root space of `α_i` kills `v`, if `V` is torsion-free.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.1.19 (the operators
  `X_{α,n}` on weight spaces).
* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, Proposition 4.2.10, where root vectors act on
  minuscule Weyl modules by `±1` in a Chevalley basis.
-/

public section

open BialgHom WithConv TauCeti.AdditiveGroup TauCeti.DiagonalizableGroup
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {V : Type*} [AddCommGroup V] [Module R V] [Comodule R H V] {i : ι}

/-- If the divided-power operators `E_i⁽ⁿ⁾` with `n ≥ 1` kill `v`, then the root group `x_i` fixes
`v`. -/
theorem endOfPoint_rootPoints_tmul_of_forall_dividedPower_eq_zero {A : Type*} [CommRing A]
    [Algebra R A] {v : V}
    (h : ∀ n, n ≠ 0 → dividedPower V (D.rootHom i).hom.toCoalgHom n v = 0) (a b : A) :
    Comodule.endOfPoint V (D.rootPoints i (.ofAdd a)).ofConv (b ⊗ₜ[R] v) = b ⊗ₜ[R] v := by
  rw [rootPoints_ofAdd, mapDomain_apply, ofConv_toConv, endOfPoint_comp_tmul_eq_finsum,
    finsum_eq_single _ 0 fun n hn ↦ by rw [h n hn, TensorProduct.tmul_zero]]
  simp

/-- **A nonzero weight vector killed by the operators `E_i⁽ⁿ⁾` and `E_{-i}⁽ⁿ⁾` with `n ≥ 1` has a
weight `x` with `⟨x, α_i^∨⟩ = 0`.** Indeed it is fixed by the root groups of `α_i` and `-α_i`, hence
by the coroot `α_i^∨`. -/
theorem coroot'_eq_zero_of_forall_dividedPower_eq_zero {x : ULift.{u} (Fin r) →₀ ℤ} {v : V}
    (hv : v ∈ weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd x)) (hv₀ : v ≠ 0)
    (h : ∀ n, n ≠ 0 → dividedPower V (D.rootHom i).hom.toCoalgHom n v = 0)
    (h' : ∀ n, n ≠ 0 →
      dividedPower V (D.rootHom (P.reflectionPerm i i)).hom.toCoalgHom n v = 0) :
    P.coroot' i x = 0 := by
  -- Apply the relation between opposite root groups to the universal unit `c`.
  let c : (LaurentPolynomial R)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  have key := congrArg (fun g ↦ Comodule.endOfPoint V g.ofConv ((1 : LaurentPolynomial R) ⊗ₜ[R] v))
    (D.rootPoints_mul_opposite i ((c : LaurentPolynomial R) - 1) 1 c (by ring))
  have hc : (Cocharacter.pointsHom (LaurentPolynomial R) (T.cocharacter P (P.coroot i)) c).ofConv =
      (T.cocharacter P (P.coroot i)).toAlgHom := by
    rw [Cocharacter.pointsHom_apply, mapDomain_apply, ofConv_toConv]
    convert AlgHom.id_comp _
    ext
    simp [c]
  have hw := weightSpace_le_cocharacterWeightSpace_cocharacter T.coordinateMap.hom V
    (P.toLinearMap.coweightCocharacter (P.coroot i)) (.ofAdd x) hv
  rw [← T.cocharacter_def] at hw
  have hw' := (T.cocharacter P (P.coroot i)).mem_cocharacterWeightSpace_iff_endOfPoint.mp hw
  simp only [Comodule.endOfPoint_convMul, LinearMap.comp_apply,
    D.endOfPoint_rootPoints_tmul_of_forall_dividedPower_eq_zero h,
    D.endOfPoint_rootPoints_tmul_of_forall_dividedPower_eq_zero h', corootPoints_def, hc, hw']
    at key
  have h0 : v ∈ (T.cocharacter P (P.coroot i)).cocharacterWeightSpace V 0 := by
    rw [mem_cocharacterWeightSpace_iff_endOfPoint, hw', LaurentPolynomial.T_zero, key]
  rw [cocharacterWeightSpace_def] at h0 hw
  have h1 := Multiplicative.ofAdd.injective (eq_of_mem_weightSpace hv₀ hw h0)
  exact (P.toLinearMap.pairing_coweightCocharacter (.ofAdd x) (P.coroot i)).symm.trans h1

/-- **The root vector does not kill the bottom of a short root string.** Suppose that
`|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of `V`. If `v` is a nonzero vector of weight `x` with
`⟨x, α_i^∨⟩ = -1`, then `E_i v ≠ 0`. -/
theorem dividedPower_one_ne_zero
    (hV : ∀ y : ULift.{u} (Fin r) →₀ ℤ,
      weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd y) ≠ ⊥ → |P.coroot' i y| ≤ 1)
    {x : ULift.{u} (Fin r) →₀ ℤ} {v : V}
    (hv : v ∈ weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd x)) (hv₀ : v ≠ 0)
    (hx : P.coroot' i x = -1) : dividedPower V (D.rootHom i).hom.toCoalgHom 1 v ≠ 0 := by
  -- An operator `E_l⁽ⁿ⁾` which leads to a pairing outside `[-1, 1]` kills `v`.
  have key (l : ι) (n : ℕ) (h : 1 < |P.coroot' i x + n * P.coroot' i (P.root l)|) :
      dividedPower V (D.rootHom l).hom.toCoalgHom n v = 0 := by
    by_contra h₀
    have hm := (D.hasConjugationWeight l).dividedPower_mem_weightSpace n hv
    have hy := hV (x + n • P.root l) ((Submodule.ne_bot_iff _).mpr ⟨_, hm, h₀⟩)
    rw [map_add, map_nsmul, nsmul_eq_mul] at hy
    exact h.not_ge hy
  intro h₁
  have h₀ : P.coroot' i x ≠ 0 := by simp [hx]
  refine h₀ (D.coroot'_eq_zero_of_forall_dividedPower_eq_zero hv hv₀ (fun n hn ↦ ?_)
    fun n hn ↦ key _ n ?_)
  · obtain rfl | hn1 := eq_or_ne n 1
    · exact h₁
    · refine key i n (lt_abs.mpr (.inl ?_))
      simp [hx]
      omega
  · refine lt_abs.mpr (.inr ?_)
    simp [hx, P.root_reflectionPerm]
    omega

section RootSpace

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The root vectors act through `E_i`**: the element `c X_i` of the root space of `α_i` acts on
`V` as `c E_i`. -/
theorem differential_rootSpaceEquiv (c : R) :
    Comodule.differential (Derivation.cotangentLinearEquiv
        (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H))) =
      c • dividedPower V (D.rootHom i).hom.toCoalgHom 1 := by
  rw [coe_rootSpaceEquiv_apply_eq_dualCotangentMap,
    Derivation.cotangentLinearEquiv_dualCotangentMap, LinearEquiv.apply_symm_apply,
    dividedPower_one_eq_differential, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

include D in
/-- **No nonzero element of the root space kills the bottom of a short root string.** Let the base
ring be a domain and `V` torsion-free, and suppose that `|⟨y, α_i^∨⟩| ≤ 1` for all weights `y` of
`V`. If `v` is a nonzero vector of weight `x` with `⟨x, α_i^∨⟩ = -1`, and `ξ ≠ 0` lies in the root
space of `α_i`, then `ξ v ≠ 0`. -/
theorem differential_ne_zero_of_mem_adjointWeightSpace [IsDomain R] [Module.IsTorsionFree R V]
    (hV : ∀ y : ULift.{u} (Fin r) →₀ ℤ,
      weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd y) ≠ ⊥ → |P.coroot' i y| ≤ 1)
    {x : ULift.{u} (Fin r) →₀ ℤ} {v : V}
    (hv : v ∈ weightSpace V T.coordinateMap.hom.toCoalgHom (.ofAdd x)) (hv₀ : v ≠ 0)
    (hx : P.coroot' i x = -1) {ξ : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hξ : ξ ∈ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i)))
    (hξ₀ : ξ ≠ 0) : Comodule.differential (Derivation.cotangentLinearEquiv ξ) v ≠ 0 := by
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
  obtain rfl : (D.rootSpaceEquiv i c : Module.Dual R (Bialgebra.CotangentSpace R H)) = ξ :=
    congrArg Subtype.val hc
  rw [D.differential_rootSpaceEquiv, LinearMap.smul_apply]
  refine smul_ne_zero (fun h ↦ hξ₀ ?_) (D.dividedPower_one_ne_zero hV hv hv₀ hx)
  rw [h, map_zero, ZeroMemClass.coe_zero]

end RootSpace

end TauCeti.SplitMaximalTorus.RootGroups
