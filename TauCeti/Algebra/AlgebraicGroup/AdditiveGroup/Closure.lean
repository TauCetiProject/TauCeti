/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.CharZero.IntCast
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Powers along an additive one-parameter subgroup

Over a field of characteristic zero, the integral multiples of a nonzero parameter
are infinite. A regular function vanishing on their images therefore pulls back
to the zero polynomial on the additive group.

For points with values in a commutative algebra, where the parameter may be nilpotent, the multiples
still determine the linear coefficient. So a closed subgroup contains the image of one point with
nonzero parameter exactly when its Lie algebra contains the derivative of the one-parameter
subgroup, and then it contains the image of every point. In characteristic `p` this fails: the
kernel of Frobenius in `𝔾ₐ` has the same Lie algebra as `𝔾ₐ`.

## Main results

* `TauCeti.AdditiveGroup.vanishingIdeal_zpowers_mapDomain`: the powers of the image of a nonzero
  parameter are schematically dense in the image of the additive group.
* `TauCeti.AdditiveGroup.mapDomain_gaPointsMulEquiv_symm_mem_quotientPointsSubgroup_iff`: the points
  of an additive one-parameter subgroup that lie in a closed subgroup.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.7, proof of Lemma 2.13.
-/

public section

open CategoryTheory WithConv

universe u

namespace TauCeti

variable {k : Type*} [Field k] [CharZero k]

namespace AdditiveGroup

private theorem eq_zero_of_zpowers {q : WithConv (coordinateHopfAlgebra k →ₐ[k] k)}
    (hq : (gaPointsMulEquiv q).toAdd ≠ 0) {x : coordinateHopfAlgebra k}
    (hx : ∀ n : ℤ, (q ^ n).ofConv x = 0) : x = 0 := by
  apply (SymmetricAlgebra.equivPolynomial (R := k)).injective
  rw [map_zero]
  let t (n : ℤ) := (n : k) * (gaPointsMulEquiv q).toAdd
  have hi : (Set.range t).Infinite := TauCeti.infinite_range_intCast_mul hq
  apply Polynomial.eq_of_infinite_eval_eq
  apply hi.mono
  rintro _ ⟨n, rfl⟩
  have ht : t n = (q ^ n).ofConv (SymmetricAlgebra.ι k k 1) := by
    rw [← toAdd_gaPointsMulEquiv, map_zpow, toAdd_zpow, zsmul_eq_mul]
  -- The infinite evaluation criterion leaves membership in its equalizer set.
  rw [Set.mem_ofPred_eq, ht, Polynomial.eval_zero, SymmetricAlgebra.eval_equivPolynomial]
  exact hx n

/-- For a homomorphism from the additive group to any affine group over a field
of characteristic zero, the powers of the image of a nonzero parameter are
schematically dense in its image. -/
theorem vanishingIdeal_zpowers_mapDomain
    {H : Type*} [CommRing H] [_root_.HopfAlgebra k H] (f : H →ₐc[k] coordinateHopfAlgebra k)
    {q : WithConv (coordinateHopfAlgebra k →ₐ[k] k)} (hq : (gaPointsMulEquiv q).toAdd ≠ 0) :
    HopfIdeal.vanishingIdeal (Subgroup.zpowers (BialgHom.mapDomain f q)) = HopfIdeal.ker f := by
  ext x
  rw [HopfIdeal.mem_vanishingIdeal, HopfIdeal.mem_ker]
  constructor
  · intro hx
    apply eq_zero_of_zpowers hq
    intro n
    have h : ((BialgHom.mapDomain f q) ^ n).ofConv x = 0 :=
      hx ⟨_, Subgroup.zpow_mem_zpowers (BialgHom.mapDomain f q) n⟩
    rw [← map_zpow, BialgHom.mapDomain_apply_apply] at h
    exact h
  · intro hx p
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp p.property
    rw [← hn, ← map_zpow, BialgHom.mapDomain_apply_apply, hx, map_zero]

/-- If a regular function on `𝔾ₐ` vanishes at all integral multiples of a nonzero element `a` of a
commutative algebra over a field of characteristic zero, then its linear coefficient is zero. The
other coefficients need not vanish, because `a` may be nilpotent. -/
theorem coeff_one_eq_zero_of_forall_zsmul {A : Type*} [CommRing A] [Algebra k A] {a : A}
    (ha : a ≠ 0) {f : SymmetricAlgebra k k}
    (hf : ∀ n : ℤ, ((gaPointsMulEquiv (R := k)).symm (.ofAdd (n • a))).ofConv f = 0) :
    coeff k 1 f = 0 := by
  by_contra hc
  refine ha ((Module.forall_dual_apply_eq_zero_iff k a).mp fun φ ↦ ?_)
  -- After applying `φ`, the values at the multiples `n • a` are those of a polynomial `q` at `n`.
  let p := SymmetricAlgebra.equivPolynomial f
  let q : Polynomial k :=
    ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j (φ (p.coeff j • a ^ j))
  have hq : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q
      ((Set.infinite_range_of_injective (Int.cast_injective (α := k))).mono ?_)
    rintro _ ⟨n, rfl⟩
    have h := congrArg φ (hf n)
    rw [← SymmetricAlgebra.aeval_equivPolynomial, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd,
      Polynomial.aeval_eq_sum_range, map_sum, map_zero] at h
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
    rw [Polynomial.eval_monomial, ← Int.cast_smul_eq_zsmul k, smul_pow, smul_comm,
      map_smul φ (_ ^ j), smul_eq_mul, mul_comm]
  have h1 : q.coeff 1 = φ (coeff k 1 f • a) := by
    rw [← coeff_equivPolynomial, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single 1 (fun j _ hj ↦ Polynomial.coeff_monomial_of_ne _ hj.symm) fun h ↦ ?_,
      Polynomial.coeff_monomial_same, pow_one]
    have hp : p.coeff 1 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at h; lia)
    rw [hp, zero_smul, map_zero, map_zero, Polynomial.coeff_zero]
  rw [hq, Polynomial.coeff_zero, map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left hc

/-- **The points of an additive one-parameter subgroup in a closed subgroup.** Let `x : 𝔾ₐ → G` be a
homomorphism over a field of characteristic zero. For a point `a` of `𝔾ₐ` with values in a
commutative algebra, `x(a)` lies in the closed subgroup `V(I)` exactly when `a = 0` or the
derivative of `x` lies in the Lie algebra of `V(I)`. -/
theorem mapDomain_gaPointsMulEquiv_symm_mem_quotientPointsSubgroup_iff {k : Type u} [Field k]
    [CharZero k] {H : CommHopfAlgCat.{u} k} (x : H ⟶ coordinateHopfAlgebra k) (I : HopfIdeal k H)
    {A : Type*} [CommRing A] [Algebra k A] (a : A) :
    x.hom.mapDomain (gaPointsMulEquiv.symm (.ofAdd a)) ∈
        CommHopfAlgCat.quotientPointsSubgroup H I (CommAlgCat.of k A) ↔
      derivationComp (B := k) x.hom (gaTangentLinearEquiv.symm 1) ∈ I.lieSubalgebra ∨ a = 0 := by
  constructor
  · refine fun h ↦ or_iff_not_imp_right.mpr fun ha ↦
      (HopfIdeal.mem_lieSubalgebra_iff _ _).mpr fun y hy ↦ ?_
    have hc : coeff k 1 (x.hom y) = 0 := coeff_one_eq_zero_of_forall_zsmul ha fun n ↦ by
      have hn := (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp (zpow_mem h n) y hy
      rwa [← map_zpow, ← map_zpow, ← ofAdd_zsmul, BialgHom.mapDomain_apply_apply] at hn
    apply (Bialgebra.CounitAlgebra.algEquivSelf k H k).injective
    rw [algEquivSelf_derivationComp_apply, algEquivSelf_gaTangentLinearEquiv_symm_apply, map_zero]
    exact (congrArg (· • (1 : k)) hc).trans (zero_smul k 1)
  · rintro (h | rfl)
    · -- The preimage of `V(I)` in `𝔾ₐ` has the full Lie algebra, so it is `𝔾ₐ`.
      have hbot : I.map x.hom = ⊥ := by
        refine HopfIdeal.eq_bot_of_lieSubalgebra_eq_top_of_charZero
          (geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra k) _ ?_
        rw [HopfIdeal.lieSubalgebra_map, eq_top_iff]
        intro d _
        obtain ⟨c, rfl⟩ := gaTangentLinearEquiv.symm.surjective d
        rw [LieSubalgebra.mem_comap, gaTangentLinearEquiv_symm_eq_smul_symm_one, map_smul,
          derivationCompLieHom_apply]
        exact I.lieSubalgebra.smul_mem c h
      refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mpr fun y hy ↦ ?_
      have hxy := HopfIdeal.mem_map_of_mem x.hom hy
      rw [hbot, HopfIdeal.mem_bot] at hxy
      rw [BialgHom.mapDomain_apply_apply, hxy, map_zero]
    · rw [ofAdd_zero, map_one, map_one]
      exact one_mem _

end AdditiveGroup

end TauCeti
