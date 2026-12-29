/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Nilpotent.UnipotentRoot
import Mathlib.RingTheory.Bialgebra.GroupLike
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Coalgebra.Convolution.Ideal
import TauCeti.Algebra.Coalgebra.Convolution.Scalar
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Roots of the points of an affine group that are congruent to the identity

Let `G` be an affine monoid scheme over `R` with coordinate bialgebra `H`, let `A` be a commutative
`R`-algebra, `I` a nilpotent ideal of `A` and `r` a natural number that is invertible in `A`. This
file proves that each point `g` of `G(A)` with `g ≡ 1` modulo `I` has exactly one `r`-th root
`h` in `G(A)` with `h ≡ 1` modulo `I`. No smoothness and no finiteness condition is necessary.

The proof takes the root in the convolution algebra of all linear maps from `H` to `A`. This algebra
need not be commutative. An element nilpotent up to `1` has a unique `r`-th root of the same
type in each algebra in which `r` is invertible. The uniqueness in the convolution algebra of
`H ⊗ H` then shows that the root is a homomorphism of algebras.

Fargues and Scholze use this formal `r`-th root map for an action of a cyclic group of prime order
`r` on `G`: it gives an equivariant retraction of the formal completion of the space of cocycles
onto the fixed locus.

## Main results

* `IsUnit.existsUnique_isNilpotent_sub_one_and_pow_eq`: the unique unipotent root
  of a unipotent element when `r` is invertible.
* `IsNilpotent.existsUnique_pow_eq_of_sub_mem`: the unique root of a point.
* `IsNilpotent.eq_one_of_pow_eq_one_of_sub_mem`: a point with trivial `r`-th power that is
  congruent to the identity is the identity.
* `IsNilpotent.apply_eq_self_of_apply_pow_eq`: a root of a fixed point is fixed if its image
  remains congruent to the identity.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VIII.5.16](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct
open WithConv Ideal.Quotient TauCeti.Bialgebra

namespace IsNilpotent

variable {R H A : Type*} [CommSemiring R] [CommRing A] [Algebra R A] {I : Ideal A} {r : ℕ}
variable [Semiring H] [Bialgebra R H]

/-- The root in the convolution algebra is multiplicative. -/
private theorem root_comp_mul' (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} {v : WithConv (H →ₗ[R] A)}
    (hvI : ∀ x, (v - 1) x ∈ I)
    (hvg : v ^ r = toConv g.ofConv.toLinearMap) :
    toConv (v.ofConv ∘ₗ LinearMap.mul' R H) = mulTensor v v := by
  have hv := WithConv.isNilpotent_of_forall_mem hI hvI
  let μ := convolutionDelta R A H
  have hsq : ∀ t, (mulTensor v v - 1) t ∈ I := convPostcomp_mkₐ_eq_one_iff.mp (by
    rw [AlgHom.convPostcomp_mulTensor, convPostcomp_mkₐ_eq_one_iff.mpr hvI, mulTensor_one_one])
  have hu : μ (v ^ r) = mulTensor (v ^ r) (v ^ r) := by
    rw [convolutionDelta_apply, hvg]
    exact AlgHom.toConv_toLinearMap_comp_mul' g.ofConv
  have hpow : mulTensor (v ^ r) (v ^ r) = mulTensor v v ^ r := by
    simpa [Algebra.TensorProduct.tmul_pow] using map_pow mulTensorAlgHom (v ⊗ₜ[R] v) r
  have hnil : IsNilpotent (μ v - 1) := by
    simpa using hv.map μ
  have hunil : IsNilpotent (μ (v ^ r) - 1) := by
    rw [map_pow]
    exact hnil.isNilpotent_pow_sub_one r
  rw [← convolutionDelta_apply]
  exact (hr.natCast_of_algebra.existsUnique_isNilpotent_sub_one_and_pow_eq hunil).unique
    ⟨hnil, (map_pow μ v r).symm⟩
    ⟨WithConv.isNilpotent_of_forall_mem hI hsq, hpow.symm.trans hu.symm⟩

/-- **The formal `r`-th root.** Let `I` be a nilpotent ideal of `A` and let `r` be invertible in
`A`. Each `A`-point `g` of an affine monoid scheme that is congruent to the identity modulo `I` has
exactly one `r`-th root that is congruent to the identity modulo `I`. -/
theorem existsUnique_pow_eq_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) :
    ∃! h : WithConv (H →ₐ[R] A),
      (∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I) ∧ h ^ r = g := by
  obtain ⟨v, ⟨hv, hvg⟩, huniq⟩ :=
    hr.natCast_of_algebra.existsUnique_isNilpotent_sub_one_and_pow_eq
      (hI.isNilpotent_toLinearMap_sub_one hg)
  have hvI := hr.sub_one_mem_of_pow (by simpa using hg) hv hvg
  have hmul := root_comp_mul' hI hr hvI hvg
  have hone : v.ofConv 1 = 1 := by
    have hnil : IsNilpotent (v.ofConv 1 - 1) := by
      simpa using hv.map ((IsGroupLikeElem.one (R := R) (A := H)).evalConv (C := A))
    have hunit : IsUnit (v.ofConv 1) := by simpa using hnil.isUnit_add_one
    apply (IsIdempotentElem.iff_eq_one_of_isUnit hunit).mp
    simpa [IsIdempotentElem] using congr(($hmul).ofConv (1 ⊗ₜ 1)).symm
  refine ⟨toConv (AlgHom.ofConvMul v hone hmul), ⟨fun x ↦ by simpa using hvI x, ?_⟩,
    fun h ⟨hh, hhg⟩ ↦ ?_⟩
  · exact WithConv.toConv_toLinearMap_injective ((AlgHom.toLinearMap_convPow _ r).trans
      ((congrArg (· ^ r) (AlgHom.toConv_toLinearMap_ofConvMul v hone hmul)).trans hvg))
  · refine WithConv.toConv_toLinearMap_injective
      ((huniq _ ⟨isNilpotent_toLinearMap_sub_one hI hh, ?_⟩).trans
        (AlgHom.toConv_toLinearMap_ofConvMul v hone hmul).symm)
    rw [← AlgHom.toLinearMap_convPow, hhg]

/-- Let `I` be nilpotent and `r` a unit in `A`. Two points congruent to the identity modulo `I`
are equal if their `r`-th powers are equal. -/
theorem eq_of_pow_eq_pow_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g h : WithConv (H →ₐ[R] A)} (hgh : g ^ r = h ^ r)
    (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (hh : ∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I) : g = h := by
  have hgn := isNilpotent_toLinearMap_sub_one hI hg
  refine WithConv.toConv_toLinearMap_injective
    ((hr.natCast_of_algebra.existsUnique_isNilpotent_sub_one_and_pow_eq
      (hgn.isNilpotent_pow_sub_one r)).unique ⟨hgn, rfl⟩
        ⟨isNilpotent_toLinearMap_sub_one hI hh, ?_⟩)
  rw [← AlgHom.toLinearMap_convPow, ← AlgHom.toLinearMap_convPow, hgh]

/-- **No torsion of invertible order near the identity.** A point that is congruent to the identity
modulo a nilpotent ideal and whose `r`-th power is the identity is the identity, if `r` is
invertible in `A`. -/
theorem eq_one_of_pow_eq_one_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} (h : g ^ r = 1)
    (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) : g = 1 :=
  eq_of_pow_eq_pow_of_sub_mem hI hr (by rw [h, one_pow]) hg (by simp)

/-- **Roots of fixed points remain fixed under the congruence hypothesis.**
Assume that `I` is nilpotent and `r` is a unit in `A`.
Let `Φ` be an endomorphism of the monoid of `A`-points, for
example from an endomorphism of the monoid scheme or of the algebra `A`. If `h` and `Φ h` are
congruent to the identity and `Φ` fixes `h ^ r`, then `Φ` fixes `h`. -/
theorem apply_eq_self_of_apply_pow_eq (hI : IsNilpotent I) (hr : IsUnit (r : A))
    (Φ : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] A)) {h : WithConv (H →ₐ[R] A)}
    (hh : ∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (hΦ : ∀ x, Φ h x - algebraMap R A (Coalgebra.counit x) ∈ I) (hfix : Φ (h ^ r) = h ^ r) :
    Φ h = h :=
  eq_of_pow_eq_pow_of_sub_mem hI hr ((map_pow Φ h r).symm.trans hfix) hΦ hh

end IsNilpotent
