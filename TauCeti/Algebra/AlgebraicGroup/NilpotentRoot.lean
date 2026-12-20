/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Dynamics.Newton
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
is not commutative, but an element that is nilpotent up to `1` has a unique `r`-th root of the same
type in each algebra in which `r` is invertible. The uniqueness in the convolution algebra of
`H ⊗ H` then shows that the root is a homomorphism of algebras.

Fargues and Scholze use this formal `r`-th root map for an action of a cyclic group of prime order
`r` on `G`: it gives an equivariant retraction of the formal completion of the space of cocycles
onto the fixed locus.

## Main results

* `TauCeti.existsUnique_isNilpotent_sub_one_and_pow_eq`: the unique root in an algebra.
* `TauCeti.Bialgebra.existsUnique_pow_eq_of_sub_mem`: the unique root of a point.
* `TauCeti.Bialgebra.eq_one_of_pow_eq_one_of_sub_mem`: a point with trivial `r`-th power that is
  congruent to the identity is the identity.
* `TauCeti.Bialgebra.apply_eq_self_of_apply_pow_eq`: the root map is equivariant, so the root of a
  fixed point is a fixed point.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Lemma VIII.5.16](https://arxiv.org/abs/2102.13459)
-/

public section

open scoped TensorProduct IsMulCommutative
open Polynomial WithConv

namespace TauCeti

section Algebra

variable {K E : Type*} [CommRing K] [Ring E] [Algebra K E] {r : ℕ}

/-- The unique root in a commutative algebra, from Newton's method. -/
private theorem existsUnique_root_of_comm {S : Type*} [CommRing S] (hr : IsUnit (r : S)) {u : S}
    (hu : IsNilpotent (u - 1)) : ∃! v : S, IsNilpotent (v - 1) ∧ v ^ r = u := by
  have h := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (R := S) (S := S)
    (P := X ^ r - C u) (x := 1) (by simpa [← isNilpotent_neg_iff (x := u - 1)] using hu)
    (by simpa [derivative_X_pow] using hr)
  simpa [← isNilpotent_neg_iff (x := _ - (1 : S)), sub_eq_zero] using h

/-- **Roots of elements that are nilpotent up to `1`.** Let `r` be invertible in `K`, and let `u` be
an element of a `K`-algebra `E` such that `u - 1` is nilpotent. Then there is exactly one `v` in `E`
such that `v ^ r = u` and `v - 1` is nilpotent. The algebra `E` need not be commutative. -/
theorem existsUnique_isNilpotent_sub_one_and_pow_eq (hr : IsUnit (r : K)) {u : E}
    (hu : IsNilpotent (u - 1)) : ∃! v : E, IsNilpotent (v - 1) ∧ v ^ r = u := by
  -- In the commutative algebra that `w` generates, each such element `u` has a unique root.
  have key (w : E) (u : Algebra.adjoin K {w}) (hu : IsNilpotent ((u : E) - 1)) :
      ∃! v : Algebra.adjoin K {w}, IsNilpotent ((v : E) - 1) ∧ v ^ r = u := by
    have hval (v : Algebra.adjoin K {w}) : IsNilpotent ((v : E) - 1) ↔ IsNilpotent (v - 1) :=
      IsNilpotent.map_iff (f := (Algebra.adjoin K {w}).val) Subtype.val_injective (r := v - 1)
    have hr' : IsUnit (r : Algebra.adjoin K {w}) := by
      simpa using hr.map (algebraMap K (Algebra.adjoin K {w}))
    simp only [hval] at hu ⊢
    exact existsUnique_root_of_comm (S := Algebra.adjoin K {w}) hr' hu
  obtain ⟨v, ⟨hv, hvu⟩, -⟩ := key u ⟨u, Algebra.self_mem_adjoin_singleton K u⟩ hu
  replace hvu : (v : E) ^ r = u := congrArg Subtype.val hvu
  refine ⟨v, ⟨hv, hvu⟩, fun w ⟨hw, hwu⟩ ↦ ?_⟩
  -- Both `w` and `v` are in the algebra that `w` generates.
  let w' : Algebra.adjoin K {w} := ⟨w, Algebra.self_mem_adjoin_singleton K w⟩
  have hle : Algebra.adjoin K {u} ≤ Algebra.adjoin K {w} :=
    Algebra.adjoin_singleton_le (hwu ▸ pow_mem w'.property r)
  have h := (key w (w' ^ r) (by simpa [w', hwu] using hu)).unique (y₁ := w')
    (y₂ := ⟨v, hle v.property⟩) ⟨hw, rfl⟩ ⟨hv, Subtype.ext (hvu.trans hwu.symm)⟩
  exact congrArg Subtype.val h

end Algebra

namespace Bialgebra

variable {R H A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal A} {r : ℕ}

section Coalgebra

variable {C : Type*} [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- A map is congruent to the unit modulo `I` exactly when its reduction is the unit. -/
private theorem convPostcomp_mkₐ_eq_one_iff {f : WithConv (C →ₗ[R] A)} :
    (Ideal.Quotient.mkₐ R I).convPostcomp f = 1 ↔ ∀ x, (f - 1) x ∈ I := by
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ R I).convPostcomp, ← map_sub]
  exact Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff

/-- An `r`-th root of `f` that is nilpotent up to `1` is congruent to `1` if `f` is so. -/
private theorem sub_one_mem_of_pow (hr : IsUnit (r : A)) {f v : WithConv (C →ₗ[R] A)}
    (hf : ∀ x, (f - 1) x ∈ I) (hv : IsNilpotent (v - 1)) (hvf : v ^ r = f) (x : C) :
    (v - 1) x ∈ I := by
  let π := (Ideal.Quotient.mkₐ R I).convPostcomp (C := C)
  have hr' : IsUnit (r : A ⧸ I) := by simpa using hr.map (Ideal.Quotient.mk I)
  have h : π v = 1 := (existsUnique_isNilpotent_sub_one_and_pow_eq (K := A ⧸ I)
    (u := (1 : WithConv (C →ₗ[R] A ⧸ I))) hr' (by simp)).unique
      ⟨by simpa using hv.map π, by
        rw [← map_pow, hvf, convPostcomp_mkₐ_eq_one_iff.mpr hf]⟩ ⟨by simp, one_pow r⟩
  exact convPostcomp_mkₐ_eq_one_iff.mp h x

end Coalgebra

variable [CommRing H] [Bialgebra R H]

/-- A point that is congruent to the identity is nilpotent up to `1` in the convolution algebra. -/
private theorem isNilpotent_toLinearMap_sub_one (hI : IsNilpotent I) {g : WithConv (H →ₐ[R] A)}
    (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) :
    IsNilpotent (toConv g.ofConv.toLinearMap - 1) :=
  WithConv.isNilpotent_of_forall_mem hI hg

/-- The root in the convolution algebra is multiplicative. -/
private theorem root_comp_mul' (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} {v : WithConv (H →ₗ[R] A)} (hvI : ∀ x, (v - 1) x ∈ I)
    (hvg : v ^ r = toConv g.ofConv.toLinearMap) :
    toConv (v.ofConv ∘ₗ LinearMap.mul' R H) = mulTensor v v := by
  let μ := convolutionDelta R A H
  have hsq : ∀ t, (mulTensor v v - 1) t ∈ I := convPostcomp_mkₐ_eq_one_iff.mp (by
    rw [AlgHom.convPostcomp_mulTensor, convPostcomp_mkₐ_eq_one_iff.mpr hvI, mulTensor_one_one])
  have hu : μ (v ^ r) = mulTensor (v ^ r) (v ^ r) := by
    rw [convolutionDelta_apply, hvg]
    exact AlgHom.toConv_toLinearMap_comp_mul' g.ofConv
  have hpow : mulTensor (v ^ r) (v ^ r) = mulTensor v v ^ r := by
    simpa [Algebra.TensorProduct.tmul_pow] using map_pow mulTensorAlgHom (v ⊗ₜ[R] v) r
  have hnil : IsNilpotent (μ v - 1) := by
    simpa using (WithConv.isNilpotent_of_forall_mem hI hvI).map μ
  have hunil : IsNilpotent (μ (v ^ r) - 1) := by
    rw [map_pow]
    exact hnil.isNilpotent_pow_sub_one r
  rw [← convolutionDelta_apply]
  exact (existsUnique_isNilpotent_sub_one_and_pow_eq (K := A) hr hunil).unique
    ⟨hnil, (map_pow μ v r).symm⟩
    ⟨WithConv.isNilpotent_of_forall_mem hI hsq, hpow.symm.trans hu.symm⟩

/-- **The formal `r`-th root.** Let `I` be a nilpotent ideal of `A` and let `r` be invertible in
`A`. Each `A`-point `g` of an affine monoid scheme that is congruent to the identity modulo `I` has
exactly one `r`-th root that is congruent to the identity modulo `I`. -/
theorem existsUnique_pow_eq_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I) :
    ∃! h : WithConv (H →ₐ[R] A),
      (∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I) ∧ h ^ r = g := by
  obtain ⟨v, ⟨hv, hvg⟩, huniq⟩ := existsUnique_isNilpotent_sub_one_and_pow_eq (K := A) hr
    (isNilpotent_toLinearMap_sub_one hI hg)
  have hvI := sub_one_mem_of_pow hr hg hv hvg
  have hmul := root_comp_mul' hI hr hvI hvg
  have hone : v.ofConv 1 = 1 := by
    have hnil : IsNilpotent (v.ofConv 1 - 1) := by
      have h : v.ofConv 1 - 1 ∈ I := by simpa using hvI 1
      obtain ⟨n, hn⟩ := hI
      exact ⟨n, by simpa [hn] using Ideal.pow_mem_pow h n⟩
    have hunit : IsUnit (v.ofConv 1) := by simpa using hnil.isUnit_add_one
    exact hunit.mul_left_cancel (by simpa using congr(($hmul).ofConv (1 ⊗ₜ 1)).symm)
  refine ⟨toConv (AlgHom.ofConvMul v hone hmul), ⟨fun x ↦ by simpa using hvI x, ?_⟩,
    fun h ⟨hh, hhg⟩ ↦ ?_⟩
  · exact WithConv.toConv_toLinearMap_injective ((AlgHom.toLinearMap_convPow _ r).trans
      ((congrArg (· ^ r) (AlgHom.toConv_toLinearMap_ofConvMul v hone hmul)).trans hvg))
  · refine WithConv.toConv_toLinearMap_injective
      ((huniq _ ⟨isNilpotent_toLinearMap_sub_one hI hh, ?_⟩).trans
        (AlgHom.toConv_toLinearMap_ofConvMul v hone hmul).symm)
    rw [← AlgHom.toLinearMap_convPow, hhg]

/-- Two points that are congruent to the identity are equal if their `r`-th powers are equal. -/
theorem eq_of_pow_eq_pow_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g h : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (hh : ∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I) (hgh : g ^ r = h ^ r) : g = h := by
  have hgn := isNilpotent_toLinearMap_sub_one hI hg
  refine WithConv.toConv_toLinearMap_injective
    ((existsUnique_isNilpotent_sub_one_and_pow_eq (K := A) hr
      (hgn.isNilpotent_pow_sub_one r)).unique ⟨hgn, rfl⟩
        ⟨isNilpotent_toLinearMap_sub_one hI hh, ?_⟩)
  rw [← AlgHom.toLinearMap_convPow, ← AlgHom.toLinearMap_convPow, hgh]

/-- **No torsion of invertible order near the identity.** A point that is congruent to the identity
modulo a nilpotent ideal and whose `r`-th power is the identity is the identity, if `r` is
invertible in `A`. -/
theorem eq_one_of_pow_eq_one_of_sub_mem (hI : IsNilpotent I) (hr : IsUnit (r : A))
    {g : WithConv (H →ₐ[R] A)} (hg : ∀ x, g x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (h : g ^ r = 1) : g = 1 :=
  eq_of_pow_eq_pow_of_sub_mem hI hr hg (by simp) (by rw [h, one_pow])

/-- **The root map is equivariant.** Let `Φ` be an endomorphism of the monoid of `A`-points, for
example from an endomorphism of the monoid scheme or of the algebra `A`. If `h` and `Φ h` are
congruent to the identity and `Φ` fixes `h ^ r`, then `Φ` fixes `h`. -/
theorem apply_eq_self_of_apply_pow_eq (hI : IsNilpotent I) (hr : IsUnit (r : A))
    (Φ : WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] A)) {h : WithConv (H →ₐ[R] A)}
    (hh : ∀ x, h x - algebraMap R A (Coalgebra.counit x) ∈ I)
    (hΦ : ∀ x, Φ h x - algebraMap R A (Coalgebra.counit x) ∈ I) (hfix : Φ (h ^ r) = h ^ r) :
    Φ h = h :=
  eq_of_pow_eq_pow_of_sub_mem hI hr hΦ hh ((map_pow Φ h r).symm.trans hfix)

end Bialgebra

end TauCeti
