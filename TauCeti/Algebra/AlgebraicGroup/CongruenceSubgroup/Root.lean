/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
import Mathlib.Dynamics.Newton
import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Convolution.Ideal
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Roots in congruence subgroups of nilpotent level

Let `H` be a Hopf algebra over `k`, let `R` be a commutative `k`-algebra, `I` a nilpotent ideal of
`R` and `r` a natural number that is invertible in `R`. This file proves that each point of the
congruence subgroup `G(R)_I = ker (G(R) → G(R ⧸ I))` has exactly one `r`-th root in `G(R)_I`. No
smoothness and no finiteness condition is necessary. This complements
`TauCeti.HopfAlgebra.pow_mem_congruenceSubgroup_pow_succ`, where the exponent is in `I`.

The proof takes the root in the convolution algebra of all linear maps from `H` to `R`. This algebra
is not commutative, but an element that is nilpotent up to `1` has a unique `r`-th root of the same
type in each algebra in which `r` is invertible. The uniqueness in the convolution algebra of
`H ⊗ H` then shows that the root is a homomorphism of algebras.

Fargues and Scholze use this formal `r`-th root map for an action of a cyclic group of prime order
`r` on `G`: it gives an equivariant retraction of the formal completion of the space of cocycles
onto the fixed locus.

## Main results

* `TauCeti.existsUnique_isNilpotent_sub_one_and_pow_eq`: the unique root in an algebra.
* `TauCeti.HopfAlgebra.existsUnique_mem_congruenceSubgroup_pow_eq`: the unique root of a point.
* `TauCeti.HopfAlgebra.injOn_pow_congruenceSubgroup` and
  `TauCeti.HopfAlgebra.eq_one_of_mem_congruenceSubgroup_of_pow_eq_one`: a congruence subgroup of
  nilpotent level has no torsion of invertible order.
* `TauCeti.HopfAlgebra.map_eq_self_of_mem_congruenceSubgroup_of_map_pow_eq`: the root map is
  equivariant, so the root of a fixed point is a fixed point.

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
such that `v ^ r = u` and `v - 1` is nilpotent. The algebra `E` need not be commutative. For a
rational algebra, `Units.existsUnique_isNilpotent_sub_one_and_zpow_eq` gives the root by the
exponential and the logarithm. -/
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

namespace HopfAlgebra

variable {k H R : Type*} [CommSemiring k] [Semiring H] [_root_.HopfAlgebra k H]
  [CommRing R] [Algebra k R] {I : Ideal R} {r : ℕ}

/-- A point that is congruent to the identity modulo a nilpotent ideal is nilpotent up to `1` in the
convolution algebra. -/
private theorem isNilpotent_toLinearMap_sub_one (hI : IsNilpotent I) {x : WithConv (H →ₐ[k] R)}
    (hx : x ∈ congruenceSubgroup k H I) : IsNilpotent (toConv x.ofConv.toLinearMap - 1) :=
  WithConv.isNilpotent_of_forall_mem hI (mem_congruenceSubgroup_iff_toLinearMap_sub_one.mp hx)

/-- A root in the convolution algebra reduces to the identity if the given point does so. -/
private theorem convPostcomp_root (hr : IsUnit (r : R)) {x : WithConv (H →ₐ[k] R)}
    (hx : x ∈ congruenceSubgroup k H I) {v : WithConv (H →ₗ[k] R)} (hv : IsNilpotent (v - 1))
    (hvx : v ^ r = toConv x.ofConv.toLinearMap) :
    (Ideal.Quotient.mkₐ k I).convPostcomp v = 1 := by
  let π := (Ideal.Quotient.mkₐ k I).convPostcomp (C := H)
  have hπx : π (v ^ r) = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, hvx]
    exact Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.mpr
      (mem_congruenceSubgroup_iff_toLinearMap_sub_one.mp hx)
  have hr' : IsUnit (r : R ⧸ I) := by simpa using hr.map (Ideal.Quotient.mk I)
  exact (existsUnique_isNilpotent_sub_one_and_pow_eq (K := R ⧸ I)
    (u := (1 : WithConv (H →ₗ[k] R ⧸ I))) hr' (by simp)).unique
      ⟨by simpa using hv.map π, by rw [← map_pow, hπx]⟩ ⟨by simp, one_pow r⟩

/-- The root in the convolution algebra is multiplicative. -/
private theorem root_comp_mul' (hI : IsNilpotent I) (hr : IsUnit (r : R))
    {x : WithConv (H →ₐ[k] R)} (hx : x ∈ congruenceSubgroup k H I) {v : WithConv (H →ₗ[k] R)}
    (hv : IsNilpotent (v - 1)) (hvx : v ^ r = toConv x.ofConv.toLinearMap) :
    toConv (v.ofConv ∘ₗ LinearMap.mul' k H) = WithConv.mulTensor v v := by
  let μ : WithConv (H →ₗ[k] R) →ₐ[k] WithConv (H ⊗[k] H →ₗ[k] R) :=
    (_root_.Bialgebra.mulCoalgHom k H).convPrecomp
  have hsq : IsNilpotent (WithConv.mulTensor v v - 1) := by
    refine WithConv.isNilpotent_of_forall_mem hI (Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.mp ?_)
    rw [map_sub, map_one, AlgHom.convPostcomp_mulTensor, convPostcomp_root hr hx hv hvx,
      WithConv.mulTensor_one_one, sub_self]
  have hpow : WithConv.mulTensor v v ^ r = WithConv.mulTensor (v ^ r) (v ^ r) := by
    have h := map_pow (WithConv.mulTensorAlgHom (R := k) (C := R) (M := H) (N := H)) (v ⊗ₜ v) r
    simpa [Algebra.TensorProduct.tmul_pow] using h.symm
  have hμ : IsNilpotent (μ v - 1) := by simpa using hv.map μ
  refine (existsUnique_isNilpotent_sub_one_and_pow_eq (K := R) hr
    (hμ.isNilpotent_pow_sub_one r)).unique ⟨hμ, rfl⟩ ⟨hsq, ?_⟩
  rw [hpow, ← map_pow, hvx]
  exact (AlgHom.toConv_toLinearMap_comp_mul' x.ofConv).symm

/-- **The formal `r`-th root.** Let `I` be a nilpotent ideal of `R` and let `r` be invertible in
`R`. Each point of the congruence subgroup of level `I` has exactly one `r`-th root in this
subgroup. -/
theorem existsUnique_mem_congruenceSubgroup_pow_eq (hI : IsNilpotent I) (hr : IsUnit (r : R))
    {x : WithConv (H →ₐ[k] R)} (hx : x ∈ congruenceSubgroup k H I) :
    ∃! y, y ∈ congruenceSubgroup k H I ∧ y ^ r = x := by
  obtain ⟨v, ⟨hv, hvx⟩, huniq⟩ := existsUnique_isNilpotent_sub_one_and_pow_eq (K := R) hr
    (isNilpotent_toLinearMap_sub_one hI hx)
  have hvI : ∀ h, (v - 1).ofConv h ∈ I := Ideal.Quotient.convPostcomp_mkₐ_eq_zero_iff.mp <| by
    rw [map_sub, map_one, convPostcomp_root hr hx hv hvx, sub_self]
  have hmul := root_comp_mul' hI hr hx hv hvx
  have hone : v.ofConv 1 = 1 := by
    obtain ⟨n, hn⟩ := hI
    have hnil : IsNilpotent (v.ofConv 1 - 1) :=
      ⟨n, by simpa [hn] using Ideal.pow_mem_pow (hvI 1) n⟩
    have hunit : IsUnit (v.ofConv 1) := by simpa using hnil.isUnit_add_one
    exact hunit.mul_left_cancel (by
      simpa using (congrArg (fun F ↦ F.ofConv (1 ⊗ₜ[k] 1)) hmul).symm)
  have hy₀ := AlgHom.toConv_toLinearMap_ofConvMul v hone hmul
  refine ⟨toConv (AlgHom.ofConvMul v hone hmul),
    ⟨mem_congruenceSubgroup_iff_toLinearMap_sub_one.mpr ?_, ?_⟩, fun y ⟨hy, hyx⟩ ↦ ?_⟩
  · rwa [ofConv_toConv, hy₀]
  · refine WithConv.toConv_toLinearMap_injective ((AlgHom.toLinearMap_convPow _ r).trans ?_)
    rw [ofConv_toConv, hy₀, hvx]
  · refine WithConv.toConv_toLinearMap_injective
      ((huniq _ ⟨isNilpotent_toLinearMap_sub_one hI hy, ?_⟩).trans hy₀.symm)
    rw [← AlgHom.toLinearMap_convPow, hyx]

/-- The `r`-th power map is injective on the congruence subgroup of a nilpotent level, if `r` is
invertible in `R`. -/
theorem injOn_pow_congruenceSubgroup (hI : IsNilpotent I) (hr : IsUnit (r : R)) :
    Set.InjOn (· ^ r) (congruenceSubgroup k H I : Set (WithConv (H →ₐ[k] R))) :=
  fun _ hx _ hy hxy ↦ (existsUnique_mem_congruenceSubgroup_pow_eq hI hr
    (pow_mem hx r)).unique ⟨hx, rfl⟩ ⟨hy, hxy.symm⟩

/-- **No torsion of invertible order near the identity.** A point of the congruence subgroup of a
nilpotent level with trivial `r`-th power is the identity, if `r` is invertible in `R`. -/
theorem eq_one_of_mem_congruenceSubgroup_of_pow_eq_one (hI : IsNilpotent I) (hr : IsUnit (r : R))
    {x : WithConv (H →ₐ[k] R)} (hx : x ∈ congruenceSubgroup k H I) (h : x ^ r = 1) : x = 1 :=
  injOn_pow_congruenceSubgroup hI hr hx (one_mem _) (by simpa using h)

/-- **The root map is equivariant.** Let `Φ` be an endomorphism of the group of `R`-points, for
example from an endomorphism of the group scheme or of the algebra `R`. If `y` and `Φ y` are in the
congruence subgroup of a nilpotent level and `Φ` fixes `y ^ r`, then `Φ` fixes `y`. -/
theorem map_eq_self_of_mem_congruenceSubgroup_of_map_pow_eq (hI : IsNilpotent I)
    (hr : IsUnit (r : R)) (Φ : WithConv (H →ₐ[k] R) →* WithConv (H →ₐ[k] R))
    {y : WithConv (H →ₐ[k] R)} (hy : y ∈ congruenceSubgroup k H I)
    (hΦ : Φ y ∈ congruenceSubgroup k H I) (hfix : Φ (y ^ r) = y ^ r) : Φ y = y :=
  injOn_pow_congruenceSubgroup hI hr hΦ hy ((map_pow Φ y r).symm.trans hfix)

end HopfAlgebra

end TauCeti
