/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Naturality
import TauCeti.Algebra.Group.Hom.Powers

/-!
# Semisimple parts of points and isogenies

Let `G₂ → G₁` be a homomorphism of affine groups over a field `k`, and let `K` be a perfect field
over `k`. Suppose that `G₂(K) → G₁(K)` is surjective with finite kernel, for instance an isogeny
with `K` algebraically closed. The semisimple part of the image of a point is the image of its
semisimple part, so conjugacy of semisimple parts in `G₁(K)` lifts to `G₂(K)` up to the kernel. As
the kernel is finite, it lifts up to a nonzero power.

A power is needed: the points `1` and `-1` of `SL₂` have the same image in `PGL₂`, but they are not
conjugate if the characteristic is not two.

## Main results

* `TauCeti.HopfAlgebra.Point.exists_isConj_semisimplePart_pow`: if the images of two points of `G₂`
  have conjugate semisimple parts, then so do the two points, up to a common nonzero power.
* `TauCeti.CommHopfAlgCat.IsIsogeny.exists_mapDomain_eq_and_isConj_semisimplePart_pow`: if the image
  of `x` under an isogeny and a point `t` of `G₁` have conjugate semisimple parts, then some point
  over `t` has the same semisimple part as `x`, up to conjugation and a nonzero power.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

/-- **Conjugacy of semisimple parts along a homomorphism with finite kernel.** Let `G₂ → G₁` be
surjective with finite kernel on points. If the images in `G₁` of two points `g` and `g'` of `G₂`
have conjugate semisimple parts, then so do `g` and `g'`, up to a common nonzero power. -/
theorem HopfAlgebra.Point.exists_isConj_semisimplePart_pow {k H₁ H₂ K : Type u} [Field k]
    [CommRing H₁] [CommRing H₂] [_root_.HopfAlgebra k H₁] [_root_.HopfAlgebra k H₂] [Field K]
    [Algebra k K] [PerfectField K] {φ : H₁ →ₐc[k] H₂} [Finite (BialgHom.mapDomain (A := K) φ).ker]
    (hφ : Function.Surjective (BialgHom.mapDomain (A := K) φ)) {g g' : WithConv (H₂ →ₐ[k] K)}
    (h : IsConj (semisimplePart k H₁ K (BialgHom.mapDomain φ g))
      (semisimplePart k H₁ K (BialgHom.mapDomain φ g'))) :
    ∃ n : ℕ, n ≠ 0 ∧ IsConj (semisimplePart k H₂ K g ^ n) (semisimplePart k H₂ K g' ^ n) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨c, rfl⟩ := hφ c
  rw [semisimplePart_mapDomain, semisimplePart_mapDomain, ← map_inv, ← map_mul, ← map_mul] at hc
  obtain ⟨n, hn, hpow⟩ := MonoidHom.exists_pow_eq_pow_of_finite_image_ker (.id _)
    (BialgHom.mapDomain (A := K) φ) (Set.toFinite _) hc
  exact ⟨n, hn, isConj_iff.2 ⟨c, by simpa only [MonoidHom.id_apply, conj_pow] using hpow⟩⟩

/-- **Conjugacy of semisimple parts lifts through an isogeny up to a power.** Let `G₂ → G₁` be an
isogeny and let `K` be algebraically closed. If the image of a point `x` of `G₂` and a point `t` of
`G₁` have conjugate semisimple parts, then there is a point `y` of `G₂` over `t` such that the
semisimple parts of `x` and `y` have conjugate `m`-th powers for some `m ≠ 0`. -/
theorem CommHopfAlgCat.IsIsogeny.exists_mapDomain_eq_and_isConj_semisimplePart_pow {k K : Type u}
    [Field k] [Field K] [Algebra k K] [IsAlgClosed K] {H₁ H₂ : _root_.CommHopfAlgCat.{u} k}
    {f : H₁ ⟶ H₂} (hf : IsIsogeny f) {x : WithConv (H₂ →ₐ[k] K)} {t : WithConv (H₁ →ₐ[k] K)}
    (h : IsConj (HopfAlgebra.Point.semisimplePart k H₁ K (BialgHom.mapDomain f.hom x))
      (HopfAlgebra.Point.semisimplePart k H₁ K t)) :
    ∃ y : WithConv (H₂ →ₐ[k] K), BialgHom.mapDomain f.hom y = t ∧ ∃ m : ℕ, m ≠ 0 ∧
      IsConj (HopfAlgebra.Point.semisimplePart k H₂ K x ^ m)
        (HopfAlgebra.Point.semisimplePart k H₂ K y ^ m) := by
  have hsurj : Function.Surjective (BialgHom.mapDomain (A := K) f.hom) :=
    hf.mapPointsFunctor_app_surjective K
  have := BialgHom.finite_ker_mapDomain (K := K) hf.finite
  obtain ⟨y, rfl⟩ := hsurj t
  exact ⟨y, rfl, HopfAlgebra.Point.exists_isConj_semisimplePart_pow hsurj h⟩

end TauCeti
