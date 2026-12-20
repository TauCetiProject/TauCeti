/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.BrauerNesbitt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.PointMaps

/-!
# The semisimplification is the only semisimple limit

Let `λ` be a cocharacter of `GL_n`. This file proves that a point of the dynamic parabolic `P(λ)`
and its limit `lim_{t → 0} λ(t) * g * λ(t)⁻¹` have the same characteristic polynomial, over an
arbitrary commutative ring.

Let `k` be a field and let `ρ : G → GL_n(k)` be a homomorphism whose image is in `P(λ)`. By the
Brauer–Nesbitt theorem, `ρ` and its limit along `λ` have equivalent semisimplifications. So two
semisimple limits of `ρ`, along two cocharacters, are conjugate by a rational point of `GL_n`.

## Main results

* `TauCeti.GeneralLinear.charpoly_limit`: the limit keeps the characteristic polynomial.
* `TauCeti.GeneralLinear.nonempty_equiv_semisimplification_of_limit`: a representation and its limit
  have equivalent semisimplifications.
* `TauCeti.GeneralLinear.exists_conj_eq_of_limit`: two semisimple limits are conjugate.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *`Ĝ`-local systems on smooth projective curves are
  potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u

section Charpoly

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

/-- **The limit keeps the characteristic polynomial.** -/
theorem charpoly_limit (l : coordinateHopfAlgebra R n →ₐc[R] LaurentPolynomial R)
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (hg : g ∈ parabolic A l) :
    (pointsMulEquiv n (limit A l ⟨g, hg⟩)).val.charpoly = (pointsMulEquiv n g).val.charpoly := by
  set N := pointsMulEquiv n (extend A l ⟨g, hg⟩) with hN
  have h1 : N.val.charpoly = (pointsMulEquiv n g).val.charpoly.map Polynomial.C := by
    refine Polynomial.map_injective _ Polynomial.toLaurent_injective ?_
    have h2 := congrArg (pointsMulEquiv n) (ofPolyPoint_extend (A := A) (l := l) ⟨g, hg⟩)
    rw [ofPolyPoint_apply, ← AlgHom.mapValue_apply, pointsMulEquiv_mapValue, conjugate_apply,
      map_mul, map_mul, map_inv, constPoint_apply, ← AlgHom.mapValue_apply,
      pointsMulEquiv_mapValue, ← hN] at h2
    have h4 (B : Type u) [CommRing B] (f : B →+* LaurentPolynomial A) (M : GL (Fin n) B) :
        (Matrix.GeneralLinearGroup.map f M).val.charpoly = M.val.charpoly.map f :=
      Matrix.charpoly_map M.val f
    have h3 := congrArg (fun M ↦ M.val.charpoly) h2
    beta_reduce at h3
    rw [h4, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj,
      h4] at h3
    rw [Polynomial.map_map]
    refine Eq.trans ?_ (h3.trans ?_)
    · congr 1
    · congr 1
      ext a
      simp [LaurentPolynomial.algebraMap_apply]
  rw [limit_apply, Dynamic.pointsMulEquiv_evalZeroPoint, ← hN]
  change (N.val.map _).charpoly = _
  rw [Matrix.charpoly_map, h1, Polynomial.map_map]
  convert Polynomial.map_id
  ext a
  simp

end Charpoly

variable {k : Type u} {G : Type*} [Field k] [Group G] {n : ℕ}

/-- A representation and its limit along a cocharacter have equivalent semisimplifications. -/
theorem nonempty_equiv_semisimplification_of_limit {ρ σ : G →* GL (Fin n) k}
    {l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k}
    (hl : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l)
    (h : ∀ g, limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ = (pointsMulEquiv n).symm (σ g)) :
    Nonempty (Representation.Equiv
      (Representation.semisimplification ((Units.coeHom _).comp
        (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ) : Representation k G (Fin n → k)))
      (Representation.semisimplification ((Units.coeHom _).comp
        (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp σ) :
          Representation k G (Fin n → k)))) := by
  refine (Representation.nonempty_equiv_semisimplification_iff_charpoly_eq _ _).mpr fun g ↦ ?_
  have h1 := charpoly_limit l _ (hl g)
  rw [h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
  change (Matrix.mulVecLin (ρ g).val).charpoly = (Matrix.mulVecLin (σ g).val).charpoly
  rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin, h1]

/-- **The semisimple limit is unique up to conjugation.** If the limits `σ` and `σ'` of `ρ` along
two cocharacters are semisimple representations, then a point of `GL_n(k)` conjugates `σ` to
`σ'`. -/
theorem exists_conj_eq_of_limit {ρ σ σ' : G →* GL (Fin n) k}
    {l l' : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k}
    (hl : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l)
    (hl' : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l')
    (h : ∀ g, limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ = (pointsMulEquiv n).symm (σ g))
    (h' : ∀ g, limit k l' ⟨(pointsMulEquiv n).symm (ρ g), hl' g⟩ = (pointsMulEquiv n).symm (σ' g))
    (hσ : Representation.IsSemisimpleRepresentation ((Units.coeHom _).comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp σ) : Representation k G (Fin n → k)))
    (hσ' : Representation.IsSemisimpleRepresentation ((Units.coeHom _).comp
      (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp σ') : Representation k G (Fin n → k))) :
    ∃ p : GL (Fin n) k, ∀ g, σ' g = p * σ g * p⁻¹ := by
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_of_limit hl h
  obtain ⟨e₂⟩ := nonempty_equiv_semisimplification_of_limit hl' h'
  obtain ⟨e₃⟩ := (Representation.nonempty_equiv_semisimplification_iff _).mpr hσ
  obtain ⟨e₄⟩ := (Representation.nonempty_equiv_semisimplification_iff _).mpr hσ'
  let e := ((e₃.symm.trans e₁.symm).trans e₂).trans e₄
  refine ⟨Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv), fun g ↦ ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  refine Matrix.GeneralLinearGroup.toLin.injective (Units.ext (LinearMap.ext fun x ↦ ?_))
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
  exact (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x).symm

end TauCeti.GeneralLinear
