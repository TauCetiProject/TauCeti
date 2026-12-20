/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.BrauerNesbitt
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.PointMaps
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The semisimplification is the only semisimple limit

Let `λ` be a cocharacter of `GL_n`. This file proves that a point of the dynamic parabolic `P(λ)`
and its limit `lim_{t → 0} λ(t) * g * λ(t)⁻¹` have the same characteristic polynomial, over an
arbitrary commutative ring.

Let `k` be a field and let `ρ : G → GL_n(k)` be a homomorphism whose image is in `P(λ)`. By the
Brauer–Nesbitt theorem, `ρ` and its limit along `λ` have equivalent semisimplifications. So two
semisimple limits of `ρ`, along two cocharacters, are conjugate by a rational point of `GL_n`.

## Main results

* `BialgHom.charpoly_limit`: the limit keeps the characteristic polynomial.
* `TauCeti.GeneralLinear.nonempty_equiv_semisimplification_of_limit`: a representation and its limit
  have equivalent semisimplifications.
* `TauCeti.GeneralLinear.exists_conj_eq_of_limit`: two semisimple limits are conjugate.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u v

section Charpoly

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}

/-- **The limit keeps the characteristic polynomial.** -/
@[simp↓]
theorem _root_.BialgHom.charpoly_limit (l : coordinateHopfAlgebra R n →ₐc[R] LaurentPolynomial R)
    (g : WithConv (coordinateHopfAlgebra R n →ₐ[R] A)) (hg : g ∈ parabolic A l) :
    (pointsMulEquiv n (limit A l ⟨g, hg⟩)).val.charpoly = (pointsMulEquiv n g).val.charpoly := by
  -- Over the Laurent polynomials, the polynomial extension of `g` is a conjugate of `g`.
  have h1 : (pointsMulEquiv n (extend A l ⟨g, hg⟩)).val.charpoly =
      ((pointsMulEquiv n g).val.map Polynomial.C).charpoly := by
    have h2 := congrArg (pointsMulEquiv n) (ofPolyPoint_extend (A := A) (l := l) ⟨g, hg⟩)
    rw [Dynamic.pointsMulEquiv_ofPolyPoint, conjugate_apply, constPoint_apply,
      ← AlgHom.mapValue_apply] at h2
    simp only [map_mul, map_inv, pointsMulEquiv_mapValue] at h2
    refine Matrix.charpoly_eq_of_map_eq_conj Polynomial.toLaurent_injective
      (P := pointsMulEquiv n (genericPoint A l)) (Matrix.ext fun i j ↦ ?_)
    simpa [Matrix.mul_apply, LaurentPolynomial.algebraMap_apply] using
      congrArg (fun M ↦ M.val i j) h2
  -- The limit is the value of the extension at zero.
  have h3 : (pointsMulEquiv n (limit A l ⟨g, hg⟩)).val =
      (pointsMulEquiv n (extend A l ⟨g, hg⟩)).val.map (Polynomial.evalRingHom 0) := by
    ext i j
    rw [limit_apply, Dynamic.pointsMulEquiv_evalZeroPoint, Matrix.GeneralLinearGroup.map_apply]
    simp
  rw [h3, Matrix.charpoly_map, h1, Matrix.charpoly_map, Polynomial.map_map]
  convert Polynomial.map_id
  ext a
  simp

end Charpoly

variable {k : Type u} {G : Type*} [Field k] [Monoid G] {n : ℕ}

/-- A representation and its limit along a cocharacter have equivalent semisimplifications. -/
theorem nonempty_equiv_semisimplification_of_limit {ρ σ : G →* GL (Fin n) k}
    {l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k}
    (hl : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l)
    (h : ∀ g, limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ = (pointsMulEquiv n).symm (σ g)) :
    Nonempty (Representation.Equiv (Representation.semisimplification (.ofGL ρ))
      (Representation.semisimplification (.ofGL σ))) := by
  refine (Representation.nonempty_equiv_semisimplification_iff_charpoly_eq _ _).mpr fun g ↦ ?_
  have h1 := l.charpoly_limit _ (hl g)
  rw [h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
  simp only [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin, h1]

/-- **The semisimple limit is unique up to conjugation.** If the limits `σ` and `σ'` of `ρ` along
two cocharacters are semisimple representations, then a point of `GL_n(k)` conjugates `σ` to
`σ'`. -/
theorem exists_conj_eq_of_limit {ρ σ σ' : G →* GL (Fin n) k}
    {l l' : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k}
    (hl : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l)
    (hl' : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l')
    (h : ∀ g, limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ = (pointsMulEquiv n).symm (σ g))
    (h' : ∀ g, limit k l' ⟨(pointsMulEquiv n).symm (ρ g), hl' g⟩ = (pointsMulEquiv n).symm (σ' g))
    (hσ : (Representation.ofGL σ).IsSemisimpleRepresentation)
    (hσ' : (Representation.ofGL σ').IsSemisimpleRepresentation) :
    ∃ p : GL (Fin n) k, ∀ g, σ' g = p * σ g * p⁻¹ := by
  obtain ⟨e₁⟩ := nonempty_equiv_semisimplification_of_limit hl h
  obtain ⟨e₂⟩ := nonempty_equiv_semisimplification_of_limit hl' h'
  obtain ⟨e₃⟩ := (Representation.nonempty_equiv_semisimplification_iff _).mpr hσ
  obtain ⟨e₄⟩ := (Representation.nonempty_equiv_semisimplification_iff _).mpr hσ'
  exact (((e₃.symm.trans e₁.symm).trans e₂).trans e₄).symm.exists_conj_ofGL

end TauCeti.GeneralLinear
