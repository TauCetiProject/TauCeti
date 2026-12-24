/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RepresentationTheory.Semisimple.Graded

/-!
# Semisimple limits along a cocharacter of `GL_n`

Let `k` be a field and let `ρ : G → GL_n(k)` be a homomorphism from an abstract monoid. This file
proves that there is a cocharacter `λ` of `GL_n` over `k` such that the dynamic parabolic `P(λ)`
contains the image of `ρ`, and such that the limit `g ↦ lim_{t → 0} λ(t) * ρ g * λ(t)⁻¹` is a
semisimple representation. The limit is a projection of `ρ` to a Levi subgroup of a parabolic
subgroup that contains the image. Mathematically, it is the semisimplification of `ρ`, but this file
does not identify it with `ρ.semisimplification`.

The proof chooses a basis of `k ^ n` that is adapted to a filtration by stable subspaces with
semisimple graded pieces, and an integral weight for each basis vector. The limit keeps the diagonal
blocks of the matrices of `ρ`, so it is the sum of the graded pieces.

The computation uses the limit along a conjugate cocharacter, `BialgHom.limit_conjCocharacter`:
`lim_{pλp⁻¹}(g) = p * lim_λ(p⁻¹ * g * p) * p⁻¹`.

## Main results

* `MonoidHom.exists_isSemisimpleRepresentation_limit`: each representation has a semisimple limit
  along a cocharacter.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *`\hat G`-local systems on smooth projective curves
  are potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv TauCeti.Cocharacter

namespace TauCeti.GeneralLinear

universe u

variable {k : Type u} {G : Type*} [Field k] [Monoid G] {n : ℕ}

/-- **Existence of a semisimple limit.** For each homomorphism `ρ : G → GL_n(k)` there is a
cocharacter `λ` of `GL_n` such that `P(λ)` contains the image of `ρ` and the limit of `ρ` along `λ`
is a semisimple representation `σ`. -/
theorem _root_.MonoidHom.exists_isSemisimpleRepresentation_limit (ρ : G →* GL (Fin n) k) :
    ∃ (l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k)
      (hl : ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l) (σ : G →* GL (Fin n) k),
      (∀ g, limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ = (pointsMulEquiv n).symm (σ g)) ∧
        (Representation.ofGL σ).IsSemisimpleRepresentation := by
  obtain ⟨b, w, τ, h⟩ := (Representation.ofGL ρ).exists_isSemisimpleGraded (n := n) (by simp)
  let P := (Pi.basisFun k (Fin n)).toGL ((Pi.basisFun k (Fin n)).equiv b (Equiv.refl (Fin n)))
  let l := (weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)
  have hconj (A : GL (Fin n) k) : ((pointsMulEquiv (R := k) n).symm P)⁻¹ *
      (pointsMulEquiv n).symm A * (pointsMulEquiv n).symm P =
        (pointsMulEquiv n).symm (MulAut.conj P⁻¹ A) := by
    simp
  have hentry (A : GL (Fin n) k) (i j : Fin n) :
      (MulAut.conj P⁻¹ A).val i j = b.repr (A.val.mulVec (b j)) i :=
    b.conj_toGL_equiv_apply A i j
  have hmem (g : G) : (pointsMulEquiv n).symm (MulAut.conj P⁻¹ (ρ g)) ∈
      parabolic k (weightCocharacter (R := k) w) := by
    rw [Dynamic.mem_parabolic_weightCocharacter_iff, MulEquiv.apply_symm_apply]
    intro i j hij
    rw [hentry]
    simpa [Module.Basis.toMatrix_apply] using
      h.blockTriangular g (OrderDual.toDual_lt_toDual.mpr hij)
  have hl (g : G) : (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l := by
    rw [BialgHom.mem_parabolic_conjCocharacter_iff, Algebra.ofId_self, AlgHom.mapValue_id,
      MonoidHom.id_apply, hconj]
    exact hmem g
  let σ : G →* GL (Fin n) k := (pointsMulEquiv n).toMonoidHom.comp
    ((limit k l).comp (((pointsMulEquiv n).symm.toMonoidHom.comp ρ).codRestrict _ hl))
  have hσ (g : G) : limit k l ⟨(pointsMulEquiv n).symm (ρ g), hl g⟩ =
      (pointsMulEquiv n).symm (σ g) :=
    ((pointsMulEquiv n).symm_apply_apply _).symm
  -- In the basis `b`, the limit has the matrix of the graded representation `τ`.
  have hσP (g : G) : (pointsMulEquiv n).symm (MulAut.conj P⁻¹ (σ g)) =
      limit k (weightCocharacter (R := k) w) ⟨_, hmem g⟩ := by
    rw [← hconj, ← hσ, BialgHom.limit_conjCocharacter]
    simp only [Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply, hconj]
    group
  have hτ : Representation.ofGL σ = τ := by
    ext1 g
    refine b.ext fun j ↦ b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h1 := congrArg (fun x ↦ (pointsMulEquiv n x).val i j) (hσP g)
    simp only [MulEquiv.apply_symm_apply, hentry,
      Dynamic.pointsMulEquiv_limit_weightCocharacter_apply] at h1
    rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply, h1]
    simpa [Module.Basis.toMatrix_apply, Matrix.blockDiagonalPart_apply] using
      (congr_fun₂ (h.toMatrix_eq g) i j).symm
  exact ⟨l, hl, σ, hσ, hτ ▸ h.isSemisimpleRepresentation⟩

end TauCeti.GeneralLinear
