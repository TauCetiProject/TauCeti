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
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Semisimple representations and the dynamic parabolic subgroups of `GL_n`

Let `k` be a field. Each cocharacter `λ` of `GL_n` over `k` is conjugate, by a rational point, to a
weight cocharacter (`BialgHom.exists_eq_conjCocharacter_weightCocharacter`). So the dynamic
parabolic `P(λ)` is the stabilizer of a filtration of `k ^ n`, and its Levi subgroups `Z(pλp⁻¹)`,
for `p` in `P(λ)`, are the stabilizers of the gradings that induce the same weight filtration.

It follows that a homomorphism `ρ : G → GL_n(k)` is a semisimple representation exactly when it is
completely reducible in the sense of Serre: if `P(λ)` contains the image of `ρ`, then a Levi
subgroup `Z(pλp⁻¹)` of `P(λ)` contains it. The field is arbitrary, and `G` is an abstract monoid.

For the first direction, the image preserves a filtration. For each weight `m`, semisimplicity gives
an equivariant
projection killing the span of basis vectors of weight above m. Apply it to the basis vectors of
weight m. Their images form a second basis, for which
the representation is graded. For the other direction, a stable subspace is one step of a
filtration with weights `0` and `1`, and a grading that induces it gives a stable complement.

## Main results

* `MonoidHom.isSemisimpleRepresentation_ofGL_iff_exists_levi`: the criterion for semisimplicity.
* `MonoidHom.exists_basis_and_forall_mem_parabolic`: a basis adapted to a
  subrepresentation, with a two-weight parabolic that contains the image.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  §VIII.3.1](https://arxiv.org/abs/2102.13459)
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Matrix.GeneralLinearGroup Submodule
open TauCeti.GeneralLinear.Dynamic

namespace TauCeti.GeneralLinear

universe u

/-! ### The criterion -/

section Criterion

variable {k : Type u} {G : Type*} [Field k] [Monoid G] {n : ℕ}

/-- A subrepresentation `W` of `ρ : G → GL_n(k)` is cut out, in the basis of the columns of some
matrix `P`, by the vanishing of the coordinates outside a set `s`. The dynamic parabolic of the
cocharacter with weight `1` on `s` and `0` elsewhere, conjugated by `P`, contains all the
matrices `ρ(g)`. -/
theorem _root_.MonoidHom.exists_basis_and_forall_mem_parabolic (ρ : G →* GL (Fin n) k)
    (W : Subrepresentation (Representation.ofGL ρ)) :
    ∃ (P : GL (Fin n) k) (s : Finset (Fin n)),
      (∀ v, v ∈ W.toSubmodule ↔ ∀ i ∉ s, (P • Pi.basisFun k (Fin n)).repr v i = 0) ∧
      ∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k
        ((weightCocharacter (R := k) fun i ↦ if i ∈ s then (1 : ℤ) else 0).conjCocharacter
          ((pointsMulEquiv n).symm P)) := by
  obtain ⟨b, s, hs, -⟩ :=
    W.toSubmodule.exists_basis_mem_iff_forall_repr_eq_zero (ι := Fin n) (by simp)
  obtain ⟨P, rfl⟩ := smul_basisFun_surjective b
  refine ⟨P, s, hs, fun g ↦
    (mem_parabolic_conjCocharacter_weightCocharacter_iff_repr _ P _).2 fun i j hij ↦ ?_⟩
  have hi : i ∉ s := fun hi ↦ by by_cases hj : j ∈ s <;> simp [hi, hj] at hij
  have hj : j ∈ s := by by_contra hj; simp [hi, hj] at hij
  rw [← Matrix.mulVecLin_apply, ← Matrix.toLin'_apply', ← Representation.ofGL_apply]
  refine (hs _).1 (W.apply_mem_toSubmodule g ((hs _).2 fun m hm ↦ ?_)) i hi
  simp [ne_of_mem_of_not_mem hj hm]

private theorem exists_levi_of_isSemisimpleRepresentation (ρ : G →* GL (Fin n) k)
    [(Representation.ofGL ρ).IsSemisimpleRepresentation] :
      ∀ l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
        (∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l) →
          ∃ p ∈ parabolic k l, ∀ g,
            (pointsMulEquiv n).symm (ρ g) ∈ levi k (l.conjCocharacter p) := by
  have hσ (g : G) (v : Fin n → k) : Representation.ofGL ρ g v = (ρ g).val.mulVec v := by
    rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  intro l hl
  obtain ⟨g, w, rfl⟩ := l.exists_eq_conjCocharacter_weightCocharacter
  obtain ⟨P, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective g
  obtain ⟨b', h1, h2⟩ :=
    (P • Pi.basisFun k (Fin n)).exists_graded_basis_of_isSemisimpleRepresentation
      w (Representation.ofGL ρ) fun g i j hij ↦ by
    rw [hσ]
    exact (mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P _).1 (hl g) i j hij
  obtain ⟨Q, rfl⟩ := smul_basisFun_surjective b'
  have hQ : Q * P⁻¹ * P = Q := inv_mul_cancel_right Q P
  refine ⟨(pointsMulEquiv n).symm (Q * P⁻¹),
    (mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P _).2
      fun i j hij ↦ ?_, fun g ↦ ?_⟩
  · rw [← Matrix.smul_eq_mulVec, ← Units.smul_def, ← smul_apply, ← mul_smul, hQ]
    exact h1 i j hij
  · rw [conjCocharacter_conjCocharacter, ← map_mul, hQ,
      mem_levi_conjCocharacter_weightCocharacter_iff_repr]
    exact fun i j hij ↦ hσ g _ ▸ h2 g i j hij

/-- **Semisimple representations are the completely reducible homomorphisms.** A homomorphism
`ρ : G → GL_n(k)` is a semisimple representation exactly when, for each cocharacter `λ` of `GL_n`
such that `P(λ)` contains the image of `ρ`, some Levi subgroup `Z(pλp⁻¹)` of `P(λ)` contains it. -/
theorem _root_.MonoidHom.isSemisimpleRepresentation_ofGL_iff_exists_levi (ρ : G →* GL (Fin n) k) :
    (Representation.ofGL ρ).IsSemisimpleRepresentation ↔
      ∀ l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
        (∀ g, (pointsMulEquiv n).symm (ρ g) ∈ parabolic k l) →
          ∃ p ∈ parabolic k l, ∀ g,
            (pointsMulEquiv n).symm (ρ g) ∈ levi k (l.conjCocharacter p) := by
  have hσ (g : G) (v : Fin n → k) : Representation.ofGL ρ g v = (ρ g).val.mulVec v := by
    rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  constructor
  · intro h
    exact exists_levi_of_isSemisimpleRepresentation ρ
  · refine fun h ↦ ⟨fun W ↦ ?_⟩
    obtain ⟨P, s, hs, hmem⟩ := ρ.exists_basis_and_forall_mem_parabolic W
    have hW : W.toSubmodule = span k ((P • Pi.basisFun k (Fin n)) '' s) := Submodule.ext fun v ↦
      (hs v).trans (P • Pi.basisFun k (Fin n)).mem_span_image_iff_repr_eq_zero.symm
    -- The basis vectors in `W` have weight `1`, and the other ones have weight `0`.
    let w (i : Fin n) : ℤ := if i ∈ s then 1 else 0
    have hw (i j : Fin n) : w i < w j ↔ j ∈ s ∧ i ∉ s := by
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [w, hi, hj]
    obtain ⟨p, hp, hlevi⟩ := h ((weightCocharacter (R := k) w).conjCocharacter
      ((pointsMulEquiv n).symm P)) hmem
    obtain ⟨Q, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective p
    have hQ := (mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P _).1 hp
    have hQ' := (mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P Q⁻¹).1
      (by rw [map_inv]; exact inv_mem hp)
    -- The columns of `Q * P` with index in `s` span the same subspace as the columns of `P`.
    have h1 : ∀ j ∈ s, ∀ i ∉ s,
        (P • Pi.basisFun k (Fin n)).repr (((Q * P) • Pi.basisFun k (Fin n)) j) i = 0 :=
      fun j hj i hi ↦ by
        rw [mul_smul, smul_apply, Units.smul_def, Matrix.smul_eq_mulVec]
        exact hQ i j ((hw i j).2 ⟨hj, hi⟩)
    have h2 : ∀ j ∈ s, ∀ i ∉ s,
        ((Q * P) • Pi.basisFun k (Fin n)).repr ((P • Pi.basisFun k (Fin n)) j) i = 0 :=
      fun j hj i hi ↦ by
        rw [smul_basisFun_repr_smul_basisFun, mul_inv_rev]
        simp only [Units.val_mul]
        rw [← smul_basisFun_repr_mulVec]
        exact hQ' i j ((hw i j).2 ⟨hj, hi⟩)
    have hW' : W.toSubmodule = span k (((Q * P) • Pi.basisFun k (Fin n)) '' s) := by
      refine hW.trans (le_antisymm ?_ ?_)
      · simpa using (((Q * P) • Pi.basisFun k (Fin n)).map_span_image_le_iff LinearMap.id).2 h2
      · simpa using ((P • Pi.basisFun k (Fin n)).map_span_image_le_iff LinearMap.id).2 h1
    refine W.exists_isCompl_of_basis ((Q * P) • Pi.basisFun k (Fin n)) s hW' fun g j hj i hi ↦ ?_
    have hg := hlevi g
    rw [conjCocharacter_conjCocharacter, ← map_mul,
      mem_levi_conjCocharacter_weightCocharacter_iff_repr] at hg
    rw [hσ]
    exact hg i j ((hw j i).2 ⟨hi, hj⟩).ne'

end Criterion

end TauCeti.GeneralLinear
