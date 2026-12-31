/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.LinearAlgebra.Basis.Submodule
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# Subrepresentations and dynamic parabolics of the general linear group

For a representation of a monoid by matrices over a field, a subrepresentation determines
a basis and a weight parabolic containing the image.

## Main result

* `MonoidHom.exists_basis_and_forall_mem_parabolic`: for a monoid homomorphism to `GL_n(k)`
  over a field and a subrepresentation, an adapted basis and a parabolic with weights in
  `{0, 1}` containing the image.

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

end TauCeti.GeneralLinear
