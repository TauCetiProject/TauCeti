/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Irreducibility
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.RepresentationTheory.OfGL
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Semisimple
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Conjugacy
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Irreducible representations and `GL_n`-irreducible subgroups

Let `k` be a field and let `ρ : G → GL_n(k)` be a homomorphism from an abstract monoid, with
`n ≠ 0`. This file proves that `ρ` is an irreducible representation exactly when no proper dynamic
parabolic subgroup `P(λ)` of `GL_n` contains all the matrices `ρ(g)`. If `G` is a group, this says
that the image of `ρ` is a `GL_n`-irreducible subgroup.

The comparison follows the model of the semisimplicity criterion
`MonoidHom.isSemisimpleRepresentation_ofGL_iff_exists_levi`, and both use the basis given by
`TauCeti.GeneralLinear.exists_basis_and_forall_mem_parabolic`.

## Main results

* `MonoidHom.isIrreducible_ofGL_iff_forall_parabolicDefiningHopfIdeal_eq_bot`: the equivalence for a
  monoid and `n ≠ 0`.
* `MonoidHom.isIrreducible_ofGL_iff_isGIrreducible_range`: the equivalence for a group, in terms of
  the image.

## References

* J.-P. Serre, *Complète réductibilité*, Séminaire Bourbaki 932 (2003-2004), §3.2.
* [G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, §3.1](https://arxiv.org/abs/1609.03491)
-/

public section

open TauCeti TauCeti.GeneralLinear TauCeti.GeneralLinear.Dynamic TauCeti.Cocharacter
open Matrix.GeneralLinearGroup Submodule

universe u

variable {k : Type u} {G : Type*} [Field k] {n : ℕ}

section Monoid

variable [Monoid G]

/-- If `ρ : G → GL_n(k)` is an irreducible representation and `P(λ)` contains all the matrices
`ρ(g)`, then `P(λ)` is all of `GL_n`. -/
theorem MonoidHom.parabolicDefiningHopfIdeal_eq_bot_of_isIrreducible_ofGL (ρ : G →* GL (Fin n) k)
    [(Representation.ofGL ρ).IsIrreducible]
    {l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k}
    (hl : ∀ g, (pointsMulEquiv (R := k) (A := k) n).symm (ρ g) ∈ parabolic k l) :
    parabolicDefiningHopfIdeal l = ⊥ := by
  obtain ⟨g, w, rfl⟩ := l.exists_eq_conjCocharacter_weightCocharacter
  obtain ⟨P, rfl⟩ := (pointsMulEquiv (R := k) (A := k) n).symm.surjective g
  rw [BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_eq_bot_iff,
    parabolicDefiningHopfIdeal_weightCocharacter, weightParabolicDefiningHopfIdeal_eq_bot_iff]
  let b := P • Pi.basisFun k (Fin n)
  have hle (i j : Fin n) : w j ≤ w i := by
    -- The span of the basis vectors of weight at least `w j` is stable, so it is everything.
    let W : Subrepresentation (Representation.ofGL ρ) :=
      Subrepresentation.ofBasis b {m | w j ≤ w m} fun g m hm i hi ↦ by
        rw [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
        exact (mem_parabolic_conjCocharacter_weightCocharacter_iff_repr w P (ρ g)).1
          (hl g) i m ((not_le.mp hi).trans_le hm)
    have hj : b j ∈ W.toSubmodule := by
      rw [Subrepresentation.toSubmodule_ofBasis]
      exact subset_span ⟨j, le_refl (w j), rfl⟩
    have hW : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun h ↦ b.ne_zero j (by
      rwa [h, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hj)
    have hi : b i ∈ W.toSubmodule := by
      rw [hW, Subrepresentation.toSubmodule_top]
      exact Submodule.mem_top
    rw [Subrepresentation.toSubmodule_ofBasis] at hi
    by_contra hij
    simpa using b.mem_span_image_iff_repr_eq_zero.1 hi i hij
  exact fun i j ↦ le_antisymm (hle j i) (hle i j)

/-- **Irreducible representations of a monoid.** For `n ≠ 0`, a homomorphism `ρ : G → GL_n(k)` is an
irreducible representation exactly when the only `P(λ)` that contain all the matrices `ρ(g)` are
equal to `GL_n`. -/
theorem MonoidHom.isIrreducible_ofGL_iff_forall_parabolicDefiningHopfIdeal_eq_bot [NeZero n]
    (ρ : G →* GL (Fin n) k) :
    (Representation.ofGL ρ).IsIrreducible ↔
      ∀ l : coordinateHopfAlgebra k n →ₐc[k] LaurentPolynomial k,
        (∀ g, (pointsMulEquiv (R := k) (A := k) n).symm (ρ g) ∈ parabolic k l) →
          parabolicDefiningHopfIdeal l = ⊥ := by
  refine ⟨fun _ _ ↦ ρ.parabolicDefiningHopfIdeal_eq_bot_of_isIrreducible_ofGL, fun h ↦ ?_⟩
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨P, s, hs, hmem⟩ := exists_basis_and_forall_mem_parabolic ρ W
  -- The basis vectors in `W` have weight `1`, and the other ones have weight `0`.
  let w (i : Fin n) : ℤ := if i ∈ s then 1 else 0
  have hw := h ((weightCocharacter (R := k) w).conjCocharacter ((pointsMulEquiv n).symm P)) hmem
  rw [BialgHom.parabolicDefiningHopfIdeal_conjCocharacter, HopfIdeal.conjugate_eq_bot_iff,
    parabolicDefiningHopfIdeal_weightCocharacter, weightParabolicDefiningHopfIdeal_eq_bot_iff] at hw
  -- All weights are equal, so `W` contains no basis vector or all of them.
  by_cases h0 : 0 ∈ s
  · refine .inr (Subrepresentation.toSubmodule_injective ?_)
    rw [Subrepresentation.toSubmodule_top, eq_top_iff]
    refine fun v _ ↦ (hs v).2 fun i hi ↦ ?_
    simpa [w, h0, hi] using hw 0 i
  · refine .inl (Subrepresentation.toSubmodule_injective ?_)
    rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
    intro v hv
    refine (Submodule.mem_bot k).2 ((P • Pi.basisFun k (Fin n)).ext_elem fun i ↦ ?_)
    have hi : i ∉ s := fun hi ↦ by simpa [w, h0, hi] using hw 0 i
    simpa using (hs v).1 hv i hi

end Monoid

section Group

variable [Group G]

/-- The image of an irreducible representation `ρ : G → GL_n(k)` is a `GL_n`-irreducible
subgroup. -/
theorem MonoidHom.isGIrreducible_range_of_isIrreducible_ofGL (ρ : G →* GL (Fin n) k)
    [(Representation.ofGL ρ).IsIrreducible] :
    ((pointsMulEquiv (R := k) (A := k) n).symm.toMonoidHom.comp ρ).range.IsGIrreducible :=
  Subgroup.isGIrreducible_iff.mpr fun _ hl ↦
    ρ.parabolicDefiningHopfIdeal_eq_bot_of_isIrreducible_ofGL fun g ↦ hl ⟨g, rfl⟩

/-- **Irreducible representations are the irreducible homomorphisms.** For `n ≠ 0`, a homomorphism
`ρ : G → GL_n(k)` is an irreducible representation exactly when its image is a `GL_n`-irreducible
subgroup. -/
theorem MonoidHom.isIrreducible_ofGL_iff_isGIrreducible_range [NeZero n] (ρ : G →* GL (Fin n) k) :
    (Representation.ofGL ρ).IsIrreducible ↔
      ((pointsMulEquiv (R := k) (A := k) n).symm.toMonoidHom.comp ρ).range.IsGIrreducible := by
  refine ⟨fun _ ↦ ρ.isGIrreducible_range_of_isIrreducible_ofGL, fun h ↦ ?_⟩
  refine ρ.isIrreducible_ofGL_iff_forall_parabolicDefiningHopfIdeal_eq_bot.mpr fun l hl ↦ ?_
  refine Subgroup.isGIrreducible_iff.mp h l ?_
  rintro _ ⟨g, rfl⟩
  exact hl g

end Group
