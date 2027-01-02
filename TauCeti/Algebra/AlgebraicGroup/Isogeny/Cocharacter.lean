/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CommutingCocharacters
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Isogeny.FiniteKernel
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Lifting cocharacters and split tori through homomorphisms with finite kernel

Let `G' → G` be a homomorphism of affine groups over a field with finite kernel, for instance an
isogeny. By `CommHopfAlgCat.Hom.eq_of_comp_eq_of_finite_kernel`, a cocharacter of `G` has at most
one lift to `G'`. Over an infinite field it follows that two cocharacters of `G'` have commuting
values at rational points if their images in `G` do.

A lift need not exist: the identity of `𝔾ₘ` does not lift through the isogeny `z ↦ z²` of `𝔾ₘ`. But
over an infinite field, a homomorphism from a split torus to `G` lifts as soon as its composites
with the cocharacters in one finite basis lift.

## Main results

* `CommHopfAlgCat.Hom.commute_pointsHom_of_finite_kernel`: over an infinite field, lifts of
  cocharacters with commuting values have commuting values.
* `CommHopfAlgCat.Hom.existsUnique_comp_eq_of_forall_cocharacter`: over an infinite field, a
  homomorphism from a split torus lifts if the cocharacters in a finite basis lift.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 21.
-/

public section

open CategoryTheory TauCeti TauCeti.CommHopfAlgCat

namespace CommHopfAlgCat.Hom

universe u

variable {k : Type u} [Field k] [Infinite k] {H K : _root_.CommHopfAlgCat.{u} k} (f : H ⟶ K)
  [Module.Finite k (K ⧸ (kernelHopfIdeal f).toIdeal)]

/-- **Lifts of commuting cocharacters commute.** Let `G' → G` be a homomorphism with finite kernel
over an infinite field. If the values of two cocharacters of `G'` at rational points commute in `G`,
then they commute in `G'`.

This fails over `𝔽₃`, where `𝔾ₘ` has only the rational points `±1`. The matrices `diag(-1, 1)` and
`!![0, 1; 1, 0]` are values at `-1` of cocharacters of `GL₂`. They do not commute, but their images
under the isogeny `GL₂ → PGL₂ × 𝔾ₘ`, `g ↦ (g, det g)`, do. -/
theorem commute_pointsHom_of_finite_kernel {l l' : K →ₐc[k] LaurentPolynomial k}
    (h : ∀ u v : kˣ, Commute (Cocharacter.pointsHom k (l.comp f.hom) u)
      (Cocharacter.pointsHom k (l'.comp f.hom) v)) (u v : kˣ) :
    Commute (Cocharacter.pointsHom k l u) (Cocharacter.pointsHom k l' v) := by
  refine l'.commute_pointsHom_of_mem_levi ((BialgHom.conjCocharacter_eq_self_iff _ _).1
    (congrArg Hom.hom <| f.eq_of_comp_eq_of_finite_kernel (G := .of k (LaurentPolynomial k))
      (_root_.CommHopfAlgCat.ofHom _) (_root_.CommHopfAlgCat.ofHom _)
      (_root_.CommHopfAlgCat.hom_ext ?_))) v
  simp only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    BialgHom.conjCocharacter_comp]
  refine Cocharacter.pointsHom_injective (A := k) (algebraMap k k).injective
    (MonoidHom.ext fun v ↦ ?_)
  rw [BialgHom.pointsHom_conjCocharacter, ← Cocharacter.pointsHom_comp, Algebra.ofId_self,
    AlgHom.mapValue_id, MonoidHom.id_apply, (h u v).eq, mul_inv_cancel_right]

/-- **A homomorphism from a split torus lifts through a homomorphism with finite kernel if the
cocharacters in a basis lift.** Let `G' → G` be a homomorphism with finite kernel over an infinite
field, with coordinate map `f`, and let `π` be the coordinate map of a homomorphism `D(M) → G`,
where `M` has a finite basis `b`. If the composites of `π` with the cocharacters in the dual basis
of `b` lift to `G'`, then `π` lifts to `G'`, in exactly one way. -/
theorem existsUnique_comp_eq_of_forall_cocharacter {M ι : Type*} [AddCommGroup M] [Finite ι]
    (b : Module.Basis ι ℤ M) (π : H →ₐc[k] MonoidAlgebra k (Multiplicative M))
    (h : ∀ i, ∃ l : K →ₐc[k] LaurentPolynomial k,
      l.comp f.hom = π.cocharacter (b.coord i).toAddMonoidHom.toMultiplicative) :
    ∃! τ : K →ₐc[k] MonoidAlgebra k (Multiplicative M), τ.comp f.hom = π := by
  choose l hl using h
  obtain ⟨τ, hτ, -⟩ := BialgHom.existsUnique_cocharacter_coord_eq b l fun i j _ ↦
    f.commute_pointsHom_of_finite_kernel fun u v ↦ by
      rw [hl, hl, BialgHom.pointsHom_cocharacter, BialgHom.pointsHom_cocharacter]
      exact (Commute.all _ _).map _
  refine ⟨τ, BialgHom.ext_cocharacter_coord b fun i ↦ by
    rw [← BialgHom.cocharacter_comp, hτ, hl], fun τ' hτ' ↦ ?_⟩
  refine BialgHom.ext_cocharacter_coord b fun i ↦
    congrArg Hom.hom <| f.eq_of_comp_eq_of_finite_kernel (G := .of k (LaurentPolynomial k))
      (_root_.CommHopfAlgCat.ofHom _) (_root_.CommHopfAlgCat.ofHom _)
      (_root_.CommHopfAlgCat.hom_ext ?_)
  simp only [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
    BialgHom.cocharacter_comp, hτ', hτ, hl]

end CommHopfAlgCat.Hom
