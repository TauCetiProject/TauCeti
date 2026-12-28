/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter.Basic

/-!
# Pseudocharacters with values in an affine group

Let `C` be a commutative Hopf algebra over a commutative semiring `O`. It represents an affine group
`H`, and the points of `H` over a commutative `O`-algebra `S` are the algebra maps `C → S` with the
convolution product. The tensor power `⨂ⁿ C` is the coordinate algebra of `Hⁿ`.

We use the algebra `O[Hⁿ]^H` of functions on `Hⁿ` that are invariant under simultaneous
conjugation by `H`. The invariance is an equation over the universal tuple, so it holds for the
points over each coefficient algebra, also a nonreduced one. A reindexing of the coordinates and
the multiplication of the last two coordinates give maps between these algebras.

An `H`-*pseudocharacter* of `Γ` with values in `A` is a family of algebra maps
`Θₙ : O[Hⁿ]^H → Map(Γⁿ, A)` that is compatible with these two operations. This is the algebraic part
of the definition of V. Lafforgue: `Θₙ(f)` is an arbitrary function on `Γⁿ`. For a topological
group `Γ` the continuity of these functions is a separate condition, which is not imposed here. The
setting of an arbitrary base ring `O`, with the evaluation at a homomorphism, is that of J. Quast.

A homomorphism `ρ : Γ → H(A)` gives the pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))`, and
conjugate homomorphisms give the same one. The algebra `⨂⁰ C` is `O`, so `Θ₀` is the coefficient map
and contains no data.

These are the relative pseudocharacters of `TauCeti.HopfAlgebra.RelativePseudocharacter` for the
identity `H → H`. Their operations and lemmas are those of relative pseudocharacters, and the
pseudocharacter of `ρ` is `RelativePseudocharacter.ofHom (BialgHom.id O C) ρ`.

## Main declarations

* `TauCeti.HopfAlgebra.Pseudocharacter`: pseudocharacters with values in an affine group.
* `TauCeti.HopfAlgebra.Pseudocharacter.ofHom_conj`: conjugate homomorphisms have the same
  pseudocharacter.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.toPseudocharacter`: the restriction of a relative
  pseudocharacter to the functions that are invariant under conjugation by all of `H`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.equivPseudocharacter`: for `N ≃ H` the relative
  pseudocharacters are the pseudocharacters with values in `H`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Section 11.
* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definition 3.1 and the evaluation at a representation after it.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne,
  *$\hat{G}$-local systems on smooth projective curves are potentially automorphic*,
  Acta Math. 223 (2019), Definition 4.1 and Lemma 4.3.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.7](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v

variable {O : Type u} {C : Type v} [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]

variable (O C) in
/-- An `H`-pseudocharacter of `Γ` with coefficients in `A` is a family of algebra maps
`O[Hⁿ]^H → Map(Γⁿ, A)` for all `n`, compatible with the reindexing of
coordinates and with the multiplication of the last two coordinates. It is a relative
pseudocharacter for the identity of `H`. -/
abbrev Pseudocharacter (Γ A : Type*) [Mul Γ] [Semiring A] [Algebra O A] :=
  RelativePseudocharacter (BialgHom.id O C) Γ A

namespace Pseudocharacter

variable {Γ A : Type*} [MulOne Γ] [CommSemiring A] [Algebra O A]

/-- Conjugate homomorphisms have the same pseudocharacter. -/
@[simp]
theorem ofHom_conj (ρ : Γ →* WithConv (C →ₐ[O] A)) (g : WithConv (C →ₐ[O] A)) :
    RelativePseudocharacter.ofHom (BialgHom.id O C)
        ((MulAut.conj g : WithConv (C →ₐ[O] A) →* WithConv (C →ₐ[O] A)).comp ρ) =
      RelativePseudocharacter.ofHom (BialgHom.id O C) ρ := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using
    RelativePseudocharacter.ofHom_conj (r := BialgHom.id O C) ρ g

end Pseudocharacter

namespace RelativePseudocharacter

variable {N : Type*} [CommSemiring N] [Bialgebra O N] {r : C →ₐc[O] N} {Γ A : Type*} [Mul Γ]
  [Semiring A] [Algebra O A]

/-- The restriction of a relative pseudocharacter to the functions that are invariant under
conjugation by all of `H`. -/
def toPseudocharacter (Θ : RelativePseudocharacter r Γ A) : Pseudocharacter O C Γ A :=
  Θ.restrict fun _ ↦ r.tupleInvariants_le_tupleInvariantsAlong

@[simp]
theorem toPseudocharacter_apply (Θ : RelativePseudocharacter r Γ A) {n : ℕ}
    (f : (BialgHom.id O C).tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    Θ.toPseudocharacter.toAlgHom n f γ = Θ.toAlgHom n
      (Subalgebra.inclusion (r.tupleInvariants_le_tupleInvariantsAlong) f) γ :=
  restrict_apply _ _ _ _

/-- The restriction of the relative pseudocharacter of a homomorphism `ρ` is the pseudocharacter
of `ρ`. -/
@[simp]
theorem toPseudocharacter_ofHom {Γ A : Type*} [MulOne Γ] [CommSemiring A] [Algebra O A]
    (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom r ρ).toPseudocharacter = ofHom (BialgHom.id O C) ρ :=
  by simp only [toPseudocharacter, restrict_ofHom]

/-- For an isomorphism `N ≃ H`, for example for `N = H⁰` and connected `H`, the relative
pseudocharacters are the pseudocharacters with values in `H`. -/
def equivPseudocharacter (hr : Bijective r) :
    RelativePseudocharacter r Γ A ≃ Pseudocharacter O C Γ A where
  toFun := toPseudocharacter
  invFun := restrict fun _ ↦ (tupleInvariantsAlong_eq_of_bijective hr).le
  left_inv Θ := by simp only [toPseudocharacter, restrict_restrict, restrict_self]
  right_inv Θ := by simp only [toPseudocharacter, restrict_restrict, restrict_self]

theorem equivPseudocharacter_apply (hr : Bijective r) (Θ : RelativePseudocharacter r Γ A) :
    equivPseudocharacter hr Θ = Θ.toPseudocharacter :=
  (rfl)

theorem equivPseudocharacter_symm_apply (hr : Bijective r) (Θ : Pseudocharacter O C Γ A) :
    (equivPseudocharacter hr).symm Θ =
      Θ.restrict fun _ ↦ (tupleInvariantsAlong_eq_of_bijective hr).le :=
  (rfl)

end RelativePseudocharacter

end TauCeti.HopfAlgebra
