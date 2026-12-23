/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.RelativePseudocharacter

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
identity `H → H`. Each operation and lemma below is the case of the identity of the one for relative
pseudocharacters, which also has the `simp` attribute.

## Main declarations

* `TauCeti.HopfAlgebra.Pseudocharacter`: pseudocharacters with values in an affine group.
* `TauCeti.HopfAlgebra.Pseudocharacter.ofHom`: the pseudocharacter of a homomorphism.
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

variable {Γ Γ' Γ'' : Type*} {n : ℕ}

section Semiring

variable {A B D : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B] [Semiring D]
  [Algebra O D]

section Mul

variable [Mul Γ]

/-- The function on `Γⁿ` of an invariant function on `Hⁿ`. -/
abbrev toAlgHom (Θ : Pseudocharacter O C Γ A) (n : ℕ) :
    tupleInvariants O C (Fin n) →ₐ[O] ((Fin n → Γ) → A) :=
  RelativePseudocharacter.toAlgHom Θ n

/-- Compatibility with the reindexing of coordinates. -/
theorem toAlgHom_reindexInvariants (Θ : Pseudocharacter O C Γ A) {m n : ℕ} (ζ : Fin m → Fin n)
    (f : tupleInvariants O C (Fin m)) (γ : Fin n → Γ) :
    Θ.toAlgHom n (reindexInvariants ζ f) γ = Θ.toAlgHom m f (γ ∘ ζ) :=
  RelativePseudocharacter.toAlgHom_reindexInvariants Θ ζ f γ

/-- Compatibility with the multiplication of the last two coordinates. -/
theorem toAlgHom_mergeInvariants (Θ : Pseudocharacter O C Γ A) {n : ℕ}
    (f : tupleInvariants O C (Fin (n + 1))) (γ : Fin (n + 2) → Γ) :
    Θ.toAlgHom (n + 2) (mergeInvariants f) γ =
      Θ.toAlgHom (n + 1) f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ) :=
  RelativePseudocharacter.toAlgHom_mergeInvariants Θ f γ

protected theorem ext {Θ Θ' : Pseudocharacter O C Γ A} (h : Θ.toAlgHom = Θ'.toAlgHom) : Θ = Θ' :=
  RelativePseudocharacter.ext h

protected theorem ext_iff {Θ Θ' : Pseudocharacter O C Γ A} :
    Θ = Θ' ↔ Θ.toAlgHom = Θ'.toAlgHom :=
  RelativePseudocharacter.ext_iff

/-- Two pseudocharacters are equal when all their values are equal. -/
theorem ext_apply {Θ Θ' : Pseudocharacter O C Γ A}
    (h : ∀ n (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      Θ.toAlgHom n f γ = Θ'.toAlgHom n f γ) :
    Θ = Θ' :=
  RelativePseudocharacter.ext_apply h

/-- Change of the coefficients of a pseudocharacter. -/
abbrev map (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) : Pseudocharacter O C Γ B :=
  RelativePseudocharacter.map φ Θ

theorem map_apply (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ) : (Θ.map φ).toAlgHom n f γ = φ (Θ.toAlgHom n f γ) :=
  RelativePseudocharacter.map_apply φ Θ f γ

theorem map_id (Θ : Pseudocharacter O C Γ A) : Θ.map (AlgHom.id O A) = Θ :=
  RelativePseudocharacter.map_id Θ

theorem map_map (ψ : B →ₐ[O] D) (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) :
    (Θ.map φ).map ψ = Θ.map (ψ.comp φ) :=
  RelativePseudocharacter.map_map ψ φ Θ

end Mul

variable [MulOne Γ] [MulOne Γ'] [MulOne Γ'']

/-- Restriction of a pseudocharacter along a homomorphism `Γ' → Γ`. -/
abbrev comap (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) : Pseudocharacter O C Γ' A :=
  RelativePseudocharacter.comap h Θ

theorem comap_apply (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ') : (Θ.comap h).toAlgHom n f γ = Θ.toAlgHom n f (h ∘ γ) :=
  RelativePseudocharacter.comap_apply h Θ f γ

theorem comap_id (Θ : Pseudocharacter O C Γ A) : Θ.comap (MonoidHom.id Γ) = Θ :=
  RelativePseudocharacter.comap_id Θ

theorem comap_comap (h' : Γ'' →* Γ') (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) :
    (Θ.comap h).comap h' = Θ.comap (h.comp h') :=
  RelativePseudocharacter.comap_comap h' h Θ

/-- Restriction commutes with the change of coefficients. -/
theorem map_comap (φ : A →ₐ[O] B) (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) :
    (Θ.comap h).map φ = (Θ.map φ).comap h :=
  RelativePseudocharacter.map_comap φ h Θ

end Semiring

section CommSemiring

variable [MulOne Γ] [MulOne Γ'] {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B]
  [Algebra O B]

/-- The pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))` of a homomorphism `ρ` into the points of `H`. -/
abbrev ofHom (ρ : Γ →* WithConv (C →ₐ[O] A)) : Pseudocharacter O C Γ A :=
  RelativePseudocharacter.ofHom (BialgHom.id O C) ρ

/-- Conjugate homomorphisms have the same pseudocharacter. -/
@[simp]
theorem ofHom_conj (ρ : Γ →* WithConv (C →ₐ[O] A)) (g : WithConv (C →ₐ[O] A)) :
    ofHom ((MulAut.conj g : WithConv (C →ₐ[O] A) →* WithConv (C →ₐ[O] A)).comp ρ) = ofHom ρ := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using
    RelativePseudocharacter.ofHom_conj (r := BialgHom.id O C) ρ g

theorem ofHom_apply (ρ : Γ →* WithConv (C →ₐ[O] A))
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (ofHom ρ).toAlgHom n f γ = tupleEval (ρ ∘ γ) f.val :=
  RelativePseudocharacter.ofHom_apply ρ f γ

/-- Change of coefficients of the pseudocharacter of a homomorphism. -/
theorem map_ofHom (φ : A →ₐ[O] B) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom ρ).map φ = ofHom ((AlgHom.mapValue φ).comp ρ) :=
  RelativePseudocharacter.map_ofHom φ ρ

/-- Restriction of the pseudocharacter of a homomorphism. -/
theorem comap_ofHom (h : Γ' →* Γ) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom ρ).comap h = ofHom (ρ.comp h) :=
  RelativePseudocharacter.comap_ofHom h ρ

end CommSemiring

end Pseudocharacter

namespace RelativePseudocharacter

variable {N : Type*} [CommSemiring N] [Bialgebra O N] {r : C →ₐc[O] N} {Γ A : Type*} [Mul Γ]
  [Semiring A] [Algebra O A]

/-- The restriction of a relative pseudocharacter to the functions that are invariant under
conjugation by all of `H`. -/
abbrev toPseudocharacter (Θ : RelativePseudocharacter r Γ A) : Pseudocharacter O C Γ A :=
  Θ.restrict fun _ ↦ tupleInvariants_le_tupleInvariantsAlong r

/-- For an isomorphism `N ≃ H`, for example for `N = H⁰` and connected `H`, the relative
pseudocharacters are the pseudocharacters with values in `H`. -/
def equivPseudocharacter (hr : Bijective r) :
    RelativePseudocharacter r Γ A ≃ Pseudocharacter O C Γ A where
  toFun := toPseudocharacter
  invFun := restrict fun _ ↦ (tupleInvariantsAlong_eq_of_bijective hr).le
  left_inv Θ := ext_apply fun _ f γ ↦ by simp
  right_inv Θ := ext_apply fun _ f γ ↦ by simp

@[simp]
theorem equivPseudocharacter_apply (hr : Bijective r) (Θ : RelativePseudocharacter r Γ A) :
    equivPseudocharacter hr Θ = Θ.toPseudocharacter :=
  (rfl)

@[simp]
theorem equivPseudocharacter_symm_apply (hr : Bijective r) (Θ : Pseudocharacter O C Γ A) :
    (equivPseudocharacter hr).symm Θ =
      Θ.restrict fun _ ↦ (tupleInvariantsAlong_eq_of_bijective hr).le :=
  (rfl)

end RelativePseudocharacter

end TauCeti.HopfAlgebra
