/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple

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

## Main declarations

* `TauCeti.HopfAlgebra.Pseudocharacter`: pseudocharacters with values in an affine group.
* `TauCeti.HopfAlgebra.Pseudocharacter.ofHom`: the pseudocharacter of a homomorphism.
* `TauCeti.HopfAlgebra.Pseudocharacter.map`, `TauCeti.HopfAlgebra.Pseudocharacter.comap`: change of
  the coefficients and of the group.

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

variable {O : Type u} {C : Type v} [CommSemiring O] {S T : Type*} [CommSemiring S] [Algebra O S]
  [CommSemiring T] [Algebra O T] {n : ℕ}

variable [CommSemiring C] [HopfAlgebra O C]

variable (O C) in
/-- An `H`-pseudocharacter of `Γ` with coefficients in `A` is a family of algebra maps
`O[Hⁿ]^H → Map(Γⁿ, A)` for all `n`, compatible with the reindexing of
coordinates and with the multiplication of the last two coordinates. -/
@[ext]
structure Pseudocharacter (Γ A : Type*) [Mul Γ] [Semiring A] [Algebra O A] where
  /-- The function on `Γⁿ` of an invariant function on `Hⁿ`. -/
  toAlgHom (n : ℕ) : tupleInvariants O C (Fin n) →ₐ[O] ((Fin n → Γ) → A)
  /-- Compatibility with the reindexing of coordinates. -/
  toAlgHom_reindexInvariants {m n : ℕ} (ζ : Fin m → Fin n) (f : tupleInvariants O C (Fin m))
    (γ : Fin n → Γ) : toAlgHom n (reindexInvariants ζ f) γ = toAlgHom m f (γ ∘ ζ)
  /-- Compatibility with the multiplication of the last two coordinates. -/
  toAlgHom_mergeInvariants {n : ℕ} (f : tupleInvariants O C (Fin (n + 1))) (γ : Fin (n + 2) → Γ) :
    toAlgHom (n + 2) (mergeInvariants f) γ =
      toAlgHom (n + 1) f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ)

namespace Pseudocharacter

attribute [simp] toAlgHom_reindexInvariants toAlgHom_mergeInvariants

variable {Γ Γ' Γ'' : Type*}

section Semiring

variable {A B D : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B] [Semiring D]
  [Algebra O D]

section

variable [Mul Γ]

/-- Two pseudocharacters are equal when all their values are equal. -/
theorem ext_apply {Θ Θ' : Pseudocharacter O C Γ A}
    (h : ∀ n (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ),
      Θ.toAlgHom n f γ = Θ'.toAlgHom n f γ) :
    Θ = Θ' :=
  Pseudocharacter.ext (funext fun n ↦ AlgHom.ext fun f ↦ funext (h n f))

/-- Change of the coefficients of a pseudocharacter. -/
def map (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) : Pseudocharacter O C Γ B where
  toAlgHom n := (φ.compLeft (Fin n → Γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariants ζ f γ := by simp
  toAlgHom_mergeInvariants f γ := by simp

@[simp]
theorem map_apply (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ) : (Θ.map φ).toAlgHom n f γ = φ (Θ.toAlgHom n f γ) :=
  (rfl)

@[simp]
theorem map_id (Θ : Pseudocharacter O C Γ A) : Θ.map (AlgHom.id O A) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem map_map (ψ : B →ₐ[O] D) (φ : A →ₐ[O] B) (Θ : Pseudocharacter O C Γ A) :
    (Θ.map φ).map ψ = Θ.map (ψ.comp φ) :=
  ext_apply fun _ f γ ↦ by simp

end

variable [MulOne Γ] [MulOne Γ'] [MulOne Γ'']

/-- Restriction of a pseudocharacter along a homomorphism `Γ' → Γ`. -/
def comap (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) : Pseudocharacter O C Γ' A where
  toAlgHom n := (TauCeti.AlgHom.funLeft O (fun _ : Fin n → Γ ↦ A)
    (fun γ : Fin n → Γ' ↦ h ∘ γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariants ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariants f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (map_mul h)]

@[simp]
theorem comap_apply (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) (f : tupleInvariants O C (Fin n))
    (γ : Fin n → Γ') : (Θ.comap h).toAlgHom n f γ = Θ.toAlgHom n f (h ∘ γ) := by
  simp [comap]

@[simp]
theorem comap_id (Θ : Pseudocharacter O C Γ A) : Θ.comap (MonoidHom.id Γ) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem comap_comap (h' : Γ'' →* Γ') (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) :
    (Θ.comap h).comap h' = Θ.comap (h.comp h') :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- Restriction commutes with the change of coefficients. -/
theorem map_comap (φ : A →ₐ[O] B) (h : Γ' →* Γ) (Θ : Pseudocharacter O C Γ A) :
    (Θ.comap h).map φ = (Θ.map φ).comap h :=
  ext_apply fun _ f γ ↦ by simp

end Semiring

section CommSemiring

variable [MulOne Γ] [MulOne Γ']

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

/-- The pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))` of a homomorphism `ρ` into the points of `H`. -/
def ofHom (ρ : Γ →* WithConv (C →ₐ[O] A)) : Pseudocharacter O C Γ A where
  toAlgHom n := AlgHom.pi fun γ ↦ (tupleEval (ρ ∘ γ)).comp (tupleInvariants O C (Fin n)).val
  toAlgHom_reindexInvariants ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariants f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (map_mul ρ)]

@[simp]
theorem ofHom_apply (ρ : Γ →* WithConv (C →ₐ[O] A))
    (f : tupleInvariants O C (Fin n)) (γ : Fin n → Γ) :
    (ofHom ρ).toAlgHom n f γ = tupleEval (ρ ∘ γ) f.val :=
  (rfl)

/-- Conjugate homomorphisms have the same pseudocharacter. -/
@[simp]
theorem ofHom_conj (ρ : Γ →* WithConv (C →ₐ[O] A)) (g : WithConv (C →ₐ[O] A)) :
    ofHom ((MulAut.conj g : WithConv (C →ₐ[O] A) →* WithConv (C →ₐ[O] A)).comp ρ) = ofHom ρ :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using tupleEval_conj f.property g (ρ ∘ γ)

/-- Change of coefficients of the pseudocharacter of a homomorphism. -/
@[simp]
theorem map_ofHom (φ : A →ₐ[O] B) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom ρ).map φ = ofHom ((AlgHom.mapValue φ).comp ρ) :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using map_tupleEval φ (ρ ∘ γ) f.val

/-- Restriction of the pseudocharacter of a homomorphism. -/
@[simp]
theorem comap_ofHom (h : Γ' →* Γ) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom ρ).comap h = ofHom (ρ.comp h) :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

end CommSemiring

end Pseudocharacter

end TauCeti.HopfAlgebra
