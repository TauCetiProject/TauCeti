/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Pi
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.RingTheory.PiTensorProduct.Equiv

/-!
# Pseudocharacters for conjugation by a subgroup

Let `H` be an affine group over `O` with the coordinate algebra `C`, and let `N → H` be a
homomorphism of affine groups with the map `r : C → O[N]` on coordinate algebras. We define the
pseudocharacters of a group `Γ` that use the algebras `O[Hⁿ]^N` of functions invariant under
simultaneous conjugation by `N`.

A relative pseudocharacter of `Γ` with values in `A` is a family of algebra maps
`Θₙ : O[Hⁿ]^N → Map(Γⁿ, A)` that is compatible with the reindexing of the coordinates and with the
multiplication of the last two coordinates. A homomorphism `ρ : Γ → H(A)` gives the pseudocharacter
`Θₙ(f)(γ) = f(ρ(γ))`, and homomorphisms that are conjugate by a point of `N` give the same one. The
algebra `⨂⁰ C` is `O`, so `Θ₀` is the coefficient map and contains no data.

There are two main examples. For `N = H` these are the pseudocharacters of V. Lafforgue with values
in `H`; see `TauCeti.HopfAlgebra.Pseudocharacter`. For `N = H⁰` this is the definition of J. Quast
for a generalized reductive group. When `H` is not connected, `O[Hⁿ]^{H⁰}` is in general larger than
`O[Hⁿ]^H`.

## Main declarations

* `TauCeti.HopfAlgebra.RelativePseudocharacter`: pseudocharacters for conjugation by `N`.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.ofHom`: the pseudocharacter of a homomorphism.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.commute_toAlgHom`: the values of a relative
  pseudocharacter commute.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.map`,
  `TauCeti.HopfAlgebra.RelativePseudocharacter.comap`: change of the coefficients and of the group.
* `TauCeti.HopfAlgebra.RelativePseudocharacter.restrict`: restriction to a smaller algebra of
  invariant functions, with its composition law and its commutation with `map` and `comap`.

## References

* J. Quast, *Deformations of G-valued pseudocharacters*,
  <https://www.julianquast.de/files/Deformations_of_G-valued_Pseudocharacters.pdf>,
  Definitions 2.3 and 3.1.
* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.3](https://arxiv.org/abs/2102.13459)
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

variable {O : Type u} {C : Type v} {N : Type w} [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]
  [CommSemiring N] [Bialgebra O N] {m n : ℕ}

/-- For a homomorphism `N → H` of affine groups with the map `r` on coordinate algebras, a relative
pseudocharacter of `Γ` with coefficients in `A` is a family of algebra maps
`O[Hⁿ]^N → Map(Γⁿ, A)` for all `n`, compatible with the reindexing of coordinates and with the
multiplication of the last two coordinates. For `N = H⁰` it is an `H`-pseudocharacter in the sense
of Quast. -/
@[ext]
structure RelativePseudocharacter (r : C →ₐc[O] N) (Γ A : Type*) [Mul Γ] [Semiring A]
    [Algebra O A] where
  /-- The function on `Γⁿ` of an `N`-invariant function on `Hⁿ`. -/
  toAlgHom (n : ℕ) : r.tupleInvariantsAlong (Fin n) →ₐ[O] ((Fin n → Γ) → A)
  /-- Compatibility with the reindexing of coordinates. -/
  toAlgHom_reindexInvariants {m n : ℕ} (ζ : Fin m → Fin n)
    (f : r.tupleInvariantsAlong (Fin m)) (γ : Fin n → Γ) :
    toAlgHom n (reindexInvariants ζ f) γ = toAlgHom m f (γ ∘ ζ)
  /-- Compatibility with the multiplication of the last two coordinates. -/
  toAlgHom_mergeInvariants {n : ℕ} (f : r.tupleInvariantsAlong (Fin (n + 1)))
    (γ : Fin (n + 2) → Γ) :
    toAlgHom (n + 2) (mergeInvariants f) γ =
      toAlgHom (n + 1) f (Fin.contractNth (Fin.last n).castSucc (· * ·) γ)

namespace RelativePseudocharacter

attribute [simp] toAlgHom_reindexInvariants toAlgHom_mergeInvariants

variable {r : C →ₐc[O] N} {Γ Γ' Γ'' : Type*}

section Semiring

variable {A B D : Type*} [Semiring A] [Algebra O A] [Semiring B] [Algebra O B] [Semiring D]
  [Algebra O D]

section Mul

variable [Mul Γ]

/-- Two relative pseudocharacters are equal when all their values are equal. -/
theorem ext_apply {Θ Θ' : RelativePseudocharacter r Γ A}
    (h : ∀ n (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ),
      Θ.toAlgHom n f γ = Θ'.toAlgHom n f γ) :
    Θ = Θ' :=
  RelativePseudocharacter.ext (funext fun n ↦ AlgHom.ext fun f ↦ funext (h n f))

/-- In arity zero a relative pseudocharacter is the coefficient map: its value at a function on the
one-point space `H⁰` is the image of the scalar that this function is. -/
@[simp]
theorem toAlgHom_zero_apply (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin 0)) (γ : Fin 0 → Γ) :
    Θ.toAlgHom 0 f γ =
      algebraMap O A (isEmptyAlgEquiv (R := O) (Fin 0) (fun _ ↦ C) f.val) := by
  have hf : f = algebraMap O _ (isEmptyAlgEquiv (R := O) (Fin 0) (fun _ ↦ C) f.val) :=
    Subtype.ext <| (isEmptyAlgEquiv (R := O) (Fin 0) (fun _ ↦ C)).injective <| by
      rw [Subalgebra.coe_algebraMap, AlgEquiv.commutes, Algebra.algebraMap_self_apply]
  conv_lhs => rw [hf, AlgHom.commutes, Pi.algebraMap_apply]

/-- The value at `γ` is the value at the concatenation of `γ` with a tuple `δ`, of the same function
in the first coordinates. -/
theorem toAlgHom_reindexInvariants_castAdd (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin m)) (γ : Fin m → Γ) (δ : Fin n → Γ) :
    Θ.toAlgHom (m + n) (reindexInvariants (Fin.castAdd n) f) (Fin.append γ δ) =
      Θ.toAlgHom m f γ :=
  (Θ.toAlgHom_reindexInvariants _ _ _).trans <|
    congrArg (Θ.toAlgHom m f) (funext (Fin.append_left γ δ))

/-- The value at `δ` is the value at the concatenation of a tuple `γ` with `δ`, of the same function
in the last coordinates. -/
theorem toAlgHom_reindexInvariants_natAdd (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin m → Γ) (δ : Fin n → Γ) :
    Θ.toAlgHom (m + n) (reindexInvariants (Fin.natAdd m) f) (Fin.append γ δ) =
      Θ.toAlgHom n f δ :=
  (Θ.toAlgHom_reindexInvariants _ _ _).trans <|
    congrArg (Θ.toAlgHom n f) (funext (Fin.append_right γ δ))

/-- The values of a relative pseudocharacter commute, also when `A` is not commutative, because two
values are values at one common tuple. -/
theorem commute_toAlgHom (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin m)) (γ : Fin m → Γ) (g : r.tupleInvariantsAlong (Fin n))
    (δ : Fin n → Γ) : Commute (Θ.toAlgHom m f γ) (Θ.toAlgHom n g δ) := by
  rw [← Θ.toAlgHom_reindexInvariants_castAdd f γ δ, ← Θ.toAlgHom_reindexInvariants_natAdd g γ δ]
  exact (Commute.all _ _).map ((Pi.evalAlgHom O _ (Fin.append γ δ)).comp (Θ.toAlgHom (m + n)))

/-- Change of the coefficients of a relative pseudocharacter. -/
def map (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A) : RelativePseudocharacter r Γ B where
  toAlgHom n := (φ.compLeft (Fin n → Γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariants ζ f γ := by simp
  toAlgHom_mergeInvariants f γ := by simp

@[simp]
theorem map_apply (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    (Θ.map φ).toAlgHom n f γ = φ (Θ.toAlgHom n f γ) :=
  (rfl)

@[simp]
theorem map_id (Θ : RelativePseudocharacter r Γ A) : Θ.map (AlgHom.id O A) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem map_map (ψ : B →ₐ[O] D) (φ : A →ₐ[O] B) (Θ : RelativePseudocharacter r Γ A) :
    (Θ.map φ).map ψ = Θ.map (ψ.comp φ) :=
  ext_apply fun _ f γ ↦ by simp

/-- Restriction of a relative pseudocharacter for a group `N' → H` to the functions that are
invariant under conjugation by `N`, when these functions are also invariant under conjugation
by `N'`. -/
def restrict {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r' Γ A) : RelativePseudocharacter r Γ A where
  toAlgHom n := (Θ.toAlgHom n).comp (Subalgebra.inclusion (h n))
  toAlgHom_reindexInvariants {m n} ζ f γ := by
    simp only [AlgHom.comp_apply, inclusion_reindexInvariants (h m) (h n),
      toAlgHom_reindexInvariants]
  toAlgHom_mergeInvariants {n} f γ := by
    simp only [AlgHom.comp_apply, inclusion_mergeInvariants (h (n + 1)) (h (n + 2)),
      toAlgHom_mergeInvariants]

@[simp]
theorem restrict_apply {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r' Γ A) (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ) :
    (Θ.restrict h).toAlgHom n f γ = Θ.toAlgHom n (Subalgebra.inclusion (h n) f) γ :=
  (rfl)

/-- Restriction to the same algebra of invariant functions changes nothing. -/
@[simp]
theorem restrict_self (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r Γ A) : Θ.restrict h = Θ :=
  ext_apply fun _ f γ ↦ by rw [restrict_apply, Subalgebra.inclusion_self, AlgHom.id_apply]

/-- Two successive restrictions are one restriction. -/
@[simp]
theorem restrict_restrict {N' N'' : Type*} [CommSemiring N'] [Bialgebra O N'] [CommSemiring N'']
    [Bialgebra O N''] {r' : C →ₐc[O] N'} {r'' : C →ₐc[O] N''}
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (h' : ∀ n, r'.tupleInvariantsAlong (Fin n) ≤ r''.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r'' Γ A) :
    (Θ.restrict h').restrict h = Θ.restrict fun n ↦ (h n).trans (h' n) :=
  ext_apply fun _ f γ ↦ by
    rw [restrict_apply, restrict_apply, restrict_apply, Subalgebra.inclusion_inclusion]

/-- Restriction to a smaller algebra of invariant functions commutes with the change of
coefficients. -/
@[simp]
theorem map_restrict {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
    (φ : A →ₐ[O] B) (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r' Γ A) : (Θ.restrict h).map φ = (Θ.map φ).restrict h :=
  ext_apply fun _ f γ ↦ by simp

end Mul

variable [MulOne Γ] [MulOne Γ'] [MulOne Γ'']

/-- Restriction of a relative pseudocharacter along a homomorphism `Γ' → Γ`. -/
def comap (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A) : RelativePseudocharacter r Γ' A where
  toAlgHom n := (TauCeti.AlgHom.funLeft O (fun _ : Fin n → Γ ↦ A)
    (fun γ : Fin n → Γ' ↦ h ∘ γ)).comp (Θ.toAlgHom n)
  toAlgHom_reindexInvariants ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariants f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (map_mul h)]

@[simp]
theorem comap_apply (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A)
    (f : r.tupleInvariantsAlong (Fin n)) (γ : Fin n → Γ') :
    (Θ.comap h).toAlgHom n f γ = Θ.toAlgHom n f (h ∘ γ) := by
  simp [comap]

@[simp]
theorem comap_id (Θ : RelativePseudocharacter r Γ A) : Θ.comap (MonoidHom.id Γ) = Θ :=
  ext_apply fun _ f γ ↦ by simp

@[simp]
theorem comap_comap (h' : Γ'' →* Γ') (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A) :
    (Θ.comap h).comap h' = Θ.comap (h.comp h') :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- Restriction to a smaller algebra of invariant functions commutes with restriction along a
homomorphism `Γ' → Γ`. -/
@[simp]
theorem comap_restrict {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
    (f : Γ' →* Γ) (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (Θ : RelativePseudocharacter r' Γ A) : (Θ.restrict h).comap f = (Θ.comap f).restrict h :=
  ext_apply fun _ g γ ↦ by simp

/-- Restriction along a homomorphism `Γ' → Γ` commutes with the change of coefficients. -/
@[simp]
theorem map_comap (φ : A →ₐ[O] B) (h : Γ' →* Γ) (Θ : RelativePseudocharacter r Γ A) :
    (Θ.comap h).map φ = (Θ.map φ).comap h :=
  ext_apply fun _ f γ ↦ by simp

end Semiring

section CommSemiring

variable [MulOne Γ] [MulOne Γ']

variable {A B : Type*} [CommSemiring A] [Algebra O A] [CommSemiring B] [Algebra O B]

variable (r) in
/-- The relative pseudocharacter `Θₙ(f)(γ) = f(ρ(γ))` of a homomorphism `ρ` into the points of
`H`. -/
def ofHom (ρ : Γ →* WithConv (C →ₐ[O] A)) : RelativePseudocharacter r Γ A where
  toAlgHom n := AlgHom.pi fun γ ↦ (tupleEval (ρ ∘ γ)).comp (r.tupleInvariantsAlong (Fin n)).val
  toAlgHom_reindexInvariants ζ f γ := by simp [Function.comp_assoc]
  toAlgHom_mergeInvariants f γ := by
    simp [Fin.comp_contractNth (· * ·) (· * ·) (map_mul ρ)]

@[simp]
theorem ofHom_apply (ρ : Γ →* WithConv (C →ₐ[O] A)) (f : r.tupleInvariantsAlong (Fin n))
    (γ : Fin n → Γ) : (ofHom r ρ).toAlgHom n f γ = tupleEval (ρ ∘ γ) f.val :=
  (rfl)

-- `simp↓` applies this lemma before `BialgHom.mapDomain r g` unfolds.
/-- Homomorphisms that are conjugate by a point of `N` have the same relative pseudocharacter. -/
@[simp↓]
theorem ofHom_conj (ρ : Γ →* WithConv (C →ₐ[O] A)) (g : WithConv (N →ₐ[O] A)) :
    ofHom r ((MulAut.conj (BialgHom.mapDomain r g) :
      WithConv (C →ₐ[O] A) →* WithConv (C →ₐ[O] A)).comp ρ) = ofHom r ρ :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using tupleEval_conj_mapDomain f.property g (ρ ∘ γ)

/-- Change of coefficients of the relative pseudocharacter of a homomorphism. -/
@[simp]
theorem map_ofHom (φ : A →ₐ[O] B) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom r ρ).map φ = ofHom r ((AlgHom.mapValue φ).comp ρ) :=
  ext_apply fun _ f γ ↦ by
    simpa [Function.comp_def] using map_tupleEval φ (ρ ∘ γ) f.val

/-- Restriction of the relative pseudocharacter of a homomorphism. -/
@[simp]
theorem comap_ofHom (h : Γ' →* Γ) (ρ : Γ →* WithConv (C →ₐ[O] A)) :
    (ofHom r ρ).comap h = ofHom r (ρ.comp h) :=
  ext_apply fun _ f γ ↦ by simp [Function.comp_assoc]

/-- The restriction of the relative pseudocharacter of a homomorphism is the relative
pseudocharacter of the same homomorphism. -/
@[simp]
theorem restrict_ofHom {N' : Type*} [CommSemiring N'] [Bialgebra O N'] {r' : C →ₐc[O] N'}
    (h : ∀ n, r.tupleInvariantsAlong (Fin n) ≤ r'.tupleInvariantsAlong (Fin n))
    (ρ : Γ →* WithConv (C →ₐ[O] A)) : (ofHom r' ρ).restrict h = ofHom r ρ :=
  ext_apply fun _ f γ ↦ by simp

end CommSemiring

end RelativePseudocharacter

end TauCeti.HopfAlgebra
