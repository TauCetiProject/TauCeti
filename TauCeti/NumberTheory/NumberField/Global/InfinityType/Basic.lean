/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.RingTheory.AlgebraicCharacter
public import TauCeti.NumberTheory.NumberField.Embeddings
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Infinity types of a number field

This file defines three carriers for the archimedean parameters of characters of a number field.
They deliberately record different kinds of data:

* `ContinuousInfinityType K` has a complex modulus exponent and a parity at every real place, and
  a complex modulus exponent and an integral angular frequency at every complex place.  These are
  the parameters in the classification of continuous characters of `ℝˣ` and `ℂˣ`.
* `AlgebraicInfinityType K` assigns an integer exponent to every embedding `K → ℂ`.
* `FiniteOrderInfinityType K` assigns only a parity to every real place.  There is no datum at a
  complex place because a finite-order continuous character of `ℂˣ` is trivial.

The map `AlgebraicInfinityType.toContinuous` performs the conjugation bookkeeping at a complex
place: exponents `a` and `b` at the chosen embedding and its conjugate give modulus exponent
`a + b` and angular frequency `a - b`.  This map is injective.  Finite-order infinity types also
embed in continuous infinity types, with all modulus exponents and complex angular frequencies
zero.

## References

* A. Weil, *Basic Number Theory*, Chapter VII.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory*, §2.3.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.GlobalNumberFields

/-- The archimedean parameters of a continuous character over `K`: a complex modulus exponent and
a parity at every real place, and a complex modulus exponent and integral angular frequency at
every complex place. -/
@[ext]
structure ContinuousInfinityType (K : Type*) [Field K] where
  /-- The exponent of the absolute value at each real place. -/
  realExponent : {w : InfinitePlace K // w.IsReal} → ℂ
  /-- The exponent of the sign character at each real place. -/
  realParity : {w : InfinitePlace K // w.IsReal} → ZMod 2
  /-- The exponent of the absolute value at each complex place. -/
  complexExponent : {w : InfinitePlace K // w.IsComplex} → ℂ
  /-- The exponent of the angular character at each complex place. -/
  complexAngularFrequency : {w : InfinitePlace K // w.IsComplex} → ℤ

namespace ContinuousInfinityType

variable {K : Type*} [Field K]

instance : Zero (ContinuousInfinityType K) :=
  ⟨⟨0, 0, 0, 0⟩⟩

instance : Add (ContinuousInfinityType K) :=
  ⟨fun t u ↦ ⟨t.realExponent + u.realExponent, t.realParity + u.realParity,
    t.complexExponent + u.complexExponent,
    t.complexAngularFrequency + u.complexAngularFrequency⟩⟩

instance : Neg (ContinuousInfinityType K) :=
  ⟨fun t ↦ ⟨-t.realExponent, -t.realParity, -t.complexExponent,
    -t.complexAngularFrequency⟩⟩

instance : Sub (ContinuousInfinityType K) :=
  ⟨fun t u ↦ ⟨t.realExponent - u.realExponent, t.realParity - u.realParity,
    t.complexExponent - u.complexExponent,
    t.complexAngularFrequency - u.complexAngularFrequency⟩⟩

instance : SMul ℕ (ContinuousInfinityType K) :=
  ⟨fun n t ↦ ⟨n • t.realExponent, n • t.realParity, n • t.complexExponent,
    n • t.complexAngularFrequency⟩⟩

instance : SMul ℤ (ContinuousInfinityType K) :=
  ⟨fun n t ↦ ⟨n • t.realExponent, n • t.realParity, n • t.complexExponent,
    n • t.complexAngularFrequency⟩⟩

/-- The zero continuous infinity type has zero real modulus exponents. -/
@[simp]
theorem zero_realExponent : (0 : ContinuousInfinityType K).realExponent = 0 :=
  rfl

/-- The zero continuous infinity type has zero real parities. -/
@[simp]
theorem zero_realParity : (0 : ContinuousInfinityType K).realParity = 0 :=
  rfl

/-- The zero continuous infinity type has zero complex modulus exponents. -/
@[simp]
theorem zero_complexExponent : (0 : ContinuousInfinityType K).complexExponent = 0 :=
  rfl

/-- The zero continuous infinity type has zero complex angular frequencies. -/
@[simp]
theorem zero_complexAngularFrequency : (0 : ContinuousInfinityType K).complexAngularFrequency = 0 :=
  rfl

/-- Real modulus exponents add pointwise. -/
@[simp]
theorem add_realExponent (t u : ContinuousInfinityType K) :
    (t + u).realExponent = t.realExponent + u.realExponent :=
  rfl

/-- Real parities add pointwise. -/
@[simp]
theorem add_realParity (t u : ContinuousInfinityType K) :
    (t + u).realParity = t.realParity + u.realParity :=
  rfl

/-- Complex modulus exponents add pointwise. -/
@[simp]
theorem add_complexExponent (t u : ContinuousInfinityType K) :
    (t + u).complexExponent = t.complexExponent + u.complexExponent :=
  rfl

/-- Complex angular frequencies add pointwise. -/
@[simp]
theorem add_complexAngularFrequency (t u : ContinuousInfinityType K) :
    (t + u).complexAngularFrequency = t.complexAngularFrequency + u.complexAngularFrequency :=
  rfl

/-- Negation negates real modulus exponents pointwise. -/
@[simp]
theorem neg_realExponent (t : ContinuousInfinityType K) :
    (-t).realExponent = -t.realExponent :=
  rfl

/-- Negation negates real parities pointwise. -/
@[simp]
theorem neg_realParity (t : ContinuousInfinityType K) :
    (-t).realParity = -t.realParity :=
  rfl

/-- Negation negates complex modulus exponents pointwise. -/
@[simp]
theorem neg_complexExponent (t : ContinuousInfinityType K) :
    (-t).complexExponent = -t.complexExponent :=
  rfl

/-- Negation negates complex angular frequencies pointwise. -/
@[simp]
theorem neg_complexAngularFrequency (t : ContinuousInfinityType K) :
    (-t).complexAngularFrequency = -t.complexAngularFrequency :=
  rfl

/-- Real modulus exponents subtract pointwise. -/
@[simp]
theorem sub_realExponent (t u : ContinuousInfinityType K) :
    (t - u).realExponent = t.realExponent - u.realExponent :=
  rfl

/-- Real parities subtract pointwise. -/
@[simp]
theorem sub_realParity (t u : ContinuousInfinityType K) :
    (t - u).realParity = t.realParity - u.realParity :=
  rfl

/-- Complex modulus exponents subtract pointwise. -/
@[simp]
theorem sub_complexExponent (t u : ContinuousInfinityType K) :
    (t - u).complexExponent = t.complexExponent - u.complexExponent :=
  rfl

/-- Complex angular frequencies subtract pointwise. -/
@[simp]
theorem sub_complexAngularFrequency (t u : ContinuousInfinityType K) :
    (t - u).complexAngularFrequency = t.complexAngularFrequency - u.complexAngularFrequency :=
  rfl

/-- Natural-number multiples scale real modulus exponents pointwise. -/
@[simp]
theorem nsmul_realExponent (n : ℕ) (t : ContinuousInfinityType K) :
    (n • t).realExponent = n • t.realExponent :=
  rfl

/-- Natural-number multiples scale real parities pointwise. -/
@[simp]
theorem nsmul_realParity (n : ℕ) (t : ContinuousInfinityType K) :
    (n • t).realParity = n • t.realParity :=
  rfl

/-- Natural-number multiples scale complex modulus exponents pointwise. -/
@[simp]
theorem nsmul_complexExponent (n : ℕ) (t : ContinuousInfinityType K) :
    (n • t).complexExponent = n • t.complexExponent :=
  rfl

/-- Natural-number multiples scale complex angular frequencies pointwise. -/
@[simp]
theorem nsmul_complexAngularFrequency (n : ℕ) (t : ContinuousInfinityType K) :
    (n • t).complexAngularFrequency = n • t.complexAngularFrequency :=
  rfl

/-- Integer multiples scale real modulus exponents pointwise. -/
@[simp]
theorem zsmul_realExponent (n : ℤ) (t : ContinuousInfinityType K) :
    (n • t).realExponent = n • t.realExponent :=
  rfl

/-- Integer multiples scale real parities pointwise. -/
@[simp]
theorem zsmul_realParity (n : ℤ) (t : ContinuousInfinityType K) :
    (n • t).realParity = n • t.realParity :=
  rfl

/-- Integer multiples scale complex modulus exponents pointwise. -/
@[simp]
theorem zsmul_complexExponent (n : ℤ) (t : ContinuousInfinityType K) :
    (n • t).complexExponent = n • t.complexExponent :=
  rfl

/-- Integer multiples scale complex angular frequencies pointwise. -/
@[simp]
theorem zsmul_complexAngularFrequency (n : ℤ) (t : ContinuousInfinityType K) :
    (n • t).complexAngularFrequency = n • t.complexAngularFrequency :=
  rfl

instance : AddCommGroup (ContinuousInfinityType K) :=
  Function.Injective.addCommGroup
    (fun t ↦ ((t.realExponent, t.realParity), (t.complexExponent, t.complexAngularFrequency)))
    (fun _ _ h ↦ by simpa [ContinuousInfinityType.ext_iff, and_assoc] using h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- A continuous infinity type is equivalently its four families of local parameters, as
additive groups. -/
def equivProd : ContinuousInfinityType K ≃+
    (({w : InfinitePlace K // w.IsReal} → ℂ) ×
      ({w : InfinitePlace K // w.IsReal} → ZMod 2)) ×
    (({w : InfinitePlace K // w.IsComplex} → ℂ) ×
      ({w : InfinitePlace K // w.IsComplex} → ℤ)) where
  toFun t := ((t.realExponent, t.realParity),
    (t.complexExponent, t.complexAngularFrequency))
  invFun t := ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `equivProd` sends a continuous infinity type to its four families of local parameters. -/
@[simp]
theorem equivProd_apply (t : ContinuousInfinityType K) :
    equivProd t = ((t.realExponent, t.realParity),
      (t.complexExponent, t.complexAngularFrequency)) :=
  (rfl)

/-- `equivProd.symm` assembles a continuous infinity type from its four families of local
parameters. -/
@[simp]
theorem equivProd_symm_apply
    (t : (({w : InfinitePlace K // w.IsReal} → ℂ) ×
      ({w : InfinitePlace K // w.IsReal} → ZMod 2)) ×
    (({w : InfinitePlace K // w.IsComplex} → ℂ) ×
      ({w : InfinitePlace K // w.IsComplex} → ℤ))) :
    equivProd.symm t = ⟨t.1.1, t.1.2, t.2.1, t.2.2⟩ :=
  (rfl)

end ContinuousInfinityType

/-- An algebraic infinity type over `K`: an integer exponent at every complex embedding of `K`.

The two embeddings belonging to one complex place are retained separately.  Their sum and
difference become the modulus exponent and angular frequency of the associated continuous
infinity type. -/
abbrev AlgebraicInfinityType (K : Type*) [Field K] := (K →+* ℂ) → ℤ

/-- A finite-order infinity type over `K`: a sign parity at every real place.

There is no complex-place field: every finite-order continuous character of `ℂˣ` is trivial. -/
abbrev FiniteOrderInfinityType (K : Type*) [Field K] :=
  {w : InfinitePlace K // w.IsReal} → ZMod 2

namespace AlgebraicInfinityType

variable {K : Type*} [Field K]

/-- The multiplicative monomial of an algebraic infinity type on global nonzero elements:
`x ↦ ∏ σ, σ(x) ^ n σ`, with its nonzero value bundled as a complex unit.

This is the algebraic character `TauCeti.algebraicCharacter ℚ K ℂ`, with the ring embeddings
`K → ℂ` read as `ℚ`-algebra maps. -/
def embeddingCharacter [NumberField K] (n : AlgebraicInfinityType K) : Kˣ →* ℂˣ :=
  algebraicCharacter ℚ K ℂ (n ∘ (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm)

/-- The zero algebraic infinity type gives the trivial embedding character. -/
@[simp]
theorem embeddingCharacter_zero [NumberField K] :
    embeddingCharacter (0 : AlgebraicInfinityType K) = 1 := by
  rw [embeddingCharacter, Pi.zero_comp, algebraicCharacter_zero]

/-- Adding algebraic infinity types multiplies their embedding characters. -/
@[simp]
theorem embeddingCharacter_add [NumberField K] (n m : AlgebraicInfinityType K) :
    embeddingCharacter (n + m) = embeddingCharacter n * embeddingCharacter m := by
  simp only [embeddingCharacter, Pi.add_comp, algebraicCharacter_add]

/-- Negating an algebraic infinity type inverts its embedding character. -/
@[simp]
theorem embeddingCharacter_neg [NumberField K] (n : AlgebraicInfinityType K) :
    embeddingCharacter (-n) = (embeddingCharacter n)⁻¹ := by
  simp only [embeddingCharacter, Pi.neg_comp, algebraicCharacter_neg]

/-- An exponent `m` supported at one embedding `σ` gives the character `x ↦ σ(x) ^ m`. -/
@[simp]
theorem embeddingCharacter_single [NumberField K] [DecidableEq (K →+* ℂ)]
    (σ : K →+* ℂ) (m : ℤ) :
    embeddingCharacter (Pi.single σ m) = Units.map (σ : K →* ℂ) ^ m := by
  classical
  rw [embeddingCharacter, Pi.single_comp_equiv, algebraicCharacter_single]
  -- Viewing σ as a ℚ-algebra map leaves its underlying monoid homomorphism unchanged.
  rfl

/-- The embedding character evaluates as the monomial in the complex embeddings. -/
@[simp]
theorem coe_embeddingCharacter_apply [NumberField K] (n : AlgebraicInfinityType K) (x : Kˣ) :
    (n.embeddingCharacter x : ℂ) = ∏ σ : K →+* ℂ, σ (x : K) ^ n σ := by
  rw [embeddingCharacter, coe_algebraicCharacter_apply]
  -- Reindex the product over `ℚ`-algebra maps by the ring embeddings they come from.
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom (R := K) (S := ℂ)).symm _ _ fun _ ↦ rfl

/-- An indexed family of embeddings gives the same character product after transport
to the complex embeddings by a compatible equivalence. -/
theorem _root_.RingHom.coe_embeddingCharacter_comp_symm_of_equiv [NumberField K]
    {Ω : Type*} [Field Ω] {α : Type*} [Fintype α] (ι : Ω →+* ℂ) (l : α → (K →+* Ω))
    (e : α ≃ (K →+* ℂ)) (he : ∀ τ, e τ = ι.comp (l τ)) (m : α → ℤ) (x : Kˣ) :
    (embeddingCharacter (m ∘ e.symm) x : ℂ) = ι (∏ τ, l τ (x : K) ^ m τ) := by
  rw [coe_embeddingCharacter_apply, map_prod]
  refine (Fintype.prod_equiv e _ _ fun τ ↦ ?_).symm
  rw [Function.comp_apply, Equiv.symm_apply_apply, he]
  simp [map_zpow₀]

/-- Transporting an infinity type along an embedding of an algebraically closed field into
`ℂ` identifies its embedding character with the corresponding monomial in that field. -/
theorem coe_embeddingCharacter_comp_symm [NumberField K] {Ω : Type*}
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (ι : Ω →+* ℂ)
    (m : (K →+* Ω) → ℤ) (x : Kˣ) :
    (embeddingCharacter (m ∘ (ι.compLeftEquiv (K := K)).symm) x : ℂ) =
      ι (∏ τ : K →+* Ω, τ (x : K) ^ m τ) :=
  ι.coe_embeddingCharacter_comp_symm_of_equiv id (ι.compLeftEquiv (K := K))
    ι.compLeftEquiv_apply m x

/-- The values of an embedding character are algebraic over `ℚ`: they are monomials in the
conjugates of an element of `K`. -/
theorem isAlgebraic_embeddingCharacter_apply [NumberField K] (n : AlgebraicInfinityType K)
    (x : Kˣ) : _root_.IsAlgebraic ℚ (n.embeddingCharacter x : ℂ) := by
  rw [coe_embeddingCharacter_apply]
  refine (IsIntegral.prod _ fun σ _ ↦ ?_).isAlgebraic
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x : K)).algHom σ.toRatAlgHom).isIntegral.zpow _

/-- The continuous infinity type associated to an algebraic infinity type.  At a real place the
integer exponent gives both the modulus exponent and its parity.  At a complex place, exponents
`a` and `b` at the chosen embedding and its conjugate give modulus exponent `a + b` and angular
frequency `a - b`. -/
def toContinuous : AlgebraicInfinityType K →+ ContinuousInfinityType K where
  toFun n :=
    { realExponent := fun w ↦ n w.val.embedding
      realParity := fun w ↦ n w.val.embedding
      complexExponent := fun w ↦
        n w.val.embedding + n (ComplexEmbedding.conjugate w.val.embedding)
      complexAngularFrequency := fun w ↦
        n w.val.embedding - n (ComplexEmbedding.conjugate w.val.embedding) }
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp <;> ring

/-- The real modulus exponent of an algebraic infinity type is its exponent at the real
embedding. -/
@[simp]
theorem toContinuous_realExponent (n : AlgebraicInfinityType K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (toContinuous n).realExponent w = n w.val.embedding :=
  (rfl)

/-- The real parity of an algebraic infinity type is its embedding exponent modulo two. -/
@[simp]
theorem toContinuous_realParity (n : AlgebraicInfinityType K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (toContinuous n).realParity w = n w.val.embedding :=
  (rfl)

/-- The complex modulus exponent of an algebraic infinity type is the sum of its two conjugate
embedding exponents. -/
@[simp]
theorem toContinuous_complexExponent (n : AlgebraicInfinityType K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (toContinuous n).complexExponent w =
      n w.val.embedding + n (ComplexEmbedding.conjugate w.val.embedding) :=
  (rfl)

/-- The complex angular frequency of an algebraic infinity type is the difference of its two
conjugate embedding exponents. -/
@[simp]
theorem toContinuous_complexAngularFrequency (n : AlgebraicInfinityType K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (toContinuous n).complexAngularFrequency w =
      n w.val.embedding - n (ComplexEmbedding.conjugate w.val.embedding) :=
  (rfl)

/-- Algebraic infinity types are determined by their associated continuous infinity types. -/
theorem toContinuous_injective : Function.Injective (toContinuous (K := K)) := by
  intro n m h
  -- `n` and `m` agree at the chosen embedding of every place and at its conjugate.
  have key (w : InfinitePlace K) : n w.embedding = m w.embedding ∧
      n (ComplexEmbedding.conjugate w.embedding) =
        m (ComplexEmbedding.conjugate w.embedding) := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hw), and_self]
      simpa using congr(($h).realExponent ⟨w, hw⟩)
    · have hsum := congr(($h).complexExponent ⟨w, hw⟩)
      have hdiff := congr(($h).complexAngularFrequency ⟨w, hw⟩)
      simp only [toContinuous_complexExponent, toContinuous_complexAngularFrequency] at hsum hdiff
      norm_cast at hsum
      omega
  funext φ
  rcases InfinitePlace.embedding_mk_eq φ with hφ | hφ
  · simpa [hφ] using (key (.mk φ)).1
  · simpa [hφ] using (key (.mk φ)).2

/-- An automorphism `σ` of `ℂ` carries the embedding character of `n` to that of
`τ ↦ n (σ⁻¹ ∘ τ)`. -/
@[simp]
theorem unitsMap_comp_embeddingCharacter [NumberField K] (n : AlgebraicInfinityType K)
    (σ : ℂ ≃+* ℂ) :
    (Units.map (σ : ℂ →* ℂ)).comp n.embeddingCharacter =
      embeddingCharacter fun τ ↦ n ((σ.symm : ℂ →+* ℂ).comp τ) := by
  have hσ : (σ : ℂ →* ℂ) = ((σ.toRatAlgEquiv : ℂ ≃ₐ[ℚ] ℂ) : ℂ →* ℂ) := by ext; simp
  rw [embeddingCharacter, embeddingCharacter, hσ, unitsMap_comp_algebraicCharacter]
  refine congrArg _ (funext fun τ ↦ congrArg n (RingHom.ext fun x ↦ ?_))
  simp

end AlgebraicInfinityType

namespace FiniteOrderInfinityType

variable {K : Type*} [Field K]

/-- A finite-order infinity type as a continuous infinity type: its real signs are retained, and
all modulus exponents and complex angular frequencies are zero. -/
def toContinuous : FiniteOrderInfinityType K →+ ContinuousInfinityType K where
  toFun ε :=
    { realExponent := 0
      realParity := ε
      complexExponent := 0
      complexAngularFrequency := 0 }
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- The continuous real exponent of a finite-order infinity type is zero. -/
@[simp]
theorem toContinuous_realExponent (ε : FiniteOrderInfinityType K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (toContinuous ε).realExponent w = 0 :=
  (rfl)

/-- Passing a finite-order infinity type to continuous parameters preserves its real parity. -/
@[simp]
theorem toContinuous_realParity (ε : FiniteOrderInfinityType K)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (toContinuous ε).realParity w = ε w :=
  (rfl)

/-- The continuous complex exponent of a finite-order infinity type is zero. -/
@[simp]
theorem toContinuous_complexExponent (ε : FiniteOrderInfinityType K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (toContinuous ε).complexExponent w = 0 :=
  (rfl)

/-- The continuous complex angular frequency of a finite-order infinity type is zero. -/
@[simp]
theorem toContinuous_complexAngularFrequency (ε : FiniteOrderInfinityType K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    (toContinuous ε).complexAngularFrequency w = 0 :=
  (rfl)

/-- Finite-order infinity types are determined by their continuous parameters. -/
theorem toContinuous_injective : Function.Injective (toContinuous (K := K)) :=
  Function.LeftInverse.injective (g := ContinuousInfinityType.realParity) fun ε ↦
    funext (toContinuous_realParity ε)

end FiniteOrderInfinityType

end TauCeti.GlobalNumberFields
