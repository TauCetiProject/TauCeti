/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Central idempotents attached to class functions and irreducible characters

To any class function `f : TauCeti.ClassFunction k G` on a finite group `G` over a field `k`,
this file attaches the central group-algebra element

`e_f = (|G|⁻¹ * f 1) • ∑_g f(g⁻¹) g`

(`TauCeti.Representation.classFunctionIdempotent` and its central counterpart
`TauCeti.Representation.classFunctionIdempotentCenter`). Unlike
`TauCeti.Representation.primitiveCentralIdempotent`, which takes a bundled representation `ρ`, this
construction takes only the class function `f` itself, so it applies directly to families of
characters indexed by algebraic data (such as Green's label characters `Ξ_c` on `GL_n(𝔽_q)`).

When `f = ClassFunction.ofCharacter ρ`, the element agrees with `primitiveCentralIdempotent ρ`;
over `ℂ`, when `f` is a virtual character, `f g⁻¹ = star (f g)` recovers the Hermitian coefficient
formula `(f 1 / |G|) * star (f g)`. Over an algebraically closed field `k`, any family of class
functions whose nonzero entries are distinct irreducible characters yields a family of pairwise
orthogonal central idempotents. If `|G|` is zero in `k`, these elements are all zero.

## Main definitions

* `TauCeti.Representation.classFunctionIdempotentCenter`: the central element
  `(|G|⁻¹ * f 1) • ∑_g f(g⁻¹) g` in `Subalgebra.center k k[G]` attached to a class function `f`.
* `TauCeti.Representation.classFunctionIdempotent`: the same element in `k[G]`.

## Main statements

* `TauCeti.Representation.classFunctionIdempotentCenter_coe`,
  `TauCeti.Representation.classFunctionIdempotent_mem_center`,
  `TauCeti.Representation.classFunctionIdempotent_coeff`,
  `TauCeti.Representation.classFunctionIdempotent_eq_sum`,
  `TauCeti.Representation.classFunctionIdempotent_zero`,
  `TauCeti.Representation.classFunctionIdempotentCenter_zero`,
  `TauCeti.Representation.classFunctionIdempotent_eq_zero`,
  `TauCeti.Representation.classFunctionIdempotentCenter_eq_zero`: centrality, coefficient, sum, and
  zero formulas.
* `Representation.classFunctionIdempotent_ofCharacter`,
  `Representation.classFunctionIdempotentCenter_ofCharacter`: agreement with
  `TauCeti.Representation.primitiveCentralIdempotent` on representation characters.
* `TauCeti.Representation.classFunctionIdempotent_coeff_of_mem_virtualCharacters`: over `ℂ`, the
  coefficients of a virtual character's element are `(f 1 / |G|) * star (f g)`.
* `TauCeti.Representation.isIntegral_natCard_mul_classFunctionIdempotent_coeff`: over any field,
  the coefficients of a virtual character's element, scaled by `|G|`, are integral over `ℤ`.
* `TauCeti.Representation.classFunctionIdempotent_mul_classFunctionIdempotent_eq_zero`: over any
  field, the elements attached to distinct irreducible characters are orthogonal.
* `TauCeti.Representation.classFunctionIdempotent_mul_classFunctionIdempotent`,
  `TauCeti.Representation.isIdempotentElem_classFunctionIdempotent`,
  `TauCeti.Representation.classFunctionIdempotent_ne_zero`: product law, idempotency, and, when
  `|G|` is invertible in `k`, nonvanishing for irreducible characters.
* `TauCeti.Representation.orthogonalIdempotents_classFunctionIdempotent`,
  `TauCeti.Representation.orthogonalIdempotents_classFunctionIdempotentCenter`: orthogonality for
  families of class functions whose nonzero entries are distinct irreducible characters.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.labelIdem`,
`New.labelIdem_eq_primitiveCentralIdempotent`, `New.labelIdem_orthogonal`,
`New.isClassFunction_labelIdem_coeff`), generalized from Green's label characters on `GL_n(k)` over
`ℂ` to arbitrary class functions and irreducible-character families on any finite group `G` over a
field `k`.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

namespace Representation

universe u v w

section Basic

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

open scoped Classical in
/-- The central group-algebra element `(|G|⁻¹ * f 1) • ∑_g f(g⁻¹) g` attached to a class function
`f : ClassFunction k G`, read as an element of `Subalgebra.center k k[G]`. -/
noncomputable def classFunctionIdempotentCenter (f : ClassFunction k G) :
    Subalgebra.center k k[G] :=
  ((Nat.card G : k)⁻¹ * f.val 1) •
    ofConjClassesCenter (ClassFunction.toConjClasses (ClassFunction.invMap f))

/-- The group-algebra element `(|G|⁻¹ * f 1) • ∑_g f(g⁻¹) g` attached to a class function `f`. -/
noncomputable def classFunctionIdempotent (f : ClassFunction k G) : k[G] :=
  classFunctionIdempotentCenter f

/-- Coercing `classFunctionIdempotentCenter f` to `k[G]` yields `classFunctionIdempotent f`. -/
@[simp]
theorem classFunctionIdempotentCenter_coe (f : ClassFunction k G) :
    (classFunctionIdempotentCenter f : k[G]) = classFunctionIdempotent f :=
  (rfl)

/-- The element attached to a class function lies in the centre of the group algebra. -/
theorem classFunctionIdempotent_mem_center (f : ClassFunction k G) :
    classFunctionIdempotent f ∈ Subalgebra.center k k[G] :=
  (classFunctionIdempotentCenter f).property

/-- The coefficient of `g` in `classFunctionIdempotent f` is `|G|⁻¹ * f 1 * f g⁻¹`. -/
@[simp]
theorem classFunctionIdempotent_coeff (f : ClassFunction k G) (g : G) :
    (classFunctionIdempotent f).coeff g = (Nat.card G : k)⁻¹ * f.val 1 * f.val g⁻¹ := by
  classical
  simp [classFunctionIdempotent, classFunctionIdempotentCenter, ClassFunction.invMap_apply]

/-- Sum expansion `classFunctionIdempotent f = ∑ g, MonoidAlgebra.single g (|G|⁻¹ * f 1 * f g⁻¹)`.
-/
theorem classFunctionIdempotent_eq_sum (f : ClassFunction k G) :
    classFunctionIdempotent f =
      ∑ g : G, MonoidAlgebra.single g ((Nat.card G : k)⁻¹ * f.val 1 * f.val g⁻¹) := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply]

/-- The element attached to the zero class function is `0`. -/
@[simp]
theorem classFunctionIdempotent_zero :
    classFunctionIdempotent (0 : ClassFunction k G) = 0 := by
  ext g
  simp

/-- If `|G|` is zero in `k`, then the element attached to any class function is `0`. -/
theorem classFunctionIdempotent_eq_zero (h : (Nat.card G : k) = 0) (f : ClassFunction k G) :
    classFunctionIdempotent f = 0 := by
  ext g
  rw [classFunctionIdempotent_coeff, h, inv_zero, zero_mul, zero_mul, MonoidAlgebra.coeff_zero,
    zero_apply]

/-- The central element attached to the zero class function is `0`. -/
@[simp]
theorem classFunctionIdempotentCenter_zero :
    classFunctionIdempotentCenter (0 : ClassFunction k G) = 0 := by
  apply Subtype.ext
  exact classFunctionIdempotent_zero

/-- If `|G|` is zero in `k`, then the central element attached to any class function is `0`. -/
theorem classFunctionIdempotentCenter_eq_zero (h : (Nat.card G : k) = 0) (f : ClassFunction k G) :
    classFunctionIdempotentCenter f = 0 :=
  Subtype.ext (classFunctionIdempotent_eq_zero h f)

/-- On the character of a representation `ρ`, `classFunctionIdempotent` agrees with
`TauCeti.Representation.primitiveCentralIdempotent ρ`. -/
theorem _root_.Representation.classFunctionIdempotent_ofCharacter {V : Type w} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) :
    classFunctionIdempotent (ClassFunction.ofCharacter ρ) = primitiveCentralIdempotent ρ := by
  ext g
  simp [ClassFunction.ofCharacter_apply]

/-- On the character of a representation `ρ`, `classFunctionIdempotentCenter` agrees with
`TauCeti.Representation.primitiveCentralIdempotentCenter ρ`. -/
theorem _root_.Representation.classFunctionIdempotentCenter_ofCharacter {V : Type w}
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    classFunctionIdempotentCenter (ClassFunction.ofCharacter ρ) =
      primitiveCentralIdempotentCenter ρ := by
  apply Subtype.ext
  rw [classFunctionIdempotentCenter_coe, primitiveCentralIdempotentCenter_coe]
  exact ρ.classFunctionIdempotent_ofCharacter

/-- For a virtual character `f` over a field `k`, multiplying any coefficient of
`classFunctionIdempotent f` by `|G|` gives an element of `k` that is integral over `ℤ`. -/
theorem isIntegral_natCard_mul_classFunctionIdempotent_coeff {f : ClassFunction k G}
    (hf : (f : G → k) ∈ virtualCharacters k G) (g : G) :
    IsIntegral ℤ ((Nat.card G : k) * (classFunctionIdempotent f).coeff g) := by
  have hval (x : G) : IsIntegral ℤ (f.val x) := by
    obtain ⟨A, B, hAB⟩ := exists_eq_character_sub_character hf
    rw [hAB]
    exact (A.isIntegral_character x).sub (B.isIntegral_character x)
  rw [classFunctionIdempotent_coeff]
  by_cases hG : (Nat.card G : k) = 0
  · rw [hG, inv_zero, zero_mul]
    exact isIntegral_zero
  · rw [mul_assoc, mul_inv_cancel_left₀ hG]
    exact (hval 1).mul (hval g⁻¹)

end Basic

section Complex

variable {G : Type v} [Group G] [Fintype G]

/-- Over `ℂ`, for a virtual character `f`, the coefficient of `g` in `classFunctionIdempotent f`
is `(f 1 / |G|) * star (f g)`. -/
theorem classFunctionIdempotent_coeff_of_mem_virtualCharacters {f : ClassFunction ℂ G}
    (hf : (f : G → ℂ) ∈ virtualCharacters ℂ G) (g : G) :
    (classFunctionIdempotent f).coeff g = f.val 1 / Nat.card G * star (f.val g) := by
  rw [classFunctionIdempotent_coeff, ← conj_apply_of_mem_virtualCharacters hf g, div_eq_inv_mul,
    RCLike.star_def]

end Complex

section Orthogonality

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]
  [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- The elements attached to distinct irreducible characters are orthogonal, over any field. -/
theorem classFunctionIdempotent_mul_classFunctionIdempotent_eq_zero {f₁ f₂ : ClassFunction k G}
    (hf₁ : (f₁ : G → k) ∈ irreducibleCharacters k G)
    (hf₂ : (f₂ : G → k) ∈ irreducibleCharacters k G) (h : f₁ ≠ f₂) :
    classFunctionIdempotent f₁ * classFunctionIdempotent f₂ = 0 := by
  obtain ⟨n₁, ρ₁, _, hρ₁⟩ := mem_irreducibleCharacters_iff.mp hf₁
  obtain ⟨n₂, ρ₂, _, hρ₂⟩ := mem_irreducibleCharacters_iff.mp hf₂
  have hf₁_eq : f₁ = ClassFunction.ofCharacter ρ₁ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ₁])
  have hf₂_eq : f₂ = ClassFunction.ofCharacter ρ₂ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ₂])
  rw [hf₁_eq, hf₂_eq, ρ₁.classFunctionIdempotent_ofCharacter,
    ρ₂.classFunctionIdempotent_ofCharacter]
  exact ρ₁.primitiveCentralIdempotent_mul_primitiveCentralIdempotent_eq_zero ρ₂
    ⟨fun e ↦ h (Subtype.ext (by rw [← hρ₁, ← hρ₂, _root_.Representation.char_iso e]))⟩

/-- The element attached to an irreducible character is idempotent. -/
theorem isIdempotentElem_classFunctionIdempotent {f : ClassFunction k G}
    (hf : (f : G → k) ∈ irreducibleCharacters k G) :
    IsIdempotentElem (classFunctionIdempotent f) := by
  obtain ⟨n, ρ, _, hρ⟩ := mem_irreducibleCharacters_iff.mp hf
  have hf_eq : f = ClassFunction.ofCharacter ρ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ])
  rw [hf_eq, ρ.classFunctionIdempotent_ofCharacter]
  exact isIdempotentElem_primitiveCentralIdempotent ρ

open scoped Classical in
/-- **Product law for irreducible-character idempotents**: for `f₁, f₂ ∈ irreducibleCharacters k G`,
`e_{f₁} * e_{f₂}` equals `e_{f₁}` when `f₁ = f₂` and `0` otherwise. -/
theorem classFunctionIdempotent_mul_classFunctionIdempotent {f₁ f₂ : ClassFunction k G}
    (hf₁ : (f₁ : G → k) ∈ irreducibleCharacters k G)
    (hf₂ : (f₂ : G → k) ∈ irreducibleCharacters k G) :
    classFunctionIdempotent f₁ * classFunctionIdempotent f₂ =
      if f₁ = f₂ then classFunctionIdempotent f₁ else 0 := by
  split_ifs with h
  · rw [← h]
    exact isIdempotentElem_classFunctionIdempotent hf₁
  · exact classFunctionIdempotent_mul_classFunctionIdempotent_eq_zero hf₁ hf₂ h

/-- The element attached to an irreducible character is nonzero when `|G|` is invertible in `k`. -/
theorem classFunctionIdempotent_ne_zero [Invertible (Nat.card G : k)] {f : ClassFunction k G}
    (hf : (f : G → k) ∈ irreducibleCharacters k G) :
    classFunctionIdempotent f ≠ 0 := by
  obtain ⟨n, ρ, _, hρ⟩ := mem_irreducibleCharacters_iff.mp hf
  have hf_eq : f = ClassFunction.ofCharacter ρ :=
    Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, ← hρ])
  rw [hf_eq, ρ.classFunctionIdempotent_ofCharacter]
  exact primitiveCentralIdempotent_ne_zero ρ

/-- Any family of class functions whose nonzero entries are pairwise distinct irreducible
characters yields a family of orthogonal idempotents in `k[G]`. -/
theorem orthogonalIdempotents_classFunctionIdempotent {ι : Type*} {f : ι → ClassFunction k G}
    (hf : ∀ i, f i = 0 ∨ (f i : G → k) ∈ irreducibleCharacters k G)
    (hinj : ∀ i j, f i ≠ 0 → f i = f j → i = j) :
    OrthogonalIdempotents fun i ↦ classFunctionIdempotent (f i) where
  idem i := by
    rcases hf i with h0 | hirr
    · simp [h0, IsIdempotentElem]
    · exact isIdempotentElem_classFunctionIdempotent hirr
  ortho i j hij := by
    by_cases hi : f i = 0
    · simp [hi]
    rcases hf j with hj | hj
    · simp [hj]
    exact classFunctionIdempotent_mul_classFunctionIdempotent_eq_zero ((hf i).resolve_left hi) hj
      fun heq ↦ hij (hinj i j hi heq)

/-- Any family of class functions whose nonzero entries are pairwise distinct irreducible
characters yields a family of orthogonal idempotents in `Subalgebra.center k k[G]`. -/
theorem orthogonalIdempotents_classFunctionIdempotentCenter {ι : Type*} {f : ι → ClassFunction k G}
    (hf : ∀ i, f i = 0 ∨ (f i : G → k) ∈ irreducibleCharacters k G)
    (hinj : ∀ i j, f i ≠ 0 → f i = f j → i = j) :
    OrthogonalIdempotents fun i ↦ classFunctionIdempotentCenter (f i) :=
  ⟨fun i ↦ Subtype.ext ((orthogonalIdempotents_classFunctionIdempotent hf hinj).idem i),
    fun _ _ hij ↦ Subtype.ext ((orthogonalIdempotents_classFunctionIdempotent hf hinj).ortho hij)⟩

end Orthogonality

end Representation

end TauCeti
