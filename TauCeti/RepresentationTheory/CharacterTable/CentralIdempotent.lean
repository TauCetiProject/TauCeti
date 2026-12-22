/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.SetTheory.Cardinal.Finite
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
public import TauCeti.RepresentationTheory.Irreducible.Absolute.Orthogonality

/-!
# The primitive central idempotents of a group algebra

Attached to a representation `ρ` of a finite group `G` over a commutative ring `k`, with character
`χ`, is the group-algebra element `∑_g χ(g⁻¹) g`, called `TauCeti.Representation.characterSum` here.
Its definition, its action, and its extension of scalars need only a commutative ring, and the
closing block-idempotent result only a domain; the comparison of representations through it, its
products, and the primitive central idempotents assume `k` is a field. Because the character is a
class function, this element is a combination of class sums, and it is built as one by
`TauCeti.ofConjClassesCenter`, so its centrality comes for free. An irreducible representation `σ`
therefore sees it as the single scalar recorded by the central character of
`TauCeti/RepresentationTheory/CharacterTable/CentralCharacter.lean`.

Two computations of one trace pin that scalar down. The trace of the action of `∑_g χ(g⁻¹) g` on
`σ` is the scalar times the degree `ψ(1)` on one side and `∑_g χ(g⁻¹) ψ(g)` on the other, which the
orthogonality relations of Mathlib's `Representation.char_orthonormal` evaluate to `|G|` or to `0`
according to whether `ρ` and `σ` are isomorphic. Two consequences follow. Taking `σ = ρ`, the
product of the scalar with the degree `χ(1)` is `|G|`, a unit, so **the degree of an irreducible
representation is itself a unit in `k`**: the characteristic of `k` divides no irreducible degree,
which is what makes dividing by degrees legitimate below. Rescaling then gives the **primitive
central idempotent**

`e_ρ = (χ(1) / |G|) ∑_g χ(g⁻¹) g`,

which acts as the identity on `ρ` and as zero on every irreducible representation not isomorphic to
`ρ`.

The multiplicative identities are obtained coefficient by coefficient rather than through a
Wedderburn decomposition. The coefficient of `x` in `(∑_g χ(g⁻¹) g) · (∑_g ψ(g⁻¹) g)` is
`∑_g χ(g⁻¹) ψ(x⁻¹ g)`, which is exactly the trace of `σ(x⁻¹)` composed with the action of
`∑_g χ(g⁻¹) g` on `σ`; that action is a scalar when `σ` is irreducible, so the trace collapses to a
multiple of `ψ(x⁻¹)`, the coefficient of `x` in `∑_g ψ(g⁻¹) g`. Orthogonality of the idempotents,
and `e_ρ² = e_ρ`, are then read off from the values of the central character.

That the `e_ρ` sum to `1` needs the classification of the irreducible representations indexing that
sum, so it is not proved here but in
`TauCeti/RepresentationTheory/CharacterTable/IdempotentDecomposition.lean`, downstream of the
completeness of the irreducible characters.

## Main definitions

* `TauCeti.Representation.characterSum`: the group-algebra element `∑_g χ(g⁻¹) g`, with
  `TauCeti.Representation.characterSumCenter` the same element read in the centre.
* `TauCeti.Representation.primitiveCentralIdempotent`: the element
  `e_ρ = (χ(1) / |G|) ∑_g χ(g⁻¹) g` of a representation, with
  `TauCeti.Representation.primitiveCentralIdempotentCenter` the same element read in the centre.

## Main statements

* `TauCeti.Representation.characterSum_eq_sum`: the character sum is the sum `∑_g χ(g⁻¹) g` over
  the group, with `TauCeti.Representation.characterSum_coeff` its coefficients and
  `TauCeti.Representation.characterSumCenter_eq_sum_classSumCenter` its expansion in the class
  sums, of which `TauCeti.Representation.primitiveCentralIdempotentCenter_eq_sum_classSumCenter`
  is the rescaled form for `e_ρ`.
* `Representation.mul_characterSum_coeff`:
  `(a * characterSum ρ).coeff g = Tr(ρ(g⁻¹) ∘ ρ(a))`.
* `Representation.IsMatrixCoefficientOrthogonal.asAlgebraHom_smul_characterSum`: if the matrix
  coefficients of `ρ` are orthogonal with constant `c`, then `c ∑_g χ(g⁻¹) g` acts on `ρ` as `1`.
* `Representation.mapRingHom_characterSum` and
  `Representation.centerMapRingHom_characterSumCenter`: the character sum commutes with
  extension of scalars.
* `Representation.IsMatrixCoefficientOrthogonal.isBlockIdempotent_smul_characterSumCenter`: over a
  domain, if the matrix coefficients of `ρ` on a nonzero free module are orthogonal with constant
  `c`, then `c ∑_g χ(g⁻¹) g` is a block idempotent.
* `Representation.IsMatrixCoefficientOrthogonal.sum_conjRepresentation_eq_smul_characterSum`: if
  the matrix coefficients of `ρ` are orthogonal with constant `c`, then `c ∑_g χ(g⁻¹) g` is a
  relative trace `Tr_1^G(a)` from the trivial subgroup.
* `Representation.IsIrreducible.nonempty_equiv_of_asAlgebraHom_characterSum_ne_zero`: over any
  field, an irreducible representation on which the character sum of an irreducible `ρ` is not zero
  is equivalent to `ρ`.
* `TauCeti.Representation.characterSum_mul_characterSum`: multiplying by `∑_g χ(g⁻¹) g` rescales the
  character sum of an irreducible representation by the scalar its central character records.
* `TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one`: that scalar,
  times the degree, is `|G|` for isomorphic representations and `0` otherwise.
* `Representation.isUnit_char_one`: the degree of an irreducible representation is a unit
  in `k`.
* `TauCeti.Representation.primitiveCentralIdempotent_eq_of_nonempty_equiv`: `e_ρ` depends only on
  the isomorphism class of `ρ`.
* `TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter`: an irreducible
  representation sees `e_ρ` as `1` or as `0` according to whether it is isomorphic to `ρ`, with
  `TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter_self` the diagonal
  case.
* `TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent`: `e_ρ` acts as the identity on
  `ρ` and as zero on an irreducible representation not isomorphic to `ρ`.
* `TauCeti.Representation.primitiveCentralIdempotent_mul_primitiveCentralIdempotent`: the
  idempotents attached to non-isomorphic irreducible representations are orthogonal, with
  `TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent` the diagonal case and
  `TauCeti.Representation.primitiveCentralIdempotent_ne_zero` their nonvanishing.

## References

See J.-P. Serre, *Linear Representations of Finite Groups*, Section 2.6, or I. M. Isaacs, *Character
Theory of Finite Groups*, Theorem 2.12.
-/

public section

open scoped MonoidAlgebra

namespace TauCeti

namespace Representation

universe u v w

/-! ### The character sum -/

section Defs

variable {k : Type u} {G : Type v} {V : Type w} {W : Type*}
variable [CommRing k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : Representation k G V) (σ : Representation k G W) [Fintype G]

open scoped Classical in
/-- The character sum `∑_g χ(g⁻¹) g`, read as an element of the centre of the group algebra.

Its coefficients `g ↦ χ(g⁻¹)` form a class function, so the element is assembled from the class
sums by `TauCeti.ofConjClassesCenter`, which is where its centrality comes from;
`TauCeti.Representation.characterSum_eq_sum` recovers the formula `∑_g χ(g⁻¹) g`.

Decidability of equality on `G` is only what indexes the class sums, so it is taken classically
rather than being a hypothesis of the definition. -/
noncomputable def characterSumCenter : Subalgebra.center k k[G] :=
  ofConjClassesCenter (ClassFunction.toConjClasses
    ⟨fun g => ρ.character g⁻¹, ClassFunction.mem_iff.mpr fun g h => by
      simpa [mul_assoc] using ρ.char_conj g⁻¹ h⟩)

/-- The group-algebra element `∑_g χ(g⁻¹) g` attached to a representation with character `χ`.

It is central because the character is a class function, and it is the unnormalized form of
`TauCeti.Representation.primitiveCentralIdempotent`. -/
noncomputable def characterSum : k[G] :=
  characterSumCenter ρ

/-- The underlying group-algebra element of the central character sum is the character sum. -/
@[simp]
theorem characterSumCenter_coe : (characterSumCenter ρ : k[G]) = characterSum ρ :=
  (rfl)

/-- The character sum lies in the centre of the group algebra. -/
theorem characterSum_mem_center : characterSum ρ ∈ Subalgebra.center k k[G] :=
  (characterSumCenter ρ).property

/-- The coefficients of `∑_g χ(g⁻¹) g` are the character values at the inverses.

This is the simp normal form: the class-sum combination is evaluated. -/
@[simp]
theorem characterSum_coeff (g : G) : (characterSum ρ).coeff g = ρ.character g⁻¹ := by
  classical
  simp [characterSum, characterSumCenter]

/-- The character sum is the sum `∑_g χ(g⁻¹) g` over the group. -/
theorem characterSum_eq_sum :
    characterSum ρ = ∑ g : G, MonoidAlgebra.single g (ρ.character g⁻¹) := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_sum, sum_apply, Finsupp.single_apply]

/-- **The class-sum expansion of the character sum.** For any choice `r` of representatives of the
conjugacy classes, `∑_g χ(g⁻¹) g` is the combination `∑_C χ(r C ⁻¹) K_C` of the class sums `K_C`.

This is the form in which the character sum is built, made available to consumers: the coefficients
`g ↦ χ(g⁻¹)` are constant on conjugacy classes, so only the value at one representative of each
class occurs. -/
theorem characterSumCenter_eq_sum_classSumCenter [DecidableEq G] (r : ConjClasses G → G)
    (hr : ∀ C, ConjClasses.mk (r C) = C) :
    characterSumCenter ρ =
      ∑ C : ConjClasses G, ρ.character (r C)⁻¹ • classSumCenter (k := k) C := by
  apply Subtype.ext
  ext g
  rw [characterSumCenter_coe]
  simp only [characterSum_coeff, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    classSumCenter_coe, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, classSum_coeff, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have key : ∀ {a b : G}, IsConj a b → ρ.character a⁻¹ = ρ.character b⁻¹ := by
    rintro a b h
    obtain ⟨c, rfl⟩ := isConj_iff.mp h
    simpa [mul_assoc] using (ρ.char_conj a⁻¹ c).symm
  exact (key (ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g)))).symm

/-- The action of the character sum of `ρ` on a representation `σ`, as a linear combination of the
operators of `σ`. -/
theorem asAlgebraHom_characterSum :
    σ.asAlgebraHom (characterSum ρ) = ∑ g : G, ρ.character g⁻¹ • σ g := by
  simp [characterSum_eq_sum, map_sum, _root_.Representation.asAlgebraHom_single]

/-- The action of the character sum of `ρ` on a representation `σ`, in terms of the diagonal matrix
coefficients of `ρ`. -/
theorem _root_.Representation.asAlgebraHom_characterSum_eq_sum_toMatrix {ι : Type*} [Fintype ι]
    [DecidableEq ι] (β : Module.Basis ι k V) : σ.asAlgebraHom (characterSum ρ) =
      ∑ i, ∑ g : G, LinearMap.toMatrix β β (ρ g⁻¹) i i • σ g := by
  rw [asAlgebraHom_characterSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [_root_.Representation.character, LinearMap.trace_eq_matrix_trace k β, Matrix.trace,
    Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply]

variable {ρ} in
/-- If the matrix coefficients of `ρ` satisfy the orthogonality relations with constant `c`, then
`c ∑_g χ(g⁻¹) g` acts on `ρ` as the identity. -/
theorem _root_.Representation.IsMatrixCoefficientOrthogonal.asAlgebraHom_smul_characterSum
    {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Module.Basis ι k V} {c : k}
    (h : ρ.IsMatrixCoefficientOrthogonal β c) : ρ.asAlgebraHom (c • characterSum ρ) = 1 := by
  rw [map_smul, _root_.Representation.asAlgebraHom_characterSum_eq_sum_toMatrix ρ ρ β]
  simp_rw [Finset.smul_sum, smul_smul, h.sum_smul_eq_toLin_single, ← map_sum]
  apply (LinearMap.toMatrix β β).injective
  rw [LinearMap.toMatrix_toLin, LinearMap.toMatrix_one]
  exact Matrix.sum_single_one

/-- **Trace formula for multiplication by a character sum.** For any `a : k[G]` and `g : G`, the
coefficient of `g` in `a * characterSum ρ` is `Tr(ρ(g⁻¹) ∘ ρ(a))`. -/
theorem _root_.Representation.mul_characterSum_coeff (a : k[G]) (g : G) :
    (a * characterSum ρ).coeff g = LinearMap.trace k V (ρ g⁻¹ * ρ.asAlgebraHom a) := by
  classical
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ fun _ ↦ by simp,
    ρ.trace_mul_asAlgebraHom_eq_sum a g⁻¹]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, characterSum_coeff, mul_inv_rev, inv_inv]

/-- **Compatibility with scalar extension.** For a representation on a finite free module over a
commutative ring `k`, and a commutative `k`-algebra `A`, the image of `∑_g χ(g⁻¹) g` in `A[G]` is
the character sum of the base change. -/
@[simp]
theorem _root_.Representation.mapRingHom_characterSum [Module.Free k V] [Module.Finite k V]
    (A : Type*) [CommRing A] [Algebra k A] :
    MonoidAlgebra.mapRingHom G (algebraMap k A) (characterSum ρ) =
      characterSum (ρ.baseChange A) := by
  ext g
  simp [_root_.Representation.character, _root_.Representation.baseChange_apply,
    LinearMap.trace_baseChange]

/-- **Compatibility with scalar extension**, for the character sum read in the centre: the image of
`∑_g χ(g⁻¹) g` in `Z(A[G])` is the central character sum of the base change. -/
@[simp]
theorem _root_.Representation.centerMapRingHom_characterSumCenter [Module.Free k V]
    [Module.Finite k V]
    (A : Type*) [CommRing A] [Algebra k A] :
    MonoidAlgebra.centerMapRingHom G (algebraMap k A) (characterSumCenter ρ) =
      characterSumCenter (ρ.baseChange A) :=
  Subtype.ext <| by
    rw [MonoidAlgebra.coe_centerMapRingHom, characterSumCenter_coe, characterSumCenter_coe,
      _root_.Representation.mapRingHom_characterSum]

end Defs

variable {k : Type u} {G : Type v} {V : Type w} {W : Type*}
variable [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : Representation k G V) (σ : Representation k G W)

/-- **The character sum detects the isomorphism class.** Over any field, an irreducible
representation on which `∑_g χ(g⁻¹) g` does not act as zero is equivalent to the irreducible
representation `ρ` of character `χ`. -/
theorem _root_.Representation.IsIrreducible.nonempty_equiv_of_asAlgebraHom_characterSum_ne_zero
    [Fintype G] {ρ : Representation k G V} {σ : Representation k G W} (hρ : ρ.IsIrreducible)
    (hσ : σ.IsIrreducible) (h : σ.asAlgebraHom (characterSum ρ) ≠ 0) : Nonempty (ρ.Equiv σ) := by
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  let β := Module.finBasis k V
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h
  -- the matrix coefficients of `ρ` give intertwining maps to `σ`, one of which is not zero
  have hs : σ.asAlgebraHom (characterSum ρ) w =
      ∑ i, ∑ g, β.repr (ρ g⁻¹ (β i)) i • σ g w := by
    simp only [_root_.Representation.asAlgebraHom_characterSum_eq_sum_toMatrix ρ σ β,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.toMatrix_apply]
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs ▸ hw)
  let f : V →ₗ[k] W := ∑ g, (β.coord i ∘ₗ ρ g⁻¹).smulRight (σ g w)
  have hf (v : V) : f v = ∑ g, β.repr (ρ g⁻¹ v) i • σ g w := by simp [f]
  let F : ρ.IntertwiningMap σ := f.intertwiningMap_of_isIntertwiningMap ρ σ fun h v ↦ by
    rw [hf, hf, map_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_).symm
    simp
  refine hρ.nonempty_equiv_of_ne_zero F fun h0 ↦ hi ?_
  rw [← hf]
  simpa [F] using DFunLike.congr_fun h0 (β i)

/-! ### Multiplying by a character sum -/

section Product

variable [Fintype G] [FiniteDimensional k W] [IsAlgClosed k] [σ.IsIrreducible]

/-- **Multiplication by the character sum of `ρ`** rescales the character sum of an irreducible `σ`
by the scalar that the central character of `σ` records.

The coefficient of `x` on the left is `∑_g χ(g⁻¹) ψ(x⁻¹ g)`, which
`Representation.mul_characterSum_coeff` identifies with a trace; a central
element acts on an irreducible representation by a scalar, so that trace collapses to a multiple of
`ψ(x⁻¹)`, the coefficient of `x` on the right. -/
theorem characterSum_mul_characterSum :
    characterSum ρ * characterSum σ =
      centralCharacter σ (characterSumCenter ρ) • characterSum σ := by
  ext x
  have hscalar : σ.asAlgebraHom (characterSum ρ) =
      centralCharacter σ (characterSumCenter ρ) • LinearMap.id := by
    rw [← characterSumCenter_coe ρ]
    exact asAlgebraHom_center σ (characterSumCenter ρ)
  rw [σ.mul_characterSum_coeff, hscalar, ← Module.End.one_eq_id, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul]
  simp [_root_.Representation.character]

end Product

/-! ### The scalar attached to a pair of irreducible representations -/

section Scalar

variable [Fintype G] [FiniteDimensional k W] [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- **The scalar by which the character sum of `ρ` acts on an irreducible `σ`.** In division-free
form: the value of the central character of `σ` on `∑_g χ(g⁻¹) g`, times the degree `ψ(1)` of `σ`,
is `|G|` when `ρ` and `σ` are isomorphic and `0` otherwise.

This is the orthogonality relation of the irreducible characters, read through the central
character. -/
theorem centralCharacter_characterSumCenter_mul_character_one :
    centralCharacter σ (characterSumCenter ρ) * σ.character 1 =
      Nat.card G * (if Nonempty (ρ.Equiv σ) then 1 else 0) := by
  have htrace : LinearMap.trace k W (σ.asAlgebraHom (characterSum ρ)) =
      ∑ g : G, σ.character g * ρ.character g⁻¹ := by
    simpa only [_root_.map_one, one_mul, characterSum_coeff, smul_eq_mul, mul_comm] using
      σ.trace_mul_asAlgebraHom_eq_sum (characterSum ρ) 1
  have hcenter := trace_asAlgebraHom_center σ (characterSumCenter ρ)
  rw [characterSumCenter_coe, htrace, ← σ.char_one] at hcenter
  rw [← hcenter, ← _root_.Representation.char_orthonormal σ ρ, ← mul_assoc,
    mul_inv_cancel₀ (Invertible.ne_zero _), one_mul]

end Scalar

/-! ### The degree of an irreducible representation is a unit -/

section Degree

variable [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible]

/-- **The degree of an irreducible representation is a unit in the base field.** Over an
algebraically closed field whose characteristic does not divide `|G|`, that characteristic divides
no irreducible degree.

This is the diagonal case of
`TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one`: the degree times
the scalar by which the character sum acts is `|G|`, which is a unit by hypothesis. -/
theorem _root_.Representation.isUnit_char_one : IsUnit (ρ.character 1) := by
  classical
  have : Finite G :=
    TauCeti.finite_of_natCast_card_ne_zero (Invertible.ne_zero (Nat.card G : k))
  have : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  have h := centralCharacter_characterSumCenter_mul_character_one ρ ρ
  rw [ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩, mul_one] at h
  exact isUnit_of_mul_isUnit_right (h ▸ isUnit_of_invertible (Nat.card G : k))

end Degree

/-! ### The primitive central idempotents -/

section Idempotent

variable [Fintype G]

/-- **The primitive central idempotent** `e_ρ = (χ(1) / |G|) ∑_g χ(g⁻¹) g` attached to a
representation `ρ` with character `χ`, over any field.

For an irreducible representation over an algebraically closed field whose characteristic does not
divide `|G|`, it is the Wedderburn projector onto the block of `ρ`: it acts as the identity on `ρ`
and as zero on every irreducible representation not isomorphic to `ρ`, by
`TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent`, and it is idempotent by
`TauCeti.Representation.isIdempotentElem_primitiveCentralIdempotent`. More generally, when `|G|`
is invertible in `k` and `ρ` stays irreducible over an algebraically closed extension of `k`, it is
idempotent by `Representation.isIdempotentElem_primitiveCentralIdempotent_of_baseChange`. Such
hypotheses are carried by the theorems rather than by the definition, which is the bare formula and
need not be idempotent: the element attached to `ρ ⊕ ρ` is `4 e_ρ`, since its character is `2 χ`.
When `|G|` is zero in `k` the inverse `(|G| : k)⁻¹` is `0`, so the element is `0`.
Use `TauCeti.Representation.characterSum` for the unnormalized element `∑_g χ(g⁻¹) g`. -/
noncomputable def primitiveCentralIdempotent : k[G] :=
  ((Nat.card G : k)⁻¹ * ρ.character 1) • characterSum ρ

/-- The primitive central idempotent is the character sum rescaled by `χ(1) / |G|`. -/
theorem _root_.Representation.primitiveCentralIdempotent_eq_smul :
    primitiveCentralIdempotent ρ = ((Nat.card G : k)⁻¹ * ρ.character 1) • characterSum ρ := by
  rfl

/-- The coefficients of the primitive central idempotent.

This is the simp normal form: the definition is evaluated to the coefficient
`(χ(1) / |G|) · χ(g⁻¹)`. -/
@[simp]
theorem primitiveCentralIdempotent_coeff (g : G) :
    (primitiveCentralIdempotent ρ).coeff g =
      (Nat.card G : k)⁻¹ * ρ.character 1 * ρ.character g⁻¹ := by
  simp [primitiveCentralIdempotent]

/-- **Equivalent representations have the same primitive central idempotent.** The idempotent is
built from the character alone, and equivalent representations have equal characters, so `e_ρ` is
an invariant of the isomorphism class of `ρ`. -/
theorem primitiveCentralIdempotent_eq_of_nonempty_equiv (h : Nonempty (ρ.Equiv σ)) :
    primitiveCentralIdempotent ρ = primitiveCentralIdempotent σ := by
  have hc : ρ.character = σ.character := _root_.Representation.char_iso h.some
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  rw [primitiveCentralIdempotent_coeff, primitiveCentralIdempotent_coeff, hc]

/-- The primitive central idempotent lies in the centre of the group algebra. -/
theorem primitiveCentralIdempotent_mem_center :
    primitiveCentralIdempotent ρ ∈ Subalgebra.center k k[G] :=
  Subalgebra.smul_mem _ (characterSum_mem_center ρ) _

/-- The primitive central idempotent, read as an element of the centre of the group algebra. -/
noncomputable def primitiveCentralIdempotentCenter : Subalgebra.center k k[G] :=
  ⟨primitiveCentralIdempotent ρ, primitiveCentralIdempotent_mem_center ρ⟩

/-- The underlying group-algebra element of the central primitive idempotent is the primitive
central idempotent. -/
@[simp]
theorem primitiveCentralIdempotentCenter_coe :
    (primitiveCentralIdempotentCenter ρ : k[G]) = primitiveCentralIdempotent ρ :=
  (rfl)

/-- The primitive central idempotent is the character sum rescaled by `χ(1) / |G|`, in the
centre. -/
theorem primitiveCentralIdempotentCenter_eq_smul :
    primitiveCentralIdempotentCenter ρ =
      ((Nat.card G : k)⁻¹ * ρ.character 1) • characterSumCenter ρ := by
  apply Subtype.ext
  simp [primitiveCentralIdempotent]

/-- **The class-sum expansion of the primitive central idempotent.** For any choice `r` of
representatives of the conjugacy classes,
`e_ρ = ∑_C (χ(1) / |G|) χ(r C ⁻¹) K_C` in the class sums `K_C`.

This is `TauCeti.Representation.characterSumCenter_eq_sum_classSumCenter` rescaled. -/
theorem primitiveCentralIdempotentCenter_eq_sum_classSumCenter [DecidableEq G]
    (r : ConjClasses G → G) (hr : ∀ C, ConjClasses.mk (r C) = C) :
    primitiveCentralIdempotentCenter ρ =
      ∑ C : ConjClasses G,
        ((Nat.card G : k)⁻¹ * ρ.character 1 * ρ.character (r C)⁻¹) • classSumCenter (k := k) C := by
  rw [primitiveCentralIdempotentCenter_eq_smul, characterSumCenter_eq_sum_classSumCenter ρ r hr,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [smul_smul]

section FiniteDimensionalRight

variable [FiniteDimensional k W] [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- **An irreducible representation sees `e_ρ` as `1` or as `0`**, according to whether it is
isomorphic to `ρ`. -/
theorem centralCharacter_primitiveCentralIdempotentCenter :
    centralCharacter σ (primitiveCentralIdempotentCenter ρ) =
      if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  have hne : (Nat.card G : k) ≠ 0 := Invertible.ne_zero _
  refine mul_right_cancel₀ (σ.isUnit_char_one).ne_zero ?_
  rw [primitiveCentralIdempotentCenter_eq_smul, map_smul, smul_eq_mul, mul_assoc,
    centralCharacter_characterSumCenter_mul_character_one ρ σ]
  rcases isEmpty_or_nonempty (ρ.Equiv σ) with hE | hN
  · rw [ite_eq_right (not_nonempty_iff.2 hE)]
    ring
  · rw [ite_eq_left hN, mul_one, one_mul, _root_.Representation.char_iso hN.some, mul_assoc,
      mul_comm (σ.character 1), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **An irreducible representation sees its own primitive central idempotent as `1`.** This is the
diagonal case of `TauCeti.Representation.centralCharacter_primitiveCentralIdempotentCenter`. -/
@[simp]
theorem centralCharacter_primitiveCentralIdempotentCenter_self [FiniteDimensional k V] :
    centralCharacter ρ (primitiveCentralIdempotentCenter ρ) = 1 := by
  classical
  rw [centralCharacter_primitiveCentralIdempotentCenter,
    ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩]

end FiniteDimensionalRight

section Action

variable [IsAlgClosed k] [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- **`e_ρ` is the Wedderburn projector onto the block of `ρ`**: it acts as the identity on `ρ`
itself and as zero on every irreducible representation not isomorphic to `ρ`. -/
theorem asAlgebraHom_primitiveCentralIdempotent :
    σ.asAlgebraHom (primitiveCentralIdempotent ρ) =
      if Nonempty (ρ.Equiv σ) then LinearMap.id else 0 := by
  have : FiniteDimensional k W := σ.asModuleEquiv.finiteDimensional
  rw [← primitiveCentralIdempotentCenter_coe ρ, asAlgebraHom_center σ,
    centralCharacter_primitiveCentralIdempotentCenter ρ σ]
  split <;> simp

end Action

section Orthogonality

variable [IsAlgClosed k]
variable [Invertible (Nat.card G : k)] [ρ.IsIrreducible] [σ.IsIrreducible]

open scoped Classical in
/-- **The primitive central idempotents are orthogonal**: `e_ρ e_σ` is `e_σ` when `ρ` and `σ` are
isomorphic, and `0` otherwise. -/
theorem primitiveCentralIdempotent_mul_primitiveCentralIdempotent :
    primitiveCentralIdempotent ρ * primitiveCentralIdempotent σ =
      if Nonempty (ρ.Equiv σ) then primitiveCentralIdempotent σ else 0 := by
  have : FiniteDimensional k W := σ.asModuleEquiv.finiteDimensional
  have hval : ((Nat.card G : k)⁻¹ * ρ.character 1) *
      centralCharacter σ (characterSumCenter ρ) = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
    rw [← centralCharacter_primitiveCentralIdempotentCenter ρ σ,
      primitiveCentralIdempotentCenter_eq_smul, map_smul, smul_eq_mul]
  rw [primitiveCentralIdempotent, primitiveCentralIdempotent, smul_mul_smul_comm,
    characterSum_mul_characterSum ρ σ, smul_smul, mul_right_comm, hval]
  split
  · rw [one_mul]
  · rw [zero_mul, zero_smul]

/-- **Each primitive central idempotent is idempotent.** -/
theorem isIdempotentElem_primitiveCentralIdempotent :
    IsIdempotentElem (primitiveCentralIdempotent ρ) := by
  classical
  rw [IsIdempotentElem, primitiveCentralIdempotent_mul_primitiveCentralIdempotent ρ ρ,
    ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩]

/-- **A primitive central idempotent is nonzero**: its coefficient at `1` is `χ(1)² / |G|`, and the
degree of an irreducible representation is a unit. -/
theorem primitiveCentralIdempotent_ne_zero : primitiveCentralIdempotent ρ ≠ 0 := by
  intro h
  have hcoeff : (primitiveCentralIdempotent ρ).coeff 1 = 0 := by rw [h]; simp
  rw [primitiveCentralIdempotent_coeff, inv_one] at hcoeff
  have hcard : ((Nat.card G : k))⁻¹ ≠ 0 := inv_ne_zero (Invertible.ne_zero _)
  have hdeg := (ρ.isUnit_char_one).ne_zero
  exact mul_ne_zero (mul_ne_zero hcard hdeg) hdeg hcoeff

end Orthogonality

end Idempotent

end Representation

end TauCeti

namespace Representation.IsMatrixCoefficientOrthogonal

open TauCeti.Representation

variable {k G V : Type*} [CommRing k] [Group G] [Fintype G] [AddCommGroup V]
  [Module k V] {ρ : Representation k G V} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {β : Module.Basis ι k V} {c : k}

/-- **The idempotent of a character is a relative trace from `1`.** If the matrix coefficients of
`ρ` satisfy the orthogonality relations with constant `c`, then for every index `i`,
`c ∑_g χ(g⁻¹) g = Tr_1^G(a)` with `a = c² ∑_g ρ(g⁻¹)ᵢᵢ g`. -/
theorem sum_conjRepresentation_eq_smul_characterSum (h : ρ.IsMatrixCoefficientOrthogonal β c)
    (i : ι) :
    ∑ x, TauCeti.conjRepresentation k G x
        (∑ g, MonoidAlgebra.single g (c * (c * LinearMap.toMatrix β β (ρ g⁻¹) i i))) =
      c • characterSum ρ := by
  have hcoeff (f : G → k) (g : G) :
      (∑ g, MonoidAlgebra.single g (f g) : MonoidAlgebra k G).coeff g = f g := by
    classical
    simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, characterSum_coeff, Representation.character,
    ← h.mul_sum_toMatrix_conj_eq_trace i g, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
    MonoidAlgebra.coeff_sum, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [TauCeti.coeff_conjRepresentation, hcoeff]

variable [IsDomain k] [Nonempty ι]

/-- **Primitivity of the idempotent of a character.** Over a domain, if the matrix coefficients of
`ρ` on a nonzero free module satisfy the orthogonality relations with constant `c`, then
`c ∑_g χ(g⁻¹) g` is a block idempotent of `k[G]`. -/
theorem isBlockIdempotent_smul_characterSumCenter (h : ρ.IsMatrixCoefficientOrthogonal β c) :
    TauCeti.IsBlockIdempotent (c • characterSumCenter ρ) := by
  -- `c ∑_g χ(g⁻¹) g` acts on `ρ` as the identity, and a central idempotent below it acts on `ρ`
  -- as `0` or `1`, so it is `0` or all of it.
  have hcoe : ((c • characterSumCenter ρ : Subalgebra.center k (MonoidAlgebra k G)) :
      MonoidAlgebra k G) = c • characterSum ρ := by
    rw [Subalgebra.coe_smul, characterSumCenter_coe]
  have : Module.Free k V := .of_basis β
  have : Nontrivial V := β.repr.toEquiv.nontrivial
  -- an element acting as the scalar `a` multiplies `c ∑ g, χ(g⁻¹) g` by `a`
  have hmul (f : Subalgebra.center k (MonoidAlgebra k G)) {a : k}
      (ha : ρ.asAlgebraHom f = a • 1) :
      f * (c • characterSumCenter ρ) = a • (c • characterSumCenter ρ) := by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hcoe, Subalgebra.coe_smul, hcoe, mul_smul_comm, smul_comm a c]
    congr 1
    ext g
    rw [ρ.mul_characterSum_coeff, ha, mul_smul_comm, mul_one, map_smul,
      MonoidAlgebra.coeff_smul_apply, characterSum_coeff, Representation.character]
  have hact := h.asAlgebraHom_smul_characterSum
  rw [← hcoe] at hact
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq ?_ (fun h0 ↦ ?_) fun f hf _ hfe ↦ ?_
  · rw [IsIdempotentElem, hmul _ (hact.trans (one_smul k _).symm), one_smul]
  · rw [h0, ZeroMemClass.coe_zero, map_zero] at hact
    exact one_ne_zero hact.symm
  · rw [← hfe]
    rcases asAlgebraHom_eq_zero_or_one_of_span_range_eq_top h.span_range_eq_top
      (hf.map (Subalgebra.val _)) f.property with h0 | h1
    · exact .inl ((hmul f (h0.trans (zero_smul k _).symm)).trans (zero_smul k _))
    · exact .inr ((hmul f (h1.trans (one_smul k _).symm)).trans (one_smul k _))

end Representation.IsMatrixCoefficientOrthogonal
