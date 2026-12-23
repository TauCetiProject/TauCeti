/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.GenusField
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.NarrowNorm
public import TauCeti.NumberTheory.Multiquadratic.Three.GenusField
import TauCeti.FieldTheory.IntermediateField.Isomorphic
import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Quadratic
import TauCeti.NumberTheory.Multiquadratic.Three.TwoRank

/-!
# The Hilbert and narrow Hilbert class fields of `ℚ(√3)`

The ordinary Hilbert class field of `ℚ(√3)` is the base field itself, whereas the narrow
Hilbert class field is `ℚ(i, √3)`. We use the quadratic base embedded in its prime-discriminant
compositum, as in the analogous calculation for `ℚ(√-5)`. The narrow identification holds for
every embedding of the compositum into the separable closure of the base.

The class number is one and the narrow class number is two. The compositum associated to
`12 = (-4)·(-3)` is abelian and unramified at every finite prime and has relative degree two,
so its image exhausts the narrow Hilbert class field. Its nontriviality, contrasted with the
ordinary Hilbert class field, records why real places must be retained in the ordinary
unramifiedness condition.

The compositum `ℚ(i, √3) = ℚ(ζ₁₂)` is isomorphic over `ℚ(√3)` to the narrow Hilbert class
field. Thus the norm from its ordinary ideal classes to narrow classes of `ℚ(√3)` has
trivial image, of index two.
For every embedding over `ℚ(√3)` into that field,
`AlgHom.range_relNormToNarrow_eq_ker_quadraticCharacter` identifies the norm image with the
kernel of the quadratic character of the restricted narrow Artin symbol. Thus this kernel
is trivial.

Use `open scoped TauCeti.ClassFieldTheory.SqrtThree` to infer the base action when working
with embeddings or equivalences over `ℚ(√3)` into the narrow Hilbert class field.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §6.A (genus fields).
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6 (Hilbert class fields).
* F. Andreatta, E. Z. Goren, B. Howard and K. Madapusi Pera, *Faltings heights of abelian
  varieties with complex multiplication*, (9.5.4) (norm to narrow classes).
-/

public noncomputable section

open IntermediateField NumberField Polynomial
open TauCeti.Multiquadratic

namespace TauCeti.ClassFieldTheory

variable (hd : Squarefree (3 : ℤ))

-- Supply the canonical base actions directly: generic intermediate-field instance search
-- otherwise explores actions of the compositum on the separable closure of its base. They are
-- named explicitly so they do not clash with the analogous shortcuts in other examples.
/-- The canonical action of the quadratic base on its separable closure. -/
local instance instAlgebraSqrtThreeSeparableClosure : Algebra (candidateGenusFieldBase hd)
    (SeparableClosure (candidateGenusFieldBase hd)) :=
  (separableClosure (candidateGenusFieldBase hd)
    (AlgebraicClosure (candidateGenusFieldBase hd))).toSubalgebra.algebra

/-- The canonical base action on subfields of the separable closure. -/
local instance instAlgebraSqrtThreeIntermediateField
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Algebra (candidateGenusFieldBase hd) F :=
  F.toSubalgebra.algebra

/-- The module structure from the canonical base action. -/
local instance instModuleSqrtThreeIntermediateField
    (F : IntermediateField (candidateGenusFieldBase hd)
      (SeparableClosure (candidateGenusFieldBase hd))) :
    Module (candidateGenusFieldBase hd) F :=
  Algebra.toModule

/-- **The ordinary Hilbert class field of `ℚ(√3)` is trivial.** Every ideal class of the base
is principal, and real places are required to remain unramified. -/
@[simp]
theorem hilbertClassField_sqrt_three_eq_bot :
    hilbertClassField (candidateGenusFieldBase hd) = ⊥ := by
  rw [hilbertClassField_eq_bot_iff]
  exact TauCeti.NumberField.classNumber_eq_one_of_minpoly_eq_X_sq_sub_three
    (minpoly_candidateGenusFieldBaseGen hd TauCeti.NumberField.not_isSquare_three_rat)
    (adjoin_candidateGenusFieldBaseGen_eq_top hd)

/-- The narrow Hilbert class field of `ℚ(√3)` has degree two. Its priority exceeds that of the
general rule `finrank_narrowHilbertClassField`, so `simp` evaluates the degree to `2`. -/
@[simp high + 1]
theorem finrank_narrowHilbertClassField_sqrt_three :
    Module.finrank (candidateGenusFieldBase hd)
      (narrowHilbertClassField (candidateGenusFieldBase hd)) = 2 := by
  rw [finrank_narrowHilbertClassField]
  exact natCard_narrowClassGroup_eq_two_of_minpoly_eq_X_sq_sub_three
    (minpoly_candidateGenusFieldBaseGen hd TauCeti.NumberField.not_isSquare_three_rat)
    (adjoin_candidateGenusFieldBaseGen_eq_top hd)

/-- **The narrow Hilbert class field of `ℚ(√3)` is its prime-discriminant compositum.**
The equality holds for every embedding over the quadratic base into its separable closure. -/
@[simp]
theorem fieldRange_candidateGenusField_three_eq_narrowHilbertClassField
    (ι : candidateGenusField hd →ₐ[candidateGenusFieldBase hd]
      SeparableClosure (candidateGenusFieldBase hd)) :
    ι.fieldRange = narrowHilbertClassField (candidateGenusFieldBase hd) := by
  apply fieldRange_candidateGenusField_eq_narrowHilbertClassField hd ?_ ι
  rw [← finrank_narrowHilbertClassField, finrank_narrowHilbertClassField_sqrt_three,
    genusPrimeDiscriminants_three]
  norm_num

/-- **`H⁺(ℚ(√3)) ≃ ℚ(i, √3)`.** This identifies the canonical narrow Hilbert class field
from global reciprocity with its concrete complex presentation. -/
theorem nonempty_algEquiv_narrowHilbertClassField_sqrt_three :
    Nonempty (narrowHilbertClassField (candidateGenusFieldBase hd) ≃ₐ[ℚ]
      adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ)) := by
  let ι : candidateGenusField hd →ₐ[candidateGenusFieldBase hd]
      SeparableClosure (candidateGenusFieldBase hd) := IsSepClosed.lift
  rw [← fieldRange_candidateGenusField_three_eq_narrowHilbertClassField hd ι,
    ← candidateGenusField_three_eq hd]
  -- The ring-level range equivalence avoids searching for the quadratic base action on the range.
  -- `AlgHom.fieldRange_toSubfield` identifies its subfield with that of `ι.fieldRange`. The
  -- resulting `ℚ`-algebra structure is the default one, as on every field of characteristic zero.
  exact ⟨(ι.toRingHom.rangeRestrictFieldEquiv.trans
    (RingEquiv.subfieldCongr (AlgHom.fieldRange_toSubfield ι).symm)).symm.toRatAlgEquiv⟩

/-- The ordinary and narrow Hilbert class fields of `ℚ(√3)` differ: the former has degree one
and the latter degree two. -/
theorem narrowHilbertClassField_sqrt_three_ne_hilbertClassField :
    narrowHilbertClassField (candidateGenusFieldBase hd) ≠
      hilbertClassField (candidateGenusFieldBase hd) := by
  intro h
  have hdeg := finrank_narrowHilbertClassField_sqrt_three hd
  rw [h, hilbertClassField_sqrt_three_eq_bot, IntermediateField.finrank_bot] at hdeg
  norm_num at hdeg

/-- **The narrow Hilbert class field of `ℚ(√3)` ramifies at infinity.** Thus finite-prime
unramifiedness alone does not characterize the ordinary Hilbert class field. -/
@[simp]
theorem not_isUnramifiedAtInfinitePlaces_narrowHilbertClassField_sqrt_three :
    ¬ IsUnramifiedAtInfinitePlaces (candidateGenusFieldBase hd)
      (narrowHilbertClassField (candidateGenusFieldBase hd)) := by
  rw [← narrowHilbertClassField_eq_hilbertClassField_iff]
  exact narrowHilbertClassField_sqrt_three_ne_hilbertClassField hd

/-! ### Norms from the twelfth cyclotomic field -/

open _root_.Int (prime_three)

namespace SqrtThree

attribute [scoped instance] instAlgebraSqrtThreeIntermediateField

-- Inferring the scalar action via the algebra alone can time out when restricting
-- an equivalence to a ring equivalence.
/-- The action of `ℚ(√3)` on its narrow Hilbert class field induced by the canonical algebra. -/
scoped instance instSMulNarrowHilbertClassField :
    SMul (candidateGenusFieldBase prime_three.squarefree)
      (narrowHilbertClassField (candidateGenusFieldBase prime_three.squarefree)) :=
  (instAlgebraSqrtThreeIntermediateField prime_three.squarefree _).toSMul

end SqrtThree

/-- The narrow Hilbert class field of `ℚ(√3)` admits an isomorphism from `ℚ(i, √3)`
over `ℚ(√3)`. -/
theorem nonempty_algEquiv_candidateGenusField_three_narrowHilbertClassField :
    Nonempty (candidateGenusField prime_three.squarefree
      ≃ₐ[candidateGenusFieldBase prime_three.squarefree]
      narrowHilbertClassField (candidateGenusFieldBase prime_three.squarefree)) :=
  ⟨IntermediateField.algHomFieldRangeEquiv _
    ⟨_, fieldRange_candidateGenusField_three_eq_narrowHilbertClassField
      prime_three.squarefree IsSepClosed.lift⟩⟩

-- Simplify the index and the range before `ClassGroup.range_relNormToNarrow` changes the source
-- to narrow classes.

/-- Every ideal class of `ℚ(i, √3)` has trivial norm in the narrow class group of `ℚ(√3)`. -/
@[simp↓]
theorem range_relNormToNarrow_sqrt_three_eq_bot :
    (ClassGroup.relNormToNarrow (candidateGenusFieldBase prime_three.squarefree)
      (L := candidateGenusField prime_three.squarefree)).range = ⊥ := by
  obtain ⟨e⟩ := nonempty_algEquiv_candidateGenusField_three_narrowHilbertClassField
  rw [ClassGroup.range_relNormToNarrow, e.range_narrowClassGroup_relNorm_eq_bot]

/-- The norm from `ℚ(i, √3)` has index two on narrow classes of `ℚ(√3)`. -/
@[simp↓]
theorem index_range_relNormToNarrow_sqrt_three :
    (ClassGroup.relNormToNarrow (candidateGenusFieldBase prime_three.squarefree)
      (L := candidateGenusField prime_three.squarefree)).range.index = 2 := by
  rw [range_relNormToNarrow_sqrt_three_eq_bot, Subgroup.index_bot,
    ← finrank_narrowHilbertClassField, finrank_narrowHilbertClassField_sqrt_three]

-- Simplify the kernel before `simp` rewrites the Artin equivalence's `toMonoidHom` coercion.
/-- For every `ℚ(√3)`-embedding of `ℚ(i, √3)` into the narrow Hilbert class field of `ℚ(√3)`,
the quadratic character of the restricted narrow Artin symbol has trivial kernel. -/
@[simp↓]
theorem _root_.AlgHom.ker_quadraticCharacter_narrowHilbertClassArtinEquiv_sqrt_three_eq_bot
    (j : candidateGenusField prime_three.squarefree
      →ₐ[candidateGenusFieldBase prime_three.squarefree]
      narrowHilbertClassField (candidateGenusFieldBase prime_three.squarefree)) :
    ((Algebra.IsQuadraticExtension.quadraticCharacter
      (candidateGenusFieldBase prime_three.squarefree)
      (candidateGenusField prime_three.squarefree)).comp (j.restrictNormalHom.comp
        (narrowHilbertClassArtinEquiv
          (candidateGenusFieldBase prime_three.squarefree)).toMonoidHom)).ker = ⊥ := by
  rw [← j.range_relNormToNarrow_eq_ker_quadraticCharacter, range_relNormToNarrow_sqrt_three_eq_bot]

end TauCeti.ClassFieldTheory
