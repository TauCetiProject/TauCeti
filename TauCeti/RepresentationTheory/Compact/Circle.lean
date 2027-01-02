/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.Character.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Continuous.Transport
import TauCeti.RepresentationTheory.FDRep.Continuous
import TauCeti.Topology.Circle.AddCircle

/-!
# The circle group: Fourier monomials are its finite-dimensional irreducible representations

For a positive period — the standing hypothesis `[Fact (0 < T)]`, which is what Mathlib's
compactness instance and its Fourier analysis on `AddCircle T` both require — the circle
`AddCircle T` is a compact abelian group. This file builds its continuous representations on `ℂ`
from Mathlib's Fourier monomials, shows that they exhaust the *finite-dimensional* irreducible
continuous representations up to equivalence and are pairwise inequivalent, and checks that the
general compact-group theory, specialized to the circle, returns Mathlib's Fourier analysis on the
nose.

Concretely, `fourierRep T n` is the continuous representation of the circle on `ℂ` in which the
group element `x` acts by multiplication by `fourier n x`. It is one-dimensional, hence
irreducible, and unitary because `fourier n x` has modulus one; its character is `fourier n` again.
Under those identifications:

* the `L²` inner product of two of these characters, computed for the normalized Haar measure of
  `TauCeti/RepresentationTheory/Compact/Haar.lean`, is Mathlib's `AddCircle.orthonormal_fourier`;
* the general first orthogonality relation `character_orthonormal_self` and the general second
  orthogonality relation `character_orthonormal_distinct` return the diagonal and off-diagonal
  halves of that same statement.

The list `n ↦ fourierRep T n` is moreover complete among the *finite-dimensional* irreducibles. A
representation carried by `ℂ` acts by the scalar `π x 1`, which is a continuous additive character
of `AddCircle T` and therefore a Fourier monomial by `AddChar.exists_fourierAddChar_eq`, so it *is*
a `fourierRep`. A finite-dimensional irreducible one on an arbitrary carrier is only *equivalent*
to a `fourierRep`, its carrier being a line by the dimension count for an irreducible
representation of a commutative group over an algebraically closed field. The index `n` is uniquely
determined, so `ℤ` indexes the finite-dimensional irreducibles exactly once.

The last two are recorded as anonymous `example`s: they are consistency checks on the general
theory's normalization, not new API, and naming them would duplicate
`TauCeti.inner_characterLp_fourierRep`.

## Main definitions

* `TauCeti.fourierChar`: the `n`-th Fourier monomial as a linear character
  `Multiplicative (AddCircle T) →* ℂˣ` of the circle group.
* `TauCeti.fourierRep`: the `n`-th Fourier monomial as a one-dimensional continuous representation
  of the circle group.
* `TauCeti.cyclicRotation`: the rotation by `T / n`, a generator of the cyclic subgroup of order
  `n` of the circle group.

## Main statements

* `TauCeti.haarProb_eq_haarAddCircle`: the normalized Haar measure of the circle group is Mathlib's
  `AddCircle.haarAddCircle`.
* `TauCeti.measurePreserving_ofAdd_haarAddCircle`: `Multiplicative.ofAdd` carries
  `AddCircle.haarAddCircle` to that normalized Haar measure.
* `TauCeti.measurePreserving_toCircle_haarAddCircle`: `AddCircle.toCircle` carries
  `AddCircle.haarAddCircle` to the normalized Haar measure of the unit circle `Circle`.
* `TauCeti.isUnitary_fourierRep`, `TauCeti.isIrreducible_fourierRep`: each `fourierRep T n` is a
  unitary irreducible representation.
* `TauCeti.character_fourierRep`: the character of `fourierRep T n` is `fourier n`.
* `TauCeti.contIntertwiningMap_fourierRep_eq_zero_of_ne`: for `m ≠ n` there is no nonzero
  continuous intertwiner `fourierRep T n → fourierRep T m`, so the Fourier representations are
  pairwise inequivalent.
* `MonoidHom.exists_fourierChar_eq`, `ContRepresentation.exists_fourierRep_eq`: every continuous
  linear character of the circle group, and every continuous representation of it carried by `ℂ`,
  is a Fourier one.
* `TauCeti.nonempty_equiv_fourierRep_iff`: two Fourier representations are equivalent only if they
  are equal.
* `ContRepresentation.exists_nonempty_equiv_fourierRep`,
  `ContRepresentation.existsUnique_nonempty_equiv_fourierRep`: **the classification.** Every
  finite-dimensional irreducible continuous representation of the circle group is equivalent to
  `fourierRep T n` for a unique `n : ℤ`.
* `Representation.IsIrreducible.exists_character_eq_fourier`: the character of an irreducible
  finite-dimensional representation of the circle group with continuous matrix coefficients is a
  Fourier monomial.
* `Representation.exists_character_eq_sum_fourier`: the character of a finite-dimensional
  representation of the circle group with continuous matrix coefficients is a nonnegative integer
  combination of Fourier monomials.
* `TauCeti.orthonormal_characterLp_fourierRep`: the characters of the `fourierRep T n` are an
  orthonormal family in `L²` of the circle group for normalized Haar measure; this is
  `AddCircle.orthonormal_fourier` read through the general compact-group packaging.

## Implementation notes

`fourierRep T n` acts by the scalar `fourierChar T n`, so its underlying representation is
`Representation.ofLinearCharacter (fourierChar T n)`
(`TauCeti.toRepresentation_fourierRep`); irreducibility and the character are then the
corresponding facts about a linear character, not fresh one-dimensional computations.

`ContRepresentation` is stated for a multiplicative monoid, while `AddCircle T` is additive, so the
group here is `Multiplicative (AddCircle T)`. The measure-theoretic instances that makes that type
usable as a compact group with Haar measure are in
`TauCeti/MeasureTheory/Group/TypeTags.lean`; they are definitional, so
`haarProb_eq_haarAddCircle` is just the uniqueness of a Haar probability measure applied on the
multiplicative side. Because `Multiplicative (AddCircle T)` and `AddCircle T` are the same type
with the same topology and σ-algebra, an integral over one is literally an integral over the other,
which is what lets `inner_characterLp_fourierRep` end in Mathlib's orthonormality statement.

The two exhaustion statements are deliberately different in kind. On the carrier `ℂ` the Fourier
representation is recovered on the nose, as an equality of representations
(`ContRepresentation.exists_fourierRep_eq`); on an arbitrary carrier no equality is available, and
`ContRepresentation.exists_nonempty_equiv_fourierRep` produces a `ContRepresentation.Equiv`
instead. The passage between them is `ContinuousLinearEquiv.congr`, the transport of a
representation along a continuous linear equivalence of carriers. What is *not* done here is the
full Peter-Weyl identification of `peterWeylBasis` with `AddCircle.fourierBasis` under the indexing
equivalence `Σ π, Fin 1 × Fin 1 ≃ ℤ`.

The general compact-group character theory that is specialized here is in
`TauCeti/RepresentationTheory/Compact/Character/Basic.lean`. The mathematical development follows
Daniel Bump, *Lie Groups*, second edition, Chapter 2.

## Tags

circle group, Fourier series, character, Peter-Weyl
-/

public section

open MeasureTheory AddCircle
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

variable (T : ℝ)

/-- **The `n`-th Fourier monomial as a linear character of the circle group.** It is Mathlib's
`AddCircle.toCircle_addChar` precomposed with multiplication by `n`, read as a multiplicative
character valued in `ℂˣ`; `TauCeti.coe_fourierChar` identifies its value with `fourier n`. -/
noncomputable def fourierChar (n : ℤ) : Multiplicative (AddCircle T) →* ℂˣ :=
  Circle.toUnits.comp (toCircle_addChar.compAddMonoidHom (zsmulAddGroupHom n)).toMonoidHom

@[simp]
theorem coe_fourierChar (n : ℤ) (x : Multiplicative (AddCircle T)) :
    (fourierChar T n x : ℂ) = AddCircle.fourier n (Multiplicative.toAdd x) := (rfl)

/-- The Fourier character is continuous as a `ℂ`-valued function: that is the continuity of
`fourier n`. This is the hypothesis of `MonoidHom.exists_fourierChar_eq`. -/
theorem continuous_coe_fourierChar (n : ℤ) :
    Continuous fun x : Multiplicative (AddCircle T) => (fourierChar T n x : ℂ) := by
  simp only [coe_fourierChar]
  exact (AddCircle.fourier n).continuous.comp continuous_id

/-- **The `n`-th Fourier character of the circle group**, as a one-dimensional continuous
representation on `ℂ`: the group element `x` acts by multiplication by `fourier n x`. -/
noncomputable def fourierRep (n : ℤ) : ContRepresentation ℂ (Multiplicative (AddCircle T)) ℂ :=
  .ofMonoidHom
    { toFun := fun x => (fourierChar T n x : ℂ) • (1 : ℂ →L[ℂ] ℂ)
      map_one' := ContinuousLinearMap.ext fun z => by simp
      map_mul' := fun x y => ContinuousLinearMap.ext fun z => by
        simp [mul_assoc] }

@[simp]
theorem fourierRep_apply (n : ℤ) (x : Multiplicative (AddCircle T)) (z : ℂ) :
    fourierRep T n x z = AddCircle.fourier n (Multiplicative.toAdd x) * z := (rfl)

/-- **The Fourier representation is the one-dimensional representation of its linear character.**
Everything about it that only depends on the scalar action -- irreducibility, the character -- is
read off from `Representation.ofLinearCharacter` through this identification. -/
theorem toRepresentation_fourierRep (n : ℤ) :
    (fourierRep T n).toRepresentation = Representation.ofLinearCharacter (fourierChar T n) :=
  MonoidHom.ext fun x => LinearMap.ext fun z => by
    rw [Representation.ofLinearCharacter_apply, coe_fourierChar]
    exact fourierRep_apply T n x z

/-- The Fourier representation is continuous: its action operator depends on the group element
through the continuous map `fourier n`. -/
theorem continuous_fourierRep (n : ℤ) : Continuous (fourierRep T n) :=
  Continuous.congr (f := fun x : Multiplicative (AddCircle T) =>
      (AddCircle.fourier n (Multiplicative.toAdd x) : ℂ) • (1 : ℂ →L[ℂ] ℂ))
    (((AddCircle.fourier n).continuous.comp continuous_id).smul continuous_const)
    fun _ => ContinuousLinearMap.ext fun _ => by simp

/-- The Fourier representation is unitary: multiplication by a number of modulus one is an
isometry of `ℂ`. -/
theorem isUnitary_fourierRep (n : ℤ) : ContRepresentation.IsUnitary (fourierRep T n) := by
  rw [ContRepresentation.isUnitary_iff_norm_map]
  intro x z
  rw [fourierRep_apply, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

/-- The Fourier representation is irreducible, being the one-dimensional representation of a
linear character. -/
theorem isIrreducible_fourierRep (n : ℤ) :
    Representation.IsIrreducible (fourierRep T n).toRepresentation := by
  rw [toRepresentation_fourierRep]
  infer_instance

/-- **The character of the `n`-th Fourier representation is `fourier n`.** A one-dimensional
representation is its own character; this is `Representation.char_ofLinearCharacter` read through
`TauCeti.toRepresentation_fourierRep`. The equality is one of continuous maps, so it identifies the
character of `fourierRep T n` with Mathlib's Fourier monomial as an element of
`C(AddCircle T, ℂ)`, and every fact Mathlib proves about `fourier n` there — its continuity, its
values, its `L²` norm — transfers to the character. -/
-- Stated unapplied because `ContRepresentation.character_apply` is itself `@[simp]`, so
-- `simpNF` rejects the tag on the pointwise form; the unapplied left-hand side is a subterm of the
-- pointwise one and rewrites it too. `TauCeti.SU2.character_symPowerModel` is stated likewise.
@[simp]
theorem character_fourierRep (n : ℤ) :
    ContRepresentation.character (fourierRep T n) (continuous_fourierRep T n) = AddCircle.fourier
        n :=
  ContinuousMap.ext fun x => by
    have h : ContRepresentation.character (fourierRep T n) (continuous_fourierRep T n) x =
        (fourierRep T n).toRepresentation.character x :=
      congrFun (ContRepresentation.coe_character _ _) x
    rw [h, toRepresentation_fourierRep, Representation.char_ofLinearCharacter]
    -- `Multiplicative (AddCircle T)` is `AddCircle T`, so `fourier n (Multiplicative.toAdd x)`
    -- and `fourier n x` are the same term.
    exact coe_fourierChar T n x

/-- **The Fourier representations are pairwise inequivalent.** For `m ≠ n` every continuous
intertwiner `fourierRep T n → fourierRep T m` vanishes: such a map is multiplication by its value
`c` at `1`, and intertwining forces `fourier n x * c = fourier m x * c` for every `x`, so `c = 0`
by `TauCeti.fourier_injective`.

This is the hypothesis of the general second orthogonality relation
`ContRepresentation.character_orthonormal_distinct`. -/
theorem contIntertwiningMap_fourierRep_eq_zero_of_ne (hT : T ≠ 0) {m n : ℤ} (h : m ≠ n)
    (f : ContIntertwiningMap (fourierRep T n) (fourierRep T m)) :
    f.toContinuousLinearMap = 0 := by
  have hlin : ∀ c : ℂ, f.toContinuousLinearMap c = c * f.toContinuousLinearMap 1 := fun c => by
    simpa using f.toContinuousLinearMap.map_smul c (1 : ℂ)
  have hone : f.toContinuousLinearMap (1 : ℂ) = 0 := by
    by_contra hne
    refine (fun hc => h (fourier_injective (T := T) hT hc)) ?_
    ext x
    have hx := congrArg (fun g : ℂ →L[ℂ] ℂ => g 1)
      (f.isIntertwining' (Multiplicative.ofAdd x))
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, fourierRep_apply,
      mul_one] at hx
    refine (mul_right_cancel₀ hne ?_).symm
    calc AddCircle.fourier n x * f.toContinuousLinearMap 1
        = f.toContinuousLinearMap (AddCircle.fourier n x) := (hlin _).symm
      _ = AddCircle.fourier m x * f.toContinuousLinearMap 1 := hx
  refine ContinuousLinearMap.ext fun z => ?_
  simp [hlin z, hone]

/-- **Two Fourier representations are equivalent only if they are equal.** The Fourier
representations of the circle group are therefore indexed by `ℤ` without repetition. -/
@[simp]
theorem nonempty_equiv_fourierRep_iff (hT : T ≠ 0) {m n : ℤ} :
    Nonempty ((fourierRep T m).Equiv (fourierRep T n)) ↔ m = n := by
  -- For `m ≠ n` every intertwiner is zero by `contIntertwiningMap_fourierRep_eq_zero_of_ne`, but
  -- the underlying map of an equivalence is invertible, so it does not kill `1`.
  refine ⟨fun ⟨φ⟩ => by_contra fun hmn => ?_, fun h => h ▸ ⟨.refl _⟩⟩
  have h0 : φ.toContIntertwiningMap.toContinuousLinearMap = 0 :=
    contIntertwiningMap_fourierRep_eq_zero_of_ne T hT (Ne.symm hmn) φ.toContIntertwiningMap
  have h1 : φ (1 : ℂ) = 0 := by
    simpa using congrArg (fun L : ℂ →L[ℂ] ℂ => L (1 : ℂ)) h0
  have h2 : (0 : ℂ) = 1 := by simpa [h1] using φ.symm_apply_apply (1 : ℂ)
  exact one_ne_zero h2.symm

/-! ### The cyclic subgroups -/

/-- The rotation by `T / n` of the circle `ℝ ⧸ T ℤ`, in multiplicative notation: a generator of the
cyclic subgroup of order `n`. -/
noncomputable def cyclicRotation (n : ℕ) : Multiplicative (AddCircle T) :=
  .ofAdd ((T / n : ℝ) : AddCircle T)

/-- Unfolding formula for `TauCeti.cyclicRotation`. -/
theorem cyclicRotation_def (n : ℕ) :
    cyclicRotation T n = .ofAdd ((T / n : ℝ) : AddCircle T) :=
  (rfl)

/-- The `k`-th power of the rotation by `T / n` is the rotation by `T * (k / n)`. -/
theorem cyclicRotation_pow (n k : ℕ) :
    cyclicRotation T n ^ k = .ofAdd ((T * (k / n) : ℝ) : AddCircle T) := by
  rw [cyclicRotation, ← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_div_left_comm]

/-- The rotation by `T / n` has order dividing `n`. -/
@[simp]
theorem cyclicRotation_pow_self (n : ℕ) : cyclicRotation T n ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [cyclicRotation_pow, div_self (Nat.cast_ne_zero.2 hn), mul_one, AddCircle.coe_period,
      ofAdd_zero]

variable [hT : Fact (0 < T)]

/-- **Normalized Haar measure on the circle group is Mathlib's `AddCircle.haarAddCircle`.** Both
are Haar probability measures on a compact group, and there is only one such. -/
theorem haarProb_eq_haarAddCircle :
    haarProb (Multiplicative (AddCircle T)) = haarAddCircle :=
  (eq_haarProb_of_isMulLeftInvariant_of_isProbabilityMeasure
    (Multiplicative (AddCircle T)) haarAddCircle).symm

/-- `Multiplicative.ofAdd` carries Mathlib's Haar measure on `AddCircle T` to the normalized Haar
measure of the circle group, so it transports `L²` of the circle group to `L²(AddCircle T)`. -/
theorem measurePreserving_ofAdd_haarAddCircle :
    MeasurePreserving (Multiplicative.ofAdd : AddCircle T → Multiplicative (AddCircle T))
      haarAddCircle (haarProb (Multiplicative (AddCircle T))) := by
  rw [haarProb_eq_haarAddCircle]
  exact MeasurePreserving.id _

/-- The identification `AddCircle.toCircle` of `AddCircle T` with the unit circle carries Mathlib's
Haar probability measure on `AddCircle T` to the normalized Haar measure of the unit circle. -/
theorem measurePreserving_toCircle_haarAddCircle :
    MeasurePreserving (AddCircle.toCircle : AddCircle T → Circle) haarAddCircle
      (haarProb Circle) := by
  let e : Multiplicative (AddCircle T) →* Circle := AddCircle.toCircle_addChar.toMonoidHom
  have hcoe : ⇑e = AddCircle.toCircle ∘ Multiplicative.toAdd := by
    funext x
    simp only [e, AddChar.toMonoidHom_apply, AddCircle.toCircle_addChar, AddChar.coe_mk,
      Function.comp_apply]
  have hcont : Continuous e := by
    rw [hcoe]
    exact AddCircle.continuous_toCircle.comp continuous_toAdd
  have hsurj : Function.Surjective e := by
    rw [hcoe]
    exact (AddCircle.surjective_toCircle hT.out.ne').comp Multiplicative.toAdd.surjective
  have hcomp : ⇑e ∘ Multiplicative.ofAdd = (AddCircle.toCircle : AddCircle T → Circle) := by
    funext x
    rw [hcoe, Function.comp_apply, Function.comp_apply, toAdd_ofAdd]
  rw [← hcomp]
  exact (MonoidHom.measurePreserving hcont hsurj (by simp)).comp
    (measurePreserving_ofAdd_haarAddCircle T)

/-- **The `L²` inner product of two Fourier characters is Mathlib's Fourier orthonormality.** Both
sides are the Haar integral of `fourier n · conj (fourier m)`; the left is that integral written
for the general compact-group packaging of
`TauCeti/RepresentationTheory/Compact/Character/Basic.lean`, the right is
`AddCircle.orthonormal_fourier`. -/
theorem inner_characterLp_fourierRep (m n : ℤ) :
    ⟪ContRepresentation.characterLp (fourierRep T m) (continuous_fourierRep T m),
      ContRepresentation.characterLp (fourierRep T n) (continuous_fourierRep T n)⟫_ℂ =
      if m = n then 1 else 0 := by
  have key : ∫ x : AddCircle T, AddCircle.fourier n x * conj (AddCircle.fourier m x)
      ∂haarAddCircle =
      if m = n then 1 else 0 := by
    rw [← ContinuousMap.inner_toLp haarAddCircle (AddCircle.fourier m) (AddCircle.fourier n)]
    exact orthonormal_iff_ite.mp AddCircle.orthonormal_fourier m n
  rw [ContRepresentation.characterLp_def, ContRepresentation.characterLp_def,
    ContinuousMap.inner_toLp, haarProb_eq_haarAddCircle]
  simp only [character_fourierRep]
  exact key

/-- **The characters of the Fourier representations are orthonormal.** They form an orthonormal
family in `L²` of the circle group for normalized Haar measure: the general compact-group character
theory, specialized to the circle, is Mathlib's `AddCircle.orthonormal_fourier`. The identification
of `peterWeylBasis` with `AddCircle.fourierBasis` is not proved here. -/
theorem orthonormal_characterLp_fourierRep :
    Orthonormal ℂ fun n : ℤ =>
      ContRepresentation.characterLp (fourierRep T n) (continuous_fourierRep T n) :=
  orthonormal_iff_ite.mpr fun m n => inner_characterLp_fourierRep T m n

-- The general first orthogonality relation returns the diagonal half of `orthonormal_fourier`.
example (n : ℤ) :
    ‖ContRepresentation.characterLp (fourierRep T n) (continuous_fourierRep T n)‖ = 1 :=
  ContRepresentation.norm_characterLp_eq_one _ _ (isIrreducible_fourierRep T n)

-- The general second orthogonality relation returns the off-diagonal half.
example {m n : ℤ} (h : m ≠ n) :
    ⟪ContRepresentation.characterLp (fourierRep T m) (continuous_fourierRep T m),
      ContRepresentation.characterLp (fourierRep T n) (continuous_fourierRep T n)⟫_ℂ = 0 :=
  ContRepresentation.character_orthonormal_distinct _ _ _ _
    (contIntertwiningMap_fourierRep_eq_zero_of_ne T hT.out.ne' h)

end TauCeti

open TauCeti

variable {T : ℝ} [hT : Fact (0 < T)]

namespace MonoidHom

include hT in
/-- **Every continuous linear character of the circle group is a Fourier character.** This is
`AddChar.exists_fourierAddChar_eq`, the classification of the continuous additive characters of
`AddCircle T`, read for the `ℂˣ`-valued multiplicative characters that
`Representation.ofLinearCharacter` consumes. -/
theorem exists_fourierChar_eq (χ : Multiplicative (AddCircle T) →* ℂˣ)
    (hχ : Continuous fun x : Multiplicative (AddCircle T) => (χ x : ℂ)) :
    ∃ n : ℤ, fourierChar T n = χ := by
  obtain ⟨n, hn⟩ :=
    AddChar.exists_fourierAddChar_eq (AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp χ)) hχ
  exact ⟨n, MonoidHom.ext fun x =>
    Units.ext (by simpa using DFunLike.congr_fun hn (Multiplicative.toAdd x))⟩

end MonoidHom

namespace ContRepresentation

include hT in
/-- **Every continuous representation of the circle group carried by `ℂ` is a Fourier
representation.** With `TauCeti.contIntertwiningMap_fourierRep_eq_zero_of_ne` this says that
`n ↦ fourierRep T n` lists the continuous representations of the circle group on `ℂ` exactly once.
The quantifier is over representations whose carrier is literally `ℂ`, which is what makes the
conclusion an equality; `ContRepresentation.exists_nonempty_equiv_fourierRep` is the corresponding
statement for an arbitrary finite-dimensional carrier, where only an equivalence can be asked
for. -/
theorem exists_fourierRep_eq (π : ContRepresentation ℂ (Multiplicative (AddCircle T)) ℂ)
    (hπ : Continuous π) : ∃ n : ℤ, fourierRep T n = π := by
  have hsmul (x : Multiplicative (AddCircle T)) (z : ℂ) : π x z = z * π x 1 := by
    simpa using (π x).map_smul z (1 : ℂ)
  obtain ⟨n, hn⟩ := AddChar.exists_fourierAddChar_eq (T := T)
    { toFun := fun x : AddCircle T => π (Multiplicative.ofAdd x) 1
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        rw [ofAdd_add, map_mul]
        simpa [mul_comm] using hsmul (Multiplicative.ofAdd x) (π (Multiplicative.ofAdd y) 1) }
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp hπ)
  refine ⟨n, DFunLike.ext _ _ fun x => ContinuousLinearMap.ext fun z => ?_⟩
  rw [fourierRep_apply, hsmul x z, mul_comm]
  exact congrArg (z * ·) (by simpa using DFunLike.congr_fun hn (Multiplicative.toAdd x))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

include hT in
/-- **Every finite-dimensional irreducible continuous representation of the circle group is
equivalent to a Fourier representation.** Together with
`TauCeti.nonempty_equiv_fourierRep_iff` this says that `ℤ` indexes the finite-dimensional
irreducibles of the circle group exactly once.

The carrier is an arbitrary finite-dimensional complex normed space, so the conclusion is an
equivalence rather than the equality of `ContRepresentation.exists_fourierRep_eq`. -/
theorem exists_nonempty_equiv_fourierRep
    (π : ContRepresentation ℂ (Multiplicative (AddCircle T)) V)
    (hπ : Continuous π) (hirr : π.toRepresentation.IsIrreducible) :
    ∃ n : ℤ, Nonempty (π.Equiv (fourierRep T n)) := by
  -- The circle group is commutative and `ℂ` is algebraically closed, so the carrier is a line;
  -- transporting `π` onto `ℂ` along that identification reduces to `exists_fourierRep_eq`.
  have := hirr
  have h1 : Module.finrank ℂ V = 1 :=
    Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative π.toRepresentation
  obtain ⟨e⟩ : Nonempty (V ≃L[ℂ] ℂ) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [h1])
  obtain ⟨n, hn⟩ := exists_fourierRep_eq (ContinuousLinearEquiv.congr e π)
    (ContinuousLinearEquiv.continuous_congr e hπ)
  refine ⟨n, ⟨?_⟩⟩
  rw [hn]
  exact π.congrEquiv e

include hT in
/-- **The Fourier index of a finite-dimensional irreducible continuous representation of the circle
group is unique.** Existence is `ContRepresentation.exists_nonempty_equiv_fourierRep` and
uniqueness is `TauCeti.nonempty_equiv_fourierRep_iff`, so `ℤ` is a complete and irredundant index
of the finite-dimensional irreducibles. -/
theorem existsUnique_nonempty_equiv_fourierRep
    (π : ContRepresentation ℂ (Multiplicative (AddCircle T)) V)
    (hπ : Continuous π) (hirr : π.toRepresentation.IsIrreducible) :
    ∃! n : ℤ, Nonempty (π.Equiv (fourierRep T n)) := by
  obtain ⟨n, ⟨ψ⟩⟩ := exists_nonempty_equiv_fourierRep π hπ hirr
  exact ⟨n, ⟨ψ⟩, fun m hm => (nonempty_equiv_fourierRep_iff T hT.out.ne').mp ⟨hm.some.symm.trans ψ⟩⟩

end ContRepresentation

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

include hT in
/-- **An irreducible continuous representation of the circle group has a Fourier character.** For
a finite-dimensional irreducible representation of `Multiplicative (AddCircle T)` over `ℂ` with
continuous matrix coefficients, the character is `x ↦ fourier n x` for some `n : ℤ`.

This is the form of `ContRepresentation.exists_nonempty_equiv_fourierRep` for a carrier without a
chosen norm, with continuity expressed through the matrix coefficients. -/
theorem IsIrreducible.exists_character_eq_fourier
    (ρ : Representation ℂ (Multiplicative (AddCircle T)) V) [hρirr : ρ.IsIrreducible]
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g => f (ρ g v)) :
    ∃ n : ℤ, ∀ x, ρ.character x = AddCircle.fourier n x.toAdd := by
  -- The group is commutative and `ℂ` is algebraically closed, so `ρ` acts through a linear
  -- character `χ`; `χ` is a matrix coefficient, hence continuous, hence a Fourier character, and on
  -- the line carrying `ρ` the trace character is that scalar.
  have := hρirr.nontrivial
  obtain ⟨χ, hχ⟩ := hρirr.exists_linearCharacter_of_commute ρ fun g h => (Commute.all g h).map ρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  -- The scalar `χ x` is the matrix coefficient `f (ρ x v)`, hence continuous in `x`.
  have hcont : Continuous fun x => (χ x : ℂ) := by
    have h (x : Multiplicative (AddCircle T)) : (χ x : ℂ) = f (ρ x v) := by simp [hχ, hf]
    simpa only [h] using hρ f v
  obtain ⟨n, hn⟩ := MonoidHom.exists_fourierChar_eq χ hcont
  refine ⟨n, fun x => ?_⟩
  rw [← coe_fourierChar, hn]
  simp [character, hχ, IsIrreducible.finrank_eq_one_of_isMulCommutative ρ]

include hT in
/-- **The character of a continuous representation of the circle group is a sum of Fourier
monomials.** For a finite-dimensional representation of `Multiplicative (AddCircle T)` over `ℂ`
with continuous matrix coefficients there are multiplicities `m n : ℕ`, finitely many nonzero, with
`χ_ρ(x) = ∑ₙ m n • fourier n x`. -/
theorem exists_character_eq_sum_fourier (ρ : Representation ℂ (Multiplicative (AddCircle T)) V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g => f (ρ g v)) :
    ∃ m : ℤ →₀ ℕ, ∀ x, ρ.character x = m.sum fun n k => k * AddCircle.fourier n x.toAdd := by
  -- Strong induction on the dimension: split off an irreducible subrepresentation, whose character
  -- is a Fourier monomial, together with an invariant complement, which is again continuous.
  induction hd : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | _ d ih =>
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun x => by simp [character, Subsingleton.elim (ρ x) 0]⟩
  obtain ⟨σ, hσ⟩ := exists_isAtom ρ
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  obtain ⟨τ, hστ⟩ := exists_isCompl σ
  have := isIrreducible_toRepresentation_of_isAtom hσ
  obtain ⟨n, hn⟩ := IsIrreducible.exists_character_eq_fourier σ.toRepresentation
    (σ.continuous_dual_apply_toRepresentation hρ)
  have hlt : Module.finrank ℂ τ.toSubmodule < d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl
      (Subrepresentation.isCompl_toSubmodule.mpr hστ)
    have hpos : 0 < Module.finrank ℂ σ.toSubmodule := Nat.pos_of_ne_zero fun h =>
      hσ.1 (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h))
    omega
  obtain ⟨m, hm⟩ := ih _ hlt τ.toRepresentation (τ.continuous_dual_apply_toRepresentation hρ) rfl
  refine ⟨Finsupp.single n 1 + m, fun x => ?_⟩
  rw [← Subrepresentation.char_add_eq_of_isCompl hστ, Pi.add_apply, hn, hm,
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  simp

end Representation
