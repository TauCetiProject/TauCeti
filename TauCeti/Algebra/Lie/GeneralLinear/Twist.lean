/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CharacterTwist
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.YoungWedge
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The trace twist of a `gl n`-module, and every dominant weight as a highest weight

Dominance for `gl n` constrains only the consecutive *differences* of a weight
(`TauCeti.IsGlDominantIntegral`), so the dominant weights are the antitone tuples of natural
numbers translated along the central direction `μ ↦ μ + c · (1, …, 1)`, with `c` a free scalar.
`TauCeti.exists_isGlHighestWeightVector_natCast` realizes the natural-number weights as highest
weights inside exterior powers; this file supplies the central direction and, with it, **every**
dominant weight.

## The twist

The trace is a Lie character of `gl n`, `TauCeti.traceLieCharacter`: it is linear and kills every
commutator. So for a scalar `c` and a `gl n`-module `M` the formula

`⁅A, m⁆' = ⁅A, m⁆ + c · tr(A) · m`

is again a `gl n`-module structure on the underlying `R`-module of `M`. It is the twist
`TauCeti.LieCharacterTwist (c • traceLieCharacter R n) M` of `M` by the character `c · tr`. The same
twist for a representation in an associative algebra is `TauCeti.glTraceTwistHom`, in
`TauCeti/Algebra/Lie/GeneralLinear/Basic.lean`.

Since `tr(Eᵢᵢ) = 1` and `tr(Eᵢⱼ) = 0` for `i ≠ j`, twisting shifts the weight of a highest weight
vector by `c` in every coordinate and changes nothing else
(`TauCeti.isGlHighestWeightVector_toTwist`). No invertibility of the size of the matrices is
needed: the shift is read off the diagonal matrix units, not off the identity matrix.

## Every dominant weight is a highest weight

A dominant weight `μ : Fin N → R` is `a + c` for an antitone `a : Fin N → ℕ` and a scalar `c`, by
`TauCeti.IsGlDominantIntegral.exists_antitone_natCast_add_const` in
`TauCeti/Algebra/Lie/GeneralLinear/HighestWeight.lean`. Twisting the exterior-power realization of
`a` by `c` then realizes `μ`, which is
`TauCeti.exists_isGlHighestWeightVector_of_isGlDominantIntegral`. The realizing module
`TauCeti.glTraceTwistedYoungWedge` is finite over `R`, hence finite-dimensional over a field.

## Main definitions

* `TauCeti.glTraceTwistedYoungWedge`: the trace twist by `c` of the exterior power in which
  `TauCeti.exists_isGlHighestWeightVector_natCast` realizes a tuple `a` of natural numbers; for an
  antitone `a` it carries a highest weight vector of the dominant weight `a + c · (1, …, 1)`.
* `TauCeti.glTraceTwistedYoungWedge.linearEquiv`: the underlying `R`-module of that carrier is the
  exterior power it twists.

## Main results

* `TauCeti.isGlHighestWeightVector_toTwist_iff` and its introduction half
  `TauCeti.isGlHighestWeightVector_toTwist`: twisting by `c` shifts the weight of a highest weight
  vector by `c` in every coordinate, and nothing else;
  `TauCeti.glTraceTwistedYoungWedge.isGlHighestWeightVector_linearEquiv_symm` is that introduction
  rule for the named carrier.
* `TauCeti.exists_isGlHighestWeightVector_of_isGlDominantIntegral`: **every dominant weight of
  `gl N` is the highest weight of a highest weight vector in a module finite over `R`.**

## Implementation notes

Twisting by the trace loses no generality. A Lie character of `gl ι` in the sense of
`LieAlgebra.LieCharacter` vanishes on the derived ideal
(`LieAlgebra.lieCharacter_apply_of_mem_derived`), which is the trace-zero ideal
(`TauCeti.derivedSeries_one_eq_slIdeal`); since a matrix differs from a multiple of a single
diagonal matrix unit by a trace-zero matrix, every character of `gl ι` is `c · tr` for a nonempty
`ι`. So the scalar `c` is a coordinate on the characters, and the twist below is the twist by an
arbitrary one.

## Use in the classification

In the highest weight classification of the finite-dimensional irreducible `gl n`-modules, the
entries of a dominant weight are free scalars and only their differences are constrained. The
existence input for the weights with natural number entries is
`TauCeti.exists_isGlHighestWeightVector_natCast`; this file supplies the remaining central
direction, so that the existence half of the classification reaches every dominant weight.
Cutting the realizing module down to an irreducible one is not done here; that is
`TauCeti.glIrreducible` in `TauCeti/Algebra/Lie/GeneralLinear/Carrier.lean`.

## References

* W. Fulton, J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991), §15.5,
  where the rational representations of `GL n` are the determinant twists of the polynomial ones.
-/

public section

namespace TauCeti

open Matrix Module LieCharacterTwist

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

universe u v

/-! ### Twisting a highest weight vector -/

section HighestWeight

variable {R : Type u} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {c : R}
variable {M : Type v} [AddCommGroup M] [Module R M] [LieRingModule (Matrix ι ι R) M]
  [LieModule R (Matrix ι ι R) M] {mu : ι → R} {v : M}

/-- **Twisting shifts a highest weight by the twisting scalar, and does nothing else.** The diagonal
matrix unit `Eᵢᵢ` has trace `1` and the raising matrix units have trace `0`, so the twisted bracket
adds `c` to every coordinate of the weight and still annihilates the vector along the raising
directions; conversely a highest weight vector of the twist that comes from `M` has a weight of that
shape, with `c` subtracted back off. This is how a twisted highest weight hypothesis is eliminated,
without unfolding the bracket. -/
theorem isGlHighestWeightVector_toTwist_iff :
    IsGlHighestWeightVector (fun i => mu i + c) (toTwist (c • traceLieCharacter R ι) v) ↔
      IsGlHighestWeightVector mu v := by
  constructor
  · intro hv
    refine isGlHighestWeightVector_iff.mpr ⟨?_, fun i => ?_, fun i j hij => ?_⟩
    · exact fun h => hv.ne_zero (ofTwist_injective (by simpa using h))
    · simpa [Matrix.trace_single_eq_same, add_smul] using
        congrArg ofTwist (hv.lie_single_self_eq_smul i)
    · simpa [Matrix.trace_single_eq_of_ne _ _ _ hij.ne] using
        congrArg ofTwist (hv.lie_single_eq_zero hij)
  · intro hv
    refine isGlHighestWeightVector_iff.mpr ⟨?_, fun i => ?_, fun i j hij => ?_⟩
    · exact fun h => hv.ne_zero (by simpa using congrArg ofTwist h)
    · exact ofTwist_injective <| by
        simp [hv.lie_single_self_eq_smul, Matrix.trace_single_eq_same, add_smul]
    · exact ofTwist_injective <| by
        simp [hv.lie_single_eq_zero hij, Matrix.trace_single_eq_of_ne _ _ _ hij.ne]

/-- **Twisting shifts a highest weight by the twisting scalar**, the introduction half of
`TauCeti.isGlHighestWeightVector_toTwist_iff`. -/
theorem isGlHighestWeightVector_toTwist (hv : IsGlHighestWeightVector mu v) :
    IsGlHighestWeightVector (fun i => mu i + c) (toTwist (c • traceLieCharacter R ι) v) :=
  isGlHighestWeightVector_toTwist_iff.mpr hv

end HighestWeight

/-! ### Every dominant weight is a highest weight -/

section Dominant

variable {R : Type u} [CommRing R] [CharZero R] {N : ℕ} {mu : Fin N → R}

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (R) in
/-- **The trace twist by `c` of the exterior power realizing a tuple `a` of natural numbers**: the
exterior power in which `TauCeti.exists_isGlHighestWeightVector_natCast` realizes `a`, twisted by
`c`. For an antitone `a` it carries a highest weight vector of the dominant weight
`a + c · (1, …, 1)`, which is `TauCeti.exists_isGlHighestWeightVector_of_isGlDominantIntegral`; for
an unrestricted `a` it is just the twisted exterior power.

As with `TauCeti.VermaModule`, the carrier is a definition with its module structures declared one
by one, so that statements about it are made against this name rather than against the exterior
power it is built from. The irreducible module of a dominant weight, cut out of such a carrier as a
subquotient, is named separately, as `TauCeti.glIrreducible`.
`TauCeti.glTraceTwistedYoungWedge.linearEquiv` is the identification of the underlying `R`-modules
and `TauCeti.glTraceTwistedYoungWedge.isGlHighestWeightVector_linearEquiv_symm` populates it. It is
finite over `R`, hence finite-dimensional over a field. -/
-- `@[expose]` is mandated by the compiler for a type synonym carrying instances under the module
-- system ("locally inferred compilation type differs from type that would be inferred in other
-- modules ... may need to be `@[expose]`d"); removing it fails the build. Consumers should still
-- go through `linearEquiv` rather than through the body.
@[expose]
def glTraceTwistedYoungWedge (a : ι → ℕ) (c : R) : Type _ :=
  LieCharacterTwist (c • traceLieCharacter R ι) (⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R))

instance (a : ι → ℕ) (c : R) : AddCommGroup (glTraceTwistedYoungWedge R a c) :=
  inferInstanceAs (AddCommGroup
    (LieCharacterTwist (c • traceLieCharacter R ι) (⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R))))

instance (a : ι → ℕ) (c : R) : Module R (glTraceTwistedYoungWedge R a c) :=
  inferInstanceAs (Module R
    (LieCharacterTwist (c • traceLieCharacter R ι) (⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R))))

noncomputable instance (a : ι → ℕ) (c : R) :
    LieRingModule (Matrix ι ι R) (glTraceTwistedYoungWedge R a c) :=
  inferInstanceAs (LieRingModule (Matrix ι ι R)
    (LieCharacterTwist (c • traceLieCharacter R ι) (⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R))))

instance (a : ι → ℕ) (c : R) : LieModule R (Matrix ι ι R) (glTraceTwistedYoungWedge R a c) :=
  inferInstanceAs (LieModule R (Matrix ι ι R)
    (LieCharacterTwist (c • traceLieCharacter R ι) (⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R))))

instance (a : ι → ℕ) (c : R) : Module.Finite R (glTraceTwistedYoungWedge R a c) :=
  inferInstanceAs (Module.Finite R
    (LieCharacterTwist (c • traceLieCharacter R ι) (⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R))))

namespace glTraceTwistedYoungWedge

variable (R) in
/-- **A trace-twisted Young wedge has the exterior power as its underlying `R`-module.** Every
statement about the carrier is made against this equivalence, so that the definition is not
unfolded. -/
def linearEquiv (a : ι → ℕ) (c : R) :
    glTraceTwistedYoungWedge R a c ≃ₗ[R] ⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R) :=
  LieCharacterTwist.linearEquiv (c • traceLieCharacter R ι) _

omit [CharZero R] in
/-- **A highest weight vector of the exterior power gives one of the trace-twisted Young wedge**, of
the weight shifted by `c` in every coordinate. This is the introduction rule for the carrier; the
matching elimination rule is `TauCeti.isGlHighestWeightVector_toTwist_iff`. -/
theorem isGlHighestWeightVector_linearEquiv_symm {a : ι → ℕ} {c : R} {nu : ι → R}
    {w : ⋀[R]^(∑ i, a i) (ι × Fin (∑ i, a i) → R)} (hw : IsGlHighestWeightVector nu w) :
    IsGlHighestWeightVector (fun i => nu i + c) ((linearEquiv R a c).symm w) := by
  have h := isGlHighestWeightVector_toTwist (c := c) hw
  rw [← LieCharacterTwist.linearEquiv_symm_apply] at h
  -- The carrier and its `linearEquiv` are those of the twist by definition.
  exact h

end glTraceTwistedYoungWedge

omit [CharZero R] in
/-- **An antitone tuple translated along the central direction is a highest weight**, realized in
the corresponding trace-twisted Young wedge. -/
theorem exists_isGlHighestWeightVector_glTraceTwistedYoungWedge [Nontrivial R] {a : ι → ℕ} {c : R}
    {nu : ι → R} (ha : Antitone a) (hnu : nu = fun i => (a i : R) + c) :
    ∃ v : glTraceTwistedYoungWedge R a c, IsGlHighestWeightVector nu v := by
  subst hnu
  obtain ⟨w, hw⟩ := exists_isGlHighestWeightVector_natCast (R := R) (ι := ι) ha
  exact ⟨_, glTraceTwistedYoungWedge.isGlHighestWeightVector_linearEquiv_symm hw⟩

/-- **Every dominant weight of `gl N` is a highest weight**, in a module finite over `R`: write the
weight as an antitone tuple of natural numbers translated along the central direction
(`TauCeti.IsGlDominantIntegral.exists_antitone_natCast_add_const`), realize the tuple in an exterior
power, and twist by the translation. -/
theorem exists_isGlHighestWeightVector_of_isGlDominantIntegral (hmu : IsGlDominantIntegral mu) :
    ∃ (a : Fin N → ℕ) (c : R), Antitone a ∧ mu = (fun i => (a i : R) + c) ∧
      ∃ v : glTraceTwistedYoungWedge R a c, IsGlHighestWeightVector mu v := by
  obtain ⟨a, c, ha, hac⟩ := hmu.exists_antitone_natCast_add_const
  exact ⟨a, c, ha, hac, exists_isGlHighestWeightVector_glTraceTwistedYoungWedge ha hac⟩

end Dominant

end TauCeti
