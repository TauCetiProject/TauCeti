/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.CharacterModule.Basic
public import TauCeti.RepresentationTheory.Matrix.Reduction
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.CharacterModule.Length
import TauCeti.Algebra.Module.CharacterModule.Torsion
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.DiscreteValuationRing.MatlisDual
import TauCeti.RingTheory.Length.Kernel

/-!
# The congruence term of a matrix representation and its conjugate dual

Let `ρ : G →* Mₙ(O)` be a representation of a group `G` on `Oⁿ`, `χ : G →* Oˣ` a character and
`c : G →* G` an endomorphism, written `g ↦ g^c`. For `a ∈ O` let `W_a = (O ⧸ a)ⁿ` with `G` acting
through `ρ` (`MonoidHom.reductionRepresentation ρ a`, in
`TauCeti/RepresentationTheory/Matrix/Reduction.lean`), and `W_a^{*c}` its character module
`Hom_ℤ(W_a, ℚ/ℤ)` on which `g` acts by `y ↦ χ(g^c) · y ∘ ρ((g^c)⁻¹)`
(`MonoidHom.conjDualRepresentation ρ χ c a`). The *congruence term* of `ρ`
(`MonoidHom.congruenceTerm ρ χ c`) is the supremum over `a ≠ 0` of the lengths of the modules
`Hom_G(W_a, W_a^{*c})` of intertwining maps. For a CM field `E`, `G = G_E`, `c` complex
conjugation and `χ` the `ℓ`-adic cyclotomic character, it is the global term of `ρ` in the
definition of Selmer data.

If some `g` acts on `Oⁿ` by a scalar `α` and `(g^c)⁻¹` by a scalar `α'`, then
`Δ = α - χ(g^c) α'` kills every intertwining map, and when the matrices `ρ g` span `Mₙ(O)` an
intertwining map is determined by its value at one basis vector. Over a discrete valuation ring
with finite residue field this bounds the congruence term by `n · v(Δ)`
(`TauCeti.congruenceTerm_le`): the value lies in the `Δ`-torsion of `W_a^*`, which has the
length of the `Δ`-torsion of `W_a` (`TauCeti.length_characterModule`), at most `n · v(Δ)`
(`IsDiscreteValuationRing.length_torsionBy_pi_quotient_span_singleton_le`).

## Main definitions

* `MonoidHom.conjDualRepresentation ρ χ c a`: the character module `Hom_ℤ(W_a, ℚ/ℤ)` of
  `W_a = (O ⧸ a)ⁿ`, on which `g` acts by `y ↦ χ(g^c) · y ∘ ρ((g^c)⁻¹)`.
* `MonoidHom.congruenceTerm ρ χ c`: the supremum of the lengths of the intertwining maps.

## Main results

* `TauCeti.length_le_congruenceTerm`, `TauCeti.congruenceTerm_le_iff`: the congruence term is the
  least bound for the lengths.
* `TauCeti.smul_apply_eq_zero_of_eq_smul_one`: `Δ` kills every intertwining map.
* `TauCeti.congruenceTerm_le`: the bound `n · v(Δ)` over a discrete valuation ring.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/SelmerData.lean`: `New.Selmer.conjDualHom`,
`New.Selmer.congruenceTerm`, `New.Selmer.smul_apply_eq_zero_of_mem_conjDualHom` and
`New.Selmer.congruenceTerm_le`. There `G` is the absolute Galois group of a CM field, `c` is
complex conjugation, `χ` the cyclotomic character and `O` a ring of `ℓ`-adic integers; here they
are any group, endomorphism, character and discrete valuation ring with finite residue field, the
equivariant maps are Mathlib's intertwining maps, and `n` may be empty.
-/

public section

noncomputable section

open Matrix.Module Module Submodule IsDiscreteValuationRing

variable {G O n : Type*} [Group G] [CommRing O] [Fintype n] [DecidableEq n]

namespace MonoidHom

variable (ρ : G →* Matrix n n O) (χ : G →* Oˣ) (c : G →* G)

/-- The conjugate dual `W^{*c}` of `W = (O ⧸ a)ⁿ`, twisted by `χ`: the character module of `W`, on
which `g` acts by `y ↦ χ(g^c) · y ∘ ρ((g^c)⁻¹)`, where `g^c = c g`. -/
def conjDualRepresentation (a : O) :
    Representation O G (CharacterModule (n → O ⧸ Ideal.span {a})) :=
  (Representation.charTwist χ (reductionRepresentation ρ a).characterDual).comp c

/-- In `conjDualRepresentation ρ χ c a`, `g` sends `y` to `m ↦ y (ρ((g^c)⁻¹) • χ(g^c) • m)`. -/
@[simp]
theorem conjDualRepresentation_apply_apply (a : O) (g : G)
    (y : CharacterModule (n → O ⧸ Ideal.span {a})) (m : n → O ⧸ Ideal.span {a}) :
    conjDualRepresentation ρ χ c a g y m = y (ρ (c g)⁻¹ • (χ (c g) : O) • m) := by
  rw [conjDualRepresentation, MonoidHom.comp_apply, Representation.charTwist_apply,
    LinearMap.smul_apply, CharacterModule.smul_apply,
    Representation.characterDual_apply_apply, reductionRepresentation_apply]

/-- **The congruence term** of `ρ`: the supremum over `a ≠ 0` of the lengths of the modules
`Hom_G(W_a, W_a^{*c})` of intertwining maps from `W_a = (O ⧸ a)ⁿ` to its conjugate dual. -/
def congruenceTerm : ℕ∞ :=
  ⨆ (a : O) (_ : a ≠ 0), Module.length O (Representation.IntertwiningMap
    (reductionRepresentation ρ a) (conjDualRepresentation ρ χ c a))

end MonoidHom

namespace TauCeti

variable {ρ : G →* Matrix n n O} {χ : G →* Oˣ} {c : G →* G}

/-- For `a ≠ 0` the length of `Hom_G(W_a, W_a^{*c})` is at most the congruence term. -/
theorem length_le_congruenceTerm {a : O} (ha : a ≠ 0) :
    Module.length O (Representation.IntertwiningMap
      (ρ.reductionRepresentation a) (ρ.conjDualRepresentation χ c a)) ≤ ρ.congruenceTerm χ c :=
  le_iSup₂ (f := fun a (_ : a ≠ 0) ↦ Module.length O (Representation.IntertwiningMap
    (ρ.reductionRepresentation a) (ρ.conjDualRepresentation χ c a))) a ha

/-- The congruence term is at most `b` exactly when every length of `Hom_G(W_a, W_a^{*c})`,
`a ≠ 0`, is. -/
theorem congruenceTerm_le_iff {b : ℕ∞} :
    ρ.congruenceTerm χ c ≤ b ↔ ∀ a : O, a ≠ 0 → Module.length O (Representation.IntertwiningMap
      (ρ.reductionRepresentation a) (ρ.conjDualRepresentation χ c a)) ≤ b :=
  iSup₂_le_iff

variable {a : O}

/-- If `g` acts by the scalar `α` and `(g^c)⁻¹` by the scalar `α'`, then `α - χ(g^c) α'` kills the
values of every intertwining map from `W_a` to `W_a^{*c}`. -/
theorem smul_apply_eq_zero_of_eq_smul_one {g : G} {α α' : O} (hα : ρ g = α • 1)
    (hα' : ρ (c g)⁻¹ = α' • 1)
    (η : Representation.IntertwiningMap (ρ.reductionRepresentation a)
      (ρ.conjDualRepresentation χ c a)) (w : n → O ⧸ Ideal.span {a}) :
    (α - (χ (c g) : O) * α') • η w = 0 := by
  have hw : η (α • w) = (χ (c g) : O) • α' • η w := by
    have h := Representation.IntertwiningMap.isIntertwining _ _ η g w
    rw [MonoidHom.reductionRepresentation_apply, hα, smul_one_smul] at h
    rw [h]
    ext m
    simp [hα']
  rw [map_smul] at hw
  rw [sub_smul, hw, mul_smul, sub_self]

variable [IsDomain O] [IsDiscreteValuationRing O]

variable [Finite (IsLocalRing.ResidueField O)]

/-- **A bound for the congruence term by an element that acts by scalars.** Over a discrete
valuation ring with finite residue field, if the matrices `ρ g` span `Mₙ(O)`, `g` acts by the
scalar `α` and `(g^c)⁻¹` by `α'`, then the congruence term is at most `n · v(α - χ(g^c) α')`. -/
theorem congruenceTerm_le (hρ : span O (Set.range ρ) = ⊤) {g : G} {α α' : O}
    (hα : ρ g = α • 1) (hα' : ρ (c g)⁻¹ = α' • 1) :
    ρ.congruenceTerm χ c ≤ Fintype.card n * addVal O (α - (χ (c g) : O) * α') := by
  refine congruenceTerm_le_iff.2 fun a ha ↦ ?_
  obtain hn | ⟨⟨i⟩⟩ := isEmpty_or_nonempty n
  · -- For `n` empty, `W_a = 0` and every intertwining map vanishes.
    refine (Module.length_eq_zero_iff.2 ⟨fun η η' ↦ ?_⟩).trans_le zero_le
    exact Representation.IntertwiningMap.ext (Subsingleton.elim _ _)
  set Δ : O := α - (χ (c g) : O) * α'
  set W := n → O ⧸ Ideal.span {a}
  -- `W` is finite, since `O` has finite quotients by nonzero ideals.
  have : Finite (O ⧸ Ideal.span {a}) := Ring.HasFiniteQuotients.finiteQuotient (by simpa using ha)
  have : IsArtinian O W := isArtinian_of_finite
  have : IsNoetherian O W := isNoetherian_of_finite O W
  -- Evaluation at `e_i` embeds the intertwining maps in the `Δ`-torsion of `W^*`.
  let ev : Representation.IntertwiningMap (ρ.reductionRepresentation a)
      (ρ.conjDualRepresentation χ c a) →ₗ[O] torsionBy O (CharacterModule W) Δ :=
    ((Representation.IntertwiningMap.toLinearMapl _ _).flip (Pi.single i 1)).codRestrict _
      fun η ↦ (mem_torsionBy_iff _ _).2 (smul_apply_eq_zero_of_eq_smul_one hα hα' η _)
  have hev : Function.Injective ev := by
    refine (injective_iff_map_eq_zero _).2 fun η hη ↦ ?_
    have hη' : η (Pi.single i 1) = 0 := by simpa [ev] using congrArg Subtype.val hη
    -- An intertwining map vanishing at `e_i` vanishes at its translates, which span `W`.
    have h : η.toLinearMap = 0 := LinearMap.ext_on_range
      (span_range_smul_single_eq_top hρ a i) fun g' ↦ by
        have := Representation.IntertwiningMap.isIntertwining _ _ η g' (Pi.single i 1)
        rw [hη', map_zero, MonoidHom.reductionRepresentation_apply] at this
        simpa using this
    exact Representation.IntertwiningMap.ext (by simpa using h)
  have : Finite (W ⧸ (Ideal.span {Δ} • ⊤ : Submodule O W)) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  calc _ ≤ Module.length O (torsionBy O (CharacterModule W) Δ) :=
        Module.length_le_of_injective ev hev
    _ = Module.length O (CharacterModule (W ⧸ (Ideal.span {Δ} • ⊤ : Submodule O W))) := by
        rw [← torsionBySet_span_singleton_eq]
        exact ((CharacterModule.quotientSMulTopDualEquiv W (Ideal.span {Δ})).length_eq).symm
    _ = Module.length O (QuotSMulTop Δ W) := by
        rw [length_characterModule, Submodule.ideal_span_singleton_smul]
    _ = Module.length O (torsionBy O W Δ) :=
        length_quotSMulTop_eq_length_torsionBy Δ Module.length_ne_top
    _ ≤ Fintype.card n * addVal O Δ := length_torsionBy_pi_quotient_span_singleton_le a Δ

end TauCeti
