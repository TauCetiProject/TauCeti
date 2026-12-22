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
import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.CharacterModule.Length
import TauCeti.Algebra.Module.CharacterModule.Torsion
import TauCeti.RingTheory.DiscreteValuationRing.MatlisDual
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Kernel

/-!
# The congruence term of a matrix representation and its conjugate dual

Let `ρ : G →* Mₙ(O)` be a representation of a group `G` on `Oⁿ`, `χ : G →* Oˣ` a character and
`c : G →* G` an endomorphism, written `g ↦ g^c`. For `a ∈ O` let `W_a = (O ⧸ a)ⁿ` with `G` acting
through `ρ` (`TauCeti.reductionRepresentation ρ a`), and `W_a^{*c}` its character module
`Hom_ℤ(W_a, ℚ/ℤ)` on which `g` acts by `y ↦ χ(g^c) · y ∘ ρ((g^c)⁻¹)`
(`TauCeti.conjDualRepresentation ρ χ c a`). The *congruence term* of `ρ`
(`TauCeti.congruenceTerm ρ χ c`) is the supremum over `a ≠ 0` of the lengths of the modules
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

* `TauCeti.reductionRepresentation ρ a`: the representation of `G` on `(O ⧸ a)ⁿ`.
* `TauCeti.conjDualRepresentation ρ χ c a`: its conjugate dual twisted by `χ`.
* `TauCeti.congruenceTerm ρ χ c`: the supremum of the lengths of the intertwining maps.

## Main results

* `TauCeti.length_le_congruenceTerm`, `TauCeti.congruenceTerm_le_iff`: the congruence term is the
  least bound for the lengths.
* `TauCeti.smul_apply_eq_zero_of_eq_smul_one`: `Δ` kills every intertwining map.
* `TauCeti.span_range_smul_single_eq_top`: the translates of a basis vector span `(O ⧸ a)ⁿ`.
* `TauCeti.congruenceTerm_le`: the bound `n · v(Δ)` over a discrete valuation ring.

## Provenance

Adapted from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/New/Congruences/Selmer/SelmerData.lean`: `New.Selmer.conjDualHom`,
`New.Selmer.congruenceTerm`, `New.Selmer.span_range_smul_single_eq_top`,
`New.Selmer.smul_apply_eq_zero_of_mem_conjDualHom` and `New.Selmer.congruenceTerm_le`. There `G`
is the absolute Galois group of a CM field, `c` is complex conjugation, `χ` the cyclotomic
character and `O` a ring of `ℓ`-adic integers; here they are any group, endomorphism, character
and discrete valuation ring with finite residue field, the equivariant maps are Mathlib's
intertwining maps, and `n` may be empty.
-/

public section

noncomputable section

open Matrix.Module Module Submodule IsDiscreteValuationRing

namespace TauCeti

variable {G O n : Type*} [Group G] [CommRing O] [Fintype n] [DecidableEq n]

variable (ρ : G →* Matrix n n O) (χ : G →* Oˣ) (c : G →* G)

/-- The representation of `G` on `(O ⧸ a)ⁿ` in which `g` acts by the matrix `ρ g`. -/
def reductionRepresentation (a : O) : Representation O G (n → O ⧸ Ideal.span {a}) :=
  (Algebra.lsmul O O (n → O ⧸ Ideal.span {a})).toMonoidHom.comp ρ

/-- In `reductionRepresentation ρ a`, `g` acts by the matrix `ρ g`. -/
@[simp]
theorem reductionRepresentation_apply (a : O) (g : G) (w : n → O ⧸ Ideal.span {a}) :
    reductionRepresentation ρ a g w = ρ g • w :=
  (rfl)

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

variable {ρ χ c} in
/-- For `a ≠ 0` the length of `Hom_G(W_a, W_a^{*c})` is at most the congruence term. -/
theorem length_le_congruenceTerm {a : O} (ha : a ≠ 0) :
    Module.length O (Representation.IntertwiningMap
      (reductionRepresentation ρ a) (conjDualRepresentation ρ χ c a)) ≤ congruenceTerm ρ χ c :=
  le_iSup₂ (f := fun a (_ : a ≠ 0) ↦ Module.length O (Representation.IntertwiningMap
    (reductionRepresentation ρ a) (conjDualRepresentation ρ χ c a))) a ha

variable {ρ χ c} in
/-- The congruence term is at most `b` exactly when every length of `Hom_G(W_a, W_a^{*c})`,
`a ≠ 0`, is. -/
theorem congruenceTerm_le_iff {b : ℕ∞} :
    congruenceTerm ρ χ c ≤ b ↔ ∀ a : O, a ≠ 0 → Module.length O (Representation.IntertwiningMap
      (reductionRepresentation ρ a) (conjDualRepresentation ρ χ c a)) ≤ b :=
  iSup₂_le_iff

variable {ρ χ c} {a : O}

/-- If `g` acts by the scalar `α` and `(g^c)⁻¹` by the scalar `α'`, then `α - χ(g^c) α'` kills the
values of every intertwining map from `W_a` to `W_a^{*c}`. -/
theorem smul_apply_eq_zero_of_eq_smul_one {g : G} {α α' : O} (hα : ρ g = α • 1)
    (hα' : ρ (c g)⁻¹ = α' • 1)
    (η : Representation.IntertwiningMap (reductionRepresentation ρ a)
      (conjDualRepresentation ρ χ c a)) (w : n → O ⧸ Ideal.span {a}) :
    (α - (χ (c g) : O) * α') • η w = 0 := by
  have hw : η (α • w) = (χ (c g) : O) • α' • η w := by
    have h := LinearMap.congr_fun (η.isIntertwining' g) w
    simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at h
    rw [reductionRepresentation_apply, hα, smul_one_smul] at h
    rw [h]
    ext m
    simp [hα']
  rw [map_smul] at hw
  rw [sub_smul, hw, mul_smul, sub_self]

/-- If the matrices `ρ g` span `Mₙ(O)`, the translates `ρ g • e_i` of a basis vector span
`(O ⧸ a)ⁿ`. -/
theorem span_range_smul_single_eq_top (hρ : span O (Set.range ρ) = ⊤) (a : O) (i : n) :
    span O (Set.range fun g : G ↦ ρ g • (Pi.single i 1 : n → O ⧸ Ideal.span {a})) = ⊤ := by
  let L : Matrix n n O →ₗ[O] (n → O ⧸ Ideal.span {a}) :=
    { toFun M := M • Pi.single i 1
      map_add' M M' := add_smul M M' _
      map_smul' r M := smul_assoc r M _ }
  have hrange : (Set.range fun g : G ↦ ρ g • (Pi.single i 1 : n → O ⧸ Ideal.span {a})) =
      L '' Set.range ρ := by
    rw [← Set.range_comp]
    simp [L, Function.comp_def]
  rw [hrange, ← Submodule.map_span, hρ, Submodule.map_top, LinearMap.range_eq_top]
  intro w
  choose w' hw' using fun j ↦ Ideal.Quotient.mk_surjective (I := Ideal.span {a}) (w j)
  refine ⟨Matrix.of fun j k ↦ if k = i then w' j else 0, funext fun j ↦ ?_⟩
  simp [L, Pi.single_apply, hw', Algebra.smul_def]

variable [IsDomain O] [IsDiscreteValuationRing O]

variable [Finite (IsLocalRing.ResidueField O)]

/-- **A bound for the congruence term by an element that acts by scalars.** Over a discrete
valuation ring with finite residue field, if the matrices `ρ g` span `Mₙ(O)`, `g` acts by the
scalar `α` and `(g^c)⁻¹` by `α'`, then the congruence term is at most `n · v(α - χ(g^c) α')`. -/
theorem congruenceTerm_le (hρ : span O (Set.range ρ) = ⊤) {g : G} {α α' : O}
    (hα : ρ g = α • 1) (hα' : ρ (c g)⁻¹ = α' • 1) :
    congruenceTerm ρ χ c ≤ Fintype.card n * addVal O (α - (χ (c g) : O) * α') := by
  refine congruenceTerm_le_iff.2 fun a ha ↦ ?_
  obtain hn | ⟨⟨i⟩⟩ := isEmpty_or_nonempty n
  · -- For `n` empty, `W_a = 0` and every intertwining map vanishes.
    refine (Module.length_eq_zero_iff.2 ⟨fun η η' ↦ ?_⟩).trans_le zero_le
    exact Representation.IntertwiningMap.ext
      (LinearMap.ext fun w ↦ by rw [Subsingleton.elim w 0, map_zero, map_zero])
  set Δ : O := α - (χ (c g) : O) * α'
  set W := n → O ⧸ Ideal.span {a}
  -- `W` is finite, since `O ⧸ a` has finite length and a finite residue field.
  have hfl : Module.length O (O ⧸ Ideal.span {a}) ≠ ⊤ :=
    Module.length_ne_top_iff.2 (isFiniteLength_quotient_span_singleton (A := O) ha)
  have : Finite (O ⧸ Ideal.span {a}) := Nat.finite_of_card_ne_zero (by
    rw [natCard_eq_pow_of_length_eq (ENat.natCast_toNat hfl).symm]
    exact pow_ne_zero _ Nat.card_pos.ne')
  have : IsArtinian O W := isArtinian_of_finite
  have : IsNoetherian O W := isNoetherian_of_finite O W
  -- Evaluation at `e_i` embeds the intertwining maps in the `Δ`-torsion of `W^*`.
  let ev : Representation.IntertwiningMap (reductionRepresentation ρ a)
      (conjDualRepresentation ρ χ c a) →ₗ[O] torsionBy O (CharacterModule W) Δ :=
    { toFun η := ⟨η (Pi.single i 1), (mem_torsionBy_iff _ _).2
        (smul_apply_eq_zero_of_eq_smul_one hα hα' η _)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev : Function.Injective ev := by
    refine (injective_iff_map_eq_zero _).2 fun η hη ↦ ?_
    have hη' : η (Pi.single i 1) = 0 := congrArg Subtype.val hη
    -- An intertwining map vanishing at `e_i` vanishes at its translates, which span `W`.
    have h : η.toLinearMap = 0 := LinearMap.ext_on_range
      (span_range_smul_single_eq_top hρ a i) fun h ↦ by
        have := LinearMap.congr_fun (η.isIntertwining' h) (Pi.single i 1)
        simp only [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at this
        rw [hη', map_zero, reductionRepresentation_apply] at this
        simpa using this
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun w ↦ ?_)
    simpa using LinearMap.congr_fun h w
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
