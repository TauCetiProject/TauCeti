/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Extension
public import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The symmetrisation of a Galois character of a CM field

Let `E` be a CM field inside a field `Ω`, and `c` a ring automorphism of `Ω` restricting to the
complex conjugation of `E`, for instance a complex conjugation of `Ω`. Conjugation
`g ↦ g^c = c g c⁻¹` is an automorphism of `Gal(Ω/E)` (`RingEquiv.algAutCongr`). For a character
`χ : Gal(Ω/E) →* C` with values in a commutative monoid, its *symmetrisation* is the character
`χ^{sym}(g) = χ(g) χ(g^c)`. It does not depend on the choice of `c`. When `Ω` is normal over `ℚ`,
the field `E_χ ⊂ Ω` fixed by the kernel of `χ^{sym}` is CM: for complex conjugations `c₁`, `c₂`
of `Ω`, the element `g = c₁ c₂` of `Gal(Ω/E)` satisfies `g g^{c₂} = 1`, so `χ^{sym}(g) = 1`.
If `χ` has open kernel, the degree `[E_χ : E]` is the order of the image of `χ^{sym}`; if
moreover `χ^p = 1` for a prime `p`, `χ^{sym} ≠ 1` and `C` has exactly `p` elements killed by `p`
(as `ℂˣ` has), then `[E_χ : E] = p`.

## Main definitions

* `TauCeti.NumberField.symmetrize hc χ`: the character `g ↦ χ(g) χ(g^c)`, with
  `TauCeti.NumberField.symmetrize_apply`, `TauCeti.NumberField.symmetrize_one` and
  `TauCeti.NumberField.symmetrize_mul`.

## Main results

* `TauCeti.NumberField.symmetrize_eq_symmetrize`: the symmetrisation does not depend on `c`.
* `TauCeti.NumberField.symmetrize_algAutCongr`: `χ^{sym}(g^c) = χ^{sym}(g)`.
* `TauCeti.NumberField.symmetrize_apply_eq_one_of_mul_eq_one`: `χ^{sym}` kills every `g` with
  `g g^c = 1`.
* `TauCeti.NumberField.isCMField_fixedField_ker_symmetrize`: the field fixed by the kernel of
  `χ^{sym}` is CM.
* `TauCeti.NumberField.isOpen_ker_symmetrize`: the kernel of `χ^{sym}` is open when that of `χ` is.
* `TauCeti.NumberField.finrank_fixedField_ker_symmetrize`: its fixed field has degree the order of
  the image of `χ^{sym}`, and `TauCeti.NumberField.finrank_fixedField_ker_symmetrize_eq_prime`:
  degree `p` when `χ^p = 1`, `χ^{sym} ≠ 1` and `C` has exactly `p` elements killed by `p`.

## Provenance

Adapted from `New.QZChar.symmetrize`, `New.QZChar.stepField`,
the instance `IsCMField (New.QZChar.stepField χ)` and `finrank_stepField` in
`grh/src/Lib/ClassField/Grunwald.lean` of https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), through
`src/Lib/ClassField/Grunwald.lean` of leanprover-community/riemann-hypothesis at `bc0e48a9c6`.
There the characters take values in `ℚ/ℤ`, `Ω` is a fixed algebraic closure of `ℚ` and `c` is a
chosen complex conjugation; here `C` is any commutative monoid (group, for the degree), `Ω` any
field (normal over `ℚ`, for the CM property) and `c` any ring automorphism restricting to the
complex conjugation of `E`.
-/

public section

open NumberField IntermediateField

namespace TauCeti.NumberField

section Symmetrize

variable {E Ω C : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] [Field Ω]
  [Algebra E Ω] {c : Ω ≃+* Ω}
  (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (IsCMField.complexConj E x))

section CommMonoid

variable [CommMonoid C]

/-- The **symmetrisation** `χ^{sym}(g) = χ(g) χ(g^c)` of a character `χ` of `Gal(Ω/E)`, for `E` a
CM field and `c` a ring automorphism of `Ω` restricting to the complex conjugation of `E`, where
`g^c = c g c⁻¹`. -/
noncomputable def symmetrize (χ : (Ω ≃ₐ[E] Ω) →* C) : (Ω ≃ₐ[E] Ω) →* C :=
  χ * χ.comp ((IsCMField.complexConj E).toRingEquiv.algAutCongr c hc).toMonoidHom

/-- The value of the symmetrisation at `g` is `χ(g) χ(g^c)`. -/
@[simp]
theorem symmetrize_apply (χ : (Ω ≃ₐ[E] Ω) →* C) (g : Ω ≃ₐ[E] Ω) :
    symmetrize hc χ g = χ g * χ ((IsCMField.complexConj E).toRingEquiv.algAutCongr c hc g) :=
  (rfl)

/-- The symmetrisation of the trivial character is trivial. -/
@[simp]
theorem symmetrize_one : symmetrize hc (1 : (Ω ≃ₐ[E] Ω) →* C) = 1 := by
  ext; simp

/-- The symmetrisation is multiplicative: `(χ ψ)^{sym} = χ^{sym} ψ^{sym}`. -/
@[simp]
theorem symmetrize_mul (χ ψ : (Ω ≃ₐ[E] Ω) →* C) :
    symmetrize hc (χ * ψ) = symmetrize hc χ * symmetrize hc ψ := by
  ext; simp [mul_mul_mul_comm]

/-- **The symmetrisation does not depend on the conjugation**: any two ring automorphisms `c`, `c'`
of `Ω` restricting to the complex conjugation of `E` give the same symmetrisation. -/
theorem symmetrize_eq_symmetrize {c' : Ω ≃+* Ω}
    (hc' : ∀ x, c' (algebraMap E Ω x) = algebraMap E Ω (IsCMField.complexConj E x))
    (χ : (Ω ≃ₐ[E] Ω) →* C) : symmetrize hc χ = symmetrize hc' χ := by
  ext g
  -- `c` and `c'` differ by `k = c ∘ c'⁻¹ ∈ Gal(Ω/E)`, and `g^c = k g^{c'} k⁻¹`.
  have hc's (e : E) : c'.symm (algebraMap E Ω e) = algebraMap E Ω (IsCMField.complexConj E e) :=
    c'.symm_apply_eq.mpr (by rw [hc', IsCMField.complexConj_apply_apply])
  let k : Ω ≃ₐ[E] Ω := AlgEquiv.ofCommutes (c'.symm.trans c) fun e ↦ by
    rw [RingEquiv.trans_apply, hc's, hc, IsCMField.complexConj_apply_apply]
  have hk : (IsCMField.complexConj E).toRingEquiv.algAutCongr c hc g =
      k * (IsCMField.complexConj E).toRingEquiv.algAutCongr c' hc' g * k⁻¹ :=
    AlgEquiv.ext fun x ↦ by simp [k]
  rw [symmetrize_apply, symmetrize_apply, hk, map_mul, map_mul, mul_right_comm (χ k), ← map_mul,
    mul_inv_cancel, map_one, one_mul]

/-- **The symmetrisation is invariant under conjugation**: `χ^{sym}(g^c) = χ^{sym}(g)`. -/
@[simp]
theorem symmetrize_algAutCongr (χ : (Ω ≃ₐ[E] Ω) →* C) (g : Ω ≃ₐ[E] Ω) :
    symmetrize hc χ ((IsCMField.complexConj E).toRingEquiv.algAutCongr c hc g) =
      symmetrize hc χ g := by
  -- Compute the left side with `c⁻¹`, which also restricts to the complex conjugation of `E`.
  have hcs (e : E) : c.symm (algebraMap E Ω e) = algebraMap E Ω (IsCMField.complexConj E e) :=
    c.symm_apply_eq.mpr (by rw [hc, IsCMField.complexConj_apply_apply])
  have hg : (IsCMField.complexConj E).toRingEquiv.algAutCongr c.symm hcs
      ((IsCMField.complexConj E).toRingEquiv.algAutCongr c hc g) = g :=
    AlgEquiv.ext fun x ↦ by simp
  conv_lhs => rw [symmetrize_eq_symmetrize hc hcs]
  rw [symmetrize_apply, symmetrize_apply, hg]
  exact mul_comm _ _

/-- **The symmetrisation kills the elements inverted by conjugation**: if `g g^c = 1`, then
`χ^{sym}(g) = 1`. -/
theorem symmetrize_apply_eq_one_of_mul_eq_one (χ : (Ω ≃ₐ[E] Ω) →* C) {g : Ω ≃ₐ[E] Ω}
    (hg : g * (IsCMField.complexConj E).toRingEquiv.algAutCongr c hc g = 1) :
    symmetrize hc χ g = 1 := by
  rw [symmetrize_apply, ← map_mul, hg, map_one]

/-- **The field cut out by a symmetrised character is CM.** Let `E` be a CM field in a normal
extension `Ω` of `ℚ`, `c` a ring automorphism of `Ω` restricting to the complex conjugation of `E`,
and `χ` a character of `Gal(Ω/E)`. Then the field fixed by the kernel of `χ^{sym}` is CM. -/
theorem isCMField_fixedField_ker_symmetrize [CharZero Ω] [Normal ℚ Ω] (χ : (Ω ≃ₐ[E] Ω) →* C) :
    IsCMField (fixedField (symmetrize hc χ).ker) := by
  refine isCMField_fixedField fun c₁ hc₁ c₂ hc₂ g hg ↦ ?_
  -- Compute with `c₂` in place of `c`: `g = c₁ c₂` and `g^{c₂} = c₂ c₁`, so `g g^{c₂} = 1`.
  have hc₂E : ∀ x, (c₂ : Ω ≃+* Ω) (algebraMap E Ω x) =
      algebraMap E Ω (IsCMField.complexConj E x) :=
    apply_eq_complexConj_of_isCMField hc₂ (algebraMap E Ω)
  rw [MonoidHom.mem_ker, symmetrize_eq_symmetrize hc hc₂E]
  refine symmetrize_apply_eq_one_of_mul_eq_one hc₂E χ (AlgEquiv.ext fun x ↦ ?_)
  simp [hg, apply_apply_of_mem_complexConjugations hc₁,
    apply_apply_of_mem_complexConjugations hc₂]

/-- **The kernel of a symmetrised character is open** when the kernel of the character is. -/
theorem isOpen_ker_symmetrize {χ : (Ω ≃ₐ[E] Ω) →* C} (hχ : IsOpen (χ.ker : Set (Ω ≃ₐ[E] Ω))) :
    IsOpen ((symmetrize hc χ).ker : Set (Ω ≃ₐ[E] Ω)) := by
  let σ := (IsCMField.complexConj E).toRingEquiv.algAutCongr c hc
  refine Subgroup.isOpen_mono (H₁ := χ.ker ⊓ χ.ker.comap σ.toMonoidHom) (fun g hg ↦ ?_)
    (hχ.inter (hχ.preimage (RingEquiv.continuous_algAutCongr _ c hc)))
  simp_all [MonoidHom.mem_ker, σ]

end CommMonoid

section CommGroup

variable [CommGroup C]

/-- **The degree of the field cut out by a symmetrised character** with open kernel, over `E`, is
the order of the image of the symmetrised character. -/
theorem finrank_fixedField_ker_symmetrize [IsGalois E Ω] {χ : (Ω ≃ₐ[E] Ω) →* C}
    (hχ : IsOpen (χ.ker : Set (Ω ≃ₐ[E] Ω))) :
    Module.finrank E (fixedField (symmetrize hc χ).ker) = Nat.card (symmetrize hc χ).range := by
  rw [finrank_fixedField_of_isOpen (isOpen_ker_symmetrize hc hχ), Subgroup.index_ker]

/-- **The field cut out by a symmetrised character of prime exponent has prime degree.** Let `p`
be a prime and `χ` a character of `Gal(Ω/E)` with open kernel and `χ^p = 1`, with values in a
commutative group `C` with exactly `p` elements killed by `p`, such as `ℂˣ`. If `χ^{sym} ≠ 1`, the
field fixed by the kernel of `χ^{sym}` has degree `p` over `E`. -/
theorem finrank_fixedField_ker_symmetrize_eq_prime [IsGalois E Ω] {p : ℕ} (hp : p.Prime)
    (hC : Nat.card (powMonoidHom p : C →* C).ker = p) {χ : (Ω ≃ₐ[E] Ω) →* C}
    (hχ : IsOpen (χ.ker : Set (Ω ≃ₐ[E] Ω))) (hχp : ∀ g, χ g ^ p = 1)
    (hsym : symmetrize hc χ ≠ 1) :
    Module.finrank E (fixedField (symmetrize hc χ).ker) = p := by
  rw [finrank_fixedField_ker_symmetrize hc hχ]
  -- The image is a subgroup of the `p` elements killed by `p`, and it is not trivial.
  have hle : (symmetrize hc χ).range ≤ (powMonoidHom p : C →* C).ker := by
    rintro _ ⟨g, rfl⟩
    simp [mul_pow, hχp]
  refine ((Nat.dvd_prime hp).mp (hC ▸ Subgroup.card_dvd_of_le hle)).resolve_left fun h ↦ hsym ?_
  rwa [Subgroup.card_eq_one, MonoidHom.range_eq_bot_iff] at h

end CommGroup

end Symmetrize

end TauCeti.NumberField
