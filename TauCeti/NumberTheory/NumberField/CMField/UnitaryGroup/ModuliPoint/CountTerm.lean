/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ChangeOfSigns.Orbits
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint

/-!
# Count terms of marked triples

Let `E` be a CM field, `𝔸_f` its finite adeles, `Φ` a CM type of `E` with a base embedding
`φ₀ ∈ Φ`, `n` a finite index set and `K` a subgroup of `GL_n(𝔸_f)`.

A *marked triple* (`TauCeti.MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ K) n`) is `(xK, y, μ)` with
`x ∈ GL_n(𝔸_f)`, `y ∈ GL_n(E)` and `μ ∈ n`; the group `GL_n(E)` acts by
`z·(xK, y, μ) = (zxK, zyz⁻¹, μ)`.

Let `ℓ` attach to `y ∈ GL_n(E)` and `μ ∈ n` a matrix `ℓ(y, μ) ∈ Mₙ(ℂ)` with
`ℓ(zyz⁻¹, μ) = φ₀(z) ℓ(y, μ) φ₀(z)⁻¹`: the marked reflection
`Matrix.GeneralLinearGroup.markedReflection y φ₀ μ` (by
`Matrix.GeneralLinearGroup.markedReflection_conj`) or the constant `1`. For a function
`f : GL_n(𝔸_f) → R` and a weight `ω : E[X] → n → R`, the *count term* of the orbit of
`(xK, y, μ)` (`TauCeti.countTerm`) is `f(x⁻¹y⁻¹x)·ω(char y, μ)` if `(x, ℓ(y, μ))` is a signed
frame (`TauCeti.IsSignedFrame`), and `0` otherwise. For `ℓ` the marked reflection this is the
*marked* count term, for `ℓ = 1` the *definite* one.

The definition reads a chosen representative of the orbit and of the coset. When `K` consists
of unitary similitudes and `f` is invariant under conjugation by `K`, the value does not depend
on these choices (`TauCeti.countTerm_mk`): signed frames are unchanged by unitary similitudes on
the right and by `z ∈ GL_n(E)` on the left with `ℓ` conjugated by `φ₀(z)`
(`TauCeti.isSignedFrame_mul_iff`).

## Main definitions

* `TauCeti.countTerm Φ φ₀ K ℓ f ω`: the count term of an orbit of marked triples.

## Main results

* `TauCeti.countTerm_mk`: the count term of the orbit of `(xK, y, μ)`, read at this triple.
* `TauCeti.countTerm_zero`: the count terms of `f = 0` are `0`.

## Provenance

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, files `Lib/Shimura/HeckeTower/HeckeData`
  (`New.Variety.countTerm`) and `Lib/Shimura/Transfer/MarkedPairs`
  (`New.Variety.countTerm_mk`); Apache 2.0, Copyright 2026 Anthropic, PBC. Here the count term
  takes any function `f` on `GL_n(𝔸_f)` invariant under conjugation by `K` in place of an element
  of the Hecke algebra, any equivariant `ℓ` in place of the marked or trivial reflection, and
  weights in any `MulZeroClass`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField Polynomial
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] (Φ : CMType E) (φ₀ : Φ) (K : Subgroup (GL n 𝔸ᶠ[E])) {R : Type*} [MulZeroClass R]

open Classical in
/-- The **count term** of a `GL_n(E)`-orbit of marked triples, read at a chosen representative
`(q, y, μ)` of the orbit and a chosen representative `x` of the coset `q`: it is
`f(x⁻¹ y⁻¹ x)·ω(char y, μ)` if `(x, ℓ(y, μ))` is a signed frame, and `0` otherwise. For `ℓ` the
marked reflection this is the marked count term, for `ℓ = 1` the definite one. The value does not
depend on the choices when `K` consists of unitary similitudes, `f` is invariant under conjugation
by `K` and `ℓ` is equivariant (`TauCeti.countTerm_mk`). -/
def countTerm (ℓ : GL n E → n → Matrix n n ℂ) (f : GL n 𝔸ᶠ[E] → R) (ω : E[X] → n → R)
    (c : MulAction.orbitRel.Quotient (GL n E) (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ K) n)) : R :=
  let t := c.out
  if IsSignedFrame Φ φ₀ t.pt.out (ℓ t.elt t.mark) then
    f (t.pt.out⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) t.elt)⁻¹ * t.pt.out) *
      ω (t.elt : Matrix n n E).charpoly t.mark
  else 0

/-- The count terms of the function `0` are `0`. -/
@[simp]
theorem countTerm_zero (ℓ : GL n E → n → Matrix n n ℂ) (ω : E[X] → n → R) :
    countTerm Φ φ₀ K ℓ 0 ω = 0 := by
  ext c
  simp [countTerm]

variable {Φ φ₀ K}

open Classical in
/-- **The count term at a representative**: when `K` consists of unitary similitudes, `f` is
invariant under conjugation by `K` and `ℓ(zyz⁻¹, μ) = φ₀(z) ℓ(y, μ) φ₀(z)⁻¹`, the count term of
the orbit of `(xK, y, μ)` is `f(x⁻¹ y⁻¹ x)·ω(char y, μ)` if `(x, ℓ(y, μ))` is a signed frame, and
`0` otherwise. -/
theorem countTerm_mk (hK : K ≤ unitarySimilitudes E n) {ℓ : GL n E → n → Matrix n n ℂ}
    (hℓ : ∀ z y μ, ℓ (z * y * z⁻¹) μ =
      ConjAct.toConjAct (GeneralLinearGroup.map (φ₀ : E →+* ℂ) z) • ℓ y μ)
    {f : GL n 𝔸ᶠ[E] → R} (hf : ∀ k ∈ K, ∀ g, f (k⁻¹ * g * k) = f g) (ω : E[X] → n → R)
    (x : GL n 𝔸ᶠ[E]) (y : GL n E) (μ : n) :
    countTerm Φ φ₀ K ℓ f ω ⟦⟨(x : GL n 𝔸ᶠ[E] ⧸ K), y, μ⟩⟧ =
      if IsSignedFrame Φ φ₀ x (ℓ y μ) then
        f (x⁻¹ * (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) y)⁻¹ * x) *
          ω (y : Matrix n n E).charpoly μ
      else 0 := by
  set ι := GeneralLinearGroup.map (n := n) (algebraMap E 𝔸ᶠ[E])
  -- the chosen representative of the orbit is the translate of `(xK, y, μ)` by some `z`
  obtain ⟨z, hz⟩ :=
    Quotient.mk_out (s := MulAction.orbitRel (GL n E) (MarkedTriple n E (GL n 𝔸ᶠ[E] ⧸ K) n))
    ⟨(x : GL n 𝔸ᶠ[E] ⧸ K), y, μ⟩
  -- the chosen representative of the coset of `z x` is `z x k` with `k ∈ K`
  obtain ⟨⟨k, hk⟩, hkx⟩ := QuotientGroup.mk_out_eq_mul K (ι z * x)
  have hchar : ((z * y * z⁻¹ : GL n E) : Matrix n n E).charpoly = (y : Matrix n n E).charpoly := by
    simp
  have hf' : f ((ι z * x * k)⁻¹ * (ι (z * y * z⁻¹))⁻¹ * (ι z * x * k)) =
      f (x⁻¹ * (ι y)⁻¹ * x) := by
    rw [← hf k hk (x⁻¹ * (ι y)⁻¹ * x)]
    simp [mul_assoc]
  -- a unitary similitude on the right and `z` on the left do not change being a signed frame
  have hframe : IsSignedFrame Φ φ₀ (ι z * x * k) (ℓ (z * y * z⁻¹) μ) ↔
      IsSignedFrame Φ φ₀ x (ℓ y μ) := by
    rw [hℓ, mul_assoc, ← isSignedFrame_mul_iff z (inv_mem (hK hk)), mul_inv_cancel_right]
  simp only [countTerm, ← hz, MarkedTriple.smul_pt, MarkedTriple.smul_elt, MarkedTriple.smul_mark,
    MulAction.Quotient.smul_mk, smul_eq_mul]
  rw [hkx, hframe, hf', hchar]

end TauCeti
