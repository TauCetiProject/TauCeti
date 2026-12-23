/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ModuliPoint
public import Mathlib.GroupTheory.DoubleCoset
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor.Finite

/-!
# Finiteness of the classes of signed frames

Let `E` be a CM field with a CM type `Φ` and a base embedding `φ₀ ∈ Φ`. A signed frame `(x, J)` has
`x` a frame for a matrix that is positive definite at every embedding of `Φ` other than `φ₀`
(`TauCeti.IsSignedFrame`). By the finiteness of the classes of frames for matrices that are
positive definite at some embedding (`TauCeti.finite_doubleCosetMk_image_setOf_isFrameFor_posDef`),
the signed frames lie in finitely many double cosets `GL_n(E) x (GU ∩ V)`, for every open subgroup
`V` of `GL_n(𝔸_f)`, when `Φ` has an embedding other than `φ₀`. The definite frames, those `x` with
`(x, 1)` a signed frame, do so for every CM type.

## Main results

* `TauCeti.isSignedFrame_one_map_mul_mul_iff`: definite frames are stable under `GL_n(E)` on the
  left and `GU` on the right.
* `TauCeti.finite_doubleCosetMk_image_setOf_isSignedFrame`: signed frames have finitely many
  classes, if the CM type has at least two embeddings.
* `TauCeti.finite_doubleCosetMk_image_setOf_isSignedFrame_one`: definite frames have finitely many
  classes, for every CM type.

## Provenance

The results correspond to `New.Variety.finite_isSignedFrame_classes` and the finiteness of the
definite classes in `Lib/Shimura/TraceFormula/DefiniteTrace.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n]

/-- Being a definite frame is unchanged by `GL_n(E)` on the left and `GU` on the right. -/
theorem isSignedFrame_one_map_mul_mul_iff (z : GL n E) {x g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E n) :
    IsSignedFrame Φ φ₀ (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z * x * g) 1 ↔
      IsSignedFrame Φ φ₀ x 1 := by
  rw [mul_assoc]
  have h₁ := isSignedFrame_mul_iff (Φ := Φ) (φ₀ := φ₀) (x := x * g) (J := 1) z (one_mem _)
  have h₂ := isSignedFrame_mul_iff (Φ := Φ) (φ₀ := φ₀) (x := x) (J := 1) 1 hg
  simp only [mul_one, map_one, one_mul, smul_one] at h₁ h₂
  rw [← h₁, h₂]

/-- **Finitely many classes of signed frames**: if the CM type `Φ` has an embedding other than the
base embedding `φ₀`, the signed frames lie in finitely many double cosets `GL_n(E) x (GU ∩ V)`, for
every open subgroup `V` of `GL_n(𝔸_f)`. -/
theorem finite_doubleCosetMk_image_setOf_isSignedFrame [Nontrivial Φ]
    {V : Subgroup (GL n 𝔸ᶠ[E])} (hV : IsOpen (V : Set (GL n 𝔸ᶠ[E]))) :
    (DoubleCoset.mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).range
      (unitarySimilitudes E n ⊓ V) ''
        {x : GL n 𝔸ᶠ[E] | ∃ J : Matrix n n ℂ, IsSignedFrame Φ φ₀ x J}).Finite := by
  obtain ⟨φ, hφ⟩ := exists_ne φ₀
  refine (finite_doubleCosetMk_image_setOf_isFrameFor_posDef hV
    (K := unitarySimilitudes E n ⊓ V) fun _ hg h ↦ Subgroup.mem_inf.2
      ⟨unitarySimilitudesOne_le_unitarySimilitudes (mem_unitarySimilitudesOne_iff.2 h), hg⟩).subset
        (Set.image_mono ?_)
  rintro x ⟨J, hx⟩
  obtain ⟨β, hβ, -, hpos⟩ := isSignedFrame_iff.1 hx
  exact ⟨β, hβ, φ, hpos φ hφ⟩

/-- **Finitely many classes of definite frames**: the frames `x` for which `(x, 1)` is a signed
frame lie in finitely many double cosets `GL_n(E) x (GU ∩ V)`, for every open subgroup `V` of
`GL_n(𝔸_f)`. No condition on the CM type is needed. -/
theorem finite_doubleCosetMk_image_setOf_isSignedFrame_one {V : Subgroup (GL n 𝔸ᶠ[E])}
    (hV : IsOpen (V : Set (GL n 𝔸ᶠ[E]))) :
    (DoubleCoset.mk (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).range
      (unitarySimilitudes E n ⊓ V) '' {x : GL n 𝔸ᶠ[E] | IsSignedFrame Φ φ₀ x 1}).Finite := by
  refine (finite_doubleCosetMk_image_setOf_isFrameFor_posDef hV
    (K := unitarySimilitudes E n ⊓ V) fun _ hg h ↦ Subgroup.mem_inf.2
      ⟨unitarySimilitudesOne_le_unitarySimilitudes (mem_unitarySimilitudesOne_iff.2 h), hg⟩).subset
        (Set.image_mono ?_)
  intro x hx
  obtain ⟨β, hβ, h₀, -⟩ := isSignedFrame_iff.1 hx
  exact ⟨β, hβ, φ₀, by simpa using h₀⟩

end TauCeti
