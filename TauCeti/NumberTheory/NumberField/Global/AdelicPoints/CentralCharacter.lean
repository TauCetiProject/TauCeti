/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Center
public import TauCeti.RepresentationTheory.Automorphic.CentralCharacter

/-!
# Central characters of functions on adelic points

Let `H` be a commutative Hopf algebra over the fraction field `K` of a Dedekind domain `R`, let
`G = Spec H`, and let `Z(𝔸_K) = TauCeti.AdelicPoints.centerPoints R K H` be the adelic points of
the centre. This file specializes `TauCeti.HasCentralCharacter` to functions on `G(𝔸_K)` that are
invariant under left translation by the rational points `G(K)`, the setting of automorphic forms.

Since `Z(𝔸_K)` is central, such functions with central character `χ` stay so under right translation
by `G(𝔸_K)` (`TauCeti.HasCentralCharacter.rightTranslate` with
`TauCeti.AdelicPoints.centerPoints_le_center`). The rational points of `G` lying in `Z(𝔸_K)` are
the rational centre `Z(K)`, so the general criterion
`TauCeti.exists_ne_zero_leftInvariant_hasCentralCharacter_iff` becomes: a nonzero such function with
central character `χ` exists exactly when `χ` is trivial on `Z(K)`. Only characters of
`Z(𝔸_K) / Z(K)` occur as central characters of automorphic forms.

## Main statements

* `TauCeti.AdelicPoints.character_diagonal_eq_one`: the central character of a nonzero left
  `G(K)`-invariant function is trivial on `Z(K)`.
* `TauCeti.AdelicPoints.exists_ne_zero_leftInvariant_hasCentralCharacter_iff`: a character `χ` of
  `Z(𝔸_K)` is the central character of a nonzero left `G(K)`-invariant function exactly when it is
  trivial on `Z(K)`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

open IsDedekindDomain NumberField WithConv TauCeti.CommHopfAlgCat

universe u

namespace TauCeti

namespace AdelicPoints

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {H : _root_.CommHopfAlgCat.{u} K} {k : Type*} [CommRing k]
  {χ : centerPoints R K H →* kˣ} {f : AdelicPoints R K H → k}

variable [Nontrivial (AdeleRing R K)]

/-- **The central character of an automorphic function is trivial on `Z(K)`**: if `f ≠ 0` is left
`G(K)`-invariant with central character `χ`, then `χ` is `1` on the diagonal image of `Z(K)`. -/
theorem character_diagonal_eq_one [NoZeroDivisors k]
    (hf : HasCentralCharacter (centerPoints R K H) χ f)
    (hinv : ∀ γ g, f (diagonal R K H γ * g) = f g) (h0 : f ≠ 0) {γ : WithConv (H →ₐ[K] K)}
    (hγ : γ ∈ quotientPointsSubgroup H (centerDefiningIdeal H) (CommAlgCat.of K K)) :
    χ ⟨diagonal R K H γ, (diagonal_mem_centerPoints_iff γ).2 hγ⟩ = 1 :=
  hf.eq_one_of_leftInvariant (Γ := (diagonal R K H).range) (centerPoints_le_center R K H)
    (by rintro _ ⟨γ, rfl⟩ g; exact hinv γ g) h0 ⟨γ, rfl⟩

/-- A character `χ` of `Z(𝔸_K)` is the central character of a nonzero left `G(K)`-invariant function
on `G(𝔸_K)` exactly when it is trivial on `Z(K)`. -/
theorem exists_ne_zero_leftInvariant_hasCentralCharacter_iff [NoZeroDivisors k] [Nontrivial k] :
    (∃ f : AdelicPoints R K H → k, f ≠ 0 ∧ (∀ γ g, f (diagonal R K H γ * g) = f g) ∧
        HasCentralCharacter (centerPoints R K H) χ f) ↔
      ∀ (γ : WithConv (H →ₐ[K] K))
        (hγ : γ ∈ quotientPointsSubgroup H (centerDefiningIdeal H) (CommAlgCat.of K K)),
        χ ⟨diagonal R K H γ, (diagonal_mem_centerPoints_iff γ).2 hγ⟩ = 1 := by
  refine ⟨fun ⟨f, h0, hinv, hf⟩ γ hγ ↦ character_diagonal_eq_one hf hinv h0 hγ, fun h ↦ ?_⟩
  obtain ⟨f, h0, hinv, hf⟩ := (TauCeti.exists_ne_zero_leftInvariant_hasCentralCharacter_iff
    (k := k) (χ := χ) (Γ := (diagonal R K H).range) (centerPoints_le_center R K H)).2 (by
      rintro ⟨_, hz⟩ ⟨γ, rfl⟩
      exact h γ ((diagonal_mem_centerPoints_iff γ).1 hz))
  exact ⟨f, h0, fun γ ↦ hinv _ ⟨γ, rfl⟩, hf⟩

end AdelicPoints

end TauCeti
