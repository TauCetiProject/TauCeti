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

For a character `χ` of `Z(𝔸_K)`, the left `G(K)`-invariant functions with central character `χ` form
a submodule `TauCeti.AdelicPoints.rationalCentralCharacterSubmodule χ`, stable under right
translation by `G(𝔸_K)`. It is nonzero exactly when `χ` is trivial on the rational centre `Z(K)`:
only characters of `Z(𝔸_K) / Z(K)` occur as central characters of automorphic forms.

## Main definitions

* `TauCeti.AdelicPoints.rationalCentralCharacterSubmodule χ`: the left `G(K)`-invariant functions on
  `G(𝔸_K)` with central character `χ`.

## Main statements

* `TauCeti.AdelicPoints.character_diagonal_eq_one`: the central character of a nonzero left
  `G(K)`-invariant function is trivial on `Z(K)`.
* `TauCeti.AdelicPoints.rationalCentralCharacterSubmodule_ne_bot_iff`: a character `χ` of `Z(𝔸_K)`
  is the central character of a nonzero left `G(K)`-invariant function exactly when it is trivial
  on `Z(K)`.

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

variable (χ) in
/-- The functions on `G(𝔸_K)` with central character `χ` on `Z(𝔸_K)` that are invariant under left
translation by the rational points `G(K)`. -/
def rationalCentralCharacterSubmodule : Submodule k (AdelicPoints R K H → k) where
  carrier := {f | (∀ γ g, f (diagonal R K H γ * g) = f g) ∧
    HasCentralCharacter (centerPoints R K H) χ f}
  zero_mem' := ⟨fun _ _ ↦ rfl, .zero _ _⟩
  add_mem' hf hf' := ⟨fun γ g ↦ congrArg₂ (· + ·) (hf.1 γ g) (hf'.1 γ g), hf.2.add hf'.2⟩
  smul_mem' c _ hf := ⟨fun γ g ↦ congrArg (c • ·) (hf.1 γ g), hf.2.scalar_mul c⟩

@[simp]
theorem mem_rationalCentralCharacterSubmodule :
    f ∈ rationalCentralCharacterSubmodule χ ↔
      (∀ γ g, f (diagonal R K H γ * g) = f g) ∧
        HasCentralCharacter (centerPoints R K H) χ f :=
  Iff.rfl

/-- Right translation by `G(𝔸_K)` preserves the left `G(K)`-invariant functions with central
character `χ`. -/
theorem rationalCentralCharacterSubmodule_le_comap_funLeft (y : AdelicPoints R K H) :
    rationalCentralCharacterSubmodule χ ≤
      (rationalCentralCharacterSubmodule χ).comap (LinearMap.funLeft k k (· * y)) :=
  fun f hf ↦ ⟨fun γ g ↦ (congrArg f (mul_assoc _ g y)).trans (hf.1 γ (g * y)),
    hf.2.rightTranslate (centerPoints_le_center R K H) y⟩

/-- If the coordinate ring is cocommutative, as for `𝔾ₘ`, then the centre is the whole group and a
function with central character `χ` is a multiple of `χ`. -/
theorem eq_apply_one_smul_of_hasCentralCharacter [Coalgebra.IsCocomm K H]
    (hf : HasCentralCharacter (centerPoints R K H) χ f) :
    f = f 1 • fun g ↦ (χ ⟨g, centerPoints_eq_top R K H ▸ Subgroup.mem_top g⟩ : k) :=
  funext fun g ↦ (hf.apply_coe ⟨g, _⟩).trans (mul_comm _ _)

/-- The central character of a nonzero left `G(K)`-invariant function on `G(𝔸_K)` is trivial at
every rational point that lies in `Z(𝔸_K)`. For the points as `Z(K)`, see
`TauCeti.AdelicPoints.character_diagonal_eq_one`. -/
theorem character_eq_one_of_mem_range_diagonal [NoZeroDivisors k]
    (hf : f ∈ rationalCentralCharacterSubmodule χ) (h0 : f ≠ 0) {z : centerPoints R K H}
    (hz : (z : AdelicPoints R K H) ∈ (diagonal R K H).range) : χ z = 1 :=
  hf.2.eq_one_of_leftInvariant (centerPoints_le_center R K H)
    (by rintro _ ⟨γ, rfl⟩ g; exact hf.1 γ g) h0 hz

section Nontrivial

variable [Nontrivial (AdeleRing R K)]

/-- **The central character of an automorphic function is trivial on `Z(K)`**: if `f ≠ 0` is left
`G(K)`-invariant with central character `χ`, then `χ` is `1` on the diagonal image of `Z(K)`. -/
theorem character_diagonal_eq_one [NoZeroDivisors k]
    (hf : f ∈ rationalCentralCharacterSubmodule χ) (h0 : f ≠ 0) {γ : WithConv (H →ₐ[K] K)}
    (hγ : γ ∈ quotientPointsSubgroup H (centerDefiningIdeal H) (CommAlgCat.of K K)) :
    χ ⟨diagonal R K H γ, (diagonal_mem_centerPoints_iff γ).2 hγ⟩ = 1 :=
  character_eq_one_of_mem_range_diagonal hf h0 ⟨γ, rfl⟩

/-- A character `χ` of `Z(𝔸_K)` is the central character of a nonzero left `G(K)`-invariant function
on `G(𝔸_K)` exactly when it is trivial on `Z(K)`. -/
theorem rationalCentralCharacterSubmodule_ne_bot_iff [NoZeroDivisors k] [Nontrivial k] :
    rationalCentralCharacterSubmodule χ ≠ ⊥ ↔
      ∀ (γ : WithConv (H →ₐ[K] K))
        (hγ : γ ∈ quotientPointsSubgroup H (centerDefiningIdeal H) (CommAlgCat.of K K)),
        χ ⟨diagonal R K H γ, (diagonal_mem_centerPoints_iff γ).2 hγ⟩ = 1 := by
  rw [Submodule.ne_bot_iff]
  refine ⟨fun ⟨f, hf, h0⟩ γ hγ ↦ character_diagonal_eq_one hf h0 hγ, fun h ↦ ?_⟩
  obtain ⟨f, h0, hinv, hf⟩ := (exists_ne_zero_leftInvariant_hasCentralCharacter_iff
    (k := k) (χ := χ) (Γ := (diagonal R K H).range) (centerPoints_le_center R K H)).2 (by
      rintro ⟨_, hz⟩ ⟨γ, rfl⟩
      exact h γ ((diagonal_mem_centerPoints_iff γ).1 hz))
  exact ⟨f, ⟨fun γ ↦ hinv _ ⟨γ, rfl⟩, hf⟩, h0⟩

end Nontrivial

end AdelicPoints

end TauCeti
