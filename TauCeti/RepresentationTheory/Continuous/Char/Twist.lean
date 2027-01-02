/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.KFinite
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Intertwining
import TauCeti.RepresentationTheory.Continuous.Restriction

/-!
# Twisting a continuous representation by a character

For a continuous representation `π` of a monoid `G` over a commutative ring `R` and a character
`χ : G →* Rˣ`, the twist `ContRepresentation.charTwist χ π` acts on the same space by
`g ↦ χ g • π g`. It is the version of `Representation.charTwist` for `ContRepresentation`: every
operator `χ g • π g` is continuous, and no continuity of `χ` is needed for this.

Over `ℝ` or `ℂ`, the twist of a unitary representation by a character with values of absolute value
one is unitary, and the twist of a strongly continuous representation by a continuous character is
strongly continuous.

## Main definitions

* `ContRepresentation.charTwist`: the representation `g ↦ χ g • π g`.
* `ContRepresentation.Equiv.charTwist`: the twist of an equivalence.
* `ContIntertwiningMap.charTwistLinearEquiv`: two representations and their twists by a common
  character have the same continuous intertwining maps.

## Main statements

* `ContRepresentation.charTwist_charTwist`: twists compose by multiplying the characters.
* `ContRepresentation.Equiv.finrank_contIntertwiningMap_charTwist`: if `π'` is equivalent to the
  twist of `π` by `χ`, the continuous intertwining maps from `σ` to `π`, and from the twist of `σ`
  to `π'`, form spaces of the same `finrank`.
* `ContRepresentation.isTopologicallyIrreducible_charTwist_iff`: twisting preserves and reflects
  topological irreducibility.
* `ContRepresentation.isKFinite_charTwist_iff`: a twist has the same `K`-finite vectors.
* `ContRepresentation.IsUnitary.charTwist`: unitary twists of unitary representations are unitary.
* `ContRepresentation.eq_of_isUnitary_charTwist`: at most one character with positive real values
  makes the twist of a given representation on a nonzero space unitary.
-/

public section

open scoped ContRepresentation

namespace ContRepresentation

section Ring

variable {R G V W : Type*} [CommRing R] [Monoid G]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [Module R V]
  [ContinuousConstSMul R V]
  [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module R W]
  [ContinuousConstSMul R W]

/-- The **twist** of a continuous representation by a character `χ`: the same space, on which `g`
acts by `χ g • π g`. -/
def charTwist (χ : G →* Rˣ) (π : ContRepresentation R G V) : ContRepresentation R G V :=
  .ofMonoidHom (smulMonoidHom.comp (((Units.coeHom R).comp χ).prod π.toMonoidHom))

@[simp]
theorem charTwist_apply (χ : G →* Rˣ) (π : ContRepresentation R G V) (g : G) :
    charTwist χ π g = (χ g : R) • π g :=
  (rfl)

theorem charTwist_apply_apply (χ : G →* Rˣ) (π : ContRepresentation R G V) (g : G) (v : V) :
    charTwist χ π g v = (χ g : R) • π g v :=
  (rfl)

/-- The representation underlying the twist is `Representation.charTwist`. -/
@[simp]
theorem toRepresentation_charTwist (χ : G →* Rˣ) (π : ContRepresentation R G V) :
    (charTwist χ π).toRepresentation = π.toRepresentation.charTwist χ :=
  MonoidHom.ext fun g ↦ by
    ext v
    rw [toRepresentation_apply, Representation.charTwist_apply_apply, toRepresentation_apply,
      charTwist_apply_apply]

/-- Twisting by the trivial character changes nothing. -/
@[simp]
theorem charTwist_one (π : ContRepresentation R G V) : charTwist 1 π = π :=
  DFunLike.ext _ _ fun g ↦ by simp

/-- Twisting twice multiplies the characters. -/
theorem charTwist_charTwist (χ ψ : G →* Rˣ) (π : ContRepresentation R G V) :
    charTwist χ (charTwist ψ π) = charTwist (χ * ψ) π :=
  DFunLike.ext _ _ fun g ↦ by simp [mul_smul]

/-- Twisting by `χ⁻¹` and then by `χ` gives back the representation. -/
@[simp]
theorem charTwist_charTwist_inv (χ : G →* Rˣ) (π : ContRepresentation R G V) :
    charTwist χ (charTwist χ⁻¹ π) = π := by
  rw [charTwist_charTwist, (mul_inv_cancel χ : χ * χ⁻¹ = 1), charTwist_one]

/-- Twisting by `χ` and then by `χ⁻¹` gives back the representation. -/
@[simp]
theorem charTwist_inv_charTwist (χ : G →* Rˣ) (π : ContRepresentation R G V) :
    charTwist χ⁻¹ (charTwist χ π) = π := by
  rw [charTwist_charTwist, (inv_mul_cancel χ : χ⁻¹ * χ = 1), charTwist_one]

/-- An equivalence of continuous representations is an equivalence of their twists by a common
character, with the same underlying map. -/
def Equiv.charTwist {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
    (e : π.Equiv ρ) (χ : G →* Rˣ) :
    (ContRepresentation.charTwist χ π).Equiv (ContRepresentation.charTwist χ ρ) :=
  .mk e.toContinuousLinearEquiv fun g ↦ by
    rw [ContRepresentation.charTwist_apply, ContRepresentation.charTwist_apply,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, e.isIntertwining]

@[simp]
theorem Equiv.charTwist_apply {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
    (e : π.Equiv ρ) (χ : G →* Rˣ) (v : V) : e.charTwist χ v = e v :=
  (rfl)

@[simp]
theorem Equiv.charTwist_symm_apply {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
    (e : π.Equiv ρ) (χ : G →* Rˣ) (w : W) : (e.charTwist χ).symm w = e.symm w :=
  (rfl)

/-- The continuous linear equivalence underlying a twisted equivalence is the original one. -/
@[simp]
theorem Equiv.toContinuousLinearEquiv_charTwist {π : ContRepresentation R G V}
    {ρ : ContRepresentation R G W} (e : π.Equiv ρ) (χ : G →* Rˣ) :
    (e.charTwist χ).toContinuousLinearEquiv = e.toContinuousLinearEquiv :=
  (rfl)

/-- **Intertwining maps are unchanged by a common twist**: the continuous intertwining maps between
two representations are those between their twists by a common character, with the same underlying
maps. This is `Representation.IntertwiningMap.charTwistLinearEquiv` for continuous maps. -/
def _root_.ContIntertwiningMap.charTwistLinearEquiv (χ : G →* Rˣ) {π : ContRepresentation R G V}
    {ρ : ContRepresentation R G W} : (π →ⁱL ρ) ≃ₗ[R] (charTwist χ π →ⁱL charTwist χ ρ) where
  toFun T := ⟨T.toContinuousLinearMap, fun g ↦ by
    rw [charTwist_apply, charTwist_apply, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp, T.isIntertwining']⟩
  invFun T := ⟨T.toContinuousLinearMap, fun g ↦ by
    have h := T.isIntertwining' g
    rw [charTwist_apply, charTwist_apply, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp] at h
    exact (χ g).isUnit.smul_left_cancel.1 h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem _root_.ContIntertwiningMap.charTwistLinearEquiv_apply (χ : G →* Rˣ)
    {π : ContRepresentation R G V} {ρ : ContRepresentation R G W} (T : π →ⁱL ρ) (v : V) :
    ContIntertwiningMap.charTwistLinearEquiv χ T v = T v :=
  (rfl)

@[simp]
theorem _root_.ContIntertwiningMap.charTwistLinearEquiv_symm_apply (χ : G →* Rˣ)
    {π : ContRepresentation R G V} {ρ : ContRepresentation R G W}
    (T : charTwist χ π →ⁱL charTwist χ ρ) (v : V) :
    (ContIntertwiningMap.charTwistLinearEquiv χ).symm T v = T v :=
  (rfl)

/-- If `π'` is equivalent to the twist of `π` by `χ`, then the space of continuous intertwining maps
from the twist of `σ` by `χ` to `π'` has the same `finrank` as that from `σ` to `π`. -/
theorem Equiv.finrank_contIntertwiningMap_charTwist {U : Type*} [AddCommGroup U]
    [TopologicalSpace U] [IsTopologicalAddGroup U] [Module R U] [ContinuousConstSMul R U]
    {χ : G →* Rˣ} {π : ContRepresentation R G V} {π' : ContRepresentation R G W}
    (e : (ContRepresentation.charTwist χ π).Equiv π') (σ : ContRepresentation R G U) :
    Module.finrank R (ContRepresentation.charTwist χ σ →ⁱL π') = Module.finrank R (σ →ⁱL π) :=
  ((ContIntertwiningMap.charTwistLinearEquiv χ).finrank_eq.trans
    ((Equiv.refl _).finrank_contIntertwiningMap_eq e)).symm

/-- A twist is topologically irreducible exactly when the representation is: the values of the
character are units, so both have the same invariant submodules. -/
@[simp]
theorem isTopologicallyIrreducible_charTwist_iff (χ : G →* Rˣ) (π : ContRepresentation R G V) :
    (charTwist χ π).IsTopologicallyIrreducible ↔ π.IsTopologicallyIrreducible := by
  simp only [isTopologicallyIrreducible_iff_forall_closed_invariant, charTwist_apply_apply,
    Submodule.smul_mem_iff_of_isUnit _ (χ _).isUnit]

/-- The twist of a strongly continuous representation by a continuous character is strongly
continuous. -/
theorem continuous_charTwist_apply [TopologicalSpace R] [ContinuousSMul R V] [TopologicalSpace G]
    {χ : G →* Rˣ} {π : ContRepresentation R G V} (hχ : Continuous χ)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (v : V) : Continuous fun g ↦ charTwist χ π g v :=
  (Units.continuous_val.comp hχ).smul (hπ v)

end Ring

/-- A vector is `K`-finite for the twist by `χ` if and only if it is `K`-finite for `π`.
The character need not be unitary. -/
@[simp]
theorem isKFinite_charTwist_iff {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul k V]
    (χ : G →* kˣ) (π : ContRepresentation k G V) (K : Subgroup G) (v : V) :
    (charTwist χ π).IsKFinite K v ↔ π.IsKFinite K v := by
  rw [IsKFinite, IsKFinite, toRepresentation_restrict, toRepresentation_restrict,
    toRepresentation_charTwist, Representation.charTwist_comp]
  exact Representation.isGFinite_charTwist_iff _ _ _

section Unitary

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

/-- The twist of a unitary representation by a character with values of absolute value one is
unitary. -/
theorem IsUnitary.charTwist (hπ : π.IsUnitary) {χ : G →* 𝕜ˣ} (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) :
    (charTwist χ π).IsUnitary :=
  (isUnitary_iff_norm_map _).2 fun g v ↦ by
    rw [charTwist_apply_apply, norm_smul, hχ, one_mul, hπ.norm_map]

/-- If two twists of a representation on a nonzero space are unitary, for the same inner product,
the characters have the same absolute value. -/
theorem norm_eq_of_isUnitary_charTwist [Nontrivial V] {χ χ' : G →* 𝕜ˣ}
    (h : (charTwist χ π).IsUnitary) (h' : (charTwist χ' π).IsUnitary) (g : G) :
    ‖(χ g : 𝕜)‖ = ‖(χ' g : 𝕜)‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := (h.norm_map g v).trans (h'.norm_map g v).symm
  rw [charTwist_apply_apply, charTwist_apply_apply, norm_smul, norm_smul] at h1
  refine mul_right_cancel₀ (fun h0 ↦ hv ?_) h1
  simpa [norm_eq_zero.1 h0] using (h.norm_map g v).symm

/-- **Uniqueness of the positive twist**: on a nonzero space, at most one character with positive
real values makes the twist unitary. -/
theorem eq_of_isUnitary_charTwist [Nontrivial V] {δ δ' : G →* ℝˣ} (hδ : ∀ g, 0 < (δ g : ℝ))
    (hδ' : ∀ g, 0 < (δ' g : ℝ))
    (h : (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsUnitary)
    (h' : (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ') π).IsUnitary) : δ = δ' := by
  ext g
  simpa [abs_of_pos (hδ g), abs_of_pos (hδ' g)] using norm_eq_of_isUnitary_charTwist h h' g

end Unitary

end ContRepresentation
