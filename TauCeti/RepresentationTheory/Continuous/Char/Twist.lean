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
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.RepresentationTheory.Continuous.Basic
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

## Main statements

* `ContRepresentation.charTwist_charTwist`: twists compose by multiplying the characters.
* `ContRepresentation.isTopologicallyIrreducible_charTwist_iff`: twisting preserves and reflects
  topological irreducibility.
* `ContRepresentation.isKFinite_charTwist_iff`: a twist has the same `K`-finite vectors.
* `ContRepresentation.IsUnitary.charTwist`: unitary twists of unitary representations are unitary.
* `ContRepresentation.eq_of_isUnitary_charTwist`: at most one character with positive real values
  makes the twist of a given representation on a nonzero space unitary.
-/

public section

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

/-- The existence of a continuous character twist satisfying a predicate is unchanged
by a further continuous character twist. -/
theorem exists_charTwist_charTwist_iff [TopologicalSpace R] [ContinuousMul R]
    [TopologicalSpace G] (π : ContRepresentation R G V) (P : ContRepresentation R G V → Prop)
    {χ : G →* Rˣ} (hχ : Continuous χ) :
    (∃ ψ : G →* Rˣ, Continuous ψ ∧ P (charTwist ψ (charTwist χ π))) ↔
      ∃ ψ : G →* Rˣ, Continuous ψ ∧ P (charTwist ψ π) := by
  refine (_root_.Equiv.mulRight χ).exists_congr fun ψ ↦ ?_
  rw [_root_.Equiv.coe_mulRight, charTwist_charTwist]
  refine and_congr_left' ⟨fun h ↦ h.mul hχ, fun h ↦ ?_⟩
  simpa using h.mul hχ.inv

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

/-- The modulus of a continuous character is a continuous positive character. After
embedding its values into the scalar field, it differs from the original character
by a continuous character of norm one. -/
theorem _root_.MonoidHom.exists_pos_eq_mul_of_continuous {𝕜 G : Type*}
    [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Monoid G] [TopologicalSpace G]
    {χ : G →* 𝕜ˣ} (hχ : Continuous χ) :
    ∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
      (∀ g, (δ g : ℝ) = ‖(χ g : 𝕜)‖) ∧ ∃ u : G →* 𝕜ˣ, Continuous u ∧
        (∀ g, ‖(u g : 𝕜)‖ = 1) ∧ (Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ = u * χ := by
  let δ := (Units.map (normHom : 𝕜 →*₀ ℝ).toMonoidHom).comp χ
  let δ' := (Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ
  have hd : Continuous δ := (Units.continuous_map continuous_norm).comp hχ
  have hd' : Continuous δ' := (Units.continuous_map (continuous_algebraMap ℝ 𝕜)).comp hd
  have hn (g : G) : (δ g : ℝ) = ‖(χ g : 𝕜)‖ := by simp [δ]
  refine ⟨δ, hd, ?_, hn, δ' * χ⁻¹, hd'.mul hχ.inv, ?_, (inv_mul_cancel_right δ' χ).symm⟩
  · intro g
    rw [hn]
    exact norm_pos_iff.mpr (χ g).ne_zero
  · intro g
    have h (g : G) : ‖(δ' g : 𝕜)‖ = ‖(χ g : 𝕜)‖ := by simp [δ', hn, norm_algebraMap']
    simp [h]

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

/-- A positive twist that preserves unitarity fixes the action, even on the zero space. -/
theorem IsUnitary.charTwist_eq_self_of_pos (hπ : π.IsUnitary) {δ : G →* ℝˣ}
    (hδ : ∀ g, 0 < (δ g : ℝ))
    (hu : (ContRepresentation.charTwist
      ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsUnitary) :
    ContRepresentation.charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π = π := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact DFunLike.ext _ _ fun _ ↦ ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
  have hd : δ = 1 := eq_of_isUnitary_charTwist hδ (fun _ ↦ by simp) hu (by simpa using hπ)
  rw [hd, MonoidHom.comp_one, charTwist_one]

/-- For a test preserved by unitary twists, one may replace a continuous character
making the action unitary and passing the test by a positive one. This is the
argument of `isEssentiallySquareIntegrableMod_iff_exists_charTwist` for a general test. -/
theorem exists_pos_charTwist_iff [TopologicalSpace G] (P : ContRepresentation 𝕜 G V → Prop)
    (hP : ∀ {σ : ContRepresentation 𝕜 G V} {u : G →* 𝕜ˣ},
      (∀ g, ‖(u g : 𝕜)‖ = 1) → P σ → P (charTwist u σ)) :
    (∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
      (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsUnitary ∧
      P (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π)) ↔
    ∃ χ : G →* 𝕜ˣ, Continuous χ ∧ (charTwist χ π).IsUnitary ∧ P (charTwist χ π) := by
  constructor
  · rintro ⟨δ, hδ, -, hu, hs⟩
    exact ⟨_, (Units.continuous_map (RCLike.continuous_ofReal (K := 𝕜))).comp hδ, hu, hs⟩
  · rintro ⟨χ, hχ, hu, hs⟩
    obtain ⟨δ, hd, hp, -, u, -, hn, he⟩ := MonoidHom.exists_pos_eq_mul_of_continuous hχ
    refine ⟨δ, hd, hp, ?_⟩
    rw [he, ← charTwist_charTwist]
    exact ⟨hu.charTwist hn, hP hn hs⟩

end Unitary

end ContRepresentation
