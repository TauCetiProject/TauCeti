/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Pi
public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.LevelForms.Basic
public import TauCeti.RepresentationTheory.MatrixCoefficients
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.RepresentationTheory.Coinduced.Level

/-!
# Functions on a group with a central character

Let `Z` be a subgroup of a group `G`, let `χ : Z →* kˣ` be a character with values in a commutative
semiring `k`, and let `f : G → k`. The function `f` **has central character `χ`** when
`f (g * z) = χ z * f g` for all `z ∈ Z` and `g ∈ G`. The equation makes sense for every subgroup
`Z`; for a central one the space of such functions is stable under right translation
`(R(y) f)(g) = f (g * y)`, the action on automorphic forms. The adelic case, with `Z` the adelic
points of the centre, is in `TauCeti.NumberTheory.NumberField.Global.AdelicPoints.CentralCharacter`.

The zero function has every character. Over a commutative ring, the functions with central character
`χ` form the joint eigenspace of the right translations by `z ∈ Z` for the eigenvalues `χ z`. Over a
commutative ring without zero divisors, a nonzero function determines its character, and the spaces
of functions with distinct characters are independent. If moreover `Z` is central and `f` is nonzero
and invariant under left translation by a subgroup `Γ`, then `χ` is trivial on `Γ ∩ Z`. When `k` is
also nontrivial, this is the only restriction: every character trivial on `Γ ∩ Z` is the central
character of a nonzero left `Γ`-invariant function.

## Main definitions

* `TauCeti.HasCentralCharacter Z χ f`: `f (g * z) = χ z * f g` for `z ∈ Z`.
* `TauCeti.centralCharacterSubmodule Z χ`: the submodule of functions with central character `χ`.
* `TauCeti.centralCharacterRepresentation χ hZ`: for central `Z`, the action of `G` by right
  translation on the functions with central character `χ`, the restriction of
  `Representation.rightRegular`.

## Main statements

* `TauCeti.HasCentralCharacter.map`: applying a monoid homomorphism `φ` to the values of a function
  with central character `χ` gives one with central character `φ ∘ χ`.
* `TauCeti.hasCentralCharacter_matrixCoefficient`: the matrix coefficients of a representation at a
  vector on which `Z` acts through `χ` have central character `χ`.
* `TauCeti.hasCentralCharacter_one_iff`: a function has trivial central character exactly when it
  is right `Z`-invariant.
* `TauCeti.HasCentralCharacter.character_unique_of_nonzero`: a nonzero function has at most one
  central character.
* `TauCeti.centralCharacterSubmodule_eq_iInf_eigenspace`: the functions with central character `χ`
  are the intersection of the eigenspaces of right translation by `z ∈ Z` for the eigenvalues `χ z`.
* `TauCeti.iSupIndep_centralCharacterSubmodule`: the spaces for distinct characters are independent.
* `TauCeti.HasCentralCharacter.rightTranslate`: for central `Z`, right translates keep the central
  character.
* `TauCeti.exists_ne_zero_leftInvariant_hasCentralCharacter_iff`: `χ` is the central character of a
  nonzero left `Γ`-invariant function exactly when it is trivial on `Γ ∩ Z`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

namespace TauCeti

variable {G k : Type*} [Group G]

section CommSemiring

variable [CommSemiring k]

/-- The function `f` on `G` **has central character `χ`** for the subgroup `Z` if
`f (g * z) = χ z * f g` for all `z ∈ Z` and `g ∈ G`. The subgroup is not required to be central;
centrality enters in the stability under right translation,
`TauCeti.HasCentralCharacter.rightTranslate`. -/
def HasCentralCharacter (Z : Subgroup G) (χ : Z →* kˣ) (f : G → k) : Prop :=
  ∀ (z : Z) (g : G), f (g * z) = χ z * f g

variable {Z : Subgroup G} {χ χ' : Z →* kˣ} {f f' : G → k}

theorem hasCentralCharacter_iff :
    HasCentralCharacter Z χ f ↔ ∀ (z : Z) (g : G), f (g * z) = χ z * f g :=
  Iff.rfl

namespace HasCentralCharacter

theorem apply_mul (hf : HasCentralCharacter Z χ f) (z : Z) (g : G) : f (g * z) = χ z * f g :=
  hf z g

/-- On `Z` itself, a function with central character `χ` is the multiple `f 1 • χ` of `χ`. -/
theorem apply_coe (hf : HasCentralCharacter Z χ f) (z : Z) : f z = χ z * f 1 := by
  simpa using hf z 1

/-- The support of a function with a central character is stable under `Z`. -/
theorem apply_mul_eq_zero_iff (hf : HasCentralCharacter Z χ f) (z : Z) (g : G) :
    f (g * z) = 0 ↔ f g = 0 := by
  rw [hf z g, Units.mul_right_eq_zero]

variable (Z χ) in
/-- The zero function has every central character. -/
@[simp]
protected theorem zero : HasCentralCharacter Z χ (0 : G → k) := fun _ _ ↦ by simp

protected theorem add (hf : HasCentralCharacter Z χ f) (hf' : HasCentralCharacter Z χ f') :
    HasCentralCharacter Z χ (f + f') := fun z g ↦ by
  simp only [Pi.add_apply, hf z g, hf' z g, mul_add]

protected theorem smul (c : k) (hf : HasCentralCharacter Z χ f) :
    HasCentralCharacter Z χ (c • f) := fun z g ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hf z g, mul_left_comm]

/-- Central characters multiply under pointwise multiplication of functions. -/
protected theorem mul (hf : HasCentralCharacter Z χ f) (hf' : HasCentralCharacter Z χ' f') :
    HasCentralCharacter Z (χ * χ') (f * f') := fun z g ↦ by
  simp only [Pi.mul_apply, hf z g, hf' z g, mul_apply, Units.val_mul, mul_mul_mul_comm]

/-- Applying a monoid homomorphism `φ` to the values of a function with central character `χ` gives
a function with central character `φ ∘ χ`. -/
protected theorem map {k' : Type*} [CommSemiring k'] (φ : k →* k')
    (hf : HasCentralCharacter Z χ f) :
    HasCentralCharacter Z ((Units.map φ).comp χ) (φ ∘ f) := fun z g ↦ by
  simp [hf z g]

/-- A central character for `Z` restricts to one for a smaller subgroup. -/
theorem mono {Z' : Subgroup G} (h : Z' ≤ Z) (hf : HasCentralCharacter Z χ f) :
    HasCentralCharacter Z' (χ.comp (Subgroup.inclusion h)) f :=
  fun z g ↦ hf (Subgroup.inclusion h z) g

/-- Left translation keeps the central character, for any subgroup `Z`. -/
theorem leftTranslate (hf : HasCentralCharacter Z χ f) (x : G) :
    HasCentralCharacter Z χ fun g ↦ f (x * g) := fun z g ↦ by
  simp only [← mul_assoc, hf z (x * g)]

/-- Right translation by an element that commutes with `Z` keeps the central character. -/
theorem rightTranslate_of_mem_centralizer (hf : HasCentralCharacter Z χ f) {y : G}
    (hy : y ∈ Subgroup.centralizer (Z : Set G)) :
    HasCentralCharacter Z χ fun g ↦ f (g * y) := fun z g ↦ by
  simp only [mul_assoc, Subgroup.mem_centralizer_iff.1 hy z z.property]
  rw [← mul_assoc, hf z (g * y)]

/-- If `Z` is central, then right translation by every element keeps the central character. -/
theorem rightTranslate (hf : HasCentralCharacter Z χ f) (hZ : Z ≤ Subgroup.center G) (y : G) :
    HasCentralCharacter Z χ fun g ↦ f (g * y) :=
  hf.rightTranslate_of_mem_centralizer <|
    Subgroup.mem_centralizer_iff.2 fun _ hz ↦ (Subgroup.mem_center_iff.1 (hZ hz) y).symm

/-- If `Z` is central, then the central character may be read off on the left. -/
theorem apply_mul_left (hf : HasCentralCharacter Z χ f) (hZ : Z ≤ Subgroup.center G) (z : Z)
    (g : G) : f (z * g) = χ z * f g := by
  rw [← Subgroup.mem_center_iff.1 (hZ z.property) g, hf z g]

/-- If `Z` is all of `G`, then a function with central character `χ` is the multiple `f 1 • χ`
of `χ`. -/
theorem eq_smul_of_eq_top (hf : HasCentralCharacter Z χ f) (hZ : Z = ⊤) :
    f = f 1 • fun g ↦ (χ ⟨g, hZ ▸ Subgroup.mem_top g⟩ : k) :=
  funext fun g ↦ (hf.apply_coe ⟨g, _⟩).trans (mul_comm _ _)

end HasCentralCharacter

/-- A character of `G` has as central character its own restriction to `Z`. -/
theorem hasCentralCharacter_val (Z : Subgroup G) (ψ : G →* kˣ) :
    HasCentralCharacter Z (ψ.comp Z.subtype) fun g ↦ (ψ g : k) := fun z g ↦ by
  simp [mul_comm]

/-- If `Z` acts on a vector `v` of a representation through `χ`, then the matrix coefficients at `v`
have central character `χ`. -/
theorem hasCentralCharacter_matrixCoefficient {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ : Representation k G V} {v : V} (hv : ∀ z : Z, ρ z v = (χ z : k) • v) (l : Module.Dual k V) :
    HasCentralCharacter Z χ (ρ.matrixCoefficient l v) := fun z g ↦ by
  simp [Representation.matrixCoefficient_apply, hv]

/-- A function has trivial central character exactly when it is right `Z`-invariant. -/
theorem hasCentralCharacter_one_iff :
    HasCentralCharacter Z 1 f ↔ ∀ (z : Z) (g : G), f (g * z) = f g := by
  simp [hasCentralCharacter_iff]

/-- Constant functions have trivial central character. -/
@[simp]
theorem hasCentralCharacter_one_const (Z : Subgroup G) (c : k) :
    HasCentralCharacter Z 1 (Function.const G c) := fun _ _ ↦ by simp

variable (Z χ) in
/-- The functions on `G` with central character `χ`, as a submodule of all functions. -/
def centralCharacterSubmodule : Submodule k (G → k) where
  carrier := {f | HasCentralCharacter Z χ f}
  zero_mem' := HasCentralCharacter.zero Z χ
  add_mem' hf hf' := HasCentralCharacter.add hf hf'
  smul_mem' c _ hf := HasCentralCharacter.smul c hf

@[simp]
theorem mem_centralCharacterSubmodule :
    f ∈ centralCharacterSubmodule Z χ ↔ HasCentralCharacter Z χ f :=
  Iff.rfl

/-- If `Z` is central, then the functions with central character `χ` are stable under every right
translation `f ↦ (g ↦ f (g * y))`. -/
theorem centralCharacterSubmodule_le_comap_funLeft (hZ : Z ≤ Subgroup.center G) (y : G) :
    centralCharacterSubmodule Z χ ≤
      (centralCharacterSubmodule Z χ).comap (LinearMap.funLeft k k (· * y)) :=
  fun _ hf ↦ HasCentralCharacter.rightTranslate hf hZ y

variable (χ) in
/-- **Right translation on functions with a central character.** If `Z` is central, then `G` acts on
the functions with central character `χ` by `(R(y) f)(g) = f (g * y)`. -/
def centralCharacterRepresentation (hZ : Z ≤ Subgroup.center G) :
    Representation k G (centralCharacterSubmodule Z χ) :=
  (Representation.rightRegular k G k).subrepresentation (centralCharacterSubmodule Z χ)
    fun y ↦ by
      simpa only [Representation.rightRegular_eq_funLeft] using
        centralCharacterSubmodule_le_comap_funLeft hZ y

@[simp]
theorem centralCharacterRepresentation_apply_coe (hZ : Z ≤ Subgroup.center G) (y : G)
    (f : centralCharacterSubmodule Z χ) (g : G) :
    (centralCharacterRepresentation χ hZ y f : G → k) g = (f : G → k) (g * y) :=
  Representation.rightRegular_apply y (f : G → k) g

/-- The inclusion of the functions with central character `χ` into all functions intertwines
`TauCeti.centralCharacterRepresentation` with right translation. -/
theorem subtype_comp_centralCharacterRepresentation (hZ : Z ≤ Subgroup.center G) (y : G) :
    (centralCharacterSubmodule Z χ).subtype ∘ₗ centralCharacterRepresentation χ hZ y =
      Representation.rightRegular k G k y ∘ₗ (centralCharacterSubmodule Z χ).subtype := by
  ext
  simp

/-- The subgroup `Z` acts on the functions with central character `χ` through `χ`. -/
@[simp]
theorem centralCharacterRepresentation_apply_of_mem (hZ : Z ≤ Subgroup.center G) (z : Z)
    (f : centralCharacterSubmodule Z χ) :
    centralCharacterRepresentation χ hZ z f = (χ z : k) • f := by
  ext g
  simpa using HasCentralCharacter.apply_mul (mem_centralCharacterSubmodule.1 f.property) z g

/-- **Level forms with a one-dimensional coefficient module** are the left `Γ`-invariant functions
with a central character: if `Z` acts on the coefficients `k` through `χ`, then the level forms of
level `Z` are the left `Γ`-invariant functions with central character `χ`. -/
theorem mem_levelForms_iff_hasCentralCharacter {Γ : Subgroup G} {ρ : Representation k Zᵐᵒᵖ k}
    (hρ : ∀ z c, ρ (MulOpposite.op z) c = χ z * c) :
    f ∈ ρ.levelForms Γ ↔ (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ HasCentralCharacter Z χ f := by
  simp only [Representation.mem_levelForms_iff, hρ, hasCentralCharacter_iff]

/-- If `χ` is trivial on `Γ ∩ Z`, then some left `Γ`-invariant function with central character `χ`
takes the value `1` at the identity: the function `γ z ↦ χ z` on `Γ Z`, extended by zero. This holds
for any subgroup `Z`, central or not. -/
theorem exists_leftInvariant_hasCentralCharacter {Γ : Subgroup G}
    (hχ : ∀ z : Z, (z : G) ∈ Γ → χ z = 1) :
    ∃ f : G → k, f 1 = 1 ∧ (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ HasCentralCharacter Z χ f := by
  classical
  -- Coinduce the trivial representation of `Γ` at character level `χ`, prescribing the value `1`
  -- on the double coset `Γ Z` of the identity and `0` on the others.
  let q₁ := DoubleCoset.mk Γ.subtype.range Z 1
  let c := Function.update (fun q ↦ q.out) q₁ 1
  have hc₁ : c q₁ = 1 := Function.update_self ..
  have hc (q) : DoubleCoset.mk Γ.subtype.range Z (c q) = q := by
    by_cases hq : q = q₁
    · rw [hq, hc₁]
    · rw [show c q = q.out from Function.update_of_ne hq .., DoubleCoset.out_eq']
  obtain ⟨F, hF⟩ := (Representation.mem_range_weightSpaceCoindEval_iff
    (Representation.trivial k Γ k) Γ.subtype ((Units.coeHom k).comp χ) hc
    (m := Pi.single q₁ 1)).2 fun q γ z h ↦ by
      by_cases hq : q = q₁
      · -- Here `γ z = 1`, so `z = γ⁻¹` lies in `Γ ∩ Z`.
        rw [hq, hc₁, mul_one, Subgroup.coe_subtype] at h
        simp [hχ z (eq_inv_of_mul_eq_one_right h ▸ Γ.inv_mem γ.property)]
      · rw [Pi.single_eq_of_ne hq, map_zero, smul_zero]
  have h1 := congrFun hF q₁
  rw [Representation.weightSpaceCoindEval_apply, hc₁, Pi.single_eq_same] at h1
  refine ⟨F.val.val, h1, fun γ hγ g ↦ ?_, fun z g ↦ ?_⟩
  · simpa using Representation.mem_coindV.1 F.val.property ⟨γ, hγ⟩ g
  · simpa using Representation.mem_weightSpace_coind_comp_subtype_iff.1 F.property z g

end CommSemiring

/-- An additive character `ℓ` of `G` that is nonzero on `Z`, such as `log |·|` on the ideles, has no
central character: its translates by `z ∈ Z` are `ℓ + ℓ z`, so it is only a generalized
eigenfunction of `Z`. -/
theorem not_hasCentralCharacter_of_map_mul_eq_add [CommRing k] {Z : Subgroup G} {ℓ : G → k}
    (hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h) {z : Z} (hz : ℓ z ≠ 0)
    (χ : Z →* kˣ) : ¬HasCentralCharacter Z χ ℓ := fun h ↦ by
  have h1 : ℓ 1 = 0 := by simpa using hℓ 1 1
  exact hz <| by rw [h.apply_coe z, h1, mul_zero]

/-- **Functions with a central character form a joint eigenspace.** The functions with central
character `χ` form the intersection, over `z ∈ Z`, of the eigenspaces of right translation by `z`
for the eigenvalue `χ z`. -/
theorem centralCharacterSubmodule_eq_iInf_eigenspace [CommRing k] (Z : Subgroup G) (χ : Z →* kˣ) :
    centralCharacterSubmodule Z χ =
      ⨅ z : Z, Module.End.eigenspace (LinearMap.funLeft k k (· * (z : G))) (χ z : k) := by
  ext f
  simp [hasCentralCharacter_iff, funext_iff]

section NoZeroDivisors

variable [CommRing k] [NoZeroDivisors k] {Z : Subgroup G} {χ χ' : Z →* kˣ} {f : G → k}

namespace HasCentralCharacter

/-- If `f` does not vanish at `g` and takes the same value at `g * z`, then its central character is
trivial at `z`. -/
theorem eq_one_of_apply_mul_eq (hf : HasCentralCharacter Z χ f) {z : Z} {g : G} (hg : f g ≠ 0)
    (h : f (g * z) = f g) : χ z = 1 :=
  Units.ext <| mul_right_cancel₀ hg <| by rw [← hf z g, h, Units.val_one, one_mul]

/-- A nonzero function has at most one central character. -/
theorem character_unique_of_nonzero (hf : HasCentralCharacter Z χ f)
    (hf' : HasCentralCharacter Z χ' f) (h0 : f ≠ 0) : χ = χ' := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  exact MonoidHom.ext fun z ↦ Units.ext <| mul_right_cancel₀ hg <| by rw [← hf z g, hf' z g]

/-- If `Z` is central, then the central character of a nonzero function invariant under left
translation by `Γ` is trivial on `Γ ∩ Z`. -/
theorem eq_one_of_leftInvariant {Γ : Subgroup G} (hf : HasCentralCharacter Z χ f)
    (hZ : Z ≤ Subgroup.center G) (hΓ : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) (h0 : f ≠ 0) {z : Z}
    (hz : (z : G) ∈ Γ) : χ z = 1 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  refine hf.eq_one_of_apply_mul_eq hg ?_
  rw [Subgroup.mem_center_iff.1 (hZ z.property) g, hΓ z hz g]

end HasCentralCharacter

/-- A nonzero constant function has central character `χ` only for `χ = 1`. -/
theorem hasCentralCharacter_const_iff {c : k} (hc : c ≠ 0) :
    HasCentralCharacter Z χ (Function.const G c) ↔ χ = 1 := by
  refine ⟨fun h ↦ h.character_unique_of_nonzero (hasCentralCharacter_one_const Z c) ?_, ?_⟩
  · exact Function.ne_iff.2 ⟨1, hc⟩
  · rintro rfl
    exact hasCentralCharacter_one_const Z c

/-- **Independence of central characters**: the spaces of functions with central character `χ`, for
`χ` running over the characters of `Z`, are independent. -/
theorem iSupIndep_centralCharacterSubmodule (Z : Subgroup G) :
    iSupIndep fun χ : Z →* kˣ ↦ centralCharacterSubmodule Z χ := by
  cases subsingleton_or_nontrivial k
  · exact fun _ ↦ disjoint_of_subsingleton
  have := NoZeroDivisors.to_isDomain k
  simpa only [centralCharacterSubmodule_eq_iInf_eigenspace, MonoidHom.comp_apply,
    Subgroup.subtype_apply, Representation.rightRegular_eq_funLeft] using
    iSupIndep_iInf_eigenspace_unitHom (ρ := (Representation.rightRegular k G k).comp Z.subtype)

/-- For central `Z`, a character `χ` is the central character of a nonzero left `Γ`-invariant
function exactly when it is trivial on `Γ ∩ Z`. -/
theorem exists_ne_zero_leftInvariant_hasCentralCharacter_iff [Nontrivial k] {Γ : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) :
    (∃ f : G → k, f ≠ 0 ∧ (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) ∧ HasCentralCharacter Z χ f) ↔
      ∀ z : Z, (z : G) ∈ Γ → χ z = 1 := by
  refine ⟨fun ⟨f, h0, hΓ, hf⟩ z hz ↦ hf.eq_one_of_leftInvariant hZ hΓ h0 hz, fun h ↦ ?_⟩
  obtain ⟨f, h1, hΓ, hf⟩ := exists_leftInvariant_hasCentralCharacter (k := k) h
  exact ⟨f, fun h0 ↦ by simp [h0] at h1, hΓ, hf⟩

end NoZeroDivisors

end TauCeti
