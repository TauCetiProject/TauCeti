/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Eigenspace.BaseChange

/-!
# Unitary central characters at a complex embedding

Let `ρ` be a representation of a group `G` over a field `E`, let `ι : E →+* ℂ` be an embedding and
let `ζ : Z →* G` be a homomorphism, in practice with values in the centre, such as the inclusion of
the centre or the scalar matrices in `GL m F`. This file defines the condition that `Z` acts through
a character `ω` with `|ι (ω z)| = 1` for all `z`. For `E = ℂ` and `ι = RingHom.id ℂ` it says that
`ρ` has a unitary central character. Extending the field `E` along `φ` replaces the embedding `ι` by
`ι ∘ φ`.

## Main definitions

* `Representation.HasIotaUnitaryCentralCharacter ι ρ ζ`: `Z` acts through a character with values of
  absolute value `1` at `ι`.

## Main results

* `Representation.hasIotaUnitaryCentralCharacter_iff_of_forall_apply_eq_smul`: if `Z` acts on a
  nonzero representation through `ω`, the condition says that `|ι (ω z)| = 1` for all `z`.
* `Representation.HasIotaUnitaryCentralCharacter.of_surjective`,
  `Representation.HasIotaUnitaryCentralCharacter.of_injective`: the condition passes to quotients
  and to subrepresentations.
* `Representation.Equiv.hasIotaUnitaryCentralCharacter_iff`: invariance under equivalences.
* `Representation.HasIotaUnitaryCentralCharacter.charTwist`: twists by characters which are
  unitary at `ι` on `Z`.
* `Representation.HasIotaUnitaryCentralCharacter.dual`: the dual representation.
* `Representation.hasIotaUnitaryCentralCharacter_subtype_range_iff`: the condition only depends on
  the image of `ζ`.
* `Representation.hasIotaUnitaryCentralCharacter_center_iff`: for a general linear group, the
  conditions along the centre and along the scalar matrices agree.
* `Representation.hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff`: the condition for a
  character of `G`.
* `Representation.hasIotaUnitaryCentralCharacter_baseChange_iff`,
  `Representation.hasIotaUnitaryCentralCharacter_baseChangeAlong_iff`: the condition after an
  extension of scalars. In particular the central character of `ℂ ⊗[E, ι] ρ` is unitary exactly when
  that of `ρ` is `ι`-unitary.
-/

public section

open TauCeti
open scoped TensorProduct

namespace Representation

variable {E G Z V W : Type*} [Field E] [Monoid G] [Monoid Z] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] (ι : E →+* ℂ) (ρ : Representation E G V) (ζ : Z →* G)

/-- A representation of `G` over a field `E` has an **`ι`-unitary central character** along
`ζ : Z →* G`, for a field embedding `ι : E →+* ℂ`, if `Z` acts through a character `ω` with
`|ι (ω z)| = 1` for all `z`. In practice `ζ` is the inclusion of the centre or a parametrisation of
it, but its values are not required to be central. For a complex representation and
`ι = RingHom.id ℂ` this says that the central character is unitary. -/
def HasIotaUnitaryCentralCharacter : Prop :=
  ∃ ω : Z →* Eˣ, (∀ z v, ρ (ζ z) v = (ω z : E) • v) ∧ ∀ z, ‖ι (ω z)‖ = 1

/-- Unfolding of `Representation.HasIotaUnitaryCentralCharacter`. -/
theorem hasIotaUnitaryCentralCharacter_iff : HasIotaUnitaryCentralCharacter ι ρ ζ ↔
    ∃ ω : Z →* Eˣ, (∀ z v, ρ (ζ z) v = (ω z : E) • v) ∧ ∀ z, ‖ι (ω z)‖ = 1 :=
  .rfl

variable {ι ρ ζ}

/-- The central character of the zero representation is `ι`-unitary. -/
theorem hasIotaUnitaryCentralCharacter_of_subsingleton [Subsingleton V] :
    HasIotaUnitaryCentralCharacter ι ρ ζ :=
  ⟨1, fun _ _ ↦ Subsingleton.elim _ _, by simp⟩

/-- If `Z` acts on a nonzero representation through `ω`, then the central character is `ι`-unitary
exactly when `|ι (ω z)| = 1` for all `z`. -/
theorem hasIotaUnitaryCentralCharacter_iff_of_forall_apply_eq_smul [Nontrivial V] {ω : Z →* Eˣ}
    (hω : ∀ z v, ρ (ζ z) v = (ω z : E) • v) :
    HasIotaUnitaryCentralCharacter ι ρ ζ ↔ ∀ z, ‖ι (ω z)‖ = 1 := by
  refine ⟨fun ⟨ω', hω', h⟩ z ↦ ?_, fun h ↦ ⟨ω, hω, h⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [smul_left_injective E hv ((hω z v).symm.trans (hω' z v)), h]

/-- An `ι`-unitary central character passes to quotients. -/
theorem HasIotaUnitaryCentralCharacter.of_surjective (h : HasIotaUnitaryCentralCharacter ι ρ ζ)
    {σ : Representation E G W} (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f) :
    HasIotaUnitaryCentralCharacter ι σ ζ := by
  obtain ⟨ω, hω, hω1⟩ := h
  refine ⟨ω, fun z w ↦ ?_, hω1⟩
  obtain ⟨v, rfl⟩ := hf w
  rw [← f.isIntertwining, hω, map_smul]

/-- An `ι`-unitary central character passes to subrepresentations. -/
theorem HasIotaUnitaryCentralCharacter.of_injective {σ : Representation E G W}
    (h : HasIotaUnitaryCentralCharacter ι σ ζ) (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) : HasIotaUnitaryCentralCharacter ι ρ ζ := by
  obtain ⟨ω, hω, hω1⟩ := h
  exact ⟨ω, fun z v ↦ hf (by rw [f.isIntertwining, hω, map_smul]), hω1⟩

/-- Equivalent representations have `ι`-unitary central characters together. -/
theorem Equiv.hasIotaUnitaryCentralCharacter_iff {σ : Representation E G W} (e : ρ.Equiv σ) :
    HasIotaUnitaryCentralCharacter ι ρ ζ ↔ HasIotaUnitaryCentralCharacter ι σ ζ :=
  ⟨fun h ↦ h.of_surjective e.toIntertwiningMap e.surjective,
    fun h ↦ h.of_injective e.toIntertwiningMap e.injective⟩

/-- Twisting by a character of `G` whose values on `Z` have absolute value `1` at `ι` preserves
`ι`-unitarity of the central character. -/
theorem HasIotaUnitaryCentralCharacter.charTwist (h : HasIotaUnitaryCentralCharacter ι ρ ζ)
    {χ : G →* Eˣ} (hχ : ∀ z, ‖ι (χ (ζ z))‖ = 1) :
    HasIotaUnitaryCentralCharacter ι (Representation.charTwist χ ρ) ζ := by
  obtain ⟨ω, hω, hω1⟩ := h
  exact ⟨χ.comp ζ * ω, fun z v ↦ by simp [hω, smul_smul], fun z ↦ by simp [hχ, hω1]⟩

/-- The central character of the dual representation is the inverse of that of `ρ`, so it is
`ι`-unitary if that of `ρ` is. -/
theorem HasIotaUnitaryCentralCharacter.dual {G : Type*} [Group G] {ρ : Representation E G V}
    {ζ : Z →* G} (h : HasIotaUnitaryCentralCharacter ι ρ ζ) :
    HasIotaUnitaryCentralCharacter ι ρ.dual ζ := by
  obtain ⟨ω, hω, hω1⟩ := h
  refine ⟨ω⁻¹, fun z l ↦ LinearMap.ext fun v ↦ ?_, fun z ↦ by simp [hω1]⟩
  have hv : ρ (ζ z)⁻¹ v = (ω z : E)⁻¹ • v := by
    rw [eq_inv_smul_iff₀ (ω z).ne_zero, ← hω, self_inv_apply]
  simp [dual_apply, Module.Dual.transpose_apply, hv]

/-- **Parametrisations of a subgroup.** The condition along a homomorphism `ζ : Z →* G` of groups
only depends on the image of `ζ`: it is the condition along the inclusion of this subgroup. -/
theorem hasIotaUnitaryCentralCharacter_subtype_range_iff {G Z : Type*} [Group G] [Group Z]
    {ρ : Representation E G V} {ζ : Z →* G} :
    HasIotaUnitaryCentralCharacter ι ρ ζ.range.subtype ↔ HasIotaUnitaryCentralCharacter ι ρ ζ := by
  refine ⟨fun ⟨ω, hω, h⟩ ↦ ⟨ω.comp ζ.rangeRestrict,
    fun z v ↦ by simpa using hω (ζ.rangeRestrict z) v, fun _ ↦ h _⟩, fun ⟨ω, hω, h⟩ ↦ ?_⟩
  cases subsingleton_or_nontrivial V with
  | inl _ => exact hasIotaUnitaryCentralCharacter_of_subsingleton
  | inr _ =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hker : ζ.rangeRestrict.ker ≤ ω.ker := fun z hz ↦ by
      rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hz
      refine Units.ext (smul_left_injective E hv ?_)
      simpa [hz] using (hω z v).symm
    have hlift (z : Z) : ζ.rangeRestrict.liftOfSurjective ζ.rangeRestrict_surjective ⟨ω, hker⟩
        (ζ.rangeRestrict z) = ω z := MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ω, hker⟩ z
    refine ⟨ζ.rangeRestrict.liftOfSurjective ζ.rangeRestrict_surjective ⟨ω, hker⟩, fun y v ↦ ?_,
      fun y ↦ ?_⟩ <;> obtain ⟨z, rfl⟩ := ζ.rangeRestrict_surjective y
    · rw [hlift, Subgroup.subtype_apply, MonoidHom.coe_rangeRestrict, hω]
    · rw [hlift, h]

/-- For `GL m R`, an `ι`-unitary central character along the inclusion of the centre is the same as
one along the scalar matrices. -/
theorem hasIotaUnitaryCentralCharacter_center_iff {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {ρ : Representation E (Matrix.GeneralLinearGroup m R) V} :
    HasIotaUnitaryCentralCharacter ι ρ
        (Subgroup.center (Matrix.GeneralLinearGroup m R)).subtype ↔
      HasIotaUnitaryCentralCharacter ι ρ (Matrix.GeneralLinearGroup.scalar m) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar,
    hasIotaUnitaryCentralCharacter_subtype_range_iff]

/-- The line of a character `χ` of `G` has an `ι`-unitary central character exactly when the values
of `χ ∘ ζ` have absolute value `1` at `ι`. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff {χ : G →* Eˣ} :
    HasIotaUnitaryCentralCharacter ι (ofLinearCharacter χ) ζ ↔ ∀ z, ‖ι (χ (ζ z))‖ = 1 :=
  hasIotaUnitaryCentralCharacter_iff_of_forall_apply_eq_smul (ω := χ.comp ζ) (by simp)

/-- **The central character after an extension of scalars.** For an extension of fields `E'` of `E`,
the central character of `E' ⊗[E] ρ` is unitary at `ι` exactly when that of `ρ` is unitary at the
restriction of `ι` to `E`. The form for a homomorphism of fields is
`Representation.hasIotaUnitaryCentralCharacter_baseChangeAlong_iff`. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_baseChange_iff {E' : Type*} [Field E'] [Algebra E E']
    {ι : E' →+* ℂ} :
    HasIotaUnitaryCentralCharacter ι (ρ.baseChange E') ζ ↔
      HasIotaUnitaryCentralCharacter (ι.comp (algebraMap E E')) ρ ζ := by
  constructor
  · rintro ⟨ω, hω, hω1⟩
    cases subsingleton_or_nontrivial V with
    | inl _ => exact hasIotaUnitaryCentralCharacter_of_subsingleton
    | inr _ =>
      have hinj := Module.FaithfullyFlat.tensorProduct_mk_injective (A := E) (B := E') V
      -- For `v₀ ≠ 0` the vector `1 ⊗ v₀` has the eigenvalue `ω z`, which therefore lies in `E`.
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
      obtain ⟨ω₀, rfl, -⟩ := (ω.existsUnique_comp_eq_iff_of_injective
          (Units.map (algebraMap E E' : E →* E'))
          (Units.map_injective (algebraMap E E').injective)).2 fun z ↦ by
        have hz : Module.End.HasEigenvector ((ρ (ζ z)).baseChange E') (ω z : E') (1 ⊗ₜ v₀) :=
          Module.End.hasEigenvector_iff.2
            ⟨Module.End.mem_eigenspace_iff.2 (by rw [← baseChange_apply, hω]),
              (map_ne_zero_iff (TensorProduct.mk E E' V 1) hinj).2 hv₀⟩
        obtain ⟨c, hc, -⟩ := Module.End.hasEigenvector_baseChange_one_tmul_iff.1 hz
        exact (mem_range_iff_exists_units_map_eq (algebraMap E E') (ω z)).1 ⟨c, hc⟩
      refine ⟨ω₀, fun z v ↦ hinj ?_, by simpa using hω1⟩
      simpa only [baseChange_apply, LinearMap.baseChange_tmul, MonoidHom.comp_apply, Units.coe_map,
        MonoidHom.coe_ofClass, algebraMap_smul, ← TensorProduct.tmul_smul,
        TensorProduct.mk_apply] using hω z (1 ⊗ₜ v)
  · rintro ⟨ω, hω, hω1⟩
    refine ⟨(Units.map (algebraMap E E' : E →* E')).comp ω, fun z v ↦ ?_, by simpa using hω1⟩
    induction v using TensorProduct.inductionOn with
    | tmul c v =>
      rw [baseChange_apply, LinearMap.baseChange_tmul, hω, TensorProduct.tmul_smul,
        ← algebraMap_smul E' (ω z : E)]
      simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]

/-- **The central character after an extension of scalars along a homomorphism.** The central
character after an extension along `φ : E →+* E'` is unitary at `ι` exactly when the original one is
unitary at `ι ∘ φ`. In particular the central character of `ℂ ⊗[E, ι] ρ` is unitary exactly when
that of `ρ` is `ι`-unitary. -/
@[simp]
theorem hasIotaUnitaryCentralCharacter_baseChangeAlong_iff {E' : Type*} [Field E'] {φ : E →+* E'}
    {ι : E' →+* ℂ} :
    HasIotaUnitaryCentralCharacter ι (ρ.baseChangeAlong φ) ζ ↔
      HasIotaUnitaryCentralCharacter (ι.comp φ) ρ ζ :=
  -- The structure homomorphism of the `E`-algebra `E'` is `φ` by definition.
  letI := φ.toAlgebra
  (ρ.baseChangeEquivBaseChangeAlongAlgebraMap
    (B := E')).hasIotaUnitaryCentralCharacter_iff.symm.trans
      hasIotaUnitaryCentralCharacter_baseChange_iff

end Representation
