/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Abelian.PrimarySubfield
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField

/-!
# Primary layers of ray class fields

For prime `p`, `primaryRayClassField` gives Rubin's `K(q)` at the finite-only
modulus of a prime ideal `q` not dividing `p`, and `K(1)` at the trivial modulus
(*Euler Systems*, IV, §1).
Using `primarySubfield`, `le_primaryRayClassField_iff` characterizes the contained
subfields by their `p`-power degree and `primaryRayClassField_mono` gives inclusions
for dividing moduli. Using `finrank_rayClassField`, `finrank_primaryRayClassField`
computes the degree as the `ordProj` of the ray class number, and
`primaryRayClassField_eq_bot_iff_not_dvd` detects triviality by divisibility.
-/

public section

open scoped Nat
open NumberField IntermediateField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- The primary subfield of the ray class field of `𝔪`, viewed in `SeparableClosure K`.
For prime `p`, it is the maximal subextension of `p`-power degree. -/
noncomputable def primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  lift (primarySubfield K (rayClassField 𝔪) p)

/-- The primary ray class field is the lift of the primary subfield of the full ray class field. -/
theorem primaryRayClassField_def (𝔪 : Modulus K) (p : ℕ) :
    primaryRayClassField 𝔪 p =
      lift (primarySubfield K (rayClassField 𝔪) p) := (rfl)

/-- The primary ray class field is contained in the full ray class field. -/
@[simp] theorem primaryRayClassField_le_rayClassField (𝔪 : Modulus K) (p : ℕ) :
    primaryRayClassField 𝔪 p ≤ rayClassField 𝔪 :=
  (primaryRayClassField_def 𝔪 p).symm ▸ lift_le _

/-- The primary ray class field is finite over the base. -/
instance finiteDimensional_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    FiniteDimensional K (primaryRayClassField 𝔪 p) :=
  (primaryRayClassField_def 𝔪 p).symm ▸
    (liftAlgEquiv (primarySubfield K (rayClassField 𝔪) p)).toLinearEquiv.finiteDimensional

/-- The primary ray class field is a number field. -/
instance numberField_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    NumberField (primaryRayClassField 𝔪 p) :=
  NumberField.of_module_finite K _

/-- The primary ray class field is abelian Galois over the base. -/
instance isAbelianGalois_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    IsAbelianGalois K (primaryRayClassField 𝔪 p) :=
  IsAbelianGalois.of_algHom (inclusion (primaryRayClassField_le_rayClassField 𝔪 p))

-- Not a simp lemma: it expands membership into a quantified fixed-point condition.
/-- Membership in the primary ray class field means membership in the full ray class field
and being fixed there by the indicated powers. -/
theorem mem_primaryRayClassField_iff {𝔪 : Modulus K} {p : ℕ} {x : SeparableClosure K} :
    x ∈ primaryRayClassField 𝔪 p ↔ ∃ hx : x ∈ rayClassField 𝔪,
      ∀ σ : Gal(rayClassField 𝔪/K),
        (σ ^ ordProj[p] (Nat.card (RayClassGroup 𝔪))) ⟨x, hx⟩ = ⟨x, hx⟩ := by
  rw [primaryRayClassField_def, ← finrank_rayClassField]
  simp only [← mem_primarySubfield_iff]
  exact ⟨fun h ↦ ⟨lift_le _ h, (mem_lift ⟨x, lift_le _ h⟩).mp h⟩,
    fun ⟨hx, h⟩ ↦ (mem_lift ⟨x, hx⟩).mpr h⟩

-- Not a simp lemma: it expands inclusion into an existential degree condition.
/-- For prime `p`, the primary ray class field is the largest ray subextension
of `p`-power degree. -/
theorem le_primaryRayClassField_iff {𝔪 : Modulus K} {p : ℕ} (hp : p.Prime)
    {E : IntermediateField K (SeparableClosure K)} :
    E ≤ primaryRayClassField 𝔪 p ↔ E ≤ rayClassField 𝔪 ∧ ∃ n : ℕ, Module.finrank K E = p ^ n := by
  rw [primaryRayClassField_def, E.le_lift_primarySubfield_iff hp]

/-- Divisibility of moduli gives inclusion of their primary ray class fields. -/
theorem primaryRayClassField_mono {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫) (p : ℕ) :
    primaryRayClassField 𝔪 p ≤ primaryRayClassField 𝔫 p := by
  simpa only [primaryRayClassField_def] using
    (rayClassField 𝔪).lift_primarySubfield_mono (rayClassField_mono h) p

/-- The degree of the primary ray class field is `ordProj[p]` of the ray class number,
which is `1` when `p` is not prime. -/
theorem finrank_primaryRayClassField (𝔪 : Modulus K) (p : ℕ) :
    Module.finrank K (primaryRayClassField 𝔪 p) = ordProj[p] (Nat.card (RayClassGroup 𝔪)) := by
  rw [primaryRayClassField_def,
    ← (liftAlgEquiv (primarySubfield K (rayClassField 𝔪) p)).toLinearEquiv.finrank_eq,
    finrank_primarySubfield, finrank_rayClassField]

/-- The primary ray class field is bottom exactly when `ordProj[p]` of the ray class number
is one. -/
@[simp] theorem primaryRayClassField_eq_bot_iff {𝔪 : Modulus K} {p : ℕ} :
    primaryRayClassField 𝔪 p = ⊥ ↔ ordProj[p] (Nat.card (RayClassGroup 𝔪)) = 1 := by
  rw [← finrank_primaryRayClassField, IntermediateField.finrank_eq_one_iff]

/-- For prime `p`, the primary ray class field is `⊥` exactly when `p` does not divide the
order of `RayClassGroup 𝔪`. -/
theorem primaryRayClassField_eq_bot_iff_not_dvd {𝔪 : Modulus K} {p : ℕ} (hp : p.Prime) :
    primaryRayClassField 𝔪 p = ⊥ ↔ ¬ p ∣ Nat.card (RayClassGroup 𝔪) := by
  have hlift : lift (primarySubfield K (rayClassField 𝔪) p) = ⊥ ↔
      primarySubfield K (rayClassField 𝔪) p = ⊥ := by
    simpa only [lift_bot] using lift_inj (primarySubfield K (rayClassField 𝔪) p) ⊥
  rw [primaryRayClassField_def, hlift,
    primarySubfield_eq_bot_iff_not_dvd hp, finrank_rayClassField]

end TauCeti.ClassFieldTheory
