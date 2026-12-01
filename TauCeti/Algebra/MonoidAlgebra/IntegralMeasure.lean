/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.MonoidAlgebra.Star
import TauCeti.Analysis.RCLike.Basic

/-!
# Integral measures on complex characters

A function on a set of characters is an integral measure if one finitely supported element of
`MonoidAlgebra R G` represents the function via `MonoidAlgebra.lift` at every character in the set.
When the coefficient subring is closed under complex conjugation and the characters are unitary,
conjugating coefficients and inverting basis elements represents complex conjugation.

## Main declarations

* `Subring.IsIntegralMeasure.single` represents a single coefficient times character evaluation.
* `Subring.IsIntegralMeasure.mono` and `Subring.IsIntegralMeasure.congr` restrict the character
  set and replace the function by an equal one on that set.
* `Subring.IsIntegralMeasure` is closed under algebra operations, conjugation, and squared
  modulus.

## References

The integral-measure argument follows [ShortProof](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, in
`grh/src/New/OneLift/HeckeValues/AlgebraicPartIntegrality.lean`.
-/

public noncomputable section

namespace Subring

/-- A character function is an integral measure if it is the evaluation of one integral
monoid-algebra element throughout `S`. -/
def IsIntegralMeasure (R : Subring ℂ) {G : Type*} [Monoid G]
    (S : Set (G →* ℂˣ)) (F : (G →* ℂˣ) → ℂ) : Prop :=
  ∃ μ : MonoidAlgebra R G, ∀ ϑ ∈ S, F ϑ = MonoidAlgebra.lift R ℂ G ((Units.coeHom ℂ).comp ϑ) μ

/-- An integral measure is represented by one monoid-algebra element on all of `S`. -/
theorem isIntegralMeasure_iff {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ} :
    IsIntegralMeasure R S F ↔
      ∃ μ : MonoidAlgebra R G, ∀ ϑ ∈ S,
        F ϑ = MonoidAlgebra.lift R ℂ G ((Units.coeHom ℂ).comp ϑ) μ :=
  (Iff.rfl)

/-- A single term given by an integral coefficient times character evaluation is an integral
measure. -/
theorem IsIntegralMeasure.single {R : Subring ℂ} {G : Type*} [Monoid G]
    (S : Set (G →* ℂˣ)) (g : G) (r : R) :
    IsIntegralMeasure R S (fun ϑ ↦ (r : ℂ) * (ϑ g : ℂ)) :=
  ⟨MonoidAlgebra.single g r, fun ϑ _ ↦ by
    rw [MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
      Subring.smul_def, smul_eq_mul]⟩

/-- An integral measure on `S` also represents the function on a smaller character set. -/
theorem IsIntegralMeasure.mono {R : Subring ℂ} {G : Type*} [Monoid G]
    {S T : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) (hTS : T ⊆ S) : IsIntegralMeasure R T F := by
  obtain ⟨μ, hμ⟩ := hF
  exact ⟨μ, fun ϑ hϑ ↦ hμ ϑ (hTS hϑ)⟩

/-- Replacing a character function by an equal one on `S` preserves integral representability. -/
theorem IsIntegralMeasure.congr {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F F' : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) (h : Set.EqOn F F' S) : IsIntegralMeasure R S F' := by
  obtain ⟨μ, hμ⟩ := hF
  exact ⟨μ, fun ϑ hϑ ↦ (h hϑ).symm.trans (hμ ϑ hϑ)⟩

/-- The zero character function is evaluation of the zero measure. -/
theorem IsIntegralMeasure.zero (R : Subring ℂ) {G : Type*} [Monoid G]
    (S : Set (G →* ℂˣ)) : IsIntegralMeasure R S 0 :=
  ⟨0, by intros; simp⟩

/-- The constant one character function is evaluation of the identity measure. -/
theorem IsIntegralMeasure.one (R : Subring ℂ) {G : Type*} [Monoid G]
    (S : Set (G →* ℂˣ)) : IsIntegralMeasure R S 1 :=
  ⟨1, by intros; simp⟩

/-- The sum of two integral measures is an integral measure. -/
theorem IsIntegralMeasure.add {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F F' : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) (hF' : IsIntegralMeasure R S F') :
    IsIntegralMeasure R S (F + F') := by
  obtain ⟨μ, hμ⟩ := hF
  obtain ⟨ν, hν⟩ := hF'
  refine ⟨μ + ν, fun ϑ hϑ ↦ ?_⟩
  rw [Pi.add_apply, hμ ϑ hϑ, hν ϑ hϑ, map_add]

/-- The negative of an integral measure is an integral measure. -/
theorem IsIntegralMeasure.neg {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) : IsIntegralMeasure R S (-F) := by
  obtain ⟨μ, hμ⟩ := hF
  refine ⟨-μ, fun ϑ hϑ ↦ ?_⟩
  rw [Pi.neg_apply, hμ ϑ hϑ, map_neg]

/-- The difference of two integral measures is an integral measure. -/
theorem IsIntegralMeasure.sub {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F F' : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) (hF' : IsIntegralMeasure R S F') :
    IsIntegralMeasure R S (F - F') := by
  simpa only [sub_eq_add_neg] using hF.add hF'.neg

/-- The pointwise product of integral measures is an integral measure. -/
theorem IsIntegralMeasure.mul {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F F' : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) (hF' : IsIntegralMeasure R S F') :
    IsIntegralMeasure R S (F * F') := by
  obtain ⟨μ, hμ⟩ := hF
  obtain ⟨ν, hν⟩ := hF'
  refine ⟨μ * ν, fun ϑ hϑ ↦ ?_⟩
  rw [Pi.mul_apply, hμ ϑ hϑ, hν ϑ hϑ, map_mul]

/-- A natural power of an integral measure is an integral measure. -/
theorem IsIntegralMeasure.pow {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hF : IsIntegralMeasure R S F) (n : ℕ) : IsIntegralMeasure R S (F ^ n) := by
  obtain ⟨μ, hμ⟩ := hF
  refine ⟨μ ^ n, fun ϑ hϑ ↦ ?_⟩
  rw [Pi.pow_apply, hμ ϑ hϑ, map_pow]

/-- A finite sum of integral measures is an integral measure. -/
theorem IsIntegralMeasure.sum {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {ι : Type*} (t : Finset ι)
    {F : ι → (G →* ℂˣ) → ℂ} (hF : ∀ i ∈ t, IsIntegralMeasure R S (F i)) :
    IsIntegralMeasure R S (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsIntegralMeasure.zero R S
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- A finite product of integral measures is an integral measure. -/
theorem IsIntegralMeasure.prod {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {ι : Type*} (t : Finset ι)
    {F : ι → (G →* ℂˣ) → ℂ} (hF : ∀ i ∈ t, IsIntegralMeasure R S (F i)) :
    IsIntegralMeasure R S (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsIntegralMeasure.one R S
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Conjugation of an integral measure is an integral measure on unitary characters. -/
theorem IsIntegralMeasure.star {R : Subring ℂ} {G : Type*} [Group G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hR : ∀ z ∈ R, Star.star z ∈ R) (hS : ∀ ϑ ∈ S, ∀ u, ‖(ϑ u : ℂ)‖ = 1)
    (hF : IsIntegralMeasure R S F) : IsIntegralMeasure R S (Star.star F) := by
  let : Star R := ⟨fun r ↦ ⟨Star.star (r : ℂ), hR r r.property⟩⟩
  let : StarRing R := Function.Injective.starRing R.subtype Subtype.val_injective
    (fun _ ↦ rfl) (map_add R.subtype) (map_mul R.subtype)
  let : StarModule R ℂ := ⟨fun r z ↦ by
    -- The star on the subring was restricted from `ℂ`. Scalars act by multiplication there.
    have hcoe : ((Star.star r : R) : ℂ) = Star.star (r : ℂ) := rfl
    simpa only [Subring.smul_def, smul_eq_mul, hcoe] using star_mul' (r : ℂ) z⟩
  obtain ⟨μ, hμ⟩ := hF
  refine ⟨Star.star μ, fun ϑ hϑ ↦ ?_⟩
  let χ := (Units.coeHom ℂ).comp ϑ
  let χu := χ.codRestrict (unitary ℂ) fun u ↦
    TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hS ϑ hϑ u)
  have heval : (MonoidAlgebra.starLift R G ℂ χu : MonoidAlgebra R G →ₐ[R] ℂ) =
      MonoidAlgebra.lift R ℂ G χ := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp [χu, MonoidAlgebra.lift_single]
    · exact Subsingleton.elim _ _
  rw [Pi.star_apply, hμ ϑ hϑ]
  simpa only [← StarAlgHom.coe_toAlgHom, heval] using
    (map_star (MonoidAlgebra.starLift R G ℂ χu) μ).symm

/-- Squared modulus of an integral measure is an integral measure on unitary characters. -/
theorem IsIntegralMeasure.norm_sq {R : Subring ℂ} {G : Type*} [Group G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hR : ∀ z ∈ R, Star.star z ∈ R) (hS : ∀ ϑ ∈ S, ∀ u, ‖(ϑ u : ℂ)‖ = 1)
    (hF : IsIntegralMeasure R S F) :
    IsIntegralMeasure R S (fun ϑ ↦ (‖F ϑ‖ : ℂ) ^ 2) := by
  simpa only [Pi.mul_def, Pi.star_apply, Complex.star_def, Complex.mul_conj'] using
    hF.mul (hF.star hR hS)

end Subring
