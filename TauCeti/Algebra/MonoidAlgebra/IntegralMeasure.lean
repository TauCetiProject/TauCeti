/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.MonoidAlgebra.Star
import TauCeti.Algebra.Star.Subring
import TauCeti.Analysis.RCLike.Basic

/-!
# Integral measures on complex characters

A function on a set of characters is an integral measure if one finitely supported element of
`MonoidAlgebra R G` represents the function via `MonoidAlgebra.lift` at every character in the set.
The integral measures on `S` form a subring of the character functions, so they are closed under
the ring operations, finite sums and finite products by the `Subring` API. When the coefficient
subring is closed under complex conjugation and the characters are unitary, conjugating
coefficients and inverting basis elements represents complex conjugation, provided `G` is a group.

## Main declarations

* `Subring.integralMeasures R S` is the subring of integral measures on `S`, and
  `Subring.mem_integralMeasures` unfolds its membership.
* `Subring.single_mem_integralMeasures` represents a single coefficient times character
  evaluation.
* `Subring.integralMeasures_anti` and `Subring.mem_integralMeasures_of_eqOn` restrict the
  character set and replace the function by an equal one on that set.
* `Subring.mem_integralMeasures_iff_exists_sum` characterizes integral measures by finite sums
  of character evaluations along any surjection onto the monoid.
* `Subring.star_mem_integralMeasures` and `Subring.norm_sq_mem_integralMeasures` give closure
  under conjugation and squared modulus, when `G` is a group, `R` is closed under complex
  conjugation and the characters in `S` are unitary.

## References

The integral-measure argument follows [ShortProof](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, in
`grh/src/New/OneLift/HeckeValues/AlgebraicPartIntegrality.lean`.
-/

public noncomputable section

namespace Subring

/-- The integral measures on `S`: the character functions that agree throughout `S` with the
evaluation of one integral monoid-algebra element. This is the preimage, under restriction to
`S`, of the range of evaluation at the characters in `S`. -/
def integralMeasures (R : Subring ℂ) {G : Type*} [Monoid G] (S : Set (G →* ℂˣ)) :
    Subring ((G →* ℂˣ) → ℂ) :=
  (RingHom.pi fun ϑ : S ↦
      (MonoidAlgebra.lift R ℂ G ((Units.coeHom ℂ).comp ϑ.val)).toRingHom).range.comap
    (RingHom.pi fun ϑ : S ↦ Pi.evalRingHom (fun _ ↦ ℂ) ϑ.val)

/-- An integral measure is represented by one monoid-algebra element on all of `S`. -/
@[simp]
theorem mem_integralMeasures {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ} :
    F ∈ R.integralMeasures S ↔
      ∃ μ : MonoidAlgebra R G, ∀ ϑ ∈ S,
        F ϑ = MonoidAlgebra.lift R ℂ G ((Units.coeHom ℂ).comp ϑ) μ :=
  by simp only [integralMeasures, mem_comap, RingHom.mem_range, funext_iff, Subtype.forall,
    RingHom.pi_apply, Pi.evalRingHom_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eq_comm]

/-- A single term given by an integral coefficient times character evaluation is an integral
measure. -/
theorem single_mem_integralMeasures {R : Subring ℂ} {G : Type*} [Monoid G]
    (S : Set (G →* ℂˣ)) (g : G) (r : R) :
    (fun ϑ ↦ (r : ℂ) * (ϑ g : ℂ)) ∈ R.integralMeasures S :=
  mem_integralMeasures.2 ⟨MonoidAlgebra.single g r, fun ϑ _ ↦ by
    simp only [MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
      Subring.smul_def, smul_eq_mul]⟩

/-- An integral measure on `S` also represents the function on a smaller character set. -/
theorem integralMeasures_anti {R : Subring ℂ} {G : Type*} [Monoid G]
    {S T : Set (G →* ℂˣ)} (hTS : T ⊆ S) : R.integralMeasures S ≤ R.integralMeasures T :=
  fun _ hF ↦ by
    obtain ⟨μ, hμ⟩ := mem_integralMeasures.1 hF
    exact mem_integralMeasures.2 ⟨μ, fun ϑ hϑ ↦ hμ ϑ (hTS hϑ)⟩

/-- Replacing a character function by an equal one on `S` preserves integral representability. -/
theorem mem_integralMeasures_of_eqOn {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F F' : (G →* ℂˣ) → ℂ}
    (hF : F ∈ R.integralMeasures S) (h : Set.EqOn F F' S) : F' ∈ R.integralMeasures S := by
  obtain ⟨μ, hμ⟩ := mem_integralMeasures.1 hF
  exact mem_integralMeasures.2 ⟨μ, fun ϑ hϑ ↦ (h hϑ).symm.trans (hμ ϑ hϑ)⟩

/-- Given a surjection `q : A → G`, a function is an integral measure on `S` if and only if one
finite set of points of `A` and one choice of coefficients in `R` represent it throughout `S`. -/
theorem mem_integralMeasures_iff_exists_sum {R : Subring ℂ} {G : Type*} [Monoid G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ} {A : Type*} {q : A → G}
    (hq : Function.Surjective q) :
    F ∈ R.integralMeasures S ↔
      ∃ s : Finset A, ∃ c : A → R, ∀ ϑ ∈ S, F ϑ = ∑ a ∈ s, (c a : ℂ) * (ϑ (q a) : ℂ) := by
  constructor
  · intro hF
    obtain ⟨μ, hμ⟩ := mem_integralMeasures.1 hF
    refine ⟨μ.coeff.support.map (.ofSurjective q hq), fun a ↦ μ.coeff (q a), fun ϑ hϑ ↦ ?_⟩
    rw [hμ ϑ hϑ, MonoidAlgebra.lift_apply, Finsupp.sum, Finset.sum_map]
    simp only [Function.Embedding.ofSurjective, Function.Embedding.coeFn_mk,
      Function.surjInv_eq, MonoidHom.comp_apply, Units.coeHom_apply, Subring.smul_def, smul_eq_mul]
  · rintro ⟨s, c, hc⟩
    refine mem_integralMeasures_of_eqOn
      (sum_mem fun a (_ : a ∈ s) ↦ single_mem_integralMeasures S (q a) (c a)) ?_
    intro ϑ hϑ
    rw [Finset.sum_apply, hc ϑ hϑ]

/-- Conjugation of an integral measure is an integral measure, when `G` is a group, the
coefficient subring `R` is closed under complex conjugation and the characters in `S` are
unitary. -/
theorem star_mem_integralMeasures {R : Subring ℂ} {G : Type*} [Group G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hR : ∀ z ∈ R, Star.star z ∈ R) (hS : ∀ ϑ ∈ S, ∀ u, ‖(ϑ u : ℂ)‖ = 1)
    (hF : F ∈ R.integralMeasures S) : Star.star F ∈ R.integralMeasures S := by
  let : StarRing R := (R.toStarSubsemiring hR).starRing
  let : StarModule R ℂ := R.starModuleOfStarMem hR
  obtain ⟨μ, hμ⟩ := mem_integralMeasures.1 hF
  refine mem_integralMeasures.2 ⟨Star.star μ, fun ϑ hϑ ↦ ?_⟩
  let χ := (Units.coeHom ℂ).comp ϑ
  let χu := χ.codRestrict (unitary ℂ) fun u ↦
    TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hS ϑ hϑ u)
  have heval : (MonoidAlgebra.starLift R G ℂ χu : MonoidAlgebra R G →ₐ[R] ℂ) =
      MonoidAlgebra.lift R ℂ G χ := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp [χu, MonoidAlgebra.lift_single]
    · -- Every `R`-algebra homomorphism from `R` to `ℂ` is the structural map.
      exact Subsingleton.elim _ _
  rw [Pi.star_apply, hμ ϑ hϑ]
  simpa only [← StarAlgHom.coe_toAlgHom, heval] using
    (map_star (MonoidAlgebra.starLift R G ℂ χu) μ).symm

/-- Squared modulus of an integral measure is an integral measure, when `G` is a group, the
coefficient subring `R` is closed under complex conjugation and the characters in `S` are
unitary. -/
theorem norm_sq_mem_integralMeasures {R : Subring ℂ} {G : Type*} [Group G]
    {S : Set (G →* ℂˣ)} {F : (G →* ℂˣ) → ℂ}
    (hR : ∀ z ∈ R, Star.star z ∈ R) (hS : ∀ ϑ ∈ S, ∀ u, ‖(ϑ u : ℂ)‖ = 1)
    (hF : F ∈ R.integralMeasures S) :
    (fun ϑ ↦ (‖F ϑ‖ : ℂ) ^ 2) ∈ R.integralMeasures S := by
  simpa only [Pi.mul_def, Pi.star_apply, Complex.star_def, Complex.mul_conj'] using
    mul_mem hF (star_mem_integralMeasures hR hS hF)

end Subring
