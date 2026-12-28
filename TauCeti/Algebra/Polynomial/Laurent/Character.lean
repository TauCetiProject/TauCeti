/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.RingTheory.Ideal.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Character twists on Laurent polynomials

For a monoid acting on a commutative semiring and a character with invariant values,
act on the coefficients and multiply the variable by the character. This realizes all
integral twists at once. Over a field, if all fixed polynomials are constant then
every nonzero stable ideal is the whole ring.
Choose the action locally via `letI A := χ.laurentCharacterAction hχ`. Also install
`letI := A.toMulAction` for fixed points and `letI := A.toSMul` for scalar notation to override
the coefficientwise instances inherited from the additive monoid algebra.
-/

public section

open LaurentPolynomial

namespace MonoidHom

section Semiring

variable {G K : Type*} [Monoid G] [CommSemiring K] [MulSemiringAction G K]
    (χ : G →* Kˣ) (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K))

/-- The action extending the one on coefficients and scaling the variable by `χ`. -/
@[instance_reducible]
noncomputable def laurentCharacterAction (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K)) :
    MulSemiringAction G K[T;T⁻¹] := by
  let act (g : G) := (rescale K (χ g)).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ (MulSemiringAction.toRingHom G K g))
  have act_C (g : G) (a : K) : act g (C a) = C (g • a) := by
    simp [act, mapRingHom_C]
  have act_T (g : G) : act g (T 1) = C (χ g : K) * T 1 := by
    simp [act, mapRingHom_T, rescale_T]
  refine MulSemiringAction.compHom K[T;T⁻¹] (show G →* (K[T;T⁻¹] →+* K[T;T⁻¹]) from
    { toFun := act
      map_one' := LaurentPolynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_
      map_mul' := fun g h => LaurentPolynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_ })
  · simp [act_C, RingHom.one_def]
  · simp [act_T, RingHom.one_def]
  · simp [act_C, RingHom.mul_def, mul_smul]
  · simp only [RingHom.mul_def, RingHom.comp_apply, act_T, map_mul, act_C, hχ, Units.val_mul]
    rw [mul_assoc, mul_left_comm]

/-- The character action transports coefficients by `g` and then rescales by `χ g`. -/
theorem laurentCharacterAction_def (g : G) (f : K[T;T⁻¹]) :
    letI := (laurentCharacterAction χ hχ).toSMul
    g • f = rescale K (χ g)
      (AddMonoidAlgebra.mapRingHom ℤ (MulSemiringAction.toRingHom G K g) f) := by
  -- The scalar action of compHom evaluates the composite ring homomorphism at f.
  rfl

/-- The degree `n` coefficient transforms by the `n`th twist. -/
@[simp] theorem laurentCharacterAction_coeff (g : G) (f : K[T;T⁻¹]) (n : ℤ) :
    letI := (laurentCharacterAction χ hχ).toSMul
    (g • f).coeff n = ((χ g ^ n : Kˣ) : K) * (g • f.coeff n) := by
  rw [laurentCharacterAction_def]
  simp [coeff_rescale, AddMonoidAlgebra.coeff_mapRingHom]

/-- The character action restricts to the given action on constants. -/
@[simp] theorem laurentCharacterAction_C (g : G) (a : K) :
    letI := (laurentCharacterAction χ hχ).toSMul
    g • C a = C (g • a) := by
  apply LaurentPolynomial.ext_iff.mpr
  intro n
  by_cases hn : n = 0 <;> simp [C_apply, hn]

/-- Integral powers of the variable transform by the corresponding character powers. -/
@[simp] theorem laurentCharacterAction_T (g : G) (n : ℤ) :
    letI := (laurentCharacterAction χ hχ).toSMul
    g • T n = C (((χ g ^ n : Kˣ) : K)) * T n := by
  rw [laurentCharacterAction_def]
  simp [mapRingHom_T, rescale_T]

/-- A fixed Laurent polynomial has an invariant coefficient in every twisted degree. -/
theorem laurentCharacterAction_mem_fixedPoints_iff (f : K[T;T⁻¹]) :
    letI := (laurentCharacterAction χ hχ).toMulAction
    f ∈ MulAction.fixedPoints G K[T;T⁻¹] ↔
      ∀ n : ℤ, ∀ g : G, ((χ g ^ n : Kˣ) : K) * (g • f.coeff n) = f.coeff n := by
  constructor
  · intro hf n g
    simpa using LaurentPolynomial.ext_iff.mp (hf g) n
  · intro hf g
    exact LaurentPolynomial.ext_iff.mpr fun n => by rw [laurentCharacterAction_coeff, hf n g]

/-- When all nonzero twists have zero invariants, the only invariants are constants
with invariant coefficient. -/
theorem laurentCharacterAction_fixedPoints
    (hvan : ∀ n : ℤ, n ≠ 0 → ∀ a : K,
      (∀ g : G, ((χ g ^ n : Kˣ) : K) * (g • a) = a) → a = 0) :
    letI := (laurentCharacterAction χ hχ).toMulAction
    MulAction.fixedPoints G K[T;T⁻¹] = C '' MulAction.fixedPoints G K := by
  ext f
  rw [laurentCharacterAction_mem_fixedPoints_iff]
  constructor
  · intro hf
    refine ⟨f.coeff 0, fun g => by simpa using hf 0 g, LaurentPolynomial.ext_iff.mpr ?_⟩
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp [C_apply, hn, hvan n hn _ (hf n)]
  · rintro ⟨a, ha, rfl⟩ n g
    by_cases hn : n = 0 <;> simp [C_apply, hn, ha g]

/-- The character action commutes with scalars whose images are fixed on coefficients. -/
theorem laurentCharacterAction_smulCommClass (R : Type*) [CommSemiring R] [Algebra R K]
    (h : ∀ (g : G) (r : R), g • algebraMap R K r = algebraMap R K r) :
    letI := (laurentCharacterAction χ hχ).toSMul
    SMulCommClass G R K[T;T⁻¹] := by
  let A := laurentCharacterAction χ hχ
  let _ := A.toSMul
  constructor
  intro g a f
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply R K K[T;T⁻¹],
    ← C_eq_algebraMap, smul_mul', laurentCharacterAction_C, h]

end Semiring

variable {G K : Type*} [Monoid G] [Field K] [MulSemiringAction G K]
    (χ : G →* Kˣ) (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K))

/-- A stable nonzero ideal is the whole Laurent ring if the fixed polynomials are
constant. This also applies when the fixed field has not yet been identified. -/
theorem laurentCharacterAction_eq_top_of_stable (I : Ideal K[T;T⁻¹]) (hne : I ≠ ⊥) :
    letI A := laurentCharacterAction χ hχ
    letI := A.toMulAction
    letI := A.toSMul
    MulAction.fixedPoints G K[T;T⁻¹] ⊆ Set.range (C : K →+* K[T;T⁻¹]) →
      (∀ g : G, ∀ f ∈ I, g • f ∈ I) → I = ⊤ := by
  let A := laurentCharacterAction χ hχ
  let := A.toMulAction
  let := A.toSMul
  intro hfix hstable
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  induction f using WellFounded.induction
      (measure (fun f : K[T;T⁻¹] => f.coeff.support.card)).wf with
  | h f ih =>
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
      (mt AddMonoidAlgebra.coeff_eq_zero.mp hf0)
    have hi0 := Finsupp.mem_support_iff.mp hi
    -- Move one term to degree zero and normalize it to one.
    let u := C (f.coeff i)⁻¹ * (f * T (-i))
    have hu : u ∈ I := I.mul_mem_left _ (I.mul_mem_right _ hf)
    have hu0 : u.coeff 0 = 1 := by simp [u, coeff_C_mul, coeff_mul_T, hi0]
    have hcard : u.coeff.support.card ≤ f.coeff.support.card := by
      rw [show u = f * AddMonoidAlgebra.single (-i) (f.coeff i)⁻¹ by
        rw [single_eq_C_mul_T, mul_left_comm]]
      exact (Finset.card_le_card
        (AddMonoidAlgebra.support_coeff_mul_single_subset f _ _)).trans Finset.card_image_le
    by_cases h : u ∈ MulAction.fixedPoints G K[T;T⁻¹]
    · obtain ⟨a, ha⟩ := hfix h
      rw [← ha, C_apply, ite_eq_left rfl] at hu0
      rw [← ha, hu0, map_one] at hu
      exact I.eq_top_of_isUnit_mem hu isUnit_one
    rw [MulAction.mem_fixedPoints, not_forall] at h
    obtain ⟨g, hg⟩ := h
    -- Subtraction kills the constant term without introducing any new degrees.
    apply ih (g • u - u) _ (I.sub_mem (hstable g u hu) hu) (sub_ne_zero.mpr hg)
    refine lt_of_lt_of_le (Finset.card_lt_card ?_) hcard
    refine ⟨fun n hn => ?_, fun hsub => ?_⟩
    · simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, sub_apply,
        laurentCharacterAction_coeff] at hn ⊢
      exact fun he => hn (by simp [he])
    · have := hsub (show 0 ∈ u.coeff.support by simp [hu0])
      simp [hu0] at this

end MonoidHom
