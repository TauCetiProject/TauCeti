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
import TauCeti.Algebra.Group.Action.MulDistribMulAction

/-!
# Character twists on Laurent polynomials

For a monoid acting on a commutative semiring and a character with invariant values,
act on the coefficients and multiply the variable by the character. This realizes all
integral twists at once. Over a field, if all fixed polynomials are constant then
every nonzero stable ideal is the whole ring.
Choose the action locally via `letI A := LaurentPolynomial.characterAction χ hχ`. Also install
`letI := A.toMulAction` for fixed points and `letI := A.toSMul` for scalar notation to override
the coefficientwise instances inherited from the additive monoid algebra.
-/

public section

namespace LaurentPolynomial

section Semiring

variable {G K : Type*} [Monoid G] [CommSemiring K] [MulSemiringAction G K]
    (χ : G →* Kˣ) (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K))

/-- The action extending the one on coefficients and scaling the variable by `χ`. -/
@[instance_reducible]
noncomputable def characterAction (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K)) :
    MulSemiringAction G K[T;T⁻¹] := by
  let act (g : G) := (rescale K (χ g)).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ (MulSemiringAction.toRingHom G K g))
  have coeff (g : G) (f : K[T;T⁻¹]) (n : ℤ) :
      (act g f).coeff n = ((χ g ^ n : Kˣ) : K) * (g • f.coeff n) := by
    simp [act, coeff_rescale, AddMonoidAlgebra.coeff_mapRingHom]
  have fixed (g h : G) (n : ℤ) : g • ((χ h ^ n : Kˣ) : K) = ((χ h ^ n : Kˣ) : K) := by
    simpa using TauCeti.smul_val_zpow_eq_of_smul_eq (g := g) (t := χ h) (u := 1)
      (by simp [hχ]) n
  exact {
    smul := fun g f => act g f
    -- The action fields use the SMul projection of the record under construction.
    -- Reduce that projection to the local ring homomorphism in both laws.
    one_smul := fun f => LaurentPolynomial.ext_iff.mpr fun n => by
      change (act 1 f).coeff n = f.coeff n
      simp [coeff]
    mul_smul := fun g h f => LaurentPolynomial.ext_iff.mpr fun n => by
      change (act (g * h) f).coeff n = (act g (act h f)).coeff n
      simp only [coeff, map_mul, Units.val_mul, mul_zpow, mul_smul, smul_mul',
        fixed, mul_assoc]
    smul_zero := fun g => map_zero (act g)
    smul_add := fun g => map_add (act g)
    smul_one := fun g => map_one (act g)
    smul_mul := fun g => map_mul (act g) }

/-- The degree `n` coefficient transforms by the `n`th twist. -/
@[simp] theorem characterAction_coeff (g : G) (f : K[T;T⁻¹]) (n : ℤ) :
    letI := (characterAction χ hχ).toSMul
    (g • f).coeff n = ((χ g ^ n : Kˣ) : K) * (g • f.coeff n) := by
  -- Reduce the chosen SMul projection to rescaling after the coefficient map.
  change (rescale K (χ g) (AddMonoidAlgebra.mapRingHom ℤ
    (MulSemiringAction.toRingHom G K g) f)).coeff n = _
  simp [coeff_rescale, AddMonoidAlgebra.coeff_mapRingHom]

/-- The character action restricts to the given action on constants. -/
@[simp] theorem characterAction_C (g : G) (a : K) :
    letI := (characterAction χ hχ).toSMul
    g • C a = C (g • a) := by
  apply LaurentPolynomial.ext_iff.mpr
  intro n
  by_cases hn : n = 0 <;> simp [C_apply, hn]

/-- Integral powers of the variable transform by the corresponding character powers. -/
@[simp] theorem characterAction_T (g : G) (n : ℤ) :
    letI := (characterAction χ hχ).toSMul
    g • T n = C (((χ g ^ n : Kˣ) : K)) * T n := by
  -- Reduce the chosen SMul projection to rescaling after the coefficient map.
  change rescale K (χ g) (AddMonoidAlgebra.mapRingHom ℤ
    (MulSemiringAction.toRingHom G K g) (T n)) = _
  simp [mapRingHom_T, rescale_T]

/-- A fixed Laurent polynomial has an invariant coefficient in every twisted degree. -/
theorem characterAction_mem_fixedPoints_iff (f : K[T;T⁻¹]) :
    letI := (characterAction χ hχ).toMulAction
    f ∈ MulAction.fixedPoints G K[T;T⁻¹] ↔
      ∀ n : ℤ, ∀ g : G, ((χ g ^ n : Kˣ) : K) * (g • f.coeff n) = f.coeff n := by
  constructor
  · intro hf n g
    simpa using LaurentPolynomial.ext_iff.mp (hf g) n
  · intro hf g
    exact LaurentPolynomial.ext_iff.mpr fun n => by rw [characterAction_coeff, hf n g]

/-- When all nonzero twists have zero invariants, the only invariants are constants
with invariant coefficient. -/
theorem characterAction_fixedPoints
    (hvan : ∀ n : ℤ, n ≠ 0 → ∀ a : K,
      (∀ g : G, ((χ g ^ n : Kˣ) : K) * (g • a) = a) → a = 0) :
    letI := (characterAction χ hχ).toMulAction
    MulAction.fixedPoints G K[T;T⁻¹] = C '' MulAction.fixedPoints G K := by
  ext f
  rw [characterAction_mem_fixedPoints_iff]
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
theorem characterAction_smulCommClass (R : Type*) [CommSemiring R] [Algebra R K]
    (h : ∀ (g : G) (r : R), g • algebraMap R K r = algebraMap R K r) :
    letI := (characterAction χ hχ).toSMul
    SMulCommClass G R K[T;T⁻¹] := by
  let A := characterAction χ hχ
  let _ := A.toSMul
  constructor
  intro g a f
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply R K K[T;T⁻¹],
    ← C_eq_algebraMap, smul_mul', characterAction_C, h]

end Semiring

variable {G K : Type*} [Monoid G] [Field K] [MulSemiringAction G K]
    (χ : G →* Kˣ) (hχ : ∀ g h : G, g • (χ h : K) = (χ h : K))

/-- A stable nonzero ideal is the whole Laurent ring if the fixed polynomials are
constant. This also applies when the fixed field has not yet been identified. -/
theorem characterAction_eq_top_of_stable (I : Ideal K[T;T⁻¹]) (hne : I ≠ ⊥) :
    letI A := characterAction χ hχ
    letI := A.toMulAction
    letI := A.toSMul
    MulAction.fixedPoints G K[T;T⁻¹] ⊆ Set.range (C : K →+* K[T;T⁻¹]) →
      (∀ g : G, ∀ f ∈ I, g • f ∈ I) → I = ⊤ := by
  let A := characterAction χ hχ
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
      refine Finset.card_le_card_of_injOn (· + i) (fun n hn => ?_) (add_left_injective i).injOn
      simp only [Finset.mem_coe, Finsupp.mem_support_iff, u, coeff_C_mul, coeff_mul_T,
        sub_neg_eq_add] at hn ⊢
      exact right_ne_zero_of_mul hn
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
        characterAction_coeff] at hn ⊢
      exact fun he => hn (by simp [he])
    · have := hsub (show 0 ∈ u.coeff.support by simp [hu0])
      simp [hu0] at this

end LaurentPolynomial
