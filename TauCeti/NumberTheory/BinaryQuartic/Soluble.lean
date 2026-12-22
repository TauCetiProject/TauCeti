/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuartic.Projective
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-!
# Soluble binary quartic forms

A binary quartic form `f` over a field `K` is `K`-soluble (`TauCeti.BinaryQuartic.IsSoluble`) when
`z² = f(x, y)` has a solution with `x, y, z ∈ K` and `(x, y) ≠ (0, 0)`; equivalently, `f` takes a
square value at a nonzero vector. The solution may have `z = 0`, so every form with a zero in
`ℙ¹(K)` is soluble, and so is every form whose leading coefficient is a square. For forms of
nonzero discriminant in characteristic not two this says that the genus-one curve `z² = f(x, y)`
has a `K`-point, but the definition does not refer to curves.

Solubility is invariant under the determinant-twisted action of `PGL₂(K)`, the action used in
two-descent, and it is preserved by field homomorphisms. Over `ℝ` a form is soluble exactly when it
is not negative definite.

A form over a number field `K` is everywhere locally soluble
(`TauCeti.BinaryQuartic.IsEverywhereLocallySoluble`) when it is soluble over the completion of `K`
at every finite and every infinite place. Over `ℚ` this is solubility over `ℝ` and over `ℚ_p` for
every prime `p` (`TauCeti.BinaryQuartic.isEverywhereLocallySoluble_rat_iff`), and the same holds for
integral forms (`TauCeti.BinaryQuartic.isEverywhereLocallySoluble_intCast_iff`).

The `2`-Selmer group of an elliptic curve over a number field is identified with the
`PGL₂`-orbits of everywhere locally soluble binary quartics with the matching invariants, and
average sizes of `2`-Selmer groups are computed by counting integral orbits of locally soluble
forms.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3.1.
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped MatrixGroups

namespace TauCeti.BinaryQuartic

section Field

variable {K L : Type*} [Field K] [Field L]

/-- A binary quartic form `f` over a field `K` is `K`-soluble if `z² = f(x, y)` has a solution
with `x, y, z ∈ K` and `(x, y) ≠ (0, 0)`. -/
def IsSoluble (f : BinaryQuartic K) : Prop :=
  ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0) ∧ z ^ 2 = eval f x y

theorem isSoluble_iff {f : BinaryQuartic K} :
    IsSoluble f ↔ ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0) ∧ z ^ 2 = eval f x y := Iff.rfl

/-- A form is soluble exactly when it takes a square value at a nonzero vector. -/
theorem isSoluble_iff_exists_isSquare {f : BinaryQuartic K} :
    IsSoluble f ↔ ∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧ IsSquare (eval f x y) := by
  refine ⟨fun ⟨x, y, z, hxy, hz⟩ ↦ ⟨x, y, hxy, z, by rw [← hz, sq]⟩,
    fun ⟨x, y, hxy, z, hz⟩ ↦ ⟨x, y, z, hxy, by rw [hz, sq]⟩⟩

/-- A square value at a nonzero vector makes a form soluble. -/
theorem IsSoluble.of_isSquare_eval {f : BinaryQuartic K} {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : IsSquare (eval f x y)) : IsSoluble f :=
  isSoluble_iff_exists_isSquare.2 ⟨x, y, hxy, h⟩

/-- A form with a zero in `ℙ¹(K)` is soluble, with `z = 0`. -/
theorem IsSoluble.of_eval_eq_zero {f : BinaryQuartic K} {x y : K} (hxy : x ≠ 0 ∨ y ≠ 0)
    (h : eval f x y = 0) : IsSoluble f :=
  .of_isSquare_eval hxy (h ▸ .zero)

/-- A form whose leading coefficient is a square is soluble, at the point `(1, 0)`. -/
theorem IsSoluble.of_isSquare_coeff_zero {f : BinaryQuartic K} (h : IsSquare (f 0)) :
    IsSoluble f :=
  .of_isSquare_eval (x := 1) (y := 0) (.inl one_ne_zero) (by simpa [eval_def] using h)

/-- Solubility is preserved by field homomorphisms. -/
theorem IsSoluble.comp {f : BinaryQuartic K} (hf : IsSoluble f) (φ : K →+* L) :
    IsSoluble (φ ∘ f) := by
  obtain ⟨x, y, z, hxy, hz⟩ := hf
  refine ⟨φ x, φ y, φ z, ?_, ?_⟩
  · simpa only [ne_eq, map_eq_zero] using hxy
  · rw [eval_comp, ← hz, map_pow]

/-- Solubility is invariant under field isomorphisms. -/
@[simp]
theorem isSoluble_comp_iff (e : K ≃+* L) {f : BinaryQuartic K} :
    IsSoluble (e ∘ f) ↔ IsSoluble f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (e : K →+* L)⟩
  simpa [Function.comp_def] using h.comp (e.symm : L →+* K)

/-- Two base changes of a form that differ by a field isomorphism are soluble together. -/
theorem isSoluble_comp_iff_of_comp_eq {M : Type*} [Field M] (e : L ≃+* M) {φ : K →+* L}
    {ψ : K →+* M} (h : (e : L →+* M).comp φ = ψ) {f : BinaryQuartic K} :
    IsSoluble (φ ∘ f) ↔ IsSoluble (ψ ∘ f) := by
  subst h
  exact (isSoluble_comp_iff e).symm

/-- If the twisted translate `γ · f` is soluble then so is `f`: a solution `(x, y, z)` for `γ · f`
gives the solution `((x, y) γ, z det γ)` for `f`. -/
theorem IsSoluble.of_twistedSMul {g : GL (Fin 2) K} {f : BinaryQuartic K}
    (h : IsSoluble (twistedSMul g f)) : IsSoluble f := by
  obtain ⟨x, y, z, hxy, hz⟩ := h
  set u := GeneralLinearGroup.det g
  have hu : (u : K) = g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
    rw [GeneralLinearGroup.val_det_apply, det_fin_two]
  refine ⟨g 0 0 * x + g 1 0 * y, g 0 1 * x + g 1 1 * y, u * z, ?_, ?_⟩
  · by_contra! h0
    have hux : (u : K) * x = 0 := by linear_combination hu * x + g 1 1 * h0.1 - g 1 0 * h0.2
    have huy : (u : K) * y = 0 := by linear_combination hu * y - g 0 1 * h0.1 + g 0 0 * h0.2
    rcases hxy with hx | hy
    · exact hx ((mul_eq_zero.1 hux).resolve_left u.ne_zero)
    · exact hy ((mul_eq_zero.1 huy).resolve_left u.ne_zero)
  · rw [twistedSMul_def, eval_smul, eval_smul_generalLinearGroup] at hz
    rw [mul_pow, hz, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- Solubility is invariant under the twisted action of `GL₂(K)`. -/
@[simp]
theorem isSoluble_twistedSMul_iff (g : GL (Fin 2) K) {f : BinaryQuartic K} :
    IsSoluble (twistedSMul g f) ↔ IsSoluble f := by
  refine ⟨.of_twistedSMul, fun h ↦ .of_twistedSMul (g := g⁻¹) ?_⟩
  rwa [← twistedSMul_mul, inv_mul_cancel, twistedSMul_one]

/-- Solubility is invariant under the action of `PGL₂(K)`. -/
@[simp]
theorem isSoluble_smul_projGenLinGroup_iff (g : PGL(2, K)) {f : BinaryQuartic K} :
    IsSoluble (g • f) ↔ IsSoluble f := by
  induction g using ProjGenLinGroup.induction_on with
  | mk g => rw [mk_smul, isSoluble_twistedSMul_iff]

end Field

section Real

/-- A real binary quartic form is soluble exactly when it takes a nonnegative value at a nonzero
vector. -/
theorem isSoluble_iff_exists_nonneg {f : BinaryQuartic ℝ} :
    IsSoluble f ↔ ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ 0 ≤ eval f x y := by
  simp only [isSoluble_iff_exists_isSquare, Real.isSquare_iff]

/-- A real binary quartic form is insoluble exactly when it is negative definite. -/
theorem not_isSoluble_iff_forall_eval_neg {f : BinaryQuartic ℝ} :
    ¬ IsSoluble f ↔ ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → eval f x y < 0 := by
  simp only [isSoluble_iff_exists_nonneg, not_exists, not_and, not_le]

end Real

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- A binary quartic form over a number field `K` is everywhere locally soluble if it is soluble
over the completion of `K` at every finite place and at every infinite place. -/
def IsEverywhereLocallySoluble (f : BinaryQuartic K) : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), IsSoluble (algebraMap K (v.adicCompletion K) ∘ f)) ∧
    ∀ v : InfinitePlace K, IsSoluble (algebraMap K v.Completion ∘ f)

theorem isEverywhereLocallySoluble_iff {f : BinaryQuartic K} :
    IsEverywhereLocallySoluble f ↔
      (∀ v : HeightOneSpectrum (𝓞 K), IsSoluble (algebraMap K (v.adicCompletion K) ∘ f)) ∧
        ∀ v : InfinitePlace K, IsSoluble (algebraMap K v.Completion ∘ f) := Iff.rfl

/-- A globally soluble form is everywhere locally soluble. -/
theorem IsSoluble.isEverywhereLocallySoluble {f : BinaryQuartic K} (hf : IsSoluble f) :
    IsEverywhereLocallySoluble f :=
  ⟨fun _ ↦ hf.comp _, fun _ ↦ hf.comp _⟩

/-- Everywhere local solubility is invariant under the action of `PGL₂(K)`. -/
@[simp]
theorem isEverywhereLocallySoluble_smul_projGenLinGroup_iff (g : PGL(2, K)) {f : BinaryQuartic K} :
    IsEverywhereLocallySoluble (g • f) ↔ IsEverywhereLocallySoluble f := by
  simp only [isEverywhereLocallySoluble_iff, ← projGenLinGroup_map_smul_comp,
    isSoluble_smul_projGenLinGroup_iff]

end NumberField

section Rat

open Rat.HeightOneSpectrum

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.prop⟩

/-- A rational binary quartic form is everywhere locally soluble exactly when it is soluble over
`ℝ` and over `ℚ_p` for every prime `p`. -/
theorem isEverywhereLocallySoluble_rat_iff {f : BinaryQuartic ℚ} :
    IsEverywhereLocallySoluble f ↔
      IsSoluble (Rat.castHom ℝ ∘ f) ∧
        ∀ (p : ℕ) [Fact p.Prime], IsSoluble (Rat.castHom ℚ_[p] ∘ f) := by
  have hfin (v : HeightOneSpectrum (𝓞 ℚ)) :
      IsSoluble (algebraMap ℚ (v.adicCompletion ℚ) ∘ f) ↔
        IsSoluble (Rat.castHom ℚ_[primesEquiv v] ∘ f) :=
    isSoluble_comp_iff_of_comp_eq (adicCompletion.padicEquiv v : _ ≃+* _) (Subsingleton.elim _ _)
  have hinf (w : InfinitePlace ℚ) :
      IsSoluble (algebraMap ℚ w.Completion ∘ f) ↔ IsSoluble (Rat.castHom ℝ ∘ f) :=
    isSoluble_comp_iff_of_comp_eq (InfinitePlace.Completion.ringEquivRealOfIsReal
      (Subsingleton.elim w Rat.infinitePlace ▸ Rat.isReal_infinitePlace)) (Subsingleton.elim _ _)
  rw [isEverywhereLocallySoluble_iff, forall_congr' hfin, forall_congr' hinf, forall_const,
    and_comm]
  refine and_congr_right' ⟨fun h p _ ↦ ?_, fun h v ↦ h _⟩
  obtain ⟨v, hv⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, Fact.out⟩
  have := h v
  rwa [hv] at this

/-- An integral binary quartic form is everywhere locally soluble over `ℚ` exactly when it is
soluble over `ℝ` and over `ℚ_p` for every prime `p`. -/
theorem isEverywhereLocallySoluble_intCast_iff {f : BinaryQuartic ℤ} :
    IsEverywhereLocallySoluble (Int.castRingHom ℚ ∘ f) ↔
      IsSoluble (Int.castRingHom ℝ ∘ f) ∧
        ∀ (p : ℕ) [Fact p.Prime], IsSoluble (Int.castRingHom ℚ_[p] ∘ f) := by
  have h (L : Type) [Field L] [CharZero L] :
      (Rat.castHom L).comp (Int.castRingHom ℚ) = Int.castRingHom L :=
    Subsingleton.elim _ _
  simp only [isEverywhereLocallySoluble_rat_iff, ← Function.comp_assoc, ← RingHom.coe_comp, h]

end Rat

end TauCeti.BinaryQuartic
