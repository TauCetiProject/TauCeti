/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Abel

/-!
# Bounded CAR vacuum representations and the all-n Wick Pfaffian

The covariance is derived from actual bounded operators and a unit vacuum vector.
No Gaussian moments or Pfaffian formula are assumed. The all-n proof is extracted
from the retained actual antisymmetric Fock implementation, which remains unchanged.
DMS (1997), §6.4, pp.168–170, supplies the CAR and NS normalization; pp.54–55
provide the fermionic pairing-sign convention. The bounded Hilbert theorem here
is derived, not quoted as a theorem stated in DMS. No unbounded field or lattice
limit is constructed. Prepared with assistance: aided by Muse Spark and Codex.
-/

public section
noncomputable section
open scoped InnerProductSpace ComplexOrder

namespace TauCeti

/-- A unit vacuum and actual bounded creation/annihilation families with the CAR
and adjoint pairing. Neither the one-particle space nor the operator carrier
is required to be complete; on a complete carrier these are Hilbert operators. -/
structure VacuumCARRepresentation (𝕜 H E : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] where
  /-- The distinguished unit vacuum vector on the actual operator carrier. -/
  vacuum : E
  norm_vacuum : ‖vacuum‖ = 1
  /-- The bounded creator associated with each one-particle vector. -/
  creation : H → (E →L[𝕜] E)
  /-- The bounded annihilator associated with each one-particle vector. -/
  annihilation : H → (E →L[𝕜] E)
  inner_creation_annihilation : ∀ f x y,
    ⟪creation f x, y⟫_𝕜 = ⟪x, annihilation f y⟫_𝕜
  annihilation_anticomm : ∀ f g,
    (annihilation f).comp (annihilation g) +
      (annihilation g).comp (annihilation f) = 0
  mixed_car : ∀ f g,
    (annihilation f).comp (creation g) + (creation g).comp (annihilation f) =
      ⟪f, g⟫_𝕜 • ContinuousLinearMap.id 𝕜 E
  annihilation_vacuum : ∀ f, annihilation f vacuum = 0

namespace VacuumCARRepresentation
variable {𝕜 H E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable (R : VacuumCARRepresentation 𝕜 H E)

/-- The actual positive vector functional, with no assignment of Gaussian moments. -/
def vacuumState : (E →L[𝕜] E) →ₚ[𝕜] 𝕜 :=
  ContinuousLinearMap.innerPositiveLinearMap 𝕜 R.vacuum

/-- Evaluate the positive functional at its actual unit vector. -/
theorem vacuumState_apply (T : E →L[𝕜] E) :
    vacuumState R T = ⟪R.vacuum, T R.vacuum⟫_𝕜 :=
  ContinuousLinearMap.innerPositiveLinearMap_apply _ _

/-- The actual vector functional is normalized on the identity. -/
@[simp] theorem vacuumState_one : vacuumState R 1 = 1 := by
  rw [vacuumState, ContinuousLinearMap.innerPositiveLinearMap_one, R.norm_vacuum]
  simp

/-- Mixed CAR and vacuum annihilation give the actual two-point vector contraction. -/
theorem annihilation_creation_vacuum (f g : H) :
    R.annihilation f (R.creation g R.vacuum) = ⟪f, g⟫_𝕜 • R.vacuum := by
  have h := congrArg (fun T => T R.vacuum) (R.mixed_car f g)
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    R.annihilation_vacuum, map_zero, add_zero, smul_apply,
    ContinuousLinearMap.id_apply] using h

/-- The occupation covariance vanishes in the actual vacuum (the S = 0 convention). -/
@[simp] theorem vacuumState_creation_annihilation (f g : H) :
    vacuumState R ((R.creation f).comp (R.annihilation g)) = 0 := by
  rw [vacuumState_apply, ContinuousLinearMap.comp_apply, R.annihilation_vacuum,
    map_zero, inner_zero_right]

/-- The complementary actual vacuum covariance is the one-particle inner product. -/
theorem vacuumState_annihilation_creation (f g : H) :
    vacuumState R ((R.annihilation f).comp (R.creation g)) = ⟪f, g⟫_𝕜 := by
  have hv : ⟪R.vacuum, R.vacuum⟫_𝕜 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, R.norm_vacuum]
    simp
  rw [vacuumState_apply, ContinuousLinearMap.comp_apply, annihilation_creation_vacuum,
    inner_smul_right, hv, mul_one]

/-- The genuine bounded polarized field a(f) + c(g), with the stated adjoint pairing
on the actual operator carrier. -/
def polarizedField (f g : H) :
    E →L[𝕜] E :=
  annihilation R f + creation R g

/-- An ordered product of genuine bounded polarized fields acting on the unit vacuum.
The head of the list is the leftmost operator; the empty word is the vacuum vector. -/
def fieldWordVector : List (H × H) → E
  | [] => vacuum R
  | fg :: xs => polarizedField R fg.1 fg.2 (fieldWordVector xs)

/-- The actual Hilbert vacuum matrix element of an ordered polarized field word.
It is defined by operator action and the inner product, without assigning Gaussian moments. -/
def polarizedVacuumMoment (xs : List (H × H)) : 𝕜 :=
  ⟪vacuum R, fieldWordVector R xs⟫_𝕜

/-- The empty genuine field word has vacuum expectation one. -/
@[simp]
theorem polarizedVacuumMoment_nil : polarizedVacuumMoment R [] = 1 := by
  simpa [vacuumState_apply, polarizedVacuumMoment, fieldWordVector] using
    vacuumState_one R

/-- Every genuine creator has zero vacuum matrix element on its left, on the entire
Hilbert carrier, because its adjoint annihilates the existing vacuum. -/
theorem inner_vacuum_creation (f : H) (x : E) :
    ⟪vacuum R, creation R f x⟫_𝕜 = 0 := by
  apply inner_eq_zero_symm.mp
  rw [inner_creation_annihilation, annihilation_vacuum, inner_zero_right]

/-- The first creator drops out of a genuine polarized vacuum word, leaving its
annihilator acting on the remaining actual field word. -/
theorem polarizedVacuumMoment_cons (f g : H) (xs : List (H × H)) :
    polarizedVacuumMoment R ((f, g) :: xs) =
      ⟪vacuum R, annihilation R f (fieldWordVector R xs)⟫_𝕜 := by
  simp only [polarizedVacuumMoment, fieldWordVector, polarizedField,
    add_apply, inner_add_right, inner_vacuum_creation, add_zero]

/-- A single genuine polarized field has zero vacuum expectation. -/
@[simp]
theorem polarizedVacuumMoment_singleton (f g : H) :
    polarizedVacuumMoment R [(f, g)] = 0 := by
  rw [polarizedVacuumMoment_cons]
  simp only [fieldWordVector, annihilation_vacuum, inner_zero_right]

/-- The genuine two-point polarized vacuum contraction is the ordered one-particle
pairing between the first annihilator and second creator; repeated vectors are allowed. -/
theorem polarizedVacuumMoment_pair (f g p q : H) :
    polarizedVacuumMoment R [(f, g), (p, q)] = ⟪f, q⟫_𝕜 := by
  have hv : ⟪vacuum R, vacuum R⟫_𝕜 = 1 := by
    simpa only [polarizedVacuumMoment, fieldWordVector] using polarizedVacuumMoment_nil R
  rw [polarizedVacuumMoment_cons]
  simp only [fieldWordVector, polarizedField, add_apply, annihilation_vacuum, zero_add,
    annihilation_creation_vacuum]
  calc
    _ = ⟪f, q⟫_𝕜 * ⟪vacuum R, vacuum R⟫_𝕜 :=
      _root_.inner_smul_right (𝕜 := 𝕜) (vacuum R) (vacuum R) ⟪f, q⟫_𝕜
    _ = _ := by rw [hv, mul_one]

/-- Moving a genuine annihilator past one bounded polarized field produces its ordered
contraction and changes the sign of the remaining annihilator. -/
theorem annihilation_polarizedField (f p q : H) (x : E) :
    annihilation R f (polarizedField R p q x) =
      ⟪f, q⟫_𝕜 • x - polarizedField R p q (annihilation R f x) := by
  have hdd : annihilation R f (annihilation R p x) +
      annihilation R p (annihilation R f x) = 0 := by
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      zero_apply] using
      congrArg (fun T => T x) (annihilation_anticomm R f p)
  have hdc : annihilation R f (creation R q x) +
      creation R q (annihilation R f x) = ⟪f, q⟫_𝕜 • x := by
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun T => T x) (mixed_car R f q)
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = (annihilation R f (annihilation R p x) +
        annihilation R p (annihilation R f x)) +
        (annihilation R f (creation R q x) +
        creation R q (annihilation R f x)) := by
      simp only [polarizedField, add_apply, map_add]
      abel
    _ = ⟪f, q⟫_𝕜 • x := by rw [hdd, hdc, zero_add]

/-- The strictly positional skew completion of ordered polarized two-point contractions.
The diagonal is zero by position even when a field has a nonzero self-contraction. -/
def polarizedCovariance {n : ℕ} (v : Fin n → H × H) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun i j => if i < j then ⟪(v i).1, (v j).2⟫_𝕜
    else if j < i then -⟪(v j).1, (v i).2⟫_𝕜 else 0

/-- A genuine annihilator acting on an arbitrary finite field word is the sum of
ordered contractions with positional deletions of that actual word. -/
theorem annihilation_fieldWordVector (f : H) (xs : List (H × H)) :
    annihilation R f (fieldWordVector R xs) =
      (xs.zipIdx.map (fun p => ((-1 : 𝕜) ^ p.2 * ⟪f, p.1.2⟫_𝕜) •
        fieldWordVector R (xs.eraseIdx p.2))).sum := by
  induction xs with
  | nil => simp [fieldWordVector, annihilation_vacuum]
  | cons pq xs ih =>
    rw [fieldWordVector, annihilation_polarizedField, ih]
    simp only [List.zipIdx_cons', List.map_cons, List.map_map,
      List.eraseIdx_cons_zero, pow_zero, one_mul, List.sum_cons]
    rw [sub_eq_add_neg]
    congr 1
    rw [map_list_sum]
    simp only [List.map_map]
    rw [List.sum_neg]
    simp only [List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [List.eraseIdx_cons_succ, fieldWordVector, pow_succ,
      map_smul, mul_smul]

/-- The Wick recurrence of actual bounded Hilbert vacuum matrix elements. Equal
vectors may occur at several positions; erasure is always by position. -/
theorem polarizedVacuumMoment_recurrence (f g : H) (xs : List (H × H)) :
    polarizedVacuumMoment R ((f, g) :: xs) =
      (xs.zipIdx.map (fun p => (-1 : 𝕜) ^ p.2 * ⟪f, p.1.2⟫_𝕜 *
        polarizedVacuumMoment R (xs.eraseIdx p.2))).sum := by
  rw [polarizedVacuumMoment_cons, annihilation_fieldWordVector]
  rw [← innerSL_apply_apply, map_list_sum]
  simp only [List.map_map, Function.comp_def, polarizedVacuumMoment]
  congr 1
  apply List.map_congr_left
  intro p _
  exact _root_.inner_smul_right (𝕜 := 𝕜) (vacuum R)
    (fieldWordVector R (xs.eraseIdx p.2)) _


private theorem zipIdx_ofFn {α : Type*} {n : ℕ} (v : Fin n → α) :
    (List.ofFn v).zipIdx = List.ofFn (fun i => (v i, i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zipIdx]

private theorem eraseIdx_ofFn {α : Type*} {n : ℕ} (v : Fin (n + 1) → α)
    (j : Fin (n + 1)) :
    (List.ofFn v).eraseIdx j.val = List.ofFn (v ∘ j.succAbove) := by
  have h : (List.ofFn v).eraseIdx j.val =
      List.ofFn (fun i : Fin n => if i.val < j.val then v i.castSucc else v i.succ) := by
    apply List.ext_getElem
    · rw [List.length_eraseIdx_of_lt (by simpa using j.isLt)]
      simp
    · intro i hi hj
      rw [List.getElem_eraseIdx, List.getElem_ofFn]
      split <;> simp_all
  rw [h]
  congr 1
  funext i
  simp [Fin.succAbove, Fin.lt_def, Function.comp_apply]
  split <;> simp_all

/-- The actual Hilbert vacuum recurrence in the precise increasing-position form
of the existing canonical Pfaffian first-row expansion. -/
theorem polarizedVacuumMoment_ofFn_recurrence {n : ℕ} (v : Fin (n + 2) → H × H) :
    polarizedVacuumMoment R (List.ofFn v) =
      ∑ j : Fin (n + 1), (-1 : 𝕜) ^ j.val * ⟪(v 0).1, (v j.succ).2⟫_𝕜 *
        polarizedVacuumMoment R
          (List.ofFn (fun i : Fin n => v ((j.succAbove i).succ))) := by
  rw [List.ofFn_succ, polarizedVacuumMoment_recurrence,
    zipIdx_ofFn, List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : 𝕜) ^ j.val * ⟪(v 0).1, (v j.succ).2⟫_𝕜 *
      polarizedVacuumMoment R
        ((List.ofFn (fun i : Fin (n + 1) => v i.succ)).eraseIdx j.val) = _
  rw [eraseIdx_ofFn]
  rfl

/-- The positional covariance has zero diagonal, including for repeated nonzero fields. -/
@[simp]
theorem polarizedCovariance_diagonal {n : ℕ} (v : Fin n → H × H) (i : Fin n) :
    polarizedCovariance (𝕜 := 𝕜) v i i = 0 := by
  simp [polarizedCovariance]

/-- The upper triangle is exactly the ordered genuine two-point contraction. -/
theorem polarizedCovariance_upper {n : ℕ} (v : Fin n → H × H)
    {i j : Fin n} (hij : i < j) :
    polarizedCovariance (𝕜 := 𝕜) v i j = ⟪(v i).1, (v j).2⟫_𝕜 := by
  simp [polarizedCovariance, hij]

/-- Position order makes the covariance skew, regardless of repeated field vectors. -/
theorem polarizedCovariance_skew {n : ℕ} (v : Fin n → H × H) (i j : Fin n) :
    polarizedCovariance (𝕜 := 𝕜) v j i = -polarizedCovariance (𝕜 := 𝕜) v i j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · simp [polarizedCovariance, hij, hij.not_gt]
  · subst j
    simp [polarizedCovariance]
  · simp [polarizedCovariance, hji, hji.not_gt]

/-- An increasing injective position map preserves the positional covariance.
Injectivity is essential here: individual fields may have nonzero self-contractions. -/
theorem polarizedCovariance_restrict {n k : ℕ} (v : Fin n → H × H)
    (e : Fin k → Fin n) (he : StrictMono e) (i j : Fin k) :
    polarizedCovariance (𝕜 := 𝕜) v (e i) (e j) =
      polarizedCovariance (𝕜 := 𝕜) (v ∘ e) i j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · rw [polarizedCovariance_upper (𝕜 := 𝕜) v (he hij),
      polarizedCovariance_upper (𝕜 := 𝕜) (v ∘ e) hij]
    rfl
  · subst j
    rw [polarizedCovariance_diagonal, polarizedCovariance_diagonal]
  · rw [polarizedCovariance_skew (𝕜 := 𝕜) v (e j) (e i),
      polarizedCovariance_skew (𝕜 := 𝕜) (v ∘ e) j i,
      polarizedCovariance_upper (𝕜 := 𝕜) v (he hji),
      polarizedCovariance_upper (𝕜 := 𝕜) (v ∘ e) hji]
    rfl


/-- Every actual finite polarized Hilbert vacuum word is the canonical Pfaffian
of its positional two-point covariance. The empty word and odd words are included;
there is no distinctness, basis, finite-dimensionality or completeness hypothesis on H. -/
theorem polarizedVacuumMoment_ofFn_eq_pfaffian {n : ℕ} (v : Fin n → H × H) :
    polarizedVacuumMoment R (List.ofFn v) =
      Matrix.pfaffian (polarizedCovariance (𝕜 := 𝕜) v) := by
  have h : ∀ n : ℕ, ∀ v : Fin n → H × H,
      polarizedVacuumMoment R (List.ofFn v) =
        Matrix.pfaffian (polarizedCovariance (𝕜 := 𝕜) v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        intro v
        simp
      | succ n =>
        cases n with
        | zero =>
          intro v
          have hodd : Odd (Fintype.card (Fin 1)) := by simp
          rw [Matrix.pfaffian_eq_zero_of_odd_card (polarizedCovariance (𝕜 := 𝕜) v) hodd]
          rw [List.ofFn_succ, List.ofFn_zero]
          exact polarizedVacuumMoment_singleton R (v 0).1 (v 0).2
        | succ n =>
          intro v
          rw [polarizedVacuumMoment_ofFn_recurrence, Matrix.pfaffian_succ_row]
          apply Finset.sum_congr rfl
          intro j _
          let e : Fin n → Fin (n + 2) := fun i => (j.succAbove i).succ
          have he : StrictMono e := by
            intro i k hik
            simpa [e] using Fin.strictMono_succAbove j hik
          have hkernel : Matrix.submatrix (polarizedCovariance (𝕜 := 𝕜) v) e e =
              polarizedCovariance (𝕜 := 𝕜) (v ∘ e) := by
            funext i k
            exact polarizedCovariance_restrict (𝕜 := 𝕜) v e he i k
          have hupper : polarizedCovariance (𝕜 := 𝕜) v 0 j.succ =
              ⟪(v 0).1, (v j.succ).2⟫_𝕜 :=
            polarizedCovariance_upper (𝕜 := 𝕜) v (Fin.succ_pos j)
          rw [hupper, hkernel]
          exact congrArg (fun x : 𝕜 => (-1 : 𝕜) ^ j.val *
              ⟪(v 0).1, (v j.succ).2⟫_𝕜 * x)
            (ih n (by omega) (v ∘ e))
  exact h n v

/-- The canonical Pfaffian formula for an arbitrary actual list of polarized fields. -/
theorem polarizedVacuumMoment_eq_pfaffian (xs : List (H × H)) :
    polarizedVacuumMoment R xs = Matrix.pfaffian
      (polarizedCovariance (𝕜 := 𝕜) (fun i : Fin xs.length => xs[i.val])) := by
  simpa only [List.ofFn_getElem] using
    polarizedVacuumMoment_ofFn_eq_pfaffian R (fun i : Fin xs.length => xs[i.val])

/-- Odd actual Hilbert vacuum words vanish because their canonical positional
Pfaffian has no perfect matching. -/
theorem polarizedVacuumMoment_eq_zero_of_odd (xs : List (H × H))
    (hodd : Odd xs.length) : polarizedVacuumMoment R xs = 0 := by
  rw [polarizedVacuumMoment_eq_pfaffian]
  apply Matrix.pfaffian_eq_zero_of_odd_card
  simpa using hodd


/-- The actual ordered bounded operator product; the rightmost operator acts first. -/
def polarizedWordOperator (xs : List (H × H)) :
    E →L[𝕜] E :=
  (xs.map (fun fg => polarizedField R fg.1 fg.2)).prod

/-- Two actual polarized fields form their ordered bounded operator product. -/
@[simp]
theorem polarizedWordOperator_pair (fg hk : H × H) :
    polarizedWordOperator R [fg, hk] =
      polarizedField R fg.1 fg.2 * polarizedField R hk.1 hk.2 := by
  simp [polarizedWordOperator]

/-- The recursively defined word vector is precisely the actual operator product
acting on the existing vacuum, on the entire Hilbert carrier. -/
theorem fieldWordVector_eq_polarizedWordOperator (xs : List (H × H)) :
    fieldWordVector R xs = polarizedWordOperator R xs (vacuum R) := by
  induction xs with
  | nil => rfl
  | cons fg xs ih =>
    rw [fieldWordVector, ih]
    rfl

/-- The genuine word moment is the existing normalized positive vacuum functional
applied to an actual product of bounded operators. -/
theorem polarizedVacuumMoment_eq_vacuumState (xs : List (H × H)) :
    polarizedVacuumMoment R xs = vacuumState R (polarizedWordOperator R xs) := by
  rw [vacuumState_apply, ← fieldWordVector_eq_polarizedWordOperator]
  rfl

/-- Wick's Pfaffian formula for the normalized positive vector functional
of an actual finite product of genuine bounded polarized fields. -/
theorem inner_vacuum_prod_eq_pfaffian (xs : List (H × H)) :
    ⟪R.vacuum, (xs.map (fun fg => R.annihilation fg.1 + R.creation fg.2)).prod
      R.vacuum⟫_𝕜 = Matrix.pfaffian
      (polarizedCovariance (𝕜 := 𝕜) (fun i : Fin xs.length => xs[i.val])) := by
  rw [← vacuumState_apply]
  change vacuumState R (polarizedWordOperator R xs) = _
  rw [← polarizedVacuumMoment_eq_vacuumState, polarizedVacuumMoment_eq_pfaffian]

/-- The actual four-point Hilbert vacuum formula, with the crossing pairing's
negative sign and no distinctness restriction on the vectors. -/
theorem polarizedVacuumMoment_four (f₀ g₀ f₁ g₁ f₂ g₂ f₃ g₃ : H) :
    polarizedVacuumMoment R [(f₀, g₀), (f₁, g₁), (f₂, g₂), (f₃, g₃)] =
      ⟪f₀, g₁⟫_𝕜 * ⟪f₂, g₃⟫_𝕜 - ⟪f₀, g₂⟫_𝕜 * ⟪f₁, g₃⟫_𝕜 +
        ⟪f₀, g₃⟫_𝕜 * ⟪f₁, g₂⟫_𝕜 := by
  rw [polarizedVacuumMoment_recurrence]
  simp [polarizedVacuumMoment_pair, pow_succ, sub_eq_add_neg, add_assoc]

/-- Four copies of the same genuine Majorana-type field a(f) + c(f) have
vacuum moment ⟪f,f⟫²; equal vectors remain distinct word positions. -/
theorem polarizedVacuumMoment_majorana_four (f : H) :
    polarizedVacuumMoment R [(f, f), (f, f), (f, f), (f, f)] = ⟪f, f⟫_𝕜 ^ 2 := by
  rw [polarizedVacuumMoment_four]
  simp [pow_two]

end VacuumCARRepresentation
end TauCeti
