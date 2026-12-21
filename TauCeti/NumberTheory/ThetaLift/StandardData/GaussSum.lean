/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import TauCeti.Algebra.Group.AddChar.Reduction
import TauCeti.LinearAlgebra.Matrix.Determinant.GaussSum
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Gauss sums of shears of the standard column datum

Let `O` be a subring of a commutative ring `A`, such as the integers of a finite product of
nonarchimedean local fields, and `χ` a multiplicative character of `O`. The standard column datum
`Ψ_s` of an integral `b × (b + a)` matrix `s` sends `y` to `χ⁻¹ (det (s y))` when `y` is integral,
and to `0` otherwise (`Subring.standardColDatum`). Let `u` be an integral `(b + a) × b` matrix with
`s u = 0`. The shears `S_z(y) = Ψ_s (y + u z s y)`, for `b × b` matrices `z` over `A`, are the
translates of `Ψ_s` by a unipotent group, and `S_z = Ψ_s` for integral `z`.

Let `χ` be tame: `χ⁻¹` is inflated from a primitive character `η` of a finite ring `R = O / ϖ O`.
Then a Gauss sum `G` of the shears `S_z`, over `z ∈ ϖ⁻¹ M_b(O)` modulo `M_b(O)` with weights
`η (det (ϖ z))`, has two properties. It is killed by every functional that transforms under the
shears by an additive character `z ↦ ψ (tr (T z))`, unless `T ∈ GL_b(O)`. And for integral `s'` with
`s' u = 1`, the translate `y ↦ G (-ϖ⁻¹ y)` has only the values `0` and `Ψ_{s'}(y)`. So a space of
functions that is stable under translation and contains what these functionals kill contains the
product of `Ψ_{s'}` with the indicator function of a set, and this product is not zero if `s k = 1`
for some integral `k`.

## Main results

* `Subring.standardColDatum_add_mul`: the datum of `s` is invariant under `y ↦ y + v s y` for
  integral `v` with `s v = 0`.
* `Subring.standardColDatum_mul_sub_smul`: `Ψ_{s'} (u r s x - ϖ x) = η (det (π r)) Ψ_s(x)`.
* `Subring.exists_mem_span_shear_standardColDatum`: the Gauss sum of the shears.

## References

Adapted from `New.Exchange.IntegralFrame.stdColDatum_shear_of_isIntMatrix`,
`New.Exchange.sum_mul_addChar_lift_eq_zero`, `New.Exchange.IntegralFrame.stdColDatum_mul_sub_smul`
and `New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `A` is a finite product of local fields,
`s`, `s'` and `u` are blocks of an integral frame, and the Gauss sum is constructed inside a proof
of membership in a stable space; here only the relations between `s`, `s'` and `u` are used, and
the sum is stated on its own.
-/

public section

open Matrix

namespace Subring

variable {A C b a : Type*} [CommRing A] [Fintype b] [Fintype a] [DecidableEq b] {O : Subring A}

section Shear

variable [CommGroupWithZero C] (χ : MulChar O C)

/-- If `s v = 0` with `v` integral, the standard column datum of `s` is invariant under the shear
`y ↦ y + v s y`. -/
theorem standardColDatum_add_mul {s : Matrix b (b ⊕ a) O} {v : Matrix (b ⊕ a) b O}
    (hv : s * v = 0) (y : Matrix (b ⊕ a) b A) :
    O.standardColDatum χ s (y + v.map Subtype.val * (s.map Subtype.val * y)) =
      O.standardColDatum χ s y := by
  -- the shear by `w` of an integral matrix is integral
  have hmap (w : Matrix (b ⊕ a) b O) (y₀ : Matrix (b ⊕ a) b O) :
      y₀.map Subtype.val + w.map Subtype.val * (s.map Subtype.val * y₀.map Subtype.val) =
        (y₀ + w * (s * y₀)).map Subtype.val := by
    ext i j
    simp [Matrix.mul_apply]
  by_cases hy : ∃ y₀ : Matrix (b ⊕ a) b O, y₀.map Subtype.val = y
  · obtain ⟨y₀, rfl⟩ := hy
    rw [hmap, standardColDatum_map, standardColDatum_map, Matrix.mul_add, ← Matrix.mul_assoc, hv,
      Matrix.zero_mul, add_zero]
  · rw [O.standardColDatum_eq_zero_of_not_integral χ s hy,
      O.standardColDatum_eq_zero_of_not_integral χ s]
    rintro ⟨y₁, hy₁⟩
    -- the shear by `-v` recovers `y`
    refine hy ⟨y₁ + -v * (s * y₁), ?_⟩
    have hsv : s.map Subtype.val * v.map Subtype.val = (0 : Matrix b b A) := by
      rw [← Matrix.map_val_mul, hv, Matrix.map_zero _ (ZeroMemClass.coe_zero O)]
    have hneg : (-v).map Subtype.val = -(v.map Subtype.val : Matrix (b ⊕ a) b A) := by
      ext
      simp
    rw [← hmap, hy₁, hneg, Matrix.mul_add (s.map Subtype.val), ← Matrix.mul_assoc (s.map _),
      hsv, Matrix.zero_mul, add_zero, Matrix.neg_mul, add_neg_cancel_right]

variable {χ} {R : Type*} [CommRing R] {π : O →+* R} {η : MulChar R C}

/-- Let `χ⁻¹ = η ∘ π` for a ring homomorphism `π`, let `ϖ` lie in the kernel of `π`, and let
`s' u = 1`. For integral `x` and `r`, the standard column datum of `s'` at `u r s x - ϖ x` is
`η (det (π r))` times the standard column datum of `s` at `x`. -/
theorem standardColDatum_mul_sub_smul (hη : ∀ x, η (π x) = (χ x)⁻¹) {ϖ : O} (hϖ : π ϖ = 0)
    (s : Matrix b (b ⊕ a) O) {s' : Matrix b (b ⊕ a) O} {u : Matrix (b ⊕ a) b O} (hu : s' * u = 1)
    (r : Matrix b b O) (x : Matrix (b ⊕ a) b O) :
    O.standardColDatum χ s' ((u * (r * (s * x)) - ϖ • x).map Subtype.val) =
      η (r.map π).det * O.standardColDatum χ s (x.map Subtype.val) := by
  have hdet (M : Matrix b b O) : (χ M.det)⁻¹ = η (M.map π).det := by
    rw [← hη, RingHom.map_det, RingHom.mapMatrix_apply]
  have hmul : s' * (u * (r * (s * x)) - ϖ • x) = r * (s * x) - ϖ • (s' * x) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hu, Matrix.one_mul, Matrix.mul_smul]
  have hred : (r * (s * x) - ϖ • (s' * x)).map π = r.map π * (s * x).map π := by
    rw [← Matrix.map_mul]
    ext i j
    simp [hϖ]
  rw [standardColDatum_map, standardColDatum_map, hdet, hdet, hmul, hred, det_mul, map_mul]

end Shear

section GaussSum

variable [Field C] {χ : MulChar O C} {R : Type*} [CommRing R] {π : O →+* R}
  {η : MulChar R C}

/-- Let `ψ` be an additive character of `A` with conductor `O`, let `T` be integral and let `l r`
lift the matrix `r` over `R = O / ϖ O` to `O`. If `det T` is not a unit of `O`, the Gauss sum of
`r ↦ η (det r) ψ (ϖ⁻¹ tr (T l(r)))` over the matrices `r` vanishes. -/
private theorem sum_mul_addChar_lift_eq_zero [Fintype R] {ϖ : Aˣ} (hϖ : (ϖ : A) ∈ O)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩})
    (hη : ∀ c : R, c ≠ 0 → ∃ d : R, IsUnit (1 + d * c) ∧ η (1 + d * c) ≠ 1)
    (hχ : ∀ x, η (π x) = (χ x)⁻¹) {ψ : AddChar A C}
    (hψ : ∀ t : A, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) {l : Matrix b b R → Matrix b b O}
    (hl : ∀ r, (l r).map π = r) {T : Matrix b b O} (hT : ¬IsUnit T.det) :
    ∑ r : Matrix b b R, η r.det *
      ψ (T.map Subtype.val * ((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val).trace = 0 := by
  obtain ⟨φ, -, hφ⟩ := TauCeti.exists_isPrimitive_addChar_apply_eq hϖ hπ hker hψ
  have hdet : η (T.map π).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hχ, χ.map_nonunit hT, _root_.inv_zero]
  calc
    _ = φ.traceFourier (fun r ↦ η r.det) (T.map π) := by
      rw [AddChar.traceFourier_apply]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg _ ?_
      have htr : (T.map π * r).trace = π (T * l r).trace := by
        conv_lhs => rw [← hl r, ← Matrix.map_mul]
        exact (AddMonoidHom.map_trace π.toAddMonoidHom _).symm
      rw [htr, hφ]
      congr 1
      simp [trace, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
    _ = 0 := by
      rw [AddChar.traceFourier_eq_inv_det_mul φ hη _ (by simp), MulChar.inv_apply_eq_inv', hdet,
        _root_.inv_zero, zero_mul]

/-- Let `Λ` be a linear functional that multiplies by `ψ (tr (T z))` under the shears
`S_z(y) = Ψ_s (y + u z s y)` of the standard column datum `Ψ_s`, and that kills `Ψ_s` when
`T ∈ GL_b(O)`. Then `Λ` kills the Gauss sum of the shears. -/
private theorem map_sum_shear_eq_zero [Fintype R] {ϖ : Aˣ} (hϖ : (ϖ : A) ∈ O)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩})
    (hη : ∀ c : R, c ≠ 0 → ∃ d : R, IsUnit (1 + d * c) ∧ η (1 + d * c) ≠ 1)
    (hχ : ∀ x, η (π x) = (χ x)⁻¹) {ψ : AddChar A C}
    (hψ : ∀ t : A, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) {l : Matrix b b R → Matrix b b O}
    (hl : ∀ r, (l r).map π = r) {s : Matrix b (b ⊕ a) O} {u : Matrix (b ⊕ a) b O}
    (hsu : s * u = 0) {S : Matrix b b A → Matrix (b ⊕ a) b A → C}
    (hS : ∀ z y, S z y = O.standardColDatum χ s
      (y + u.map Subtype.val * (z * (s.map Subtype.val * y))))
    {T : Matrix b b A} (Λ : (Matrix (b ⊕ a) b A → C) →ₗ[C] C)
    (hΛ : ∀ z, Λ (S z) = ψ (T * z).trace * Λ (O.standardColDatum χ s))
    (hT : (∃ g : GL b O, g.val.map Subtype.val = T) → Λ (O.standardColDatum χ s) = 0) :
    Λ (∑ r, η r.det • S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val)) = 0 := by
  by_cases h₀ : Λ (O.standardColDatum χ s) = 0
  · simp [hΛ, h₀]
  -- `T` is integral, because `S z` is the standard datum itself for integral `z`
  have hTO (i j : b) : T i j ∈ O := by
    refine (hψ _).1 fun x hx ↦ ?_
    have hshear : S ((single j i (⟨x, hx⟩ : O)).map Subtype.val) = O.standardColDatum χ s := by
      funext y
      have hv : s * (u * single j i (⟨x, hx⟩ : O)) = 0 := by
        rw [← Matrix.mul_assoc, hsu, Matrix.zero_mul]
      rw [hS, ← O.standardColDatum_add_mul χ hv y, Matrix.map_val_mul, Matrix.mul_assoc]
    have h := hΛ ((single j i (⟨x, hx⟩ : O)).map Subtype.val)
    rw [hshear, eq_comm, mul_eq_right₀ h₀, ← Subring.coe_subtype, map_single,
      trace_mul_single] at h
    simpa using h
  obtain ⟨T, rfl⟩ : ∃ T₀ : Matrix b b O, T₀.map Subtype.val = T := ⟨of fun i j ↦ ⟨_, hTO i j⟩, rfl⟩
  have hdet : ¬IsUnit T.det := fun h ↦ h₀ (hT ⟨GeneralLinearGroup.mk'' T h, rfl⟩)
  simp only [map_sum, map_smul, hΛ, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
  rw [sum_mul_addChar_lift_eq_zero hϖ hπ hker hη hχ hψ hl hdet, zero_mul]

omit [DecidableEq b] [Field C] in
/-- Let `x` be the shear by `ϖ⁻¹ l` of `-ϖ⁻¹ y`, that is `x = -ϖ⁻¹ y + u (ϖ⁻¹ l) s (-ϖ⁻¹ y)`, with
`s u = 0`. If `x` is integral, then `s x = -ϖ⁻¹ s y` and `y = u l s x - ϖ x`. -/
private theorem map_mul_eq_and_eq_map_of_shear {ϖ : Aˣ} (hϖ : (ϖ : A) ∈ O)
    {s : Matrix b (b ⊕ a) O} {u : Matrix (b ⊕ a) b O} (hsu : s * u = 0) {l : Matrix b b O}
    {x : Matrix (b ⊕ a) b O} {y : Matrix (b ⊕ a) b A}
    (hx : x.map Subtype.val = -((ϖ⁻¹ : Aˣ) : A) • y + u.map Subtype.val *
      ((((ϖ⁻¹ : Aˣ) : A) • l.map Subtype.val) *
        (s.map Subtype.val * -((ϖ⁻¹ : Aˣ) : A) • y))) :
    (s * x).map Subtype.val = -((ϖ⁻¹ : Aˣ) : A) • (s.map Subtype.val * y) ∧
      y = (u * (l * (s * x)) - (⟨ϖ, hϖ⟩ : O) • x).map Subtype.val := by
  have hsu' : s.map Subtype.val * u.map Subtype.val = (0 : Matrix b b A) := by
    rw [← Matrix.map_val_mul, hsu, Matrix.map_zero _ (ZeroMemClass.coe_zero O)]
  have hsx : (s * x).map Subtype.val = -((ϖ⁻¹ : Aˣ) : A) • (s.map Subtype.val * y) := by
    rw [Matrix.map_val_mul, hx, Matrix.mul_add, ← Matrix.mul_assoc _ (u.map _), hsu',
      Matrix.zero_mul, add_zero, Matrix.mul_smul]
  refine ⟨hsx, ?_⟩
  have hmap : (u * (l * (s * x)) - (⟨ϖ, hϖ⟩ : O) • x).map Subtype.val =
      u.map Subtype.val * (l.map Subtype.val * (s * x).map Subtype.val) -
        (ϖ : A) • x.map Subtype.val := by
    rw [← Matrix.map_val_mul, ← Matrix.map_val_mul]
    generalize u * (l * (s * x)) = m
    ext
    simp
  rw [hmap, hsx, hx]
  simp [smul_smul]

variable (χ) in
/-- The shear by `ϖ⁻¹` of the standard column datum of `s` is `1` at `-ϖ⁻¹ (u - ϖ k)` when
`s u = 0` and `s k = 1`. -/
private theorem shear_neg_inv_smul_eq_one {ϖ : Aˣ} (hϖ : (ϖ : A) ∈ O) {s : Matrix b (b ⊕ a) O}
    {u k : Matrix (b ⊕ a) b O} (hsu : s * u = 0) (hk : s * k = 1)
    {S : Matrix b b A → Matrix (b ⊕ a) b A → C}
    (hS : ∀ z y, S z y = O.standardColDatum χ s
      (y + u.map Subtype.val * (z * (s.map Subtype.val * y)))) :
    S (((ϖ⁻¹ : Aˣ) : A) • (1 : Matrix b b O).map Subtype.val)
      (-((ϖ⁻¹ : Aˣ) : A) • (u - (⟨ϖ, hϖ⟩ : O) • k).map Subtype.val) = 1 := by
  have hone : (1 : Matrix b b O).map Subtype.val = (1 : Matrix b b A) :=
    Matrix.map_one _ (ZeroMemClass.coe_zero O) (OneMemClass.coe_one O)
  have hsu' : s.map Subtype.val * u.map Subtype.val = (0 : Matrix b b A) := by
    rw [← Matrix.map_val_mul, hsu, Matrix.map_zero _ (ZeroMemClass.coe_zero O)]
  have hsk : s.map Subtype.val * k.map Subtype.val = (1 : Matrix b b A) := by
    rw [← Matrix.map_val_mul, hk, hone]
  have hy : -((ϖ⁻¹ : Aˣ) : A) • (u - (⟨ϖ, hϖ⟩ : O) • k).map Subtype.val =
      k.map Subtype.val - ((ϖ⁻¹ : Aˣ) : A) • u.map Subtype.val := by
    ext
    simp [mul_sub, neg_add_eq_sub]
  have hs : s.map Subtype.val * (k.map Subtype.val - ((ϖ⁻¹ : Aˣ) : A) • u.map Subtype.val) = 1 := by
    rw [Matrix.mul_sub, hsk, Matrix.mul_smul, hsu', smul_zero, sub_zero]
  rw [hS, hy, hs, hone, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel,
    standardColDatum_map, hk, det_one, map_one, inv_one]

/-- At `-ϖ⁻¹ y`, at most one term `η (det r) S_z`, `z = ϖ⁻¹ l(r)`, of the Gauss sum of the shears
of the standard column datum of `s` is not zero, and such a term is the standard column datum of
`s'` at `y`. So the sum is equal to it. -/
private theorem sum_shear_eq_standardColDatum_of_ne_zero [Fintype R] {ϖ : Aˣ}
    (hϖ : (ϖ : A) ∈ O) (hϖπ : π ⟨ϖ, hϖ⟩ = 0) (hχ : ∀ x, η (π x) = (χ x)⁻¹)
    {l : Matrix b b R → Matrix b b O} (hl : ∀ r, (l r).map π = r) {s s' : Matrix b (b ⊕ a) O}
    {u : Matrix (b ⊕ a) b O} (hsu : s * u = 0) (hs'u : s' * u = 1)
    {S : Matrix b b A → Matrix (b ⊕ a) b A → C}
    (hS : ∀ z y, S z y = O.standardColDatum χ s
      (y + u.map Subtype.val * (z * (s.map Subtype.val * y)))) {y : Matrix (b ⊕ a) b A}
    {r : Matrix b b R}
    (hr : η r.det * S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val) (-((ϖ⁻¹ : Aˣ) : A) • y) ≠ 0) :
    ∑ r, η r.det * S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val) (-((ϖ⁻¹ : Aˣ) : A) • y) =
      O.standardColDatum χ s' y := by
  -- a nonzero term has an integral argument `x`, and `y = u l(r) s x - ϖ x`
  have hterm {r : Matrix b b R} (hr : η r.det *
      S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val) (-((ϖ⁻¹ : Aˣ) : A) • y) ≠ 0) :
      ∃ x : Matrix (b ⊕ a) b O, IsUnit (s * x).det ∧
        S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val) (-((ϖ⁻¹ : Aˣ) : A) • y) =
          O.standardColDatum χ s (x.map Subtype.val) ∧
        (s * x).map Subtype.val = -((ϖ⁻¹ : Aˣ) : A) • (s.map Subtype.val * y) ∧
        y = (u * (l r * (s * x)) - (⟨ϖ, hϖ⟩ : O) • x).map Subtype.val := by
    have h := right_ne_zero_of_mul hr
    rw [hS] at h
    obtain ⟨x, hx, hdet⟩ := (O.standardColDatum_ne_zero_iff χ s).1 h
    exact ⟨x, hdet, by rw [hS, hx], map_mul_eq_and_eq_map_of_shear hϖ hsu hx⟩
  obtain ⟨x, hdet, hSx, hsx, hy⟩ := hterm hr
  rw [Finset.sum_eq_single r (fun r' _ hne ↦ ?_) (by simp)]
  · conv_rhs => rw [hy, standardColDatum_mul_sub_smul hχ hϖπ s hs'u, hl]
    rw [hSx]
  · by_contra hr'
    obtain ⟨x', -, -, hsx', hy'⟩ := hterm hr'
    -- `s x' = s x`, so `r' (s x) = s' y = r (s x)` modulo `ϖ`, and `s x` is invertible
    have hinj := Matrix.map_injective (m := b) (n := b) (Subtype.val_injective (p := (· ∈ O)))
    have hsxx : s * x' = s * x := hinj (hsx'.trans hsx.symm)
    have hred (r : Matrix b b R) (x : Matrix (b ⊕ a) b O) :
        (s' * (u * (l r * (s * x)) - (⟨ϖ, hϖ⟩ : O) • x)).map π = r * (s * x).map π := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hs'u, Matrix.one_mul, Matrix.mul_smul]
      conv_rhs => rw [← hl r, ← Matrix.map_mul]
      ext
      simp [hϖπ]
    have hyy := Matrix.map_injective (Subtype.val_injective (p := (· ∈ O))) (hy'.symm.trans hy)
    have hrr : r' * (s * x).map π = r * (s * x).map π := by
      rw [← hred r x, ← hyy, hred r' x', hsxx]
    have hunit : IsUnit ((s * x).map π) :=
      ((isUnit_iff_isUnit_det _).2 hdet).map π.mapMatrix
    exact hne (hunit.mul_right_cancel hrr)

/-- **The Gauss sum of the shears of the standard column datum.** Let `ϖ` be a unit of `A` in `O`
and `π : O → R` a surjection onto a finite ring with kernel `ϖ O`. Let `χ⁻¹ = η ∘ π` for a primitive
character `η` of `R`, and let the additive character `ψ` of `A` have conductor `O`. Let `s`, `s'`,
`u` be integral with `s u = 0` and `s' u = 1`, and write `Ψ_s`, `Ψ_{s'}` for the standard column
data. There is a linear combination `G` of the shears `S_z(y) = Ψ_s (y + u z s y)` such that

* `Λ G = 0` for every matrix `T` and every linear functional `Λ` with
  `Λ (S_z) = ψ (tr (T z)) Λ (Ψ_s)` for all `z`, and with `Λ (Ψ_s) = 0` in case `T ∈ GL_b(O)`;
* `G (-ϖ⁻¹ y)` is `0` or `Ψ_{s'}(y)` for every `y`, and it is `1` at `y = u - ϖ k` for every
  integral `k` with `s k = 1`. -/
theorem exists_mem_span_shear_standardColDatum [Finite R] {ϖ : Aˣ} (hϖ : (ϖ : A) ∈ O)
    (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {⟨ϖ, hϖ⟩})
    (hη : ∀ c : R, c ≠ 0 → ∃ d : R, IsUnit (1 + d * c) ∧ η (1 + d * c) ≠ 1)
    (hχ : ∀ x, η (π x) = (χ x)⁻¹) {ψ : AddChar A C}
    (hψ : ∀ t : A, (∀ x ∈ O, ψ (t * x) = 1) ↔ t ∈ O) {s s' : Matrix b (b ⊕ a) O}
    {u : Matrix (b ⊕ a) b O} (hsu : s * u = 0) (hs'u : s' * u = 1)
    {S : Matrix b b A → Matrix (b ⊕ a) b A → C}
    (hS : ∀ z y, S z y = O.standardColDatum χ s
      (y + u.map Subtype.val * (z * (s.map Subtype.val * y)))) :
    ∃ G ∈ Submodule.span C (Set.range S),
      (∀ (T : Matrix b b A) (Λ : (Matrix (b ⊕ a) b A → C) →ₗ[C] C),
        (∀ z, Λ (S z) = ψ (T * z).trace * Λ (O.standardColDatum χ s)) →
        ((∃ g : GL b O, g.val.map Subtype.val = T) → Λ (O.standardColDatum χ s) = 0) →
        Λ G = 0) ∧
      (∀ y, G (-((ϖ⁻¹ : Aˣ) : A) • y) = 0 ∨
        G (-((ϖ⁻¹ : Aˣ) : A) • y) = O.standardColDatum χ s' y) ∧
      ∀ k : Matrix (b ⊕ a) b O, s * k = 1 →
        G (-((ϖ⁻¹ : Aˣ) : A) • (u - (⟨ϖ, hϖ⟩ : O) • k).map Subtype.val) = 1 := by
  classical
  cases nonempty_fintype R
  have hϖπ : π ⟨ϖ, hϖ⟩ = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  -- `l r` is a lift of `r` to `O`, with `l 1 = 1`
  obtain ⟨l, hl, hl₁⟩ : ∃ l : Matrix b b R → Matrix b b O, (∀ r, (l r).map π = r) ∧ l 1 = 1 := by
    refine ⟨Function.update (fun r ↦ r.map (Function.surjInv hπ)) 1 1, fun r ↦ ?_, by simp⟩
    obtain rfl | hr := eq_or_ne r 1
    · simp
    · ext
      simp [hr, Function.surjInv_eq hπ]
  let G : Matrix (b ⊕ a) b A → C := ∑ r, η r.det • S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val)
  have hG (y : Matrix (b ⊕ a) b A) :
      G y = ∑ r, η r.det * S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val) y := by
    simp [G]
  refine ⟨G, sum_mem fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
    fun T Λ hΛ hT ↦ map_sum_shear_eq_zero hϖ hπ hker hη hχ hψ hl hsu hS Λ hΛ hT,
    fun y ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hG]
    by_cases h : ∃ r, η r.det *
        S (((ϖ⁻¹ : Aˣ) : A) • (l r).map Subtype.val) (-((ϖ⁻¹ : Aˣ) : A) • y) ≠ 0
    · obtain ⟨r, hr⟩ := h
      exact .inr (sum_shear_eq_standardColDatum_of_ne_zero hϖ hϖπ hχ hl hsu hs'u hS hr)
    · push Not at h
      exact .inl (Finset.sum_eq_zero fun r _ ↦ h r)
  · have h₁ := shear_neg_inv_smul_eq_one χ hϖ hsu hk hS
    rw [hG, sum_shear_eq_standardColDatum_of_ne_zero hϖ hϖπ hχ hl hsu hs'u hS (r := 1)
      (by rw [hl₁, h₁]; simp), standardColDatum_map, ← hχ, RingHom.map_det, RingHom.mapMatrix_apply,
      Matrix.mul_sub, hs'u, Matrix.mul_smul]
    have hred : (1 - (⟨ϖ, hϖ⟩ : O) • (s' * k)).map π = 1 := by
      ext i j
      simp [hϖπ, Matrix.one_apply, apply_ite π]
    rw [hred, det_one, map_one]

end GaussSum

end Subring
