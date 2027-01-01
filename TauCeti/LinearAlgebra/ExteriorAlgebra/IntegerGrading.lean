/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The integer grading of an exterior algebra

The exterior algebra `Λ_R M` is graded by exterior degree, with pieces the exterior powers
`⋀[R]^n M`; Mathlib records this as an `ℕ`-graded algebra.  Extending by zero in negative degrees
gives the cohomological `ℤ`-grading (`TauCeti.ExteriorAlgebra.integerGrading`), in which the
generators `ι R m` have degree one.

For this grading the grade involution is the sign `(-1) ^ p` on the piece of degree `p`, a
contraction lowers the degree by one, and left multiplication by a generator raises it by one.

## Main definitions

* `TauCeti.ExteriorAlgebra.integerGrading`: the `ℤ`-grading of `Λ_R M` by exterior degree.
* `TauCeti.ExteriorAlgebra.integerGradedAlgebra`: `Λ_R M` as a `ℤ`-graded algebra.
* `TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading`: for an `S`-algebra `R`, the same
  grading by `S`-submodules, making `Λ_R M` a `ℤ`-graded `S`-algebra.

## Main results

* `TauCeti.ExteriorAlgebra.integerGrading_eq_bot_of_span_eq_top_of_card_lt`,
  `TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading_eq_bot_of_span_eq_top_of_card_lt`: the
  grading vanishes in degrees above the size of a finite spanning family of `M`.
* `TauCeti.ExteriorAlgebra.involute_of_mem_integerGrading`: the grade involution is `p.negOnePow`
  on the piece of degree `p`.
* `ExteriorAlgebra.map_involute_of_map_mem_integerGrading`,
  `ExteriorAlgebra.map_involute_of_map_mem_exteriorPower`: any additive map shifting the
  integer grading, or raising the exterior degree, by `r` intertwines the grade involution by
  `r.negOnePow`.
* `TauCeti.ExteriorAlgebra.contractLeft_mem_integerGrading`: contraction has degree `-1`.
* `TauCeti.ExteriorAlgebra.ι_mul_mem_integerGrading`: left multiplication by a generator has
  degree one.
* `TauCeti.ExteriorAlgebra.mul_self_eq_zero_of_mem_integerGrading_one`: degree-one elements square
  to zero.
* `TauCeti.ExteriorAlgebra.map_mem_integerGrading_of_map_mem_exteriorPower`: a map raising the
  exterior degree by `r` raises the integer degree by `r`.
* `TauCeti.ExteriorAlgebra.map_mem_integerGrading`: the map of exterior algebras induced by a
  linear map has degree zero.
* `TauCeti.ExteriorAlgebra.involute_of_mem_restrictScalarsIntegerGrading`,
  `TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading_natCast`: the restricted grading has the
  same pieces and the same signs.
* `TauCeti.ExteriorAlgebra.algHom_mem_of_mem_restrictScalarsIntegerGrading`: an algebra
  homomorphism from an exterior algebra to a `ℤ`-graded algebra preserves degrees if it does on
  scalars and on a spanning family of generators.
-/

public section

open CliffordAlgebra

namespace TauCeti.ExteriorAlgebra

variable (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The cohomological `ℤ`-grading of the exterior algebra by exterior degree: the `n`-th exterior
power in degree `n ≥ 0`, and zero in negative degrees. -/
def integerGrading : ℤ → Submodule R (ExteriorAlgebra R M) :=
  Graded.extendByZero fun n : ℕ ↦ ⋀[R]^n M

/-- The exterior algebra is a `ℤ`-graded algebra for `integerGrading`, as the extension by zero of
the exterior powers. -/
@[instance_reducible]
noncomputable def integerGradedAlgebra : GradedAlgebra (integerGrading R M) :=
  Graded.gradedAlgebraExtendByZero _

attribute [instance] integerGradedAlgebra

variable {R M}

/-- In a nonnegative degree the integer grading is the exterior power. -/
@[simp]
theorem integerGrading_natCast (n : ℕ) : integerGrading R M n = ⋀[R]^n M :=
  Graded.extendByZero_natCast _ n

/-- The integer grading vanishes in negative degrees. -/
theorem integerGrading_of_neg {p : ℤ} (hp : p < 0) : integerGrading R M p = ⊥ :=
  Graded.extendByZero_of_neg _ hp

/-- The integer grading vanishes in degrees above the size of a finite spanning family of `M`. -/
theorem integerGrading_eq_bot_of_span_eq_top_of_card_lt {ι : Type*} [Finite ι] (v : ι → M)
    (hv : Submodule.span R (Set.range v) = ⊤) {p : ℤ} (hp : Nat.card ι < p) :
    integerGrading R M p = ⊥ := by
  lift p to ℕ using by omega
  have := exteriorPower.subsingleton_of_span_eq_top_of_card_lt v hv p (by exact_mod_cast hp)
  rw [integerGrading_natCast, Submodule.eq_bot_iff]
  exact fun x hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ⋀[R]^p M) 0)

/-- The generators have degree one. -/
theorem ι_mem_integerGrading_one (m : M) : ExteriorAlgebra.ι R m ∈ integerGrading R M 1 := by
  rw [← Nat.cast_one, integerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ _

/-- **Degree-one elements of an exterior algebra square to zero.** -/
theorem mul_self_eq_zero_of_mem_integerGrading_one {x : ExteriorAlgebra R M}
    (hx : x ∈ integerGrading R M 1) : x * x = 0 := by
  rw [← Nat.cast_one, integerGrading_natCast, _root_.ExteriorAlgebra.exteriorPower, pow_one] at hx
  obtain ⟨m, rfl⟩ := hx
  exact ExteriorAlgebra.ι_sq_zero m

/-- **The grade involution acts on the piece of degree `p` by `(-1) ^ p`.** -/
theorem involute_of_mem_integerGrading {p : ℤ} {x : ExteriorAlgebra R M}
    (hx : x ∈ integerGrading R M p) :
    involute (Q := (0 : QuadraticForm R M)) x = p.negOnePow • x := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [integerGrading_of_neg hp, Submodule.mem_bot] at hx
    simp [hx]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rw [integerGrading_natCast] at hx
  rw [involute_of_mem_exteriorPower hx]
  simp [Int.negOnePow_def, Units.smul_def, ← Int.cast_smul_eq_zsmul R]

/-- **Contraction lowers the degree by one.** -/
theorem contractLeft_mem_integerGrading (d : Module.Dual R M) {p : ℤ} {x : ExteriorAlgebra R M}
    (hx : x ∈ integerGrading R M p) :
    contractLeft (Q := (0 : QuadraticForm R M)) d x ∈ integerGrading R M (p - 1) := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [integerGrading_of_neg hp, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rw [integerGrading_natCast] at hx
  rcases n with _ | n
  · rw [contractLeft_eq_zero_of_mem_exteriorPower_zero _ hx]
    exact zero_mem _
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, integerGrading_natCast]
    exact contractLeft_mem_exteriorPower _ hx

/-- **Left multiplication by a generator raises the degree by one.** -/
theorem ι_mul_mem_integerGrading (m : M) {p : ℤ} {x : ExteriorAlgebra R M}
    (hx : x ∈ integerGrading R M p) :
    ExteriorAlgebra.ι R m * x ∈ integerGrading R M (p + 1) := by
  rw [add_comm]
  exact SetLike.mul_mem_graded (ι_mem_integerGrading_one m) hx

/-- **A map raising the exterior degree by `r` raises the integer degree by `r`**: if `f` maps
`⋀[R]^n M` into `⋀[R]^(n + r) N` for every `n`, it maps `integerGrading R M p` into
`integerGrading R N (p + r)`. -/
theorem map_mem_integerGrading_of_map_mem_exteriorPower {N F : Type*} [AddCommGroup N]
    [Module R N] [FunLike F (ExteriorAlgebra R M) (ExteriorAlgebra R N)]
    [ZeroHomClass F (ExteriorAlgebra R M) (ExteriorAlgebra R N)] (f : F) (r : ℕ)
    (hf : ∀ {n : ℕ} {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^n M → f x ∈ ⋀[R]^(n + r) N) {p : ℤ}
    {x : ExteriorAlgebra R M} (hx : x ∈ integerGrading R M p) :
    f x ∈ integerGrading R N (p + r) := by
  rcases lt_or_ge p 0 with hp | hp
  · rw [integerGrading_of_neg hp, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  rw [integerGrading_natCast] at hx
  rw [← Nat.cast_add, integerGrading_natCast]
  exact hf hx

/-- **The map induced by a linear map has degree zero.** -/
theorem map_mem_integerGrading {N : Type*} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {p : ℤ}
    {x : ExteriorAlgebra R M} (hx : x ∈ integerGrading R M p) :
    ExteriorAlgebra.map f x ∈ integerGrading R N p := by
  simpa using map_mem_integerGrading_of_map_mem_exteriorPower (ExteriorAlgebra.map f) 0
    f.exteriorAlgebra_map_mem_exteriorPower hx

end TauCeti.ExteriorAlgebra

namespace TauCeti.ExteriorAlgebra

section RestrictScalars

variable (S R M : Type*) [CommRing S] [CommRing R] [Algebra S R] [AddCommGroup M] [Module R M]
  [Module S M] [IsScalarTower S R M]

/-- The integer grading of `Λ_R M` by exterior degree, restricted to `S`-submodules for an
`S`-algebra `R`. It makes `Λ_R M` a `ℤ`-graded `S`-algebra, the grading of a de Rham algebra
whose exterior derivative is only `S`-linear. -/
def restrictScalarsIntegerGrading (p : ℤ) : Submodule S (ExteriorAlgebra R M) :=
  (integerGrading R M p).restrictScalars S

/-- The exterior algebra `Λ_R M` is a `ℤ`-graded `S`-algebra for the restricted integer grading.
-/
noncomputable instance : GradedAlgebra (restrictScalarsIntegerGrading S R M) :=
  inferInstanceAs <| GradedAlgebra fun p ↦ (integerGrading R M p).restrictScalars S

variable {S R M}

/-- The restricted integer grading in degree `p` is the integer grading viewed over `S`. -/
theorem restrictScalarsIntegerGrading_def (p : ℤ) :
    restrictScalarsIntegerGrading S R M p = (integerGrading R M p).restrictScalars S :=
  (rfl)

/-- Membership in the restricted integer grading is membership in the integer grading. -/
@[simp]
theorem mem_restrictScalarsIntegerGrading_iff {p : ℤ} {x : ExteriorAlgebra R M} :
    x ∈ restrictScalarsIntegerGrading S R M p ↔ x ∈ integerGrading R M p :=
  Iff.rfl

/-- In a nonnegative degree the restricted integer grading is the exterior power. -/
@[simp]
theorem restrictScalarsIntegerGrading_natCast (n : ℕ) :
    restrictScalarsIntegerGrading S R M n = (⋀[R]^n M).restrictScalars S := by
  ext x
  simp

/-- In a nonnegative degree `n`, membership in the restricted integer grading is membership in the
exterior power `⋀[R]^n M`. -/
theorem mem_restrictScalarsIntegerGrading_natCast {n : ℕ} {x : ExteriorAlgebra R M} :
    x ∈ restrictScalarsIntegerGrading S R M n ↔ x ∈ ⋀[R]^n M := by
  simp

/-- The restricted integer grading vanishes in negative degrees. -/
theorem restrictScalarsIntegerGrading_of_neg {p : ℤ} (hp : p < 0) :
    restrictScalarsIntegerGrading S R M p = ⊥ := by
  ext x
  simp [integerGrading_of_neg hp]

/-- The restricted integer grading vanishes in degrees above the size of a finite spanning family
of `M`. -/
theorem restrictScalarsIntegerGrading_eq_bot_of_span_eq_top_of_card_lt {ι : Type*} [Finite ι]
    (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤) {p : ℤ} (hp : Nat.card ι < p) :
    restrictScalarsIntegerGrading S R M p = ⊥ := by
  rw [restrictScalarsIntegerGrading_def, integerGrading_eq_bot_of_span_eq_top_of_card_lt v hv hp,
    Submodule.restrictScalars_bot]

/-- The grade involution acts on the piece of degree `p` of the restricted integer grading by
`(-1) ^ p`. -/
theorem involute_of_mem_restrictScalarsIntegerGrading {p : ℤ} {x : ExteriorAlgebra R M}
    (hx : x ∈ restrictScalarsIntegerGrading S R M p) :
    involute (Q := (0 : QuadraticForm R M)) x = p.negOnePow • x :=
  involute_of_mem_integerGrading (mem_restrictScalarsIntegerGrading_iff.mp hx)

/-- Scalars `algebraMap R _ r` have degree zero in the restricted integer grading. -/
theorem algebraMap_mem_restrictScalarsIntegerGrading_zero (r : R) :
    algebraMap R (ExteriorAlgebra R M) r ∈ restrictScalarsIntegerGrading S R M 0 := by
  rw [← Nat.cast_zero, mem_restrictScalarsIntegerGrading_natCast,
    _root_.ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.algebraMap_mem r

/-- The generators have degree one in the restricted integer grading. -/
theorem ι_mem_restrictScalarsIntegerGrading_one (m : M) :
    ExteriorAlgebra.ι R m ∈ restrictScalarsIntegerGrading S R M 1 :=
  mem_restrictScalarsIntegerGrading_iff.mpr (ι_mem_integerGrading_one m)

/-- A homomorphism of `S`-algebras from an exterior algebra to a `ℤ`-graded algebra preserves
degrees as soon as it sends scalars to degree zero and the generators of a family spanning `M` to
degree one. -/
theorem algHom_mem_of_mem_restrictScalarsIntegerGrading {B ι : Type*} [Semiring B] [Algebra S B]
    {ℬ : ℤ → Submodule S B} [SetLike.GradedMonoid ℬ] (F : ExteriorAlgebra R M →ₐ[S] B) {v : ι → M}
    (hv : Submodule.span R (Set.range v) = ⊤) (h₀ : ∀ r, F (algebraMap R _ r) ∈ ℬ 0)
    (h₁ : ∀ i, F (ExteriorAlgebra.ι R (v i)) ∈ ℬ 1) {p : ℤ} {x : ExteriorAlgebra R M}
    (hx : x ∈ restrictScalarsIntegerGrading S R M p) : F x ∈ ℬ p := by
  have hι (m : M) : F (ExteriorAlgebra.ι R m) ∈ ℬ 1 := by
    induction (hv ▸ Submodule.mem_top : m ∈ Submodule.span R (Set.range v)) using
      Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      exact h₁ i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | smul r x _ hx =>
      rw [LinearMap.map_smul, Algebra.smul_def, map_mul]
      simpa using SetLike.mul_mem_graded (h₀ r) hx
  rcases lt_or_ge p 0 with hp | hp
  · rw [restrictScalarsIntegerGrading_of_neg hp, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    clear hp
    rw [mem_restrictScalarsIntegerGrading_natCast] at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => simpa using h₀ r
    | add x y k _ _ ihx ihy =>
      rw [map_add]
      exact add_mem ihx ihy
    | mem_mul m hm k x _ ih =>
      obtain ⟨m, rfl⟩ := hm
      rw [map_mul, Nat.cast_succ, add_comm]
      exact SetLike.mul_mem_graded (hι m) ih

end RestrictScalars

end TauCeti.ExteriorAlgebra

namespace ExteriorAlgebra

open TauCeti.ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Any additive map shifting the integer grading by `r` intertwines the grade involution by
`r.negOnePow`**: if `f` maps `integerGrading R M p` into `integerGrading R M (p + r)` for all
`p : ℤ`, then `f (involute x) = r.negOnePow • involute (f x)` for all `x`. -/
theorem map_involute_of_map_mem_integerGrading {F : Type*}
    [FunLike F (ExteriorAlgebra R M) (ExteriorAlgebra R M)]
    [AddMonoidHomClass F (ExteriorAlgebra R M) (ExteriorAlgebra R M)]
    (f : F) (r : ℤ)
    (hf : ∀ {p : ℤ} {x : ExteriorAlgebra R M},
      x ∈ integerGrading R M p → f x ∈ integerGrading R M (p + r))
    (x : ExteriorAlgebra R M) :
    f (involute (Q := (0 : QuadraticForm R M)) x) =
      r.negOnePow • involute (Q := (0 : QuadraticForm R M)) (f x) := by
  induction x using DirectSum.Decomposition.inductionOn (integerGrading R M) with
  | zero => simp
  | homogeneous x =>
    rw [involute_of_mem_integerGrading x.property, Units.smul_def, map_zsmul,
      involute_of_mem_integerGrading (hf x.property), ← mul_smul, add_comm _ r, Int.negOnePow_add,
      ← mul_assoc, Int.units_mul_self, one_mul, Units.smul_def]
  | add x y ihx ihy => simp [ihx, ihy]

/-- An additive map raising the exterior degree by `r` intertwines the grade involution by
`(-1) ^ r`: if `f` maps `⋀[R]^n M` into `⋀[R]^(n + r) M` for all `n : ℕ`, then
`f (involute x) = (-1) ^ r • involute (f x)` for all `x`. -/
theorem map_involute_of_map_mem_exteriorPower {F : Type*}
    [FunLike F (ExteriorAlgebra R M) (ExteriorAlgebra R M)]
    [AddMonoidHomClass F (ExteriorAlgebra R M) (ExteriorAlgebra R M)]
    (f : F) (r : ℕ)
    (hf : ∀ {n : ℕ} {x : ExteriorAlgebra R M}, x ∈ ⋀[R]^n M → f x ∈ ⋀[R]^(n + r) M)
    (x : ExteriorAlgebra R M) :
    f (involute (Q := (0 : QuadraticForm R M)) x) =
      (r : ℤ).negOnePow • involute (Q := (0 : QuadraticForm R M)) (f x) :=
  map_involute_of_map_mem_integerGrading f r
    (map_mem_integerGrading_of_map_mem_exteriorPower f r hf) x

end ExteriorAlgebra
