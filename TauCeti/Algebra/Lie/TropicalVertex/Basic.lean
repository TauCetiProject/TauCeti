/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Graded
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.MonoidAlgebra.MonomialDerivation
public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.RestrictScalars

/-!
# The tropical vertex Lie algebra

The homogeneous field of degree `n` and character `m` is written `z^n ∂_m`. Only nonzero
allowed degrees occur, and their characters annihilate the geometric direction `ρ n`.
The bracket of two fields uses the sum degree and the character obtained by contracting
with the two spatial directions. This is the logarithmic bracket in Mandel,
*Scattering diagrams, theta functions, and refined tropical curve counts*, Example 2.1(i).

The algebra is realized faithfully on a monoid algebra with independent exponent and tangent
variables. The field `z^n ∂_m` has exponent `(n, ρ n)` there and its character acts on the
tangent variable. Thus each character can be recovered even when the spatial map is zero.

Use `open scoped TauCeti.TropicalVertex` for the Lie algebra structure over `ℚ` when `R`
is a `ℚ`-algebra.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Basic.lean` and `Mei/Algebra/Lie/Logarithmic/Grading.lean`,
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

open AddMonoidAlgebra
open scoped DirectSum

namespace TauCeti

variable {R Γ Λ : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]

namespace TropicalVertex

variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

section Characters

/-- The coefficient module in degree `n`. Only nonzero allowed degrees carry fields. -/
def characters (R : Type*) [CommSemiring R] (n : Γ) : Submodule R (Λ →+ R) := by
  classical
  exact if n ∈ d.monoid ∧ n ≠ 0 then tangentCharacters R (ρ n) else ⊥

variable [CommSemiring R]

/-- In a nonzero allowed degree, the character module is the annihilator of the spatial degree. -/
theorem characters_of_mem {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) :
    characters d ρ R n = tangentCharacters R (ρ n) := by
  simp [characters, hn, hn₀]

/-- Character membership in an allowed nonzero degree is the tangency condition. -/
@[simp]
theorem mem_characters_of_mem {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) {m : Λ →+ R} :
    m ∈ characters d ρ R n ↔ m (ρ n) = 0 := by
  rw [characters_of_mem d ρ hn hn₀, mem_tangentCharacters]

/-- Outside the nonzero allowed degrees the character module is zero. -/
theorem characters_eq_bot {n : Γ} (hn : n ∉ d.monoid ∨ n = 0) :
    characters d ρ R n = ⊥ := by
  classical
  rcases hn with hn | rfl
  · simp [characters, hn]
  · simp [characters]

/-- A character in a forbidden degree is zero. -/
theorem character_eq_zero_of_notMem_or_degree_eq_zero {n : Γ} (hn : n ∉ d.monoid ∨ n = 0)
    (m : characters d ρ R n) : m = 0 := by
  apply Subtype.ext
  simpa only [characters_eq_bot d ρ hn, Submodule.mem_bot, ZeroMemClass.coe_zero] using m.property

/-- Composing a character with an additive map of coefficient rings keeps it tangent. -/
theorem comp_mem_characters {R' : Type*} [CommSemiring R'] (f : R →+ R') {n : Γ} {m : Λ →+ R}
    (hm : m ∈ characters d ρ R n) : f.comp m ∈ characters d ρ R' n := by
  by_cases hn : n ∈ d.monoid ∧ n ≠ 0
  · rw [mem_characters_of_mem d ρ hn.1 hn.2] at hm ⊢
    simp [hm]
  · rw [characters_eq_bot d ρ (by simpa only [not_not] using not_and_or.mp hn),
      Submodule.mem_bot] at hm
    simp [hm]

end Characters

variable [CommRing R]

/-- The bracket of two allowed tangent characters is tangent in the sum degree. -/
theorem bracketCharacter_mem {n n' : Γ} {m m' : Λ →+ R}
    (hm : m ∈ characters d ρ R n) (hm' : m' ∈ characters d ρ R n') :
    bracketCharacter ρ n n' m m' ∈ characters d ρ R (n + n') := by
  by_cases hn : n ∈ d.monoid ∧ n ≠ 0
  · by_cases hn' : n' ∈ d.monoid ∧ n' ≠ 0
    · rw [mem_characters_of_mem d ρ hn.1 hn.2] at hm
      rw [mem_characters_of_mem d ρ hn'.1 hn'.2] at hm'
      rw [mem_characters_of_mem d ρ (d.monoid.add_mem hn.1 hn'.1) (d.add_ne_zero hn.1 hn'.1 hn.2)]
      exact bracketCharacter_apply_add_eq_zero ρ hm hm'
    · rw [characters_eq_bot d ρ (by simpa only [not_not] using not_and_or.mp hn'),
        Submodule.mem_bot] at hm'
      simp [bracketCharacter_def, hm']
  · rw [characters_eq_bot d ρ (by simpa only [not_not] using not_and_or.mp hn),
      Submodule.mem_bot] at hm
    simp [bracketCharacter_def, hm]

-- A second set of variables permits recovery of every character from its action.
private def graphDerivation (n : Γ) : (Λ →+ R) →ₗ[R] Derivation R R[Γ × Λ] R[Γ × Λ] where
  toFun m := monomialDerivation (((AddMonoidHom.id Γ).prod ρ) n) (m.comp (AddMonoidHom.snd Γ Λ))
  map_add' m m' := by rw [AddMonoidHom.add_comp, map_add]
  map_smul' c m := by rw [AddMonoidHom.smul_comp, map_smul, RingHom.id_apply]

private theorem graphDerivation_apply (n : Γ) (m : Λ →+ R) :
    graphDerivation ρ n m =
      monomialDerivation (((AddMonoidHom.id Γ).prod ρ) n) (m.comp (AddMonoidHom.snd Γ Λ)) := rfl

private theorem graphDerivation_lie (n n' : Γ) (m m' : Λ →+ R) :
    ⁅graphDerivation ρ n m, graphDerivation ρ n' m'⁆ =
      graphDerivation ρ (n + n') (bracketCharacter ρ n n' m m') := by
  let f := (AddMonoidHom.id Γ).prod ρ
  simp only [graphDerivation_apply]
  rw [lie_monomialDerivation, ← f.map_add, bracketCharacter_comp (AddMonoidHom.id (Γ × Λ)) ρ
    (AddMonoidHom.snd Γ Λ) (p := n) (p' := n') rfl rfl]

private def graphPiece (n : Γ) : Submodule R (Derivation R R[Γ × Λ] R[Γ × Λ]) :=
  (characters d ρ R n).map (graphDerivation ρ n)

private theorem lie_mem_graphPiece {n n' : Γ} {x y : Derivation R R[Γ × Λ] R[Γ × Λ]}
    (hx : x ∈ graphPiece d ρ n) (hy : y ∈ graphPiece d ρ n') :
    ⁅x, y⁆ ∈ graphPiece d ρ (n + n') := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨m', hm', rfl⟩ := Submodule.mem_map.mp hy
  rw [graphDerivation_lie]
  exact Submodule.mem_map_of_mem (bracketCharacter_mem d ρ hm hm')

end TropicalVertex

variable [CommRing R]

open TropicalVertex in
/-- The Lie algebra of formal positive tangent logarithmic fields. Its realization on the
exponent–tangent monoid algebra distinguishes characters with the same pullback along `ρ`. -/
def tropicalVertexLieAlgebra (R : Type*) [CommRing R] (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) :
    LieSubalgebra R (Derivation R R[Γ × Λ] R[Γ × Λ]) where
  toSubmodule := ⨆ n, graphPiece d ρ n
  lie_mem' hx hy :=
    lie_mem_of_mem_iSup _ _ _
      (fun n n' _ hx _ hy ↦ le_iSup (graphPiece d ρ) (n + n') (lie_mem_graphPiece d ρ hx hy)) hx hy

namespace TropicalVertex

variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

variable [Algebra ℚ R] in
/-- The rational Lie algebra uses the restricted scalar action of the coefficient algebra. -/
scoped instance instRatLieAlgebra : LieAlgebra ℚ (tropicalVertexLieAlgebra R d ρ) where
  lie_smul := by
    let restricted := LieAlgebra.restrictScalars ℚ R (tropicalVertexLieAlgebra R d ρ)
    -- The BCH action needs the inferred module to retain the coefficient scalar tower.
    have hModule : restricted.toModule =
        (inferInstance : Module ℚ (tropicalVertexLieAlgebra R d ρ)) := Subsingleton.elim _ _
    simpa +instances only [hModule] using restricted.lie_smul

/-- The logarithmic field with the indicated homogeneous degree and character. -/
def single (n : Γ) : characters d ρ R n →ₗ[R] tropicalVertexLieAlgebra R d ρ :=
  ((graphDerivation ρ n).comp (characters d ρ R n).subtype).codRestrict
    (tropicalVertexLieAlgebra R d ρ).toSubmodule
    (fun m ↦ le_iSup (graphPiece d ρ) n (Submodule.mem_map_of_mem m.property))

/-- Equal degrees and equal underlying characters determine equal homogeneous fields. -/
theorem single_congr {n n' : Γ} (hn : n = n') {m : characters d ρ R n}
    {m' : characters d ρ R n'} (hm : m.val = m'.val) :
    single d ρ n m = single d ρ n' m' := by
  subst n'
  exact congrArg (single d ρ n) (Subtype.ext hm)

private theorem single_coe (n : Γ) (m : characters d ρ R n) :
    (single d ρ n m).val = graphDerivation ρ n m.val := (rfl)

/-- In the faithful realization a field acts by its character on the tangent variable, shifting
both exponent and tangent variables by its graph degree. -/
@[simp]
theorem single_apply (n : Γ) (m : characters d ρ R n) (p : Γ × Λ) (r : R) :
    (single d ρ n m).val (AddMonoidAlgebra.single p r) =
      AddMonoidAlgebra.single ((n, ρ n) + p) (m.val p.2 * r) := by
  rw [single_coe]
  exact monomialDerivation_single _ _ _ _

/-- The Lie bracket on generators is the logarithmic bracket. -/
@[simp]
theorem lie_single_single (n n' : Γ) (m : characters d ρ R n) (m' : characters d ρ R n') :
    ⁅single d ρ n m, single d ρ n' m'⁆ =
      single d ρ (n + n') ⟨bracketCharacter ρ n n' m.val m'.val,
        bracketCharacter_mem d ρ m.property m'.property⟩ :=
  Subtype.ext (graphDerivation_lie ρ n n' m.val m'.val)

/-- The homogeneous submodule of logarithmic fields in an exponent degree. -/
def grading (n : Γ) : Submodule R (tropicalVertexLieAlgebra R d ρ) := LinearMap.range (single d ρ n)

/-- The degree grading is given by the ranges of the homogeneous field inclusions. -/
theorem grading_def : grading (R := R) d ρ = fun n ↦ LinearMap.range (single d ρ n) := (rfl)

/-- A field is homogeneous of degree `n` exactly when it is a single field of that degree. -/
theorem mem_grading_iff {n : Γ} {x : tropicalVertexLieAlgebra R d ρ} :
    x ∈ grading d ρ n ↔ ∃ m : characters d ρ R n, single d ρ n m = x := Iff.rfl

variable {d ρ} in
/-- The field associated to any single character belongs to its homogeneous piece. -/
@[simp]
theorem single_mem_grading (n : Γ) (m : characters d ρ R n) :
    single d ρ n m ∈ grading d ρ n := LinearMap.mem_range_self _ m

private def sumFields : (⨁ n, characters d ρ R n) →ₗ[R] tropicalVertexLieAlgebra R d ρ := by
  classical
  exact DirectSum.toModule R Γ _ (single d ρ)

private theorem sumFields_of [DecidableEq Γ] (n : Γ) (m : characters d ρ R n) :
    sumFields d ρ (DirectSum.of _ n m) = single d ρ n m := by
  unfold sumFields
  rw [← DirectSum.lof_eq_of R]
  -- The local classical index decision in sumFields agrees with the supplied instance.
  convert DirectSum.toModule_lof R (φ := single d ρ) n m

private theorem sumFields_apply_coeff (x : ⨁ n, characters d ρ R n) (n : Γ) (v : Λ) :
    ((sumFields d ρ x).val (AddMonoidAlgebra.single (0, v) 1)).coeff (n, ρ n + v) =
      (x n).val v := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of j m =>
    rw [sumFields_of, single_apply, Prod.mk_add_mk, add_zero, mul_one]
    by_cases h : j = n
    · subst j
      simp
    · have hpair : (n, ρ n + v) ≠ (j, ρ j + v) := fun he ↦ h (congrArg Prod.fst he).symm
      simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), coeff_single, Finsupp.single_eq_of_ne hpair]
  | add x y hx hy => simp [hx, hy]

private theorem sumFields_injective : Function.Injective (sumFields (R := R) d ρ) := by
  intro x y he
  refine DirectSum.ext fun n ↦ Subtype.ext (AddMonoidHom.ext fun v ↦ ?_)
  rw [← sumFields_apply_coeff d ρ x, ← sumFields_apply_coeff d ρ y, he]

private theorem sumFields_surjective : Function.Surjective (sumFields (R := R) d ρ) := by
  classical
  intro x
  suffices h : ∃ a, (sumFields (R := R) d ρ a).val = x.val by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, Subtype.ext ha⟩
  refine Submodule.iSup_induction (graphPiece d ρ) (motive := fun a ↦
    ∃ x, (sumFields (R := R) d ρ x).val = a) x.property ?_ ⟨0, by simp⟩ ?_
  · rintro n a ⟨m, hm, rfl⟩
    exact ⟨DirectSum.of _ n ⟨m, hm⟩, by rw [sumFields_of, single_coe]⟩
  · rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add]; exact congrArg₂ (· + ·) hx hy⟩

/-- Every field has a unique finite expansion in the homogeneous character modules. -/
def directSumEquiv : (⨁ n, characters d ρ R n) ≃ₗ[R] tropicalVertexLieAlgebra R d ρ :=
  LinearEquiv.ofBijective (sumFields d ρ) ⟨sumFields_injective d ρ, sumFields_surjective d ρ⟩

/-- The finite-expansion equivalence sends each character inclusion to the corresponding field. -/
@[simp]
theorem directSumEquiv_of [DecidableEq Γ] (n : Γ) (m : characters d ρ R n) :
    directSumEquiv d ρ (DirectSum.of _ n m) = single d ρ n m := sumFields_of d ρ n m

/-- The finite-expansion inverse sends a single field to its character in the given degree. -/
@[simp]
theorem directSumEquiv_symm_single [DecidableEq Γ] (n : Γ) (m : characters d ρ R n) :
    (directSumEquiv d ρ).symm (single d ρ n m) = DirectSum.of _ n m :=
  (LinearEquiv.symm_apply_eq _).mpr (directSumEquiv_of d ρ n m).symm

/-- The coefficient of the shifted tangent monomial recovers the degree-`n` character of a field
evaluated at `v`. -/
theorem coeff_apply_single_eq_character (x : tropicalVertexLieAlgebra R d ρ) (n : Γ) (v : Λ) :
    (x.val (AddMonoidAlgebra.single (0, v) 1)).coeff (n, ρ n + v) =
      (((directSumEquiv d ρ).symm x) n).val v := by
  have hx : sumFields d ρ ((directSumEquiv d ρ).symm x) = x :=
    (directSumEquiv d ρ).apply_symm_apply x
  simpa only [hx] using sumFields_apply_coeff d ρ ((directSumEquiv d ρ).symm x) n v

/-- A homogeneous logarithmic field determines its character. -/
theorem single_injective (n : Γ) : Function.Injective (single (R := R) d ρ n) := by
  classical
  intro m m' h
  rw [← directSumEquiv_of d ρ n m, ← directSumEquiv_of d ρ n m'] at h
  exact DirectSum.of_injective n ((directSumEquiv d ρ).injective h)

/-- The degree-`n` homogeneous piece is linearly equivalent to its character module. -/
def gradingEquiv (n : Γ) : characters d ρ R n ≃ₗ[R] grading (R := R) d ρ n :=
  (LinearEquiv.ofInjective (single (R := R) d ρ n) (single_injective d ρ n)).trans
    (LinearEquiv.ofEq _ _ (by rw [grading_def d ρ]))

/-- The degree identification sends a character to its single homogeneous field. -/
@[simp]
theorem coe_gradingEquiv (n : Γ) (m : characters d ρ R n) :
    (gradingEquiv d ρ n m).val = single d ρ n m := (rfl)

instance [DecidableEq Γ] : GradedLieAlgebra (grading (R := R) d ρ) where
  toDecomposition := by
    apply DirectSum.IsInternal.chooseDecomposition
    refine TauCeti.DirectSum.isInternal_of_lof (E := directSumEquiv d ρ)
      (e := gradingEquiv (R := R) d ρ) ?_
    intro n m
    rw [DirectSum.lof_eq_of, directSumEquiv_of, coe_gradingEquiv]
  bracket_mem := by
    rintro n n' x y ⟨m, rfl⟩ ⟨m', rfl⟩
    rw [lie_single_single, vadd_eq_add]
    exact single_mem_grading _ _

/-- The degree component of a field is the single field of its degree character. -/
@[simp]
theorem coe_decompose_apply [DecidableEq Γ] (x : tropicalVertexLieAlgebra R d ρ) (n : Γ) :
    (DirectSum.decompose (grading d ρ) x n).val =
      single d ρ n ((directSumEquiv d ρ).symm x n) := by
  rw [← (directSumEquiv d ρ).apply_symm_apply x, LinearEquiv.symm_apply_apply]
  generalize (directSumEquiv d ρ).symm x = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | of j m =>
    rw [directSumEquiv_of]
    by_cases h : j = n
    · subst j
      rw [DirectSum.decompose_of_mem_same _ (single_mem_grading n m), DirectSum.of_eq_same]
    · rw [DirectSum.decompose_of_mem_ne _ (single_mem_grading j m) h,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
  | add y z hy hz => simp [hy, hz]

instance : IsPositiveGrading d (grading (R := R) d ρ) where
  eq_bot n hn := by
    apply le_antisymm ?_ bot_le
    rintro x ⟨m, rfl⟩
    simp [character_eq_zero_of_notMem_or_degree_eq_zero d ρ hn m]

end TropicalVertex

end TauCeti
