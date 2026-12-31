/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.Algebra.FreeAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Basic
public import TauCeti.QuantumGroups.HalfAlgebra.Quotient.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.Algebra.FreeAlgebra
import TauCeti.Algebra.Group.FreeCommMonoidCharacter
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The multidegree grading of Lusztig's half algebra

The form on the free algebra pairs words of distinct multidegrees to zero. Its radical is
therefore homogeneous, so the word grading descends to the half algebra. The descended form is
perfect on each component over a field. In particular this gives the degreewise duality used to
construct canonical tensors from the half pairing. The diagonal scaling `θᵢ ↦ cᵢθᵢ` acts on the
component of multidegree `ν` by the scalar `∏ᵢ cᵢ^(νᵢ)`. The left and right skew derivatives `Lᵢ`
and `Rᵢ` lower the multidegree by `αᵢ`, and vanish on the components whose multidegree does not
involve `αᵢ`. The component of multidegree `0` consists of the scalars, so over a domain `0` and `1`
are the only idempotents of the half algebra. An algebra homomorphism to a graded algebra that sends
the generators to homogeneous elements of degrees `βᵢ` sends the component of multidegree `ν` into
degree `∑ᵢ νᵢ βᵢ`.

For any grading of the free algebra with homogeneous generators whose degrees are linearly
independent over `ℕ`, the component in the degree of a generator is given by the pairing with this
generator.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser,
  1993, §1.2.
-/

public section

noncomputable section

open FreeAlgebra

namespace TauCeti

open TauCeti.GradedAlgebra (mem_wordSpan_self wordSpan wordSpan_single_eq_span_range
  wordSpan_single_zero)

variable {I R : Type*}

local notation "deg" => fun i : I => Finsupp.single i (1 : ℕ)
local notation "𝒯" => wordSpan R (ι R : I → FreeAlgebra R I) deg

section FreePairing

variable [CommSemiring R] [DecidableEq I] (χ : I → I → R)

/-- Distinct multidegree components of the free algebra are orthogonal for the free half pairing. -/
theorem freePairing_eq_zero_of_mem_wordSpan_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {x y : FreeAlgebra R I} (hx : x ∈ 𝒯 μ) (hy : y ∈ 𝒯 ν) :
    freePairing χ x y = 0 := by
  rw [wordSpan_single_eq_span_range] at hx hy
  refine LinearMap.BilinForm.apply_eq_zero_of_mem_span ?_ hx hy
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact freePairing_list_prod_map_ι_eq_zero_of_multidegree_ne χ
    (fun he => h (u.property.symm.trans (he.trans v.property)))

/-- Every multidegree component of an element of Lusztig's radical belongs to the radical. -/
theorem decompose_mem_halfRadical {x : FreeAlgebra R I} (hx : x ∈ halfRadical χ) (ν : I →₀ ℕ) :
    (DirectSum.decompose 𝒯 x ν : FreeAlgebra R I) ∈ halfRadical χ :=
  mem_halfRadical.2 fun y => ((freePairing χ).apply_decompose_left_eq_apply_decompose_right 𝒯
    (fun _ _ h _ ha _ hb ↦ freePairing_eq_zero_of_mem_wordSpan_of_ne χ h ha hb) ν x y).trans
    (mem_halfRadical.1 hx _)

/-- Every multidegree component of an element of Lusztig's radical ideal belongs to the ideal. -/
theorem isHomogeneous_halfIdeal (hχ : ∀ i j, χ i j = χ j i) :
    (halfIdeal χ hχ).IsHomogeneous 𝒯 := fun ν _ hx =>
  (mem_halfIdeal χ hχ).2 (decompose_mem_halfRadical χ ((mem_halfIdeal χ hχ).1 hx) ν)

/-- An additive map vanishing on the homogeneous elements of Lusztig's radical vanishes on the
radical. -/
theorem map_eq_zero_of_mem_halfRadical {M F : Type*} [AddCommMonoid M]
    [FunLike F (FreeAlgebra R I) M] [AddMonoidHomClass F (FreeAlgebra R I) M] (φ : F)
    (h : ∀ ν, ∀ x ∈ 𝒯 ν, x ∈ halfRadical χ → φ x = 0) {x : FreeAlgebra R I}
    (hx : x ∈ halfRadical χ) : φ x = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒯 x, map_sum]
  exact Finset.sum_eq_zero fun ν _ =>
    h ν _ (SetLike.coe_mem _) (decompose_mem_halfRadical χ hx ν)

/-- If the degrees `β c` of the free generators are linearly independent over `ℕ`, the component of
degree `β b` of an element `x` of the free algebra is the generator `b` times the pairing of this
generator with `x` in Lusztig's form for any braiding `χ`. -/
theorem decompose_eq_freePairing_smul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {𝒮 : G → Submodule R (FreeAlgebra R I)} [GradedAlgebra 𝒮] {β : I → G}
    (hι : ∀ c, ι R c ∈ 𝒮 (β c)) (hβ : LinearIndependent ℕ β) (b : I) (x : FreeAlgebra R I) :
    (DirectSum.decompose 𝒮 x (β b) : FreeAlgebra R I) = freePairing χ (ι R b) x • ι R b := by
  suffices h : GradedAlgebra.proj 𝒮 (β b) = (freePairing χ (ι R b)).smulRight (ι R b) by
    simpa [GradedAlgebra.proj_apply] using DFunLike.congr_fun h x
  refine (basisFreeMonoid R I).ext fun w ↦ ?_
  have hw : (w.toList.map (ι R)).prod ∈ 𝒮 (w.toList.map β).sum :=
    SetLike.list_prod_map_mem_graded _ _ _ fun c _ ↦ hι c
  simp only [basisFreeMonoid_apply, LinearMap.smulRight_apply, GradedAlgebra.proj_apply]
  by_cases h : (w.toList.map β).sum = β b
  · have hb : w.toList = [b] := by
      simpa using (hβ.sum_map_eq_nsmul_iff (m := 1)).mp (by simpa using h)
    simp [hb, DirectSum.decompose_of_mem_same _ (hι b)]
  · rw [DirectSum.decompose_of_mem_ne _ hw h]
    cases hl : w.toList with
    | nil => simp
    | cons c l =>
      rw [List.map_cons, List.prod_cons, freePairing_ι_ι_mul]
      cases l with
      | nil =>
        have hbc : b ≠ c := by rintro rfl; simp [hl] at h
        simp [hbc]
      | cons d l => simp

end FreePairing

variable [CommRing R] [DecidableEq I] (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- The multidegree component of Lusztig's half algebra, obtained by descending the free grading. -/
abbrev halfGradedPiece : (I →₀ ℕ) → Submodule R (Half χ hχ) :=
  GradedAlgebra.quotientPiece 𝒯 (halfIdeal χ hχ)

instance : GradedAlgebra (halfGradedPiece χ hχ) :=
  GradedAlgebra.gradedAlgebraQuotientPiece 𝒯 (halfIdeal χ hχ) (isHomogeneous_halfIdeal χ hχ)

/-- An element of the half algebra lies in a multidegree component exactly when it has a
representative of that multidegree. -/
theorem mem_halfGradedPiece_iff {ν : I →₀ ℕ} {x : Half χ hχ} :
    x ∈ halfGradedPiece χ hχ ν ↔ ∃ a ∈ 𝒯 ν, halfMk χ hχ a = x := by
  simpa only [halfMk_def, Ideal.Quotient.mkₐ_eq_mk] using
    (GradedAlgebra.mem_quotientPiece_iff 𝒯 (halfIdeal χ hχ) (i := ν) (x := x))

/-- A simple generator has its simple multidegree. -/
theorem halfGenerator_mem_halfGradedPiece (i : I) :
    halfGenerator χ hχ i ∈ halfGradedPiece χ hχ (Finsupp.single i 1) := by
  rw [← halfMk_ι, halfMk_def, Ideal.Quotient.mkₐ_eq_mk]
  exact GradedAlgebra.mk_mem_quotientPiece 𝒯 (halfIdeal χ hχ) (mem_wordSpan_self (ι R) deg i)

/-- The `n`-th power of a simple generator has `n` times its simple multidegree. -/
theorem halfGenerator_pow_mem_halfGradedPiece (i : I) (n : ℕ) :
    halfGenerator χ hχ i ^ n ∈ halfGradedPiece χ hχ (Finsupp.single i n) := by
  simpa using SetLike.pow_mem_graded n (halfGenerator_mem_halfGradedPiece χ hχ i)

/-- Left multiplication by `θᵢ` shifts the multidegree projections. -/
theorem proj_halfGenerator_mul (ν : I →₀ ℕ) (i : I) (x : Half χ hχ) :
    GradedAlgebra.proj (halfGradedPiece χ hχ) (ν + Finsupp.single i 1) (halfGenerator χ hχ i * x) =
      halfGenerator χ hχ i * GradedAlgebra.proj (halfGradedPiece χ hχ) ν x := by
  -- Mathlib has `IsCancelAdd` for finitely supported functions, but not the bundled class needed by
  -- `DirectSum.coe_decompose_mul_add_of_left_mem`.
  let _ : AddLeftCancelMonoid (I →₀ ℕ) := { add_left_cancel := fun _ _ _ => add_left_cancel }
  rw [add_comm, GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.coe_decompose_mul_add_of_left_mem _ (halfGenerator_mem_halfGradedPiece χ hχ i)]

/-- Right multiplication by `θᵢ` shifts the multidegree projections. -/
theorem proj_mul_halfGenerator (ν : I →₀ ℕ) (i : I) (x : Half χ hχ) :
    GradedAlgebra.proj (halfGradedPiece χ hχ) (ν + Finsupp.single i 1) (x * halfGenerator χ hχ i) =
      GradedAlgebra.proj (halfGradedPiece χ hχ) ν x * halfGenerator χ hχ i := by
  -- As above, Mathlib does not have the bundled class.
  let _ : AddRightCancelMonoid (I →₀ ℕ) := { add_right_cancel := fun _ _ _ => add_right_cancel }
  rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
    DirectSum.coe_decompose_mul_add_of_right_mem _ (halfGenerator_mem_halfGradedPiece χ hχ i)]

/-- A product `θᵢ x` has no component in a degree not involving `αᵢ`. -/
theorem proj_halfGenerator_mul_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) (x : Half χ hχ) :
    GradedAlgebra.proj (halfGradedPiece χ hχ) ν (halfGenerator χ hχ i * x) = 0 := by
  rw [GradedAlgebra.proj_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le _
    (halfGenerator_mem_halfGradedPiece χ hχ i) (by simp [hν])

/-- A product `x θᵢ` has no component in a degree not involving `αᵢ`. -/
theorem proj_mul_halfGenerator_eq_zero {ν : I →₀ ℕ} {i : I} (hν : ν i = 0) (x : Half χ hχ) :
    GradedAlgebra.proj (halfGradedPiece χ hχ) ν (x * halfGenerator χ hχ i) = 0 := by
  rw [GradedAlgebra.proj_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le _
    (halfGenerator_mem_halfGradedPiece χ hχ i) (by simp [hν])

/-- The projection to the half algebra preserves the multidegree. -/
def halfMkGraded : 𝒯 →ₐᵍ[R] halfGradedPiece χ hχ where
  toAlgHom := halfMk χ hχ
  map_mem := fun hx => (mem_halfGradedPiece_iff χ hχ).2 ⟨_, hx, rfl⟩

/-- The graded projection sends a free element to its class in the half algebra. -/
@[simp]
theorem halfMkGraded_apply (x : FreeAlgebra R I) :
    halfMkGraded χ hχ x = halfMk χ hχ x := (rfl)

/-- The multidegree component is the span of the images of words of that degree. -/
theorem halfGradedPiece_eq_wordSpan (ν : I →₀ ℕ) :
    halfGradedPiece χ hχ ν = wordSpan R (halfGenerator χ hχ) deg ν := by
  rw [GradedAlgebra.grade_eq_wordSpan (halfGradedPiece χ hχ) (halfGenerator χ hχ) deg
    (adjoin_range_halfGenerator χ hχ) (halfGenerator_mem_halfGradedPiece χ hχ)]

variable {χ hχ} in
/-- If an algebra homomorphism `f` from Lusztig's half for the symmetric matrix `χ` to an algebra
with a multiplicative family of submodules `𝒜` sends each generator `b` into `𝒜 (β b)`, then it
sends the elements of multidegree `μ` into `𝒜 (∑ μ_b β_b)`. -/
theorem _root_.AlgHom.map_mem_of_mem_halfGradedPiece {G A : Type*} [AddCommMonoid G] [Semiring A]
    [Algebra R A] {𝒜 : G → Submodule R A} [SetLike.GradedMonoid 𝒜] (f : Half χ hχ →ₐ[R] A)
    {β : I → G} (hf : ∀ b, f (halfGenerator χ hχ b) ∈ 𝒜 (β b)) {μ : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ μ) : f x ∈ 𝒜 (Finsupp.linearCombination ℕ β μ) := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  simpa only [LinearMap.toAddMonoidHom_coe] using GradedAlgebra.map_mem_of_mem_wordSpan (ℬ := 𝒜) f
    (Finsupp.linearCombination ℕ β).toAddMonoidHom (fun b ↦ by simpa using hf b) hx

/-- The descended diagonal scaling preserves the multidegree. -/
theorem halfScale_mem_halfGradedPiece (c : I → R) {ν : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) : halfScale χ hχ c x ∈ halfGradedPiece χ hχ ν := by
  rw [halfGradedPiece_eq_wordSpan] at hx ⊢
  exact GradedAlgebra.map_mem_of_mem_wordSpan (halfScale χ hχ c) (AddMonoidHom.id _)
    (fun i => by
      rw [halfScale_generator, ← halfGradedPiece_eq_wordSpan]
      exact Submodule.smul_mem _ _ (halfGenerator_mem_halfGradedPiece χ hχ i)) hx

/-- The descended diagonal scaling multiplies the component of multidegree `ν` by `∏ᵢ cᵢ^(νᵢ)`. -/
theorem halfScale_eq_smul_of_mem_halfGradedPiece (c : I → R) {ν : I →₀ ℕ}
    {x : Half χ hχ} (hx : x ∈ halfGradedPiece χ hχ ν) :
    halfScale χ hχ c x = (ν.prod fun i n => c i ^ n) • x := by
  let ψ : AddChar (I →₀ ℕ) R :=
    AddChar.toMonoidHomEquiv.symm (freeCommMonoidCharEquiv.symm c)
  rw [halfGradedPiece_eq_wordSpan] at hx
  simpa [ψ] using AlgHom.apply_eq_smul_of_mem_wordSpan (halfScale χ hχ c) ψ
    (fun i => by simp [ψ]) hx

section SkewDerivative

open Finsupp (single)

variable {χ hχ} {i : I} {ν : I →₀ ℕ} {x : Half χ hχ}

local notation "𝒜" => halfGradedPiece χ hχ

/-- The left skew derivative `Lᵢ` of the half algebra lowers the multidegree by `αᵢ`. -/
theorem halfRemove_mem_halfGradedPiece (hx : x ∈ 𝒜 (ν + single i 1)) :
    halfRemove χ hχ i x ∈ 𝒜 ν := by
  simpa only [halfRemove_eq_remove] using
    HalfQuotient.remove_mem_quotientPiece _ _ _ hx

/-- The left skew derivative `Lᵢ` of the half algebra vanishes in the multidegrees `ν` with
`νᵢ = 0`. -/
theorem halfRemove_eq_zero_of_mem_halfGradedPiece (hν : ν i = 0) (hx : x ∈ 𝒜 ν) :
    halfRemove χ hχ i x = 0 := by
  simpa only [halfRemove_eq_remove] using
    HalfQuotient.remove_eq_zero_of_mem_quotientPiece _ _ _ hν hx

/-- The iterate `Lᵢⁿ` of the left skew derivative of the half algebra vanishes in multidegree `ν`
for `n > νᵢ`. -/
theorem iterate_halfRemove_eq_zero_of_mem_halfGradedPiece {n : ℕ} (hn : ν i < n)
    (hx : x ∈ 𝒜 ν) : (halfRemove χ hχ i)^[n] x = 0 := by
  rw [funext (halfRemove_eq_remove χ hχ i)]
  exact HalfQuotient.iterate_remove_eq_zero_of_mem_quotientPiece _ _ _ hn hx

/-- The right skew derivative `Rᵢ` of the half algebra lowers the multidegree by `αᵢ`. -/
theorem halfRemoveRight_mem_halfGradedPiece (hx : x ∈ 𝒜 (ν + single i 1)) :
    halfRemoveRight χ hχ i x ∈ 𝒜 ν := by
  simpa only [halfRemoveRight_def] using
    HalfQuotient.removeRight_mem_quotientPiece _ _ hx

/-- The right skew derivative `Rᵢ` of the half algebra vanishes in the multidegrees `ν` with
`νᵢ = 0`. -/
theorem halfRemoveRight_eq_zero_of_mem_halfGradedPiece (hν : ν i = 0) (hx : x ∈ 𝒜 ν) :
    halfRemoveRight χ hχ i x = 0 := by
  simpa only [halfRemoveRight_def] using
    HalfQuotient.removeRight_eq_zero_of_mem_quotientPiece _ _ hν hx

/-- The iterate `Rᵢⁿ` of the right skew derivative of the half algebra vanishes in multidegree `ν`
for `n > νᵢ`. -/
theorem iterate_halfRemoveRight_eq_zero_of_mem_halfGradedPiece {n : ℕ} (hn : ν i < n)
    (hx : x ∈ 𝒜 ν) : (halfRemoveRight χ hχ i)^[n] x = 0 := by
  rw [halfRemoveRight_def]
  exact HalfQuotient.iterate_removeRight_eq_zero_of_mem_quotientPiece _ _ hn hx

variable (i ν x)

/-- The component of `Lᵢ x` in multidegree `ν` is `Lᵢ` of the component of `x` in multidegree
`ν + αᵢ`. -/
theorem decompose_halfRemove :
    (DirectSum.decompose 𝒜 (halfRemove χ hχ i x) ν : Half χ hχ) =
      halfRemove χ hχ i (DirectSum.decompose 𝒜 x (ν + single i 1)) := by
  simpa only [halfRemove_eq_remove] using
    HalfQuotient.decompose_remove _ _ _ ν x

/-- The component of `Rᵢ x` in multidegree `ν` is `Rᵢ` of the component of `x` in multidegree
`ν + αᵢ`. -/
theorem decompose_halfRemoveRight :
    (DirectSum.decompose 𝒜 (halfRemoveRight χ hχ i x) ν : Half χ hχ) =
      halfRemoveRight χ hχ i (DirectSum.decompose 𝒜 x (ν + single i 1)) := by
  simpa only [halfRemoveRight_def] using
    HalfQuotient.decompose_removeRight _ _ ν x

end SkewDerivative

/-- Degree zero in the half algebra is the scalar line. -/
@[simp]
theorem halfGradedPiece_zero : halfGradedPiece χ hχ 0 = R ∙ 1 :=
  (halfGradedPiece_eq_wordSpan χ hχ 0).trans (wordSpan_single_zero R (halfGenerator χ hχ))

/-- The descended pairing is zero on elements of distinct multidegrees. -/
theorem halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne {μ ν : I →₀ ℕ} (h : μ ≠ ν)
    {x y : Half χ hχ} (hx : x ∈ halfGradedPiece χ hχ μ) (hy : y ∈ halfGradedPiece χ hχ ν) :
    halfPairing χ hχ x y = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).mp hx
  obtain ⟨b, hb, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).mp hy
  exact (halfPairing_halfMk χ hχ a b).trans (freePairing_eq_zero_of_mem_wordSpan_of_ne χ h ha hb)

/-- The augmentation vanishes on each nonzero multidegree component. -/
theorem halfAugmentation_eq_zero_of_mem {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : Half χ hχ}
    (hx : x ∈ halfGradedPiece χ hχ ν) : halfAugmentation χ hχ x = 0 := by
  rw [← halfPairing_one_right]
  exact halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ hν hx (SetLike.one_mem_graded _)

/-- The component of multidegree `0` is given by the augmentation. -/
theorem coe_decompose_zero_eq_algebraMap_halfAugmentation (x : Half χ hχ) :
    (DirectSum.decompose (halfGradedPiece χ hχ) x 0 : Half χ hχ) =
      algebraMap R _ (halfAugmentation χ hχ x) := by
  induction x using DirectSum.Decomposition.inductionOn (halfGradedPiece χ hχ) with
  | zero => simp
  | @homogeneous ν x =>
    rcases eq_or_ne ν 0 with rfl | hν
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        ((halfGradedPiece_zero χ hχ).le x.property)
      rw [DirectSum.decompose_of_mem_same _ x.property, ← hc, map_smul, map_one, smul_eq_mul,
        mul_one, Algebra.algebraMap_eq_smul_one]
    · rw [DirectSum.decompose_of_mem_ne _ x.property hν,
        halfAugmentation_eq_zero_of_mem χ hχ hν x.property, map_zero]
  | add x y hx hy => simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      hx, hy, map_add]

/-- **The half algebra has no idempotents besides `0` and `1`** when the coefficients form a
domain. -/
theorem isIdempotentElem_half_iff [IsDomain R] {x : Half χ hχ} :
    IsIdempotentElem x ↔ x = 0 ∨ x = 1 := by
  refine ⟨fun hx => ?_, ?_⟩
  · have key {y : Half χ hχ} (hy : IsIdempotentElem y) (h : halfAugmentation χ hχ y = 0) : y = 0 :=
      GradedAlgebra.eq_zero_of_isIdempotentElem_of_decompose_zero (𝒜 := halfGradedPiece χ hχ)
        (fun _ hν => absurd zero_le hν) hy
        (by rw [coe_decompose_zero_eq_algebraMap_halfAugmentation, h, map_zero])
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hx.map (halfAugmentation χ hχ)) with h | h
    · exact .inl (key hx h)
    · exact .inr (sub_eq_zero.mp (key hx.one_sub (by rw [map_sub, map_one, h, sub_self]))).symm
  · rintro (rfl | rfl)
    exacts [.zero, .one]

/-- The pairing restricted to one multidegree component is nondegenerate. -/
theorem halfPairing_restrict_nondegenerate (ν : I →₀ ℕ) :
    ((halfPairing χ hχ).restrict (halfGradedPiece χ hχ ν)).Nondegenerate := by
  exact (halfPairing_nondegenerate χ hχ).restrict_of_orthogonal (halfGradedPiece χ hχ)
    (fun _ _ h _ hx _ hy ↦ halfPairing_eq_zero_of_mem_halfGradedPiece_of_ne χ hχ h hx hy) ν

/-- Over a field, Lusztig's form identifies each multidegree component with its linear dual. -/
instance {K : Type*} [Field K] (χ : I → I → K) (hχ : ∀ i j, χ i j = χ j i) (ν : I →₀ ℕ) :
    ((halfPairing χ hχ).restrict (halfGradedPiece χ hχ ν)).IsPerfPair := by
  have h := halfPairing_restrict_nondegenerate χ hχ ν
  exact LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp h.ker_eq_bot) (LinearMap.ker_eq_bot.mp h.flip.ker_eq_bot)

end TauCeti
