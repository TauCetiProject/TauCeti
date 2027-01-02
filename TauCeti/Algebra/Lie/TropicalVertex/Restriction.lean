/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Subalgebra
public import TauCeti.Algebra.Lie.TropicalVertex.Basic
import TauCeti.Algebra.Lie.Basic

/-!
# Character restrictions of the tropical vertex Lie algebra

Logarithmic fields whose homogeneous characters lie in a chosen submodule form a Lie
subalgebra. It inherits the positive grading, and its homogeneous characters can be
inserted as single fields and recovered by projection.

The bracket is the logarithmic bracket of Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, Example 2.1(i). The construction is adapted from
[Mei](https://github.com/yuma-mizuno-lean/Mei), `Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean`
and `Mei/Algebra/Lie/Logarithmic/Grading.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.TropicalVertex

variable {R Γ Λ : Type*} [AddCommMonoid Γ] [AddCommMonoid Λ]

variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

section Characters

variable [CommSemiring R] (U : Submodule R (Λ →+ R))

/-- The degree-`n` tangent characters that belong to `U`. -/
def restrictedCharacters (n : Γ) : Submodule R (characters d ρ R n) :=
  U.comap (characters d ρ R n).subtype

/-- A tangent character belongs to the restriction exactly when its underlying character is in
the selected submodule. -/
@[simp]
theorem mem_restrictedCharacters {n : Γ} {m : characters d ρ R n} :
    m ∈ restrictedCharacters d ρ U n ↔ m.val ∈ U := Iff.rfl

/-- A restricted character in a forbidden degree is zero. -/
theorem restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero {n : Γ}
    (hn : n ∉ d.monoid ∨ n = 0) (m : restrictedCharacters d ρ U n) : m = 0 :=
  Subtype.ext (character_eq_zero_of_notMem_or_degree_eq_zero d ρ hn m.val)

end Characters

variable [CommRing R] (U : Submodule R (Λ →+ R))

/-- The bracket of selected tangent characters belongs to the selected characters in the
sum degree. -/
theorem bracketCharacter_mem_restrictedCharacters {n j : Γ}
    {m : characters d ρ R n} {a : characters d ρ R j}
    (hm : m ∈ restrictedCharacters d ρ U n) (ha : a ∈ restrictedCharacters d ρ U j) :
    ⟨bracketCharacter ρ n j m.val a.val, bracketCharacter_mem d ρ m.property a.property⟩ ∈
      restrictedCharacters d ρ U (n + j) := by
  simp only [mem_restrictedCharacters, bracketCharacter_def]
  exact U.sub_mem (U.smul_mem _ ((mem_restrictedCharacters d ρ U).mp ha))
    (U.smul_mem _ ((mem_restrictedCharacters d ρ U).mp hm))

private def characterPiece (n : Γ) : Submodule R (tropicalVertexLieAlgebra R d ρ) :=
  (restrictedCharacters d ρ U n).map (single d ρ n)

private theorem lie_mem_characterPiece {n j : Γ} {x y : tropicalVertexLieAlgebra R d ρ}
    (hx : x ∈ characterPiece d ρ U n) (hy : y ∈ characterPiece d ρ U j) :
    ⁅x, y⁆ ∈ characterPiece d ρ U (n + j) := by
  obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
  rw [lie_single_single]
  exact Submodule.mem_map_of_mem (bracketCharacter_mem_restrictedCharacters d ρ U hm ha)

/-- Logarithmic fields whose homogeneous characters are all in `U`. -/
def characterSubalgebra : LieSubalgebra R (tropicalVertexLieAlgebra R d ρ) where
  toSubmodule := ⨆ n, characterPiece d ρ U n
  lie_mem' hx hy := lie_mem_of_mem_iSup _ _ _
    (fun n j _ hx _ hy ↦ le_iSup (characterPiece d ρ U) (n + j)
      (lie_mem_characterPiece d ρ U hx hy)) hx hy

/-- Membership in the restricted subalgebra is tested on each homogeneous character. -/
theorem mem_characterSubalgebra_iff (x : tropicalVertexLieAlgebra R d ρ) :
    x ∈ characterSubalgebra d ρ U ↔ ∀ n, (((directSumEquiv d ρ).symm x) n).val ∈ U := by
  classical
  constructor
  · intro hx n
    refine Submodule.iSup_induction (characterPiece d ρ U)
      (motive := fun x ↦ (((directSumEquiv d ρ).symm x) n).val ∈ U) hx ?_ (by simp) ?_
    · rintro j x ⟨m, hm, rfl⟩
      rw [directSumEquiv_symm_single]
      by_cases h : j = n
      · subst j
        simpa using hm
      · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
    · intro x y hx hy
      simpa only [map_add, DirectSum.add_apply, Submodule.coe_add] using U.add_mem hx hy
  · intro hx
    let a := (directSumEquiv d ρ).symm x
    suffices (directSumEquiv d ρ) a ∈ characterSubalgebra d ρ U by simpa [a] using this
    rw [← DirectSum.sum_support_of a, map_sum]
    exact Submodule.sum_mem (characterSubalgebra d ρ U).toSubmodule fun n _ ↦ by
      rw [directSumEquiv_of]
      exact le_iSup (characterPiece d ρ U) n (Submodule.mem_map_of_mem (hx n))

/-- A single field belongs to the restricted subalgebra exactly when its character is in `U`. -/
@[simp]
theorem single_mem_characterSubalgebra_iff (n : Γ) (m : characters d ρ R n) :
    single d ρ n m ∈ characterSubalgebra d ρ U ↔ m.val ∈ U := by
  classical
  refine ⟨fun h ↦ ?_, fun hm ↦ le_iSup (characterPiece d ρ U) n (Submodule.mem_map_of_mem hm)⟩
  have hn := (mem_characterSubalgebra_iff d ρ U _).mp h n
  rwa [directSumEquiv_symm_single, DirectSum.of_eq_same] at hn

/-- The single homogeneous field formed from a restricted character. -/
def restrictedSingle (n : Γ) :
    restrictedCharacters d ρ U n →ₗ[R] characterSubalgebra d ρ U :=
  ((single d ρ n).comp (restrictedCharacters d ρ U n).subtype).codRestrict
    (characterSubalgebra d ρ U).toSubmodule
    (fun m ↦ (single_mem_characterSubalgebra_iff d ρ U n m.val).mpr m.property)

/-- Inclusion of a restricted single field recovers the underlying logarithmic field. -/
@[simp]
theorem coe_restrictedSingle (n : Γ) (m : restrictedCharacters d ρ U n) :
    (restrictedSingle d ρ U n m).val = single d ρ n m.val := (rfl)

/-- The degree-`n` character of a field in the restricted subalgebra. -/
def characterComponent (n : Γ) :
    characterSubalgebra d ρ U →ₗ[R] restrictedCharacters d ρ U n :=
  let K := characterSubalgebra d ρ U
  ((DirectSum.component R Γ _ n).comp
    ((directSumEquiv d ρ).symm.toLinearMap.comp K.incl.toLinearMap)).codRestrict
      (restrictedCharacters d ρ U n)
      (fun x ↦ (mem_restrictedCharacters d ρ U).mpr
        ((mem_characterSubalgebra_iff d ρ U x.val).mp x.property n))

/-- The underlying character of the restricted projection is the degree-`n` character of the
ambient field. -/
theorem coe_characterComponent (n : Γ) (x : characterSubalgebra d ρ U) :
    (characterComponent d ρ U n x).val = ((directSumEquiv d ρ).symm x.val) n := (rfl)

/-- The degree-`n` character of a restricted single field of degree `n` is its input character. -/
@[simp]
theorem characterComponent_restrictedSingle (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    characterComponent d ρ U n (restrictedSingle d ρ U n m) = m := by
  classical
  apply Subtype.ext
  rw [coe_characterComponent, coe_restrictedSingle, directSumEquiv_symm_single,
    DirectSum.of_eq_same]

/-- A restricted single field has zero character in every degree different from its own. -/
@[simp]
theorem characterComponent_restrictedSingle_of_ne {n j : Γ} (h : n ≠ j)
    (m : restrictedCharacters d ρ U j) :
    characterComponent d ρ U n (restrictedSingle d ρ U j m) = 0 := by
  classical
  apply Subtype.ext
  simp only [coe_characterComponent, coe_restrictedSingle, directSumEquiv_symm_single,
    DirectSum.of_eq_of_ne _ _ _ h, Submodule.coe_zero]

/-- The bracket of restricted single fields has the logarithmic bracket character. -/
@[simp]
theorem lie_restrictedSingle_restrictedSingle (n j : Γ)
    (m : restrictedCharacters d ρ U n) (a : restrictedCharacters d ρ U j) :
    ⁅restrictedSingle d ρ U n m, restrictedSingle d ρ U j a⁆ =
      restrictedSingle d ρ U (n + j)
        ⟨⟨bracketCharacter ρ n j m.val.val a.val.val,
          bracketCharacter_mem d ρ m.val.property a.val.property⟩,
          bracketCharacter_mem_restrictedCharacters d ρ U m.property a.property⟩ :=
  Subtype.ext (by simp)

/-- The homogeneous pieces of the restricted subalgebra are inherited from the ambient grading. -/
def restrictedGrading (n : Γ) : Submodule R (characterSubalgebra d ρ U) :=
  (grading d ρ n).comap (characterSubalgebra d ρ U).incl.toLinearMap

/-- The inherited pieces are inverse images under inclusion of the character subalgebra. -/
theorem restrictedGrading_def :
    restrictedGrading d ρ U =
      fun n ↦ (grading d ρ n).comap (characterSubalgebra d ρ U).incl.toLinearMap := (rfl)

/-- Membership in a restricted homogeneous piece is membership in the ambient piece. -/
@[simp]
theorem mem_restrictedGrading {n : Γ} {x : characterSubalgebra d ρ U} :
    x ∈ restrictedGrading d ρ U n ↔ x.val ∈ grading d ρ n := Iff.rfl

/-- Every restricted homogeneous field is a single field with a restricted character. -/
theorem mem_restrictedGrading_iff {n : Γ} {x : characterSubalgebra d ρ U} :
    x ∈ restrictedGrading d ρ U n ↔
      ∃ m : restrictedCharacters d ρ U n, restrictedSingle d ρ U n m = x := by
  classical
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := (mem_grading_iff d ρ).mp ((mem_restrictedGrading d ρ U).mp hx)
    have hU := (mem_characterSubalgebra_iff d ρ U x.val).mp x.property n
    rw [← hm, directSumEquiv_symm_single, DirectSum.of_eq_same] at hU
    exact ⟨⟨m, hU⟩, Subtype.ext (by simpa only [coe_restrictedSingle] using hm)⟩
  · rintro ⟨m, rfl⟩
    exact (mem_restrictedGrading d ρ U).mpr (by simp)

/-- The restricted subalgebra is stable under every homogeneous projection. -/
theorem isHomogeneous_characterSubalgebra [DecidableEq Γ] :
    DirectSum.SetLike.IsHomogeneous (grading d ρ) (characterSubalgebra d ρ U) := by
  intro n x hx
  rw [coe_decompose_apply]
  exact (single_mem_characterSubalgebra_iff d ρ U n _).mpr
    ((mem_characterSubalgebra_iff d ρ U x).mp hx n)

/-- The character restriction inherits the direct-sum Lie grading along the inclusion. -/
@[no_expose]
instance [DecidableEq Γ] : GradedLieAlgebra (restrictedGrading d ρ U) :=
  (characterSubalgebra d ρ U).gradedLieAlgebra (grading d ρ)
    (isHomogeneous_characterSubalgebra d ρ U)

variable {d ρ U} in
/-- Induction on fields of the restricted subalgebra: a property holding for zero and for each
restricted single field, and preserved by addition, holds for every field. -/
@[elab_as_elim]
theorem characterSubalgebra_induction_on {motive : characterSubalgebra d ρ U → Prop}
    (x : characterSubalgebra d ρ U) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (single : ∀ n m, motive (restrictedSingle d ρ U n m)) : motive x := by
  classical
  induction x using DirectSum.Decomposition.inductionOn (restrictedGrading d ρ U) with
  | zero => exact zero
  | add x y hx hy => exact add x y hx hy
  | @homogeneous n x =>
    obtain ⟨m, hm⟩ := (mem_restrictedGrading_iff d ρ U).mp x.property
    rw [← hm]
    exact single n m

/-- Restricting characters preserves positivity of the grading. -/
instance : IsPositiveGrading d (restrictedGrading d ρ U) where
  eq_bot n hn := by
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    have hx' := (mem_restrictedGrading d ρ U).mp hx
    rw [IsPositiveGrading.eq_bot (d := d) (ℒ := grading (R := R) d ρ) n hn,
      Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot R).mpr (Subtype.ext hx')

variable {d ρ U} in
/-- Restricted single fields determine an additive map on a character subalgebra. -/
@[ext high]
theorem characterSubalgebra_addMonoidHom_ext {A : Type*} [AddZeroClass A]
    {f g : characterSubalgebra d ρ U →+ A}
    (h : ∀ n m, f (restrictedSingle d ρ U n m) = g (restrictedSingle d ρ U n m)) : f = g := by
  apply AddMonoidHom.ext
  intro x
  induction x using characterSubalgebra_induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single n m => exact h n m

variable {d ρ U} in
/-- Restricted single fields determine a Lie homomorphism on a character subalgebra. -/
@[ext high]
theorem characterSubalgebra_lieHom_ext {L : Type*} [LieRing L] [LieAlgebra R L]
    {f g : characterSubalgebra d ρ U →ₗ⁅R⁆ L}
    (h : ∀ n m, f (restrictedSingle d ρ U n m) = g (restrictedSingle d ρ U n m)) : f = g :=
  LieHom.ext fun x ↦ DFunLike.congr_fun
    (characterSubalgebra_addMonoidHom_ext (f := (f : characterSubalgebra d ρ U →+ L))
      (g := (g : characterSubalgebra d ρ U →+ L)) h) x

end TauCeti.TropicalVertex
