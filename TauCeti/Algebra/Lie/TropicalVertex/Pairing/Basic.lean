/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Subalgebra
public import TauCeti.Algebra.Lie.TropicalVertex.Basic
public import TauCeti.Algebra.PositiveDegrees.Map
import TauCeti.Algebra.Lie.Basic

/-!
# Tropical vertex pairings and restricted characters

A tropical pairing transports degrees by a positive degree map and transports characters
linearly, preserving their evaluations on the corresponding spatial degrees. The character map
can be defined on a submodule of characters. Fields with all their characters in that submodule
form a positively graded Lie subalgebra, the domain for transport of logarithmic fields.

The bracket is the logarithmic bracket of Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, Example 2.1(i). The restricted characters and pairing are
adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean` and `Mei/Algebra/Lie/Logarithmic/Grading.lean`
at commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti

variable {R Γ Λ Γ' Λ' : Type*} [CommRing R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']

namespace TropicalVertex

variable (d : PositiveDegrees Γ) (ρ : Γ →+ Λ) (U : Submodule R (Λ →+ R))

/-- The degree-`n` tangent characters that belong to `U`. -/
def restrictedCharacters (n : Γ) : Submodule R (characters d ρ R n) :=
  U.comap (characters d ρ R n).subtype

/-- A tangent character belongs to the restriction exactly when its underlying character is in
the selected submodule. -/
@[simp]
theorem mem_restrictedCharacters {n : Γ} {m : characters d ρ R n} :
    m ∈ restrictedCharacters d ρ U n ↔ m.val ∈ U := Iff.rfl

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

/-- A single field with character in `U` belongs to the restricted Lie subalgebra. -/
theorem single_mem_characterSubalgebra (n : Γ) (m : restrictedCharacters d ρ U n) :
    single d ρ n m.val ∈ characterSubalgebra d ρ U :=
  le_iSup (characterPiece d ρ U) n (Submodule.mem_map_of_mem m.property)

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
      exact single_mem_characterSubalgebra d ρ U n ⟨a n, hx n⟩

/-- The single homogeneous field formed from a restricted character. -/
def restrictedSingle (n : Γ) :
    restrictedCharacters d ρ U n →ₗ[R] characterSubalgebra d ρ U :=
  ((single d ρ n).comp (restrictedCharacters d ρ U n).subtype).codRestrict
    (characterSubalgebra d ρ U).toSubmodule (single_mem_characterSubalgebra d ρ U n)

/-- Inclusion of a restricted single field recovers the underlying logarithmic field. -/
@[simp]
theorem coe_restrictedSingle (n : Γ) (m : restrictedCharacters d ρ U n) :
    (restrictedSingle d ρ U n m).val = single d ρ n m.val := (rfl)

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
  exact single_mem_characterSubalgebra d ρ U n
    ⟨_, (mem_characterSubalgebra_iff d ρ U x).mp hx n⟩

/-- The character restriction inherits the direct-sum Lie grading. -/
instance [DecidableEq Γ] : GradedLieAlgebra (restrictedGrading d ρ U) := by
  simpa only [restrictedGrading_def] using
    (characterSubalgebra d ρ U).gradedLieAlgebra (grading d ρ)
      (isHomogeneous_characterSubalgebra d ρ U)

/-- Restricting characters preserves positivity of the grading. -/
instance : IsPositiveGrading d (restrictedGrading d ρ U) where
  eq_bot n hn := by
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    have hx' := (mem_restrictedGrading d ρ U).mp hx
    rw [IsPositiveGrading.eq_bot (d := d) (ℒ := grading (R := R) d ρ) n hn,
      Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot R).mpr (Subtype.ext hx')

end TropicalVertex

variable {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

/-- A positive degree map and a linear map on selected characters that preserves evaluations
on the spatial directions of allowed degrees. -/
@[ext]
structure TropicalPairing (d : PositiveDegrees Γ) (e : PositiveDegrees Γ')
    (ρ : Γ →+ Λ) (ρ' : Γ' →+ Λ') (U : Submodule R (Λ →+ R)) where
  /-- The degree map and its cutoff modulus. -/
  degreeMap : PositiveDegreeMap d e
  /-- The image character, defined linearly on the chosen submodule. -/
  characterMap : U →ₗ[R] (Λ' →+ R)
  /-- Evaluation on allowed degrees agrees before and after transport. -/
  eval_eq : ∀ (m : U) {n : Γ}, n ∈ d.monoid →
    characterMap m (ρ' (degreeMap n)) = m.val (ρ n)

namespace TropicalPairing

/-- A spatial isomorphism commuting with the degree map on allowed degrees gives a pairing
by precomposing characters with the inverse spatial map. -/
def ofSpatialEquiv (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R)) :
    TropicalPairing d e ρ ρ' U where
  degreeMap := T
  characterMap :=
    { toFun := fun m ↦ m.val.comp S.symm.toAddMonoidHom
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  eval_eq m n hn := by simp [h n hn]

/-- The spatial isomorphism leaves the chosen degree map and its cutoff modulus intact. -/
@[simp]
theorem ofSpatialEquiv_degreeMap (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R)) :
    (ofSpatialEquiv T S h U).degreeMap = T := (rfl)

/-- The target character evaluates on the inverse image of the spatial vector. -/
@[simp]
theorem ofSpatialEquiv_characterMap_apply (T : PositiveDegreeMap d e) (S : Λ ≃+ Λ')
    (h : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) {U : Submodule R (Λ →+ R)} (m : U) (v : Λ') :
    (ofSpatialEquiv T S h U).characterMap m v = m.val (S.symm v) := (rfl)

end TropicalPairing

end TauCeti
