/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Basic
public import TauCeti.Algebra.Lie.TropicalVertex.Restriction
public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom

/-!
# Transport of logarithmic fields by a tropical pairing

A pairing sends a homogeneous field of degree `n` and character `m` to the field of
the image degree with the image character. The evaluation condition preserves tangency
and both terms of the logarithmic bracket. The resulting graded Lie map records the cutoff
modulus of the pairing. Over a rational algebra, the induced map of completed BCH groups is
`TauCeti.GradedLieHom.completedMap` of this graded Lie map.

When the character image lies in a submodule `V`, `codRestrictGradedLieHom` takes values
in the corresponding character subalgebra. The underlying Lie map is independent of the
choice of cutoff modulus by `toLieHom_gradedLieHom_congr`.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The codomain restriction and cutoff-independent congruence are adapted from
`Mei/Algebra/Lie/Logarithmic/Pairing/Composition.lean` and
`Mei/Algebra/Lie/Logarithmic/Pairing/Equiv.lean`, respectively, at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` of the same project under Apache 2.0.
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.TropicalPairing

open TropicalVertex

variable {R Γ Λ Γ' Λ' : Type*}
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

section Characters

variable [CommSemiring R] {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)

private theorem characterMap_mem {n : Γ} (m : restrictedCharacters d ρ U n) :
    P.characterMap ⟨m.val.val, (mem_restrictedCharacters d ρ U).mp m.property⟩ ∈
      characters e ρ' R (P.degreeMap n) := by
  by_cases hn : n ∈ d.monoid ∧ n ≠ 0
  · rw [mem_characters_of_mem e ρ' (P.degreeMap.map_mem hn.1) (P.degreeMap.map_ne_zero hn.1 hn.2),
      P.eval_eq _ hn.1]
    exact (mem_characters_of_mem d ρ hn.1 hn.2).mp m.val.property
  · obtain rfl := restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U
      (by simpa only [not_not] using not_and_or.mp hn) m
    rw [(Submodule.mk_eq_zero U _).mpr (by simp), map_zero]
    exact zero_mem _

/-- The pairing carries restricted tangent characters into the target tangent characters. -/
def mapCharacter (n : Γ) :
    restrictedCharacters d ρ U n →ₗ[R] characters e ρ' R (P.degreeMap n) :=
  let restrict : restrictedCharacters d ρ U n →ₗ[R] U :=
    ((characters d ρ R n).subtype.comp (restrictedCharacters d ρ U n).subtype).codRestrict U
      fun m ↦ (mem_restrictedCharacters d ρ U).mp m.property
  (P.characterMap.comp restrict).codRestrict _ P.characterMap_mem

/-- The target tangent character evaluates as the pairing's character map. -/
@[simp]
theorem coe_mapCharacter (n : Γ) (m : restrictedCharacters d ρ U n) :
    (P.mapCharacter n m).val =
      P.characterMap ⟨m.val.val, (mem_restrictedCharacters d ρ U).mp m.property⟩ := (rfl)

end Characters

variable [CommRing R] {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)

/-- A pairing preserves the logarithmic bracket of characters of positive degrees. -/
theorem characterMap_bracketCharacter {n j : Γ} (hn : n ∈ d.monoid) (hj : j ∈ d.monoid)
    {m a : Λ →+ R} (hm : m ∈ U) (ha : a ∈ U) :
    P.characterMap ⟨bracketCharacter ρ n j m a, by
        rw [bracketCharacter_def]; exact U.sub_mem (U.smul_mem _ ha) (U.smul_mem _ hm)⟩ =
      bracketCharacter ρ' (P.degreeMap n) (P.degreeMap j)
        (P.characterMap ⟨m, hm⟩) (P.characterMap ⟨a, ha⟩) := by
  simp only [bracketCharacter_def, P.eval_eq _ hn, P.eval_eq _ hj]
  rw [← map_smul P.characterMap, ← map_smul P.characterMap, ← map_sub]
  exact congrArg P.characterMap (Subtype.ext (by simp))

private def mapLinear [DecidableEq Γ] :
    characterSubalgebra d ρ U →ₗ[R] tropicalVertexLieAlgebra R e ρ' :=
  let f (n : Γ) := (single e ρ' (P.degreeMap n)).comp
      ((P.mapCharacter n).comp
        ((characterComponent d ρ U n).comp (restrictedGrading d ρ U n).subtype))
  (DirectSum.toModule R Γ _ f).comp
    (DirectSum.decomposeLinearEquiv (restrictedGrading d ρ U)).toLinearMap

private theorem mapLinear_restrictedSingle [DecidableEq Γ] (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    P.mapLinear (restrictedSingle d ρ U n m) =
      single e ρ' (P.degreeMap n) (P.mapCharacter n m) := by
  have hm : restrictedSingle d ρ U n m ∈ restrictedGrading d ρ U n :=
    (mem_restrictedGrading_iff d ρ U).mpr ⟨m, rfl⟩
  simp only [mapLinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply,
    DirectSum.decompose_of_mem _ hm, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof,
    Submodule.subtype_apply, characterComponent_restrictedSingle]

private theorem mapLinear_lie_restrictedSingle [DecidableEq Γ] (n j : Γ)
    (m : restrictedCharacters d ρ U n) (a : restrictedCharacters d ρ U j) :
    P.mapLinear ⁅restrictedSingle d ρ U n m, restrictedSingle d ρ U j a⁆ =
      ⁅P.mapLinear (restrictedSingle d ρ U n m), P.mapLinear (restrictedSingle d ρ U j a)⁆ := by
  by_cases hn : n ∈ d.monoid
  swap
  · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hn) m]
  by_cases hj : j ∈ d.monoid
  swap
  · simp [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (Or.inl hj) a]
  rw [lie_restrictedSingle_restrictedSingle, mapLinear_restrictedSingle,
    mapLinear_restrictedSingle, mapLinear_restrictedSingle, lie_single_single]
  refine single_congr e ρ' (P.degreeMap.map_add n j) ?_
  simp only [coe_mapCharacter]
  exact P.characterMap_bracketCharacter hn hj _ _

/-- The graded Lie homomorphism of a tropical pairing. Distinct homogeneous degrees can map to
the same degree, in which case their images are added. -/
def gradedLieHom [DecidableEq Γ] :
    GradedLieHom P.degreeMap (restrictedGrading d ρ U) (grading e ρ') where
  toLieHom :=
    { P.mapLinear with
      map_lie' := by
        intro x y
        simp only [LinearMap.toFun_eq_coe]
        induction x using characterSubalgebra_induction_on with
        | zero => simp
        | add x x' hx hx' => simp [add_lie, hx, hx']
        | single n m =>
          induction y using characterSubalgebra_induction_on with
          | zero => simp
          | add y y' hy hy' => simp [lie_add, hy, hy']
          | single j a => exact P.mapLinear_lie_restrictedSingle n j m a }
  map_mem {n x} hx := by
    obtain ⟨m, rfl⟩ := (mem_restrictedGrading_iff d ρ U).mp hx
    rw [LieHom.coe_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      P.mapLinear_restrictedSingle]
    exact single_mem_grading _ _

/-- A single logarithmic field maps to the field of the image degree and image character. -/
@[simp]
theorem gradedLieHom_restrictedSingle [DecidableEq Γ] (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    P.gradedLieHom (restrictedSingle d ρ U n m) =
      single e ρ' (P.degreeMap n) (P.mapCharacter n m) :=
  P.mapLinear_restrictedSingle n m

variable {V : Submodule R (Λ' →+ R)} (p : TropicalPairing d e ρ ρ' U)

/-- A pairing takes values in any character subalgebra containing its character image. -/
theorem gradedLieHom_mem_characterSubalgebra [DecidableEq Γ]
    (h : ∀ m, p.characterMap m ∈ V) (x : characterSubalgebra d ρ U) :
    p.gradedLieHom x ∈ characterSubalgebra e ρ' V := by
  induction x using characterSubalgebra_induction_on with
  | zero => simpa only [map_zero] using (characterSubalgebra e ρ' V).zero_mem
  | add x y hx hy =>
    simpa only [map_add] using (characterSubalgebra e ρ' V).add_mem hx hy
  | single n m =>
    rw [gradedLieHom_restrictedSingle, single_mem_characterSubalgebra_iff, coe_mapCharacter]
    exact h _

/-- The pairing-induced graded Lie map with its codomain restricted to an intermediate character
subalgebra. -/
def codRestrictGradedLieHom [DecidableEq Γ] (h : ∀ m, p.characterMap m ∈ V) :
    GradedLieHom p.degreeMap (restrictedGrading d ρ U) (restrictedGrading e ρ' V) where
  toLieHom :=
    { toLinearMap := p.gradedLieHom.toLieHom.toLinearMap.codRestrict
        (characterSubalgebra e ρ' V).toSubmodule (p.gradedLieHom_mem_characterSubalgebra h)
      map_lie' := fun {x y} ↦ Subtype.ext (p.gradedLieHom.map_lie x y) }
  map_mem hx := (mem_restrictedGrading e ρ' V).mpr (p.gradedLieHom.map_mem hx)

/-- Forgetting the intermediate character restriction recovers the original graded Lie map. -/
@[simp]
theorem coe_codRestrictGradedLieHom [DecidableEq Γ] (h : ∀ m, p.characterMap m ∈ V)
    (x : characterSubalgebra d ρ U) :
    (p.codRestrictGradedLieHom h x).val = p.gradedLieHom x := (rfl)

/-- On a restricted single field, the restricted graded Lie map transports the degree and
character. -/
@[simp]
theorem codRestrictGradedLieHom_restrictedSingle [DecidableEq Γ] (h : ∀ m, p.characterMap m ∈ V)
    (n : Γ) (m : restrictedCharacters d ρ U n) :
    p.codRestrictGradedLieHom h (restrictedSingle d ρ U n m) =
      restrictedSingle e ρ' V (p.degreeMap n)
        ⟨p.mapCharacter n m, (mem_restrictedCharacters e ρ' V).mpr
          (by rw [coe_mapCharacter]; exact h _)⟩ :=
  Subtype.ext (by
    rw [coe_codRestrictGradedLieHom, gradedLieHom_restrictedSingle, coe_restrictedSingle])

/-- The induced Lie map depends on the degree map on allowed degrees and the character map,
independently of the chosen cutoff bounds. -/
theorem toLieHom_gradedLieHom_congr [DecidableEq Γ] (Q : TropicalPairing d e ρ ρ' U)
    (hd : ∀ n ∈ d.monoid, P.degreeMap n = Q.degreeMap n)
    (hc : ∀ m, P.characterMap m = Q.characterMap m) :
    P.gradedLieHom.toLieHom = Q.gradedLieHom.toLieHom := by
  apply characterSubalgebra_lieHom_ext
  intro n m
  by_cases hn : n ∈ d.monoid
  · rw [GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom,
      gradedLieHom_restrictedSingle, gradedLieHom_restrictedSingle]
    exact single_congr e ρ' (hd n hn) (by rw [coe_mapCharacter, coe_mapCharacter, hc])
  rw [restrictedCharacter_eq_zero_of_notMem_or_degree_eq_zero d ρ U (.inl hn) m,
    map_zero, map_zero, map_zero]

end TauCeti.TropicalPairing
