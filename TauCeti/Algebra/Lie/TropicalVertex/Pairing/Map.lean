/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Basic
public import TauCeti.Algebra.Lie.Graded.PositiveDegreeHom

/-!
# Transport of logarithmic fields by a tropical pairing

A pairing sends a homogeneous field of degree `n` and character `m` to the field of
the image degree with the image character. The evaluation condition preserves tangency
and both terms of the logarithmic bracket. The resulting graded Lie map records the cutoff
modulus of the pairing.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Basic.lean` at commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.TropicalPairing

open TropicalVertex

variable {R Γ Λ Γ' Λ' : Type*} [CommRing R]
  [AddCommMonoid Γ] [AddCommMonoid Λ] [AddCommMonoid Γ'] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  {U : Submodule R (Λ →+ R)} (P : TropicalPairing d e ρ ρ' U)

private theorem characterMap_mem {n : Γ} (m : restrictedCharacters d ρ U n) :
    P.characterMap ⟨m.val.val, (mem_restrictedCharacters d ρ U).mp m.property⟩ ∈
      characters e ρ' R (P.degreeMap n) := by
  by_cases hn : n ∈ d.monoid ∧ n ≠ 0
  · rw [mem_characters_of_mem e ρ' (P.degreeMap.map_mem hn.1) (P.degreeMap.map_ne_zero hn.1 hn.2),
      P.eval_eq _ hn.1]
    exact (mem_characters_of_mem d ρ hn.1 hn.2).mp m.val.property
  · have hm : m = 0 := Subtype.ext (character_eq_zero_of_notMem_or_degree_eq_zero d ρ
      (by simpa only [not_not] using not_and_or.mp hn) m.val)
    subst m
    exact (map_zero P.characterMap).symm ▸ zero_mem _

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

private def characterComponent (n : Γ) :
    characterSubalgebra d ρ U →ₗ[R] restrictedCharacters d ρ U n :=
  let K := characterSubalgebra d ρ U
  ((DirectSum.component R Γ _ n).comp
    ((directSumEquiv d ρ).symm.toLinearMap.comp K.incl.toLinearMap)).codRestrict
      (restrictedCharacters d ρ U n)
      (fun x ↦ (mem_restrictedCharacters d ρ U).mpr
        ((mem_characterSubalgebra_iff d ρ U x.val).mp x.property n))

private theorem characterComponent_restrictedSingle (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    characterComponent (d := d) (ρ := ρ) (U := U) n (restrictedSingle d ρ U n m) = m := by
  classical
  apply Subtype.ext
  simp only [characterComponent, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    coe_restrictedSingle, directSumEquiv_symm_single, ← DirectSum.lof_eq_of R,
    DirectSum.component.lof_self]

private def mapLinear [DecidableEq Γ] :
    characterSubalgebra d ρ U →ₗ[R] tropicalVertexLieAlgebra R e ρ' :=
  let f (n : Γ) := (single e ρ' (P.degreeMap n)).comp
      ((P.mapCharacter n).comp ((characterComponent n).comp (restrictedGrading d ρ U n).subtype))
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
  · have hm : m = 0 := Subtype.ext
      (character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl hn) m.val)
    simp [hm]
  by_cases hj : j ∈ d.monoid
  swap
  · have ha : a = 0 := Subtype.ext
      (character_eq_zero_of_notMem_or_degree_eq_zero d ρ (Or.inl hj) a.val)
    simp [ha]
  let b : restrictedCharacters d ρ U (n + j) :=
    ⟨⟨bracketCharacter ρ n j m.val.val a.val.val,
      bracketCharacter_mem d ρ m.val.property a.val.property⟩,
      bracketCharacter_mem_restrictedCharacters d ρ U m.property a.property⟩
  rw [lie_restrictedSingle_restrictedSingle, mapLinear_restrictedSingle,
    mapLinear_restrictedSingle, mapLinear_restrictedSingle, lie_single_single]
  let f (t : Σ k, characters e ρ' R k) := single e ρ' t.1 t.2
  let c := bracketCharacter ρ' (P.degreeMap n) (P.degreeMap j)
    (P.mapCharacter n m).val (P.mapCharacter j a).val
  have hc := bracketCharacter_mem e ρ' (P.mapCharacter n m).property (P.mapCharacter j a).property
  refine congrArg f (Sigma.ext
    (x := (⟨P.degreeMap (n + j), P.mapCharacter (n + j) b⟩ : Σ k, characters e ρ' R k))
    (y := ⟨P.degreeMap n + P.degreeMap j, ⟨c, hc⟩⟩) (P.degreeMap.map_add n j) ?_)
  have hdegree (m' : Λ' →+ R) : m' ∈ characters e ρ' R (P.degreeMap (n + j)) ↔
      m' ∈ characters e ρ' R (P.degreeMap n + P.degreeMap j) := by
    rw [P.degreeMap.map_add]
  apply (Subtype.heq_iff_coe_eq hdegree).mpr
  simp only [coe_mapCharacter, c, bracketCharacter_def, P.eval_eq _ hn, P.eval_eq _ hj]
  rw [← map_smul P.characterMap, ← map_smul P.characterMap, ← map_sub]
  congr 1
  exact Subtype.ext (by simp [b, bracketCharacter_def])

/-- The graded Lie homomorphism of a tropical pairing. Distinct homogeneous degrees can map to
the same degree, in which case their images are added. -/
def gradedLieHom [DecidableEq Γ] :
    GradedLieHom P.degreeMap (restrictedGrading d ρ U) (grading e ρ') where
  toLieHom :=
    { P.mapLinear with
      map_lie' := by
        intro x y
        simp only [LinearMap.toFun_eq_coe]
        induction x using DirectSum.Decomposition.inductionOn (restrictedGrading d ρ U) with
        | zero => simp
        | add x x' hx hx' => simp [add_lie, hx, hx']
        | @homogeneous n x =>
          obtain ⟨m, hm⟩ := (mem_restrictedGrading_iff d ρ U).mp x.property
          rw [← hm]
          induction y using DirectSum.Decomposition.inductionOn (restrictedGrading d ρ U) with
          | zero => simp
          | add y y' hy hy' => simp [lie_add, hy, hy']
          | @homogeneous j y =>
            obtain ⟨a, ha⟩ := (mem_restrictedGrading_iff d ρ U).mp y.property
            rw [← ha]
            exact P.mapLinear_lie_restrictedSingle n j m a }
  map_mem {n x} hx := by
    obtain ⟨m, rfl⟩ := (mem_restrictedGrading_iff d ρ U).mp hx
    exact (P.mapLinear_restrictedSingle n m).symm ▸ single_mem_grading _ _

/-- A single logarithmic field maps to the field of the image degree and image character. -/
@[simp]
theorem gradedLieHom_restrictedSingle [DecidableEq Γ] (n : Γ)
    (m : restrictedCharacters d ρ U n) :
    P.gradedLieHom (restrictedSingle d ρ U n m) =
      single e ρ' (P.degreeMap n) (P.mapCharacter n m) :=
  P.mapLinear_restrictedSingle n m

end TauCeti.TropicalPairing
