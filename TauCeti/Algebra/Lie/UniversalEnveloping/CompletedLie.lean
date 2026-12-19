/-
Copyright (c) 2026 The Tau Ceti contributors and Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import TauCeti.Algebra.Lie.Graded.Completion
public import TauCeti.Algebra.Lie.UniversalEnveloping.DegreeFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Bialgebra

import TauCeti.Algebra.Lie.UniversalEnveloping.BCH
import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# Completed Lie algebras and primitive elements of completed enveloping algebras

For a graded Lie algebra `L` with nonnegative support relative to `d : Γ →+ ℤ`, coarsening along
`n ↦ (d n).toNat` preserves the enveloping degree filtration identically, so the comultiplication
preserves the total-degree filtration over any commutative ring (`degreeFiltration_le_comap_comul`).

For `d : PositiveDegrees N` and a positive grading `ℒ`, the Lie inclusion descends to finite cutoffs
(`truncatedLieToU`) and extends to a Lie homomorphism `completedLieToU` landing in the completed
primitives of the first completed ideal, whose range consists of the elements with finite-order Lie
representatives (`mem_range_completedLieToU_iff`). Over a commutative rational algebra,
`completedLieToU` is injective and identifies `d.completedLie ℒ` bijectively with the completed
primitive elements of the first completed ideal (`completedPrimitiveEquiv`).

## Attribution

Adapted from `Mei/Algebra/Lie/UniversalEnveloping/Coproduct.lean`,
`Mei/Algebra/Lie/UniversalEnveloping/CompletedLie.lean`, and
`Mei/Algebra/Lie/UniversalEnveloping/Dynkin/Completion.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0). Original copyright and author credit are
retained.
-/

public section

open scoped TensorProduct

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

section Comul

variable {Γ R L : Type*} [AddCommMonoid Γ] [DecidableEq Γ] [CommRing R] [LieRing L]
  [LieAlgebra R L] (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ) [GradedLieAlgebra ℒ]
  (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

/-- Coarsening a nonnegatively supported Lie grading along `n ↦ (d n).toNat` gives an
`ℕ`-graded Lie algebra. -/
@[instance_reducible]
private noncomputable def gradedLieAlgebra_coarsen :
    GradedLieAlgebra (TauCeti.coarsenGrading ℒ fun n => (d n).toNat) where
  toDecomposition := inferInstance
  bracket_mem {i j x y} hx hy := by
    refine TauCeti.coarsenGrading_induction hx (fun a ha x hx => ?_) (by simp)
      (fun x₁ x₂ h₁ h₂ => by simpa only [add_lie] using add_mem h₁ h₂)
    refine TauCeti.coarsenGrading_induction hy (fun b hb y hy => ?_) (by simp)
      (fun y₁ y₂ h₁ h₂ => by simpa only [lie_add] using add_mem h₁ h₂)
    by_cases ha0 : d a < 0
    · have hx0 : x = 0 := by simpa only [hneg a ha0, Submodule.mem_bot] using hx
      simp [hx0]
    · by_cases hb0 : d b < 0
      · have hy0 : y = 0 := by simpa only [hneg b hb0, Submodule.mem_bot] using hy
        simp [hy0]
      · have hab : (d (a + b)).toNat = i + j := by
          rw [map_add, Int.toNat_add (not_lt.mp ha0) (not_lt.mp hb0), ha, hb]
        simpa only [vadd_eq_add, hab] using TauCeti.mem_coarsenGrading_of_mem
          (fun n => (d n).toNat) (SetLike.GradedBracket.bracket_mem hx hy)

/-- Coarsening a nonnegatively supported Lie grading along `n ↦ (d n).toNat` preserves the
enveloping degree filtration identically. -/
private theorem degreeFiltration_eq_coarsen :
    let _ := gradedLieAlgebra_coarsen ℒ d hneg
    degreeFiltration ℒ d hneg =
      degreeFiltration (TauCeti.coarsenGrading ℒ fun n => (d n).toNat)
        (Nat.castAddMonoidHom ℤ) (fun _ hn => absurd hn (by simp)) := by
  let _ := gradedLieAlgebra_coarsen ℒ d hneg
  let ℒₙ := TauCeti.coarsenGrading ℒ fun n => (d n).toNat
  let Fₙ := degreeFiltration ℒₙ (Nat.castAddMonoidHom ℤ) (fun _ hn => absurd hn (by simp))
  have hword₁ : ∀ m : List (Σ i, ℒ i),
      (m.map fun x => ι R (x.2 : L)).prod ∈ Fₙ.ideal (d (m.map Sigma.fst).sum).toNat := by
    intro m; induction m with
    | nil => simp [Fₙ]
    | cons a m ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_add]
      by_cases ha : d a.1 < 0
      · have h0 : (a.2 : L) = 0 := by simpa only [hneg a.1 ha, Submodule.mem_bot] using a.2.property
        simp [h0]
      · exact Fₙ.antitone (by omega) (Fₙ.mul_mem (ι_mem_degreeFiltration ℒₙ _ _
          (TauCeti.mem_coarsenGrading_of_mem (fun i => (d i).toNat) a.2.property) le_rfl) ih)
  have hι : ∀ j (x : L), x ∈ ℒₙ j → ι R x ∈ (degreeFiltration ℒ d hneg).ideal j := fun j x hx =>
    TauCeti.coarsenGrading_induction hx (fun n hn y hy => by
      by_cases h0 : d n < 0
      · have hy0 : y = 0 := by simpa only [hneg n h0, Submodule.mem_bot] using hy
        simp [hy0]
      · exact ι_mem_degreeFiltration ℒ d hneg hy (by omega))
      (by simp) (fun _ _ hy hz => by simpa only [map_add] using Ideal.add_mem _ hy hz)
  have hword₂ : ∀ t : List (Σ j, ℒₙ j),
      (t.map fun x => ι R (x.2 : L)).prod ∈
        (degreeFiltration ℒ d hneg).ideal (t.map Sigma.fst).sum := by
    intro t; induction t with
    | nil => simp
    | cons a t ih => exact (degreeFiltration ℒ d hneg).mul_mem (hι a.1 _ a.2.property) ih
  refine AlgFiltration.ext (funext fun k => le_antisymm ?_ ?_)
  · exact (degreeFiltration_ideal_le_iff ℒ d hneg k _).mpr fun n hn a ha =>
      (Submodule.restrictScalars_mem R _ _).mp
        ((homogeneousSubmodule_le_iff ℒ n ((Fₙ.ideal k).restrictScalars R)).mpr (fun l hl =>
          Fₙ.antitone (by rw [hl]; omega) (hword₁ l)) ha)
  · exact (degreeFiltration_ideal_le_iff ℒₙ _ _ k _).mpr fun m hm a ha =>
      (Submodule.restrictScalars_mem R _ _).mp
        ((homogeneousSubmodule_le_iff ℒₙ m
          (((degreeFiltration ℒ d hneg).ideal k).restrictScalars R)).mpr (fun l hl =>
          (degreeFiltration ℒ d hneg).antitone (by rw [hl]; simpa using hm) (hword₂ l)) ha)

/-- The enveloping comultiplication sends each degree filtration ideal into the corresponding
total-degree tensor filtration ideal. -/
theorem degreeFiltration_le_comap_comul (k : ℕ) :
    (degreeFiltration ℒ d hneg).ideal k ≤
      (((degreeFiltration ℒ d hneg).tensorProduct R (degreeFiltration ℒ d hneg)).ideal k).comap
        (Bialgebra.comulAlgHom R (_root_.UniversalEnvelopingAlgebra R L)) := by
  let _ := gradedLieAlgebra_coarsen ℒ d hneg
  rw [degreeFiltration_eq_coarsen ℒ d hneg]
  exact degreeFiltration_ideal_le_comap_comul (TauCeti.coarsenGrading ℒ fun n => (d n).toNat) k

/-- Truncated Friedrichs criterion for an integer-valued degree map with nonnegative support. -/
private theorem exists_ι_sub_mem_degreeFiltration [Algebra ℚ R]
    {u : _root_.UniversalEnvelopingAlgebra R L} {k : ℕ}
    (hu : Coalgebra.comul (R := R) u - (1 ⊗ₜ[R] u + u ⊗ₜ[R] 1) ∈
      ((degreeFiltration ℒ d hneg).tensorProduct R (degreeFiltration ℒ d hneg)).ideal k) :
    ∃ x : L, ι R x - u ∈ (degreeFiltration ℒ d hneg).ideal k := by
  let _ := gradedLieAlgebra_coarsen ℒ d hneg
  rw [degreeFiltration_eq_coarsen ℒ d hneg] at hu ⊢
  exact exists_ι_sub_mem_of_comul_sub_mem (TauCeti.coarsenGrading ℒ fun n => (d n).toNat) hu

end Comul

section CompletedLie

variable {N R L : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R]
  [LieRing L] [LieAlgebra R L] (d : PositiveDegrees N) (ℒ : N → Submodule R L)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]

local notation "U" => _root_.UniversalEnvelopingAlgebra R L
local notation "hneg" => (fun n hn => d.eq_bot_of_degree_nonpos ℒ n (le_of_lt hn))
local notation "F" => degreeFiltration ℒ d.degree hneg
local notation "π" => LieIdeal.completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)

/-- The canonical Lie map sends the degree ideal above cutoff `k` into filtration order `k + 1`. -/
theorem ι_mem_degreeFiltration_of_mem_degreeIdeal {k : ℕ} {x : L}
    (hx : x ∈ d.degreeIdeal ℒ k) : ι R x ∈ (F).ideal (k + 1) := by
  have hx' : x ∈ d.degreeSubmodule ℒ k := (d.degreeIdeal_toSubmodule ℒ k) ▸ hx
  rw [d.degreeSubmodule_def ℒ] at hx'
  exact (iSup_le fun n _ hy => ι_mem_degreeFiltration ℒ d.degree hneg hy
    (by have := n.property; omega) :
      _ ≤ (((F).ideal (k + 1)).restrictScalars R).comap (ι R).toLinearMap) hx'

/-- The canonical Lie homomorphism at a finite degree cutoff. -/
noncomputable def truncatedLieToU (k : ℕ) : d.truncatedLie ℒ k →ₗ⁅R⁆ U ⧸ (F).ideal (k + 1) :=
  (d.degreeIdeal ℒ k).liftQ ((Ideal.Quotient.mkₐ R ((F).ideal (k + 1))).toLieHom.comp (ι R)) (by
    intro x hx
    rw [LieHom.mem_ker, LieHom.comp_apply, AlgHom.toLieHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact ι_mem_degreeFiltration_of_mem_degreeIdeal d ℒ hx)

/-- The finite canonical Lie map sends a quotient class to the class of its enveloping image. -/
@[simp] theorem truncatedLieToU_mk (k : ℕ) (x : L) :
    truncatedLieToU d ℒ k (LieSubmodule.Quotient.mk x) =
      Ideal.Quotient.mk ((F).ideal (k + 1)) (ι R x) := by simp [truncatedLieToU]

/-- The finite canonical Lie image has vanishing `(k + 1)`-st power in the enveloping quotient. -/
theorem truncatedLieToU_pow_eq_zero (k : ℕ) (x : d.truncatedLie ℒ k) :
    truncatedLieToU d ℒ k x ^ (k + 1) = 0 := by
  obtain ⟨a, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ x
  simpa only [LieIdeal.mkQ_apply, truncatedLieToU_mk] using (F).mk_pow_eq_zero_of_mem_ideal_one
    (ι_mem_degreeFiltration_one ℒ d.degree (fun n hn => d.eq_bot_of_degree_nonpos ℒ n hn) a) (k + 1)

/-- The finite canonical Lie maps commute with lowering the degree cutoff. -/
theorem factor_truncatedLieToU {k l : ℕ} (h : k ≤ l) (x : d.truncatedLie ℒ l) :
    Ideal.Quotient.factor ((F).antitone (Nat.add_le_add_right h 1))
        (truncatedLieToU d ℒ l x) =
      truncatedLieToU d ℒ k (d.truncationMap ℒ h x) := by
  obtain ⟨a, rfl⟩ := (d.degreeIdeal ℒ l).surjective_mkQ x
  simp only [LieIdeal.mkQ_apply, truncatedLieToU_mk, Ideal.Quotient.factor_mk,
    PositiveDegrees.truncationMap_mk]

private theorem truncationMap_eq_factor {k l : ℕ} (h : k ≤ l) :
    d.truncationMap ℒ h = LieIdeal.factor (d.degreeIdeal_antitone ℒ h) :=
  (d.degreeIdeal ℒ l).lieHom_qext fun y => by simp [LieIdeal.mkQ_apply]

/-- The canonical Lie homomorphism from the completed Lie algebra into the degree-completed
enveloping algebra, defined levelwise by `truncatedLieToU`. -/
noncomputable def completedLieToU : d.completedLie ℒ →ₗ⁅R⁆ (F).completion where
  toFun x := ⟨fun k => truncatedLieToU d ℒ k.unop (π k.unop x),
    ((F).mem_completion_iff _).mpr fun h => by
      rw [factor_truncatedLieToU d ℒ h, truncationMap_eq_factor]
      exact congrArg (truncatedLieToU d ℒ _)
        (LieIdeal.factor_completionProjection (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) h x)⟩
  map_add' x y := (F).completion_ext fun k => by simp only [map_add, AlgFiltration.projection_apply]
  map_smul' r x := (F).completion_ext fun k => by
    have hs (z : (F).completion) : (F).projection k (r • z) = r • (F).projection k z := by
      simpa only [AlgFiltration.projectionₐ_apply] using
        map_smul ((F).projectionₐ (R := R) k) r z
    rw [RingHom.id_apply, hs, AlgFiltration.projection_apply, AlgFiltration.projection_apply]
    exact map_smul ((truncatedLieToU d ℒ k).comp (π k)) r x
  map_lie' {x y} := (F).completion_ext fun k => by
    simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul,
      AlgFiltration.projection_apply]
    exact ((truncatedLieToU d ℒ k).comp (π k)).map_lie x y

/-- The order-`k` projection of `completedLieToU` is `truncatedLieToU` on the order-`k`
projection. -/
@[simp] theorem projection_completedLieToU (k : ℕ) (x : d.completedLie ℒ) :
    (F).projection k (completedLieToU d ℒ x) = truncatedLieToU d ℒ k (π k x) := by
  rw [AlgFiltration.projection_apply, completedLieToU]; rfl

/-- The completed canonical Lie map extends the original Lie inclusion `ι`. -/
@[simp] theorem completedLieToU_toCompletion (x : L) :
    completedLieToU d ℒ (LieIdeal.toCompletion (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) x) =
      (F).toCompletion (ι R x) :=
  (F).completion_ext fun k => by
    rw [projection_completedLieToU, LieIdeal.completionProjection_toCompletion, LieIdeal.mkQ_apply,
      truncatedLieToU_mk, AlgFiltration.projection_toCompletion]

/-- Finite-order projections uniquely characterize `completedLieToU`. -/
theorem completedLieToU_unique (f : d.completedLie ℒ →ₗ⁅R⁆ (F).completion)
    (hf : ∀ k x, (F).projection k (f x) = truncatedLieToU d ℒ k (π k x)) :
    f = completedLieToU d ℒ :=
  LieHom.ext fun x => (F).completion_ext fun k =>
    (hf k x).trans (projection_completedLieToU d ℒ k x).symm

/-- Every completed Lie element maps into the first completed filtration ideal. -/
theorem completedLieToU_mem_completionIdeal_one (x : d.completedLie ℒ) :
    completedLieToU d ℒ x ∈ (F).completionIdeal 1 := by
  rw [AlgFiltration.completionIdeal_succ, RingHom.mem_ker, projection_completedLieToU,
    Subsingleton.elim (π 0 x) 0, map_zero]

/-- The canonical completed Lie map lands in the completed primitive elements. -/
theorem isCompletedPrimitive_completedLieToU (x : d.completedLie ℒ) :
    (F).IsCompletedPrimitive R (degreeFiltration_le_comap_comul ℒ d.degree hneg)
      (completedLieToU d ℒ x) := by
  refine (AlgFiltration.isCompletedPrimitive_iff R F _).mpr
    (((F).tensorProduct R F).completion_ext fun k => ?_)
  obtain ⟨a, ha⟩ := (d.degreeIdeal ℒ k).surjective_mkQ (π k x)
  have hrep : Ideal.Quotient.mk ((F).ideal (k + 1)) (ι R a) =
      (F).projection k (completedLieToU d ℒ x) := by
    rw [projection_completedLieToU, ← ha, LieIdeal.mkQ_apply, truncatedLieToU_mk]
  exact ((F).projection_completedComul_eq_iff R _ hrep).mpr <| by
    rw [comul_ι, add_comm (ι R a ⊗ₜ[R] 1), sub_self]; exact Ideal.zero_mem _

/-- Assemble a compatible family of finite Lie truncations into an element of the Lie completion. -/
private noncomputable def mkCompletedLie (y : ∀ k, d.truncatedLie ℒ k)
    (hy : ∀ k, d.truncationMap ℒ (Nat.le_succ k) (y (k + 1)) = y k) : d.completedLie ℒ :=
  LieIdeal.completionLift (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ)
    (fun k =>
      { toLinearMap := LinearMap.toSpanSingleton R (d.truncatedLie ℒ k) (y k)
        map_lie' := fun {r s} => by
          simp only [LinearMap.toFun_eq_coe, LinearMap.toSpanSingleton_apply,
            LieRing.of_associative_ring_bracket, mul_comm r s, sub_self, zero_smul, smul_lie,
            lie_smul, lie_self, smul_zero] })
    (fun k => by
      ext r; rw [LieHom.comp_apply, ← truncationMap_eq_factor d ℒ (Nat.le_succ k)]
      exact (map_smul (d.truncationMap ℒ (Nat.le_succ k)) r (y (k + 1))).trans
        (congrArg (r • ·) (hy k)))
    (1 : R)

private theorem completionProjection_mkCompletedLie (y : ∀ k, d.truncatedLie ℒ k)
    (hy : ∀ k, d.truncationMap ℒ (Nat.le_succ k) (y (k + 1)) = y k) (k : ℕ) :
    π k (mkCompletedLie d ℒ y hy) = y k := by
  rw [mkCompletedLie, LieIdeal.completionProjection_lift]; exact one_smul R (y k)

/-- Homogeneous enveloping components of finite Lie representatives agree in low degrees. -/
private theorem ι_component_eq_of_representatives (u : (F).completion) (a : ℕ → L)
    (ha : ∀ k, Ideal.Quotient.mk ((F).ideal (k + 1)) (ι R (a k)) = (F).projection k u)
    (k l : ℕ) (n : N) (hnk : d.degree n ≤ k) (hnl : d.degree n ≤ l) :
    ι R (DirectSum.decompose ℒ (a k) n : L) = ι R (DirectSum.decompose ℒ (a l) n : L) := by
  have hsmall : ∀ (i j : ℕ), i ≤ j → d.degree n ≤ i →
      (DirectSum.decompose (homogeneousSubmodule ℒ) (ι R (a i)) n : U) =
        (DirectSum.decompose (homogeneousSubmodule ℒ) (ι R (a j)) n : U) := fun i j hij hni => by
    have he : Ideal.Quotient.mk ((F).ideal (i + 1)) (ι R (a i)) =
        Ideal.Quotient.mk ((F).ideal (i + 1)) (ι R (a j)) := by
      rw [ha i, ← Ideal.Quotient.factor_mk ((F).antitone (Nat.add_le_add_right hij 1)),
        ha j, (F).factor_projection hij]
    simpa only [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, sub_eq_zero] using
      (mem_degreeFiltration_ideal_iff ℒ d.degree hneg).mp (Ideal.Quotient.eq.mp he) n (by omega)
  simp only [← coe_decompose_mkAlgHom_ι ℒ, ← ι_apply]
  exact (hsmall k (max k l) (le_max_left _ _) hnk).trans
    (hsmall l (max k l) (le_max_right _ _) hnl).symm

/-- A completed enveloping element comes from the completed Lie algebra exactly when every
finite-order projection has a Lie representative. This holds over any commutative ring. -/
theorem mem_range_completedLieToU_iff (u : (F).completion) :
    u ∈ Set.range (completedLieToU d ℒ) ↔
      ∀ k, (F).projection k u ∈ Set.range (truncatedLieToU d ℒ k) := by
  classical
  refine ⟨by rintro ⟨x, rfl⟩ k; exact ⟨π k x, (projection_completedLieToU d ℒ k x).symm⟩,
    fun hu => ?_⟩
  have hreps : ∀ k, ∃ a : L, Ideal.Quotient.mk ((F).ideal (k + 1)) (ι R a) = (F).projection k u :=
    fun k => by
      obtain ⟨x, hx⟩ := hu k; obtain ⟨a, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ x
      exact ⟨a, by simpa only [LieIdeal.mkQ_apply, truncatedLieToU_mk] using hx⟩
  choose a ha using hreps
  let x : ∀ n, ℒ n := fun n => DirectSum.decompose ℒ (a (d.degree n).toNat) n
  let s : ℕ → L := fun k => ∑ i ∈ (d.finite_cutoff k).toFinset, (x i : L)
  have hdecomp : ∀ (k : ℕ) (n : N), d.degree n ≤ k →
      (DirectSum.decompose ℒ (s k) n : L) = (x n : L) := fun k n hnk => by
    rw [DirectSum.coe_decompose_sum]
    by_cases hP : n ∈ d.monoid
    · have hmem : n ∈ (d.finite_cutoff k).toFinset := by simp [PositiveDegrees.mem_cutoff, hP, hnk]
      rw [Finset.sum_eq_single n (fun i _ hin => DirectSum.decompose_of_mem_ne ℒ (x i).property hin)
        (fun h => (h hmem).elim), DirectSum.decompose_of_mem_same ℒ (x n).property]
    · have hz : ∀ y : ℒ n, (y : L) = 0 := fun y => by
        simpa only [IsPositiveGrading.eq_bot (d := d) n (.inl hP), Submodule.mem_bot] using
          y.property
      simp [hz]
  have hy : ∀ k, d.truncationMap ℒ (Nat.le_succ k) (LieSubmodule.Quotient.mk (s (k + 1))) =
      LieSubmodule.Quotient.mk (s k) := fun k => by
    rw [PositiveDegrees.truncationMap_mk, ← LieSubmodule.Quotient.mk'_apply,
      ← LieSubmodule.Quotient.mk'_apply, ← sub_eq_zero, ← map_sub,
      LieSubmodule.Quotient.mk'_apply, LieSubmodule.Quotient.mk_eq_zero', d.mem_degreeIdeal_iff ℒ]
    intro n hnk
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
      hdecomp (k + 1) n (by omega), hdecomp k n hnk, sub_self]
  refine ⟨mkCompletedLie d ℒ (fun k => LieSubmodule.Quotient.mk (s k)) hy,
    (F).completion_ext fun k => ?_⟩
  rw [projection_completedLieToU, completionProjection_mkCompletedLie, truncatedLieToU_mk, ← ha k]
  refine Ideal.Quotient.eq.mpr ((mem_degreeFiltration_ideal_iff ℒ d.degree hneg).mpr fun n hn => ?_)
  simp only [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub, ι_apply,
    coe_decompose_mkAlgHom_ι, hdecomp k n (by omega)]
  exact sub_eq_zero.mpr (ι_component_eq_of_representatives d ℒ u a ha _ k n
    (Int.self_le_toNat _) (by omega))

section Rational

variable [Algebra ℚ R]

/-- Over a commutative rational algebra, the finite canonical Lie map is injective, without a
freeness hypothesis. -/
theorem truncatedLieToU_injective (k : ℕ) : Function.Injective (truncatedLieToU d ℒ k) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨a, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ x
  rw [LieIdeal.mkQ_apply, truncatedLieToU_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  have hι : Function.Injective (ι R : L → U) := fun _ _ hyz =>
    (primitiveEquiv R L).injective (Subtype.ext <| by simpa only [coe_primitiveEquiv_apply])
  have ha : a ∈ DirectSum.degreeTail ℒ d.degree (k + 1) := by
    rw [← comap_degreeFiltration_ι ℒ d.degree hneg hι (k + 1)]; exact hx
  exact (d.degreeIdeal ℒ k).mkQ_eq_zero.mpr ((d.mem_degreeIdeal_iff ℒ).mpr fun n hn =>
    (DirectSum.mem_degreeTail_iff ℒ d.degree).mp ha n (by omega))

/-- Over a commutative rational algebra, the completed canonical Lie map is injective. -/
theorem completedLieToU_injective : Function.Injective (completedLieToU d ℒ) := fun x y hxy =>
  LieIdeal.completion_ext (d.degreeIdeal ℒ) (d.degreeIdeal_antitone ℒ) fun k =>
    truncatedLieToU_injective d ℒ k <| by
      simpa only [projection_completedLieToU] using congrArg ((F).projection k) hxy

/-- Over a commutative rational algebra, the completed primitive elements of the degree-completed
enveloping algebra are precisely the canonical images of completed Lie elements. -/
theorem mem_range_completedLieToU_iff_isCompletedPrimitive (u : (F).completion) :
    u ∈ Set.range (completedLieToU d ℒ) ↔
      (F).IsCompletedPrimitive R (degreeFiltration_le_comap_comul ℒ d.degree hneg) u := by
  refine ⟨by rintro ⟨x, rfl⟩; exact isCompletedPrimitive_completedLieToU d ℒ x, fun hu => ?_⟩
  rw [mem_range_completedLieToU_iff]; intro k
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((F).projection k u)
  obtain ⟨y, hy⟩ := exists_ι_sub_mem_degreeFiltration ℒ d.degree hneg
    ((AlgFiltration.isCompletedPrimitive_iff_forall_comul_sub_mem R F _).mp hu k a ha)
  exact ⟨LieSubmodule.Quotient.mk y, by rw [truncatedLieToU_mk, Ideal.Quotient.eq.mpr hy, ha]⟩

/-- Over a commutative rational algebra, `completedLieToU` identifies `d.completedLie ℒ`
bijectively with the completed primitive elements of the first completed ideal. -/
noncomputable def completedPrimitiveEquiv :
    d.completedLie ℒ ≃
      {x : (F).completionIdeal 1 //
        (F).IsCompletedPrimitive R (degreeFiltration_le_comap_comul ℒ d.degree hneg) x} :=
  Equiv.ofBijective
    (fun x => ⟨⟨completedLieToU d ℒ x, completedLieToU_mem_completionIdeal_one d ℒ x⟩,
      isCompletedPrimitive_completedLieToU d ℒ x⟩)
    ⟨fun _ _ hxy => completedLieToU_injective d ℒ
        (congrArg (fun p => (p.val : (F).completion)) hxy),
      fun p => by
        obtain ⟨x, hx⟩ := (mem_range_completedLieToU_iff_isCompletedPrimitive d ℒ p.val).mpr
          p.property
        exact ⟨x, Subtype.ext (Subtype.ext hx)⟩⟩

/-- The forward map of `completedPrimitiveEquiv` is `completedLieToU`. -/
@[simp] theorem coe_completedPrimitiveEquiv (x : d.completedLie ℒ) :
    ((completedPrimitiveEquiv d ℒ x : (F).completionIdeal 1) : (F).completion) =
      completedLieToU d ℒ x := (rfl)

/-- Applying `completedLieToU` to the inverse of `completedPrimitiveEquiv` recovers the primitive
element. -/
@[simp] theorem completedLieToU_completedPrimitiveEquiv_symm
    (p : {x : (F).completionIdeal 1 //
      (F).IsCompletedPrimitive R (degreeFiltration_le_comap_comul ℒ d.degree hneg) x}) :
    completedLieToU d ℒ ((completedPrimitiveEquiv d ℒ).symm p) = p.val :=
  congrArg (fun q => (q.val : (F).completion)) ((completedPrimitiveEquiv d ℒ).apply_symm_apply p)

end Rational

end CompletedLie

end TauCeti.UniversalEnvelopingAlgebra
