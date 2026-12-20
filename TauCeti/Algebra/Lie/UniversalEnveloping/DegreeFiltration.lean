/-
Copyright (c) 2026 Mei contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Grading
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.RingTheory.GradedAlgebra.Degree.Filtration

/-!
# Degree filtrations on graded universal enveloping algebras

The word description of the enveloping grading shows that nonnegative support of the Lie
algebra implies nonnegative support of its enveloping algebra, without a basis assumption.
Every strictly positive degree ideal lies in the augmentation ideal, so the counit vanishes on
filtration order one. Conversely,
the degree filtration contains the powers of the augmentation ideal when the Lie
algebra is supported in strictly positive degrees. When the canonical map `L → U(L)` is
injective, the Lie elements it sends into filtration order `k` are those of degree at least `k`.

## Attribution

Adapted from `Mei/Algebra/Lie/UniversalEnveloping/DegreeFiltration.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`3d2e9c869ee44c41ae9c7b5c6e2042898430d0ca` (Apache 2.0). The graded-embedding result
`TauCeti.UniversalEnvelopingAlgebra.comap_degreeFiltration_ι` is adapted from
`Mei/Algebra/Lie/UniversalEnveloping/GradedEmbedding.lean` in the same repository, commit
`9cf969cdee9748087aae45dbf4888a130890655c` (Apache 2.0). Original copyright and author credit
are retained.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

open _root_.UniversalEnvelopingAlgebra

variable {Γ R L : Type*} [AddCommMonoid Γ] [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : Γ → Submodule R L) (d : Γ →+ ℤ)

variable [DecidableEq Γ] [GradedLieAlgebra ℒ]

-- The canonical map `ι` is a Lie homomorphism into the commutator Lie algebra of `U(L)`.
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The decreasing total-degree filtration on the enveloping algebra. -/
noncomputable def degreeFiltration (hneg : ∀ n, d n < 0 → ℒ n = ⊥) :
    TauCeti.AlgFiltration (_root_.UniversalEnvelopingAlgebra R L) :=
  TauCeti.GradedAlgebra.degreeFiltration (homogeneousSubmodule ℒ) d
    (fun _ hn => homogeneousSubmodule_eq_bot_of_degree_neg ℒ d hneg hn)

/-- The enveloping degree filtration consists of the corresponding degree ideals. -/
@[simp]
theorem degreeFiltration_ideal (hneg : ∀ n, d n < 0 → ℒ n = ⊥) (k : ℕ) :
    (degreeFiltration ℒ d hneg).ideal k =
      TauCeti.GradedAlgebra.degreeIdeal (homogeneousSubmodule ℒ) d
        (fun _ hn => homogeneousSubmodule_eq_bot_of_degree_neg ℒ d hneg hn) k := by
  rw [degreeFiltration, TauCeti.GradedAlgebra.degreeFiltration_ideal]

/-- An enveloping element has filtration order at least `k` exactly when its homogeneous
components of degree below `k` vanish. -/
theorem mem_degreeFiltration_ideal_iff (hneg : ∀ n, d n < 0 → ℒ n = ⊥) {k : ℕ}
    {a : _root_.UniversalEnvelopingAlgebra R L} :
    a ∈ (degreeFiltration ℒ d hneg).ideal k ↔
      ∀ n, d n < k → (DirectSum.decompose (homogeneousSubmodule ℒ) a n :
        _root_.UniversalEnvelopingAlgebra R L) = 0 := by
  rw [degreeFiltration_ideal, TauCeti.GradedAlgebra.mem_degreeIdeal_iff,
    TauCeti.DirectSum.mem_degreeTail_iff]

/-- Homogeneous enveloping elements of degree at least `k` lie in filtration order `k`. -/
theorem mem_degreeFiltration_ideal_of_mem_homogeneousSubmodule
    (hneg : ∀ n, d n < 0 → ℒ n = ⊥) {n : Γ} {a : _root_.UniversalEnvelopingAlgebra R L}
    (ha : a ∈ homogeneousSubmodule ℒ n) {k : ℕ} (hn : (k : ℤ) ≤ d n) :
    a ∈ (degreeFiltration ℒ d hneg).ideal k := by
  rw [degreeFiltration_ideal]
  exact TauCeti.GradedAlgebra.le_degreeIdeal _ d _ hn a ha

/-- Homogeneous generators of degree at least `k` lie in filtration order `k`. -/
theorem ι_mem_degreeFiltration (hneg : ∀ n, d n < 0 → ℒ n = ⊥)
    {n : Γ} {x : L} (hx : x ∈ ℒ n) {k : ℕ} (hn : (k : ℤ) ≤ d n) :
    ι R x ∈ (degreeFiltration ℒ d hneg).ideal k :=
  mem_degreeFiltration_ideal_of_mem_homogeneousSubmodule ℒ d hneg
    (ι_mem_homogeneousSubmodule ℒ hx) hn

/-- If the canonical map `ι : L → U(L)` is injective, the Lie elements that it sends into
filtration order `k` are exactly those with no components of degree below `k`. -/
theorem comap_degreeFiltration_ι (hneg : ∀ n, d n < 0 → ℒ n = ⊥)
    (hι : Function.Injective (ι R : L → _root_.UniversalEnvelopingAlgebra R L)) (k : ℕ) :
    (((degreeFiltration ℒ d hneg).ideal k).restrictScalars R).comap
        (ι R : L →ₗ⁅R⁆ _root_.UniversalEnvelopingAlgebra R L).toLinearMap =
      TauCeti.DirectSum.degreeTail ℒ d k := by
  rw [degreeFiltration_ideal, TauCeti.GradedAlgebra.degreeIdeal_restrictScalars]
  exact LinearMap.comap_degreeTail_eq_of_injective _ ℒ (homogeneousSubmodule ℒ) hι
    (fun _ _ hx => ι_mem_homogeneousSubmodule ℒ hx) d k

/-- To contain a filtration ideal, it suffices to contain the homogeneous enveloping pieces of
degree at least `k`. -/
theorem degreeFiltration_ideal_le_iff (hneg : ∀ n, d n < 0 → ℒ n = ⊥) (k : ℕ)
    (K : Ideal (_root_.UniversalEnvelopingAlgebra R L)) :
    (degreeFiltration ℒ d hneg).ideal k ≤ K ↔
      ∀ n, (k : ℤ) ≤ d n → ∀ a ∈ homogeneousSubmodule ℒ n, a ∈ K := by
  rw [degreeFiltration_ideal]
  exact TauCeti.GradedAlgebra.degreeIdeal_le_iff _ d _ k K

/-- The enveloping degree filtration is separated. -/
theorem iInf_degreeFiltration_ideal_eq_bot (hneg : ∀ n, d n < 0 → ℒ n = ⊥) :
    (⨅ k : ℕ, (degreeFiltration ℒ d hneg).ideal k) = ⊥ := by
  simp only [degreeFiltration_ideal]
  exact TauCeti.GradedAlgebra.iInf_degreeIdeal_eq_bot _ d _

/-- Every strictly positive degree ideal is contained in the augmentation ideal,
even when the Lie algebra has a degree-zero part. -/
theorem degreeFiltration_le_augmentation (hneg : ∀ n, d n < 0 → ℒ n = ⊥)
    {k : ℕ} (hk : 0 < k) :
    (degreeFiltration ℒ d hneg).ideal k ≤
      (TauCeti.HopfIdeal.augmentation R (_root_.UniversalEnvelopingAlgebra R L)).toIdeal := by
  rw [degreeFiltration_ideal_le_iff]
  intro n hn
  have hle := (homogeneousSubmodule_le_iff ℒ n
    ((TauCeti.HopfIdeal.augmentation R
      (_root_.UniversalEnvelopingAlgebra R L)).toIdeal.restrictScalars R)).mpr (by
    intro l hl
    cases l with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at hl
      subst n
      rw [map_zero] at hn
      omega
    | cons a l =>
      rw [List.map_cons, List.prod_cons]
      exact (Submodule.restrictScalars_mem R _ _).mpr <| Ideal.mul_mem_right _ _
        (HopfIdeal.mem_toIdeal.mpr
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_augmentation R L (a.2 : L))))
  exact fun a ha => (Submodule.restrictScalars_mem R _ _).mp (hle ha)

/-- The counit of the enveloping algebra vanishes on the first term of the degree filtration. -/
theorem counit_eq_zero_of_mem_degreeFiltration_one (hneg : ∀ n, d n < 0 → ℒ n = ⊥) :
    ∀ a ∈ (degreeFiltration ℒ d hneg).ideal 1, Coalgebra.counit (R := R) a = 0 := fun _ ha =>
  (TauCeti.HopfIdeal.mem_augmentation R (_root_.UniversalEnvelopingAlgebra R L)).mp
    (degreeFiltration_le_augmentation ℒ d hneg one_pos ha)

/-- A strictly positive Lie grading puts every Lie generator in filtration order one. -/
theorem ι_mem_degreeFiltration_one (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) (x : L) :
    ι R x ∈ (degreeFiltration ℒ d (fun n hn => hpos n hn.le)).ideal 1 := by
  have hneg : ∀ n, d n < 0 → ℒ n = ⊥ := fun n hn => hpos n hn.le
  induction x using _root_.DirectSum.Decomposition.inductionOn ℒ with
  | zero => simpa only [map_zero] using ((degreeFiltration ℒ d hneg).ideal 1).zero_mem
  | add x y hx hy => simpa only [map_add] using Ideal.add_mem _ hx hy
  | @homogeneous n x =>
    by_cases hn : (1 : ℤ) ≤ d n
    · exact ι_mem_degreeFiltration ℒ d hneg x.property (by exact_mod_cast hn)
    · have hx0 : (x : L) = 0 := by
        simpa only [hpos n (by omega), Submodule.mem_bot] using x.property
      simp only [hx0, map_zero, Ideal.zero_mem]

/-- The augmentation ideal lies in filtration order one for a positive Lie grading. -/
theorem augmentation_le_degreeFiltration_one (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) :
    (TauCeti.HopfIdeal.augmentation R (_root_.UniversalEnvelopingAlgebra R L)).toIdeal ≤
      (degreeFiltration ℒ d (fun n hn => hpos n hn.le)).ideal 1 := by
  rw [TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_eq_span_range_ι, Ideal.span_le]
  rintro _ ⟨x, rfl⟩
  exact ι_mem_degreeFiltration_one ℒ d hpos x

/-- For a positive Lie grading, the kernel of the counit lies in filtration order one. -/
theorem mem_degreeFiltration_one_of_counit_eq_zero (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥)
    {a : _root_.UniversalEnvelopingAlgebra R L} (ha : Coalgebra.counit (R := R) a = 0) :
    a ∈ (degreeFiltration ℒ d (fun n hn => hpos n hn.le)).ideal 1 :=
  augmentation_le_degreeFiltration_one ℒ d hpos
    ((TauCeti.HopfIdeal.mem_augmentation R (_root_.UniversalEnvelopingAlgebra R L)).mpr ha)

/-- Powers of the augmentation ideal have at least their corresponding total degree. -/
theorem augmentation_pow_le_degreeFiltration (hpos : ∀ n, d n ≤ 0 → ℒ n = ⊥) (k : ℕ) :
    (TauCeti.HopfIdeal.augmentation R (_root_.UniversalEnvelopingAlgebra R L)).toIdeal ^ k ≤
      (degreeFiltration ℒ d (fun n hn => hpos n hn.le)).ideal k := by
  exact (Ideal.pow_right_mono (augmentation_le_degreeFiltration_one ℒ d hpos) k).trans
    ((degreeFiltration ℒ d (fun n hn => hpos n hn.le)).ideal_one_pow_le k)

variable (hneg : ∀ n, d n < 0 → ℒ n = ⊥)

/-- Coarsening a nonnegatively supported Lie grading along `n ↦ (d n).toNat` gives an
`ℕ`-graded Lie algebra. -/
@[instance_reducible]
noncomputable def gradedLieAlgebraCoarsen :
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
theorem degreeFiltration_eq_coarsen :
    let _ := gradedLieAlgebraCoarsen ℒ d hneg
    degreeFiltration ℒ d hneg =
      degreeFiltration (TauCeti.coarsenGrading ℒ fun n => (d n).toNat)
        (Nat.castAddMonoidHom ℤ) (fun _ hn => absurd hn (by simp)) := by
  let _ := gradedLieAlgebraCoarsen ℒ d hneg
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

end TauCeti.UniversalEnvelopingAlgebra
