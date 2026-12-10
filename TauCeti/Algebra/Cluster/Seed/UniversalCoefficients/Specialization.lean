/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.BaseChange
public import TauCeti.Algebra.Cluster.Seed.Laurent.Classical

/-!
# Universal specialization of classical polynomial cluster algebras

Coefficientwise specialization sends the universal cluster algebra into the initial chart of a
classical scalar-coefficient seed. When the target admits all finite mutation words, the map lands
in its cluster algebra and extends to a surjective algebra homomorphism after base change.
-/

public section

noncomputable section

namespace TauCeti.UniversalCoefficientRing

open LaurentRing

section BaseChange

open scoped TensorProduct

variable {C I K B : Type*} [CommRing C] [Fintype I] [DecidableEq I] [DecidableEq K]
  [Semiring B] [Algebra C B] {row : K ↪ I}

omit [DecidableEq K] in
private theorem toRingHom_mapAlgHom_specialize
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    (AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (Algebra.ofId (UniversalCoefficientRing r) C)).toRingHom =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg) := by
  let : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  exact (AddMonoidAlgebra.toRingHom_mapAlgHom _ _).trans <|
    congrArg (AddMonoidAlgebra.mapRingHom (I →₀ ℤ))
      ((Algebra.toRingHom_ofId C).trans
        (RingHom.algebraMap_toAlgebra (specialize s.state.polynomial hdeg)))

private noncomputable def specializeChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    letI : Algebra (UniversalCoefficientRing r) B := Algebra.compHom B
      (specialize s.state.polynomial hdeg)
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S
        →ₐ[UniversalCoefficientRing r] B :=
  letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  letI : Algebra (UniversalCoefficientRing r) B := Algebra.compHom B
    (specialize s.state.polynomial hdeg)
  haveI : IsScalarTower (UniversalCoefficientRing r) C B := IsScalarTower.of_algebraMap_eq' rfl
  ((s.laurentChart.restrictScalars (UniversalCoefficientRing r)).comp
    (AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (Algebra.ofId (UniversalCoefficientRing r) C))).comp
      ((seed s.state.exchange r _ _).laurentChartExpansion S)

omit [DecidableEq K] in
private theorem specializeChart_apply
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S) :
    specializeChart s r hdeg S x =
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seed s.state.exchange r _ _).laurentChartExpansion S x)) := by
  exact congrArg s.laurentChart (RingHom.congr_fun (toRingHom_mapAlgHom_specialize s r hdeg)
    ((seed s.state.exchange r _ _).laurentChartExpansion S x))

omit [DecidableEq K] in
private theorem specializeChart_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (j : I)
    (hj : (↑((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chart.monomial (Finsupp.single j 1))⁻¹ :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
          (seed s.state.exchange r _ _).chartAlgebra S) :
    specializeChart s r hdeg S ⟨_, hj⟩ =
      (((s.chart.monomial (Finsupp.single j 1))⁻¹ : Bˣ) : B) := by
  let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
    (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
  have hu : s₀.chart.monomial (Finsupp.single j (-1)) =
      (s₀.chart.monomial (Finsupp.single j 1))⁻¹ := by
    rw [Finsupp.single_neg, s₀.chart.monomial_inv s₀.isAlt]
  have hval := congrArg Units.val hu
  have hmem : (s₀.chart.monomial (Finsupp.single j (-1)) :
      FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈ s₀.chartAlgebra S := hval ▸ hj
  have harg : (⟨_, hj⟩ : s₀.chartAlgebra S) = ⟨_, hmem⟩ := Subtype.ext hval.symm
  rw [harg, specializeChart_apply, Seed.laurentChartExpansion_monomial,
    AddMonoidAlgebra.mapRingHom_single, map_one, s.laurentChart_single, one_smul,
    Finsupp.single_neg, ← s.chart.monomial_inv s.isAlt]

private noncomputable def specializationPullback
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B) :
    Subalgebra (UniversalCoefficientRing r)
      (FractionRing (LaurentRing (UniversalCoefficientRing r) I)) := by
  let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
    (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
  letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  letI : Algebra (UniversalCoefficientRing r) B := Algebra.compHom B
    (specialize s.state.polynomial hdeg)
  letI : IsScalarTower (UniversalCoefficientRing r) C B := IsScalarTower.of_algebraMap_eq' rfl
  exact ((A.restrictScalars (UniversalCoefficientRing r)).comap
    (specializeChart s r hdeg S)).map (s₀.chartAlgebra S).val

omit [DecidableEq K] in
private theorem mem_specializationPullback
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B)
    (x : FractionRing (LaurentRing (UniversalCoefficientRing r) I)) :
    x ∈ specializationPullback s r hdeg S A ↔
      ∃ y : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chartAlgebra S,
        specializeChart s r hdeg S y ∈ A ∧ ↑y = x := by
  simp only [specializationPullback, Subalgebra.mem_map, Subalgebra.mem_comap,
    Subalgebra.mem_restrictScalars, Subalgebra.val_apply]

private theorem clusterAlgebra_le_specializationPullback
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B)
    (hm : ∀ w : List K, ∀ t' : Seed (CoefficientSystem.trivial _) row 1 _,
      (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).IsMutationWord w t' →
      ∀ k, s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (laurentCoord s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k) w (row k))) ∈ A)
    (hf : ∀ j : {i : I // i ∉ Set.range row},
      (s.chart.monomial (Finsupp.single j.val 1) : B) ∈ A)
    (hi : ∀ j : {i : I // i ∉ Set.range row}, j ∈ S →
      (((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B) ∈ A) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S ≤
      specializationPullback s r hdeg S A := by
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  let s₀ := seed s.state.exchange r hr hd
  refine (s₀.clusterAlgebra_le_iff S _).mpr ⟨fun t' ht' k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht'
    have hmem := ht'.coordinate_mem_chartAlgebra_of_commRing S (row k)
    refine (mem_specializationPullback s r hdeg S A _).2 ⟨⟨_, hmem⟩, ?_, rfl⟩
    rw [specializeChart_apply,
      laurentChartExpansion_coordinate_of_isMutationWord s.state.exchange r hr hd hw S (row k)]
    exact hm w t' hw k
  · have hmem := s₀.coordinate_mem_chartAlgebra S j.val
    refine (mem_specializationPullback s r hdeg S A _).2 ⟨⟨_, hmem⟩, ?_, rfl⟩
    rw [specializeChart_apply, s₀.laurentChartExpansion_coordinate, LaurentRing.mapRingHom_X,
      s.laurentChart_X]
    exact hf j
  · have hmem := s₀.inv_frozen_mem_chartAlgebra S j hj
    refine (mem_specializationPullback s r hdeg S A _).2 ⟨⟨_, hmem⟩, ?_, rfl⟩
    rw [specializeChart_inv_frozen]
    exact hi j hj

private noncomputable def specializeToSubalgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B)
    (hle : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S ≤
      specializationPullback s r hdeg S A) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →+* A := by
  let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
    (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
  let h := s₀.clusterAlgebra_le_chartAlgebra_of_commRing S
  letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  letI : Algebra (UniversalCoefficientRing r) B := Algebra.compHom B
    (specialize s.state.polynomial hdeg)
  letI : IsScalarTower (UniversalCoefficientRing r) C B := IsScalarTower.of_algebraMap_eq' rfl
  refine ((specializeChart s r hdeg S).toRingHom.comp
    (Subalgebra.inclusion h : _ →+* _)).codRestrict A fun x ↦ ?_
  let preimage := (A.restrictScalars (UniversalCoefficientRing r)).comap
    (specializeChart s r hdeg S)
  have hmem : Subalgebra.inclusion h x ∈
      (preimage.map (s₀.chartAlgebra S).val).comap (s₀.chartAlgebra S).val :=
    hle x.property
  rw [Subalgebra.comap_map_eq_self_of_injective Subtype.val_injective] at hmem
  exact hmem

private theorem val_specializeToSubalgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B)
    (hle : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S ≤
      specializationPullback s r hdeg S A)
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    (specializeToSubalgebra s r hdeg S A hle x : B) =
      specializeChart s r hdeg S
        (Subalgebra.inclusion
          ((seed s.state.exchange r _ _).clusterAlgebra_le_chartAlgebra_of_commRing S) x) := rfl

/-- The universal polynomial cluster algebra specializes into the initial chart of a classical
scalar-coefficient seed with the same matrix and degrees over a commutative ring. -/
noncomputable def specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →+* s.chartAlgebra S :=
  specializeToSubalgebra s r hdeg S (s.chartAlgebra S) fun x hx ↦ by
    let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
    let y : s₀.chartAlgebra S := ⟨x, s₀.clusterAlgebra_le_chartAlgebra_of_commRing S hx⟩
    refine (mem_specializationPullback s r hdeg S (s.chartAlgebra S) x).2 ⟨y, ?_, rfl⟩
    rw [specializeChart_apply, s.laurentChart_mem_chartAlgebra_iff]
    exact mapRingHom_mem_partiallyLaurent _ (s₀.laurentChartExpansion_mem_partiallyLaurent S y)

/-- Evaluating `specializeClusterAlgebraToChart` expands through the universal Laurent chart and
coefficientwise specialization. -/
@[simp]
theorem val_specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    ((specializeClusterAlgebraToChart s r hdeg S x : s.chartAlgebra S) : B) =
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S
          ⟨x.val, (seed s.state.exchange r _ _).clusterAlgebra_le_chartAlgebra_of_commRing S
            x.property⟩)) := by
  exact (val_specializeToSubalgebra s r hdeg S _ _ x).trans (specializeChart_apply s r hdeg S _)

/-- Taking the Laurent chart expansion of a specialized element equals applying the coefficientwise
specialization homomorphism to its universal Laurent chart expansion. -/
@[simp]
theorem laurentChartExpansion_specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    s.laurentChartExpansion S (specializeClusterAlgebraToChart s r hdeg S x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
          (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).laurentChartExpansion S
          ⟨x.val, (seed s.state.exchange r _ _).clusterAlgebra_le_chartAlgebra_of_commRing S
            x.property⟩) := by
  apply s.laurentChart_injective
  rw [s.laurentChart_laurentChartExpansion, val_specializeClusterAlgebraToChart]

/-- `specializeClusterAlgebraToChart` specializes scalars along `specialize`. -/
@[simp]
theorem specializeClusterAlgebraToChart_algebraMap
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (u : UniversalCoefficientRing r) :
    specializeClusterAlgebraToChart s r hdeg S (algebraMap _ _ u) =
      algebraMap C (s.chartAlgebra S) (specialize s.state.polynomial hdeg u) := by
  let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
    (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
  apply s.laurentChartExpansion_injective S
  rw [laurentChartExpansion_specializeClusterAlgebraToChart, AlgHom.commutes]
  rw [← Subalgebra.inclusion_mk (s₀.clusterAlgebra_le_chartAlgebra_of_commRing S)
    _ (algebraMap _ (s₀.clusterAlgebra S) u).property, AlgHom.commutes, AlgHom.commutes]
  exact RingHom.congr_fun (AddMonoidAlgebra.mapRingHom_comp_algebraMap
    (M := I →₀ ℤ) (specialize s.state.polynomial hdeg)) u

/-- For a classical scalar-coefficient seed admitting all finite mutation words, coefficient
specialization defines a ring homomorphism into `s.clusterAlgebra S`. Surjectivity after base
change is `baseChangeSpecializeClusterAlgebra_surjective`. -/
noncomputable def specializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →+* s.clusterAlgebra S :=
  specializeToSubalgebra s r hdeg S (s.clusterAlgebra S) <|
    clusterAlgebra_le_specializationPullback s r hdeg S (s.clusterAlgebra S)
      (fun w _ _ k ↦ by
        obtain ⟨t, ht⟩ := hwords w
        rw [ht.laurentChart_mapRingHom_laurentCoord r hdeg (row k)]
        exact Seed.mutable_coordinate_mem_clusterAlgebra ht.reachable S k)
      (fun j ↦ s.frozen_coordinate_mem_clusterAlgebra S j)
      (fun j hj ↦ s.inv_frozen_mem_clusterAlgebra S hj)

/-- Evaluating `specializeClusterAlgebra` in `B` agrees with `specializeClusterAlgebraToChart`. -/
@[simp]
theorem val_specializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    ((specializeClusterAlgebra s r hdeg hwords S x : s.clusterAlgebra S) : B) =
      ((specializeClusterAlgebraToChart s r hdeg S x : s.chartAlgebra S) : B) := by
  simp only [specializeClusterAlgebra, specializeClusterAlgebraToChart, val_specializeToSubalgebra]

/-- `specializeClusterAlgebra` sends scalars through `specialize`. -/
@[simp]
theorem specializeClusterAlgebra_algebraMap
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) (u : UniversalCoefficientRing r) :
    specializeClusterAlgebra s r hdeg hwords S (algebraMap _ _ u) =
      algebraMap C (s.clusterAlgebra S) (specialize s.state.polynomial hdeg u) := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebra]
  exact congrArg Subtype.val (specializeClusterAlgebraToChart_algebraMap s r hdeg S u)

/-- `specializeClusterAlgebra` maps each universal reached coordinate along `w` to the
corresponding reached coordinate along `w` in `s.clusterAlgebra S`. -/
theorem specializeClusterAlgebra_coordinate
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) {w : List K}
    {t₀ : Seed (CoefficientSystem.trivial _) row 1 _}
    {t : Seed (CoefficientSystem.trivial C) row 1 B}
    (ht₀ : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    specializeClusterAlgebra s r hdeg hwords S
      ⟨(t₀.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
        Seed.coordinate_mem_clusterAlgebra ht₀.reachable S i⟩ =
      ⟨(t.chart.monomial (Finsupp.single i 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht.reachable S i⟩ := by
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  apply Subtype.ext
  rw [val_specializeClusterAlgebra, val_specializeClusterAlgebraToChart]
  rw [laurentChartExpansion_coordinate_of_isMutationWord s.state.exchange r hr hd ht₀ S i]
  exact ht.laurentChart_mapRingHom_laurentCoord r hdeg i

/-- `specializeClusterAlgebra` maps each inverted universal frozen coordinate to the
corresponding inverted frozen coordinate of `s`. -/
theorem specializeClusterAlgebra_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    specializeClusterAlgebra s r hdeg hwords S
      ⟨(((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chart.monomial
          (Finsupp.single j.val 1))⁻¹ : _),
        Seed.inv_frozen_mem_clusterAlgebra _ S hj⟩ =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩ := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebra, val_specializeClusterAlgebraToChart]
  exact specializeChart_inv_frozen s r hdeg S j.val _

/-- For a classical scalar-coefficient seed admitting every mutation word, `AlgHom.liftEquiv`
extends coefficient specialization across the tensor product with `C`. The resulting
`C`-algebra map is surjective onto `s.clusterAlgebra S`. -/
noncomputable def baseChangeSpecializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    C ⊗[UniversalCoefficientRing r]
      (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →ₐ[C] s.clusterAlgebra S :=
  letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  letI : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.compHom (s.clusterAlgebra S) (algebraMap (UniversalCoefficientRing r) C)
  haveI : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  AlgHom.liftEquiv (UniversalCoefficientRing r) C _ (s.clusterAlgebra S)
    { toRingHom := specializeClusterAlgebra s r hdeg hwords S
      commutes' := fun u ↦
        (specializeClusterAlgebra_algebraMap s r hdeg hwords S u).trans
          (by rw [Algebra.compHom_algebraMap_apply, RingHom.algebraMap_toAlgebra]) }

/-- Evaluating `baseChangeSpecializeClusterAlgebra` on a pure tensor scales the specialized
element. -/
@[simp]
theorem baseChangeSpecializeClusterAlgebra_tmul
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (c : C)
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S (c ⊗ₜ x) =
      c • specializeClusterAlgebra s r hdeg hwords S x := by
  let : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  let : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.compHom (s.clusterAlgebra S) (algebraMap (UniversalCoefficientRing r) C)
  have : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_algebraMap_eq' rfl
  rw [baseChangeSpecializeClusterAlgebra, AlgHom.liftEquiv_tmul]
  rfl

/-- Coefficientwise specialization of the universal Laurent expansion after extending
scalars to `C`. -/
noncomputable def baseChangeSpecializeClusterAlgebraExpansion
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    C ⊗[UniversalCoefficientRing r]
      (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S →ₐ[C] LaurentRing C I :=
  letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
    (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
  AlgHom.liftEquiv (UniversalCoefficientRing r) C _ (LaurentRing C I)
    ((AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (Algebra.ofId (UniversalCoefficientRing r) C)).comp
      ((s₀.laurentChartExpansion S).comp
        (Subalgebra.inclusion (s₀.clusterAlgebra_le_chartAlgebra_of_commRing S))))

/-- On a pure tensor, the expanded base-change map specializes the universal Laurent
coefficients and multiplies them by the scalar in the left factor. -/
@[simp]
theorem baseChangeSpecializeClusterAlgebraExpansion_tmul
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (c : C)
    (x : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).clusterAlgebra S) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    let s₀ := seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)
    baseChangeSpecializeClusterAlgebraExpansion s r hdeg S (c ⊗ₜ x) =
      c • AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        (s₀.laurentChartExpansion S
          (Subalgebra.inclusion (s₀.clusterAlgebra_le_chartAlgebra_of_commRing S) x)) := by
  let : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  rw [baseChangeSpecializeClusterAlgebraExpansion, AlgHom.liftEquiv_tmul]
  simp only [AlgHom.comp_apply]
  exact congrArg (c • ·) (RingHom.congr_fun (toRingHom_mapAlgHom_specialize s r hdeg) _)

/-- For a target admitting all mutation words, the coefficientwise Laurent lift agrees
with expanding the cluster-valued specialization in the initial chart. -/
theorem baseChangeSpecializeClusterAlgebraExpansion_eq_comp
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    baseChangeSpecializeClusterAlgebraExpansion s r hdeg S =
      ((s.laurentChartExpansion S).comp
        (Subalgebra.inclusion (s.clusterAlgebra_le_chartAlgebra_of_commRing S))).comp
          (baseChangeSpecializeClusterAlgebra s r hdeg hwords S) := by
  let : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  apply Algebra.TensorProduct.ext'
  intro c x
  rw [baseChangeSpecializeClusterAlgebraExpansion_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
    baseChangeSpecializeClusterAlgebra_tmul, map_smul, map_smul]
  congr 1
  have heq : Subalgebra.inclusion (s.clusterAlgebra_le_chartAlgebra_of_commRing S)
      (specializeClusterAlgebra s r hdeg hwords S x) =
        specializeClusterAlgebraToChart s r hdeg S x :=
    Subtype.ext (val_specializeClusterAlgebra s r hdeg hwords S x)
  rw [heq, laurentChartExpansion_specializeClusterAlgebraToChart, Subalgebra.inclusion_mk]

/-- `baseChangeSpecializeClusterAlgebra` sends `1 ⊗ₜ x` for each universal reached coordinate along
`w` to the corresponding reached coordinate of `s`. -/
theorem baseChangeSpecializeClusterAlgebra_one_tmul_coordinate
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    {w : List K}
    {t₀ : Seed (CoefficientSystem.trivial _) row 1 _}
    {t : Seed (CoefficientSystem.trivial C) row 1 B}
    (ht₀ : (seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
      (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S
      (1 ⊗ₜ ⟨(t₀.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
        Seed.coordinate_mem_clusterAlgebra ht₀.reachable S i⟩) =
      ⟨(t.chart.monomial (Finsupp.single i 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht.reachable S i⟩ := by
  rw [baseChangeSpecializeClusterAlgebra_tmul, one_smul]
  exact specializeClusterAlgebra_coordinate s r hdeg hwords S ht₀ ht i

/-- `baseChangeSpecializeClusterAlgebra` sends `1 ⊗ₜ x` for each inverted universal frozen
coordinate to the corresponding inverted frozen coordinate of `s`. -/
theorem baseChangeSpecializeClusterAlgebra_one_tmul_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S
      (1 ⊗ₜ ⟨(((seed s.state.exchange r (fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos)
        (fun i k ↦ hdeg k ▸ s.state.degree_dvd i k)).chart.monomial
          (Finsupp.single j.val 1))⁻¹ : _),
        Seed.inv_frozen_mem_clusterAlgebra _ S hj⟩) =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩ := by
  rw [baseChangeSpecializeClusterAlgebra_tmul, one_smul]
  exact specializeClusterAlgebra_inv_frozen s r hdeg hwords S hj

/-- The base-change specialization homomorphism from the universal polynomial cluster algebra is
surjective onto `s.clusterAlgebra S`. -/
theorem baseChangeSpecializeClusterAlgebra_surjective
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
    Function.Surjective (baseChangeSpecializeClusterAlgebra s r hdeg hwords S) := by
  let : Algebra (UniversalCoefficientRing r) C := (specialize s.state.polynomial hdeg).toAlgebra
  let hr : ∀ k, 0 < r k := fun k ↦ hdeg k ▸ (s.state.polynomial k).degree_pos
  let hd : ∀ i k, (r k : ℤ) ∣ s.state.exchange.matrix i k :=
    fun i k ↦ hdeg k ▸ s.state.degree_dvd i k
  let s₀ := seed s.state.exchange r hr hd
  let Φ := baseChangeSpecializeClusterAlgebra s r hdeg hwords S
  have hle : s.clusterAlgebra S ≤ Φ.range.map (Subalgebra.val (s.clusterAlgebra S)) := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
      let t₀ := (Seed.isTotal_admissible.mutationWord
        ⟨s₀, admissible_seed s.state.exchange hr hd⟩ w).val
      have ht₀ : s₀.IsMutationWord w t₀ :=
        Seed.isTotal_admissible.isMutationWord_mutationWord
          ⟨s₀, admissible_seed s.state.exchange hr hd⟩ w
      refine ⟨⟨(t.chart.monomial (Finsupp.single (row k) 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht S (row k)⟩,
        ⟨1 ⊗ₜ _, baseChangeSpecializeClusterAlgebra_one_tmul_coordinate
          s r hdeg hwords S ht₀ hw (row k)⟩, rfl⟩
    · have ht₀ : s₀.IsMutationWord [] s₀ := Seed.isMutationWord_nil_iff.mpr rfl
      have ht : s.IsMutationWord [] s := Seed.isMutationWord_nil_iff.mpr rfl
      refine ⟨⟨(s.chart.monomial (Finsupp.single j.val 1) : B),
        s.frozen_coordinate_mem_clusterAlgebra S j⟩,
        ⟨1 ⊗ₜ _, baseChangeSpecializeClusterAlgebra_one_tmul_coordinate
          s r hdeg hwords S ht₀ ht j.val⟩, rfl⟩
    · refine ⟨⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩,
        ⟨1 ⊗ₜ _, baseChangeSpecializeClusterAlgebra_one_tmul_inv_frozen
          s r hdeg hwords S hj⟩, rfl⟩
  intro ⟨y, hy⟩
  obtain ⟨z, ⟨a, rfl⟩, hza⟩ := hle hy
  exact ⟨a, Subtype.ext hza⟩

end BaseChange

end TauCeti.UniversalCoefficientRing
