/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.Seed.Laurent.Classical

/-!
# Universal specialization of classical polynomial cluster algebras

Coefficientwise specialization sends the universal cluster algebra into the initial chart of a
classical scalar-coefficient seed. When the target admits all finite mutation words, the map lands
in its cluster algebra and extends to a surjective algebra homomorphism after base change.

## References

* S. Fomin and A. Zelevinsky, [*Cluster algebras IV:
  Coefficients*](https://arxiv.org/abs/math/0602259), §2, for specialization of universal
  expressions in exchange coefficients.
* L. Chekhov and M. Shapiro, [*Teichmüller spaces of Riemann surfaces with orbifold points of
  arbitrary order and cluster variables*](https://arxiv.org/abs/1111.3963), §2, and
  T. Nakanishi, [*Structure of seeds in generalized cluster
  algebras*](https://arxiv.org/abs/1409.5967), §2, for polynomial exchange patterns.
* Mathlib's `AlgHom.liftEquiv` for the extension of specialization to the tensor product.
* The restriction to the cluster algebra uses the shared generator criterion
  `Seed.clusterAlgebra_ringHom_mem_of_generators`. The chart pullback, restriction, and
  surjectivity arguments follow `Seed.specializeOneChart_mem_clusterAlgebra` and
  `Seed.specializeOneClusterAlgebra_surjective` in
  `TauCeti.Algebra.Cluster.Seed.Specialization.Quantum`.
-/

public section

noncomputable section

namespace TauCeti.UniversalCoefficientRing

open LaurentRing

section BaseChange

open scoped TensorProduct

variable {C I K B : Type*} [CommRing C] [Fintype I] [DecidableEq I] [DecidableEq K]
  [Semiring B] [Algebra C B] {row : K ↪ I}

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
private theorem toRingHom_mapAlgHom_specialize
    (p : K → ExchangePolynomial C) {r : K → ℕ} (hdeg : ∀ k, (p k).degree = r k) :
    letI := specializationAlgebra p hdeg
    (AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (Algebra.ofId (UniversalCoefficientRing r) C)).toRingHom =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize p hdeg) := by
  let := specializationAlgebra p hdeg
  exact (AddMonoidAlgebra.toRingHom_mapAlgHom _ _).trans <|
    congrArg (AddMonoidAlgebra.mapRingHom (I →₀ ℤ))
      ((Algebra.toRingHom_ofId C).trans (RingHom.algebraMap_toAlgebra (specialize p hdeg)))

private noncomputable def specializeChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra s.state.polynomial hdeg
    letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
    (seedOf s.state r hdeg).chartAlgebra S →ₐ[UniversalCoefficientRing r] B :=
  letI := specializationAlgebra s.state.polynomial hdeg
  letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
  haveI : IsScalarTower (UniversalCoefficientRing r) C B :=
    IsScalarTower.of_compHom (UniversalCoefficientRing r) C B
  ((s.laurentChart.restrictScalars (UniversalCoefficientRing r)).comp
    (AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (Algebra.ofId (UniversalCoefficientRing r) C))).comp
      ((seedOf s.state r hdeg).laurentChartExpansion S)

omit [DecidableEq K] in
private theorem specializeChart_apply
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seedOf s.state r hdeg).chartAlgebra S) :
    specializeChart s r hdeg S x =
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seedOf s.state r hdeg).laurentChartExpansion S x)) := by
  simp only [specializeChart, AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  exact congrArg s.laurentChart (RingHom.congr_fun
    (toRingHom_mapAlgHom_specialize s.state.polynomial hdeg)
    ((seedOf s.state r hdeg).laurentChartExpansion S x))

omit [DecidableEq K] in
private theorem specializeChart_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (j : I)
    (hj : (↑((seedOf s.state r hdeg).chart.monomial (Finsupp.single j 1))⁻¹ :
        FractionRing (LaurentRing (UniversalCoefficientRing r) I)) ∈
        (seedOf s.state r hdeg).chartAlgebra S) :
    specializeChart s r hdeg S ⟨_, hj⟩ =
      (((s.chart.monomial (Finsupp.single j 1))⁻¹ : Bˣ) : B) := by
  rw [specializeChart_apply, Seed.laurentChartExpansion_inv_coordinate,
    val_inv_unitX, AddMonoidAlgebra.mapRingHom_single, map_one, ← val_inv_unitX,
    s.laurentChart_inv_unitX]

private noncomputable def specializeClusterAlgebraAmbient
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra s.state.polynomial hdeg
    letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
    (seedOf s.state r hdeg).clusterAlgebra S →ₐ[UniversalCoefficientRing r] B :=
  letI := specializationAlgebra s.state.polynomial hdeg
  letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
  (specializeChart s r hdeg S).comp
    (Subalgebra.inclusion ((seedOf s.state r hdeg).clusterAlgebra_le_chartAlgebra_of_commRing S))

private theorem specializeClusterAlgebraAmbient_apply
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seedOf s.state r hdeg).clusterAlgebra S) :
    specializeClusterAlgebraAmbient s r hdeg S x =
      specializeChart s r hdeg S
        (Subalgebra.inclusion
          ((seedOf s.state r hdeg).clusterAlgebra_le_chartAlgebra_of_commRing S) x) := by
  simp only [specializeClusterAlgebraAmbient, AlgHom.comp_apply]

/-- The ambient value of a codomain restriction of `specializeClusterAlgebraAmbient` to a
`C`-subalgebra of `B`. Both cluster-algebra-valued specializations are such restrictions. -/
private theorem val_codRestrict_specializeClusterAlgebraAmbient
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (A : Subalgebra C B) :
    letI := specializationAlgebra s.state.polynomial hdeg
    letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
    haveI : IsScalarTower (UniversalCoefficientRing r) C B :=
      IsScalarTower.of_compHom (UniversalCoefficientRing r) C B
    ∀ (hA : ∀ x, specializeClusterAlgebraAmbient s r hdeg S x ∈
        A.restrictScalars (UniversalCoefficientRing r))
      (x : (seedOf s.state r hdeg).clusterAlgebra S),
      ((specializeClusterAlgebraAmbient s r hdeg S).codRestrict _ hA x : B) =
        specializeChart s r hdeg S
          (Subalgebra.inclusion
            ((seedOf s.state r hdeg).clusterAlgebra_le_chartAlgebra_of_commRing S) x) := by
  let := specializationAlgebra s.state.polynomial hdeg
  let : Algebra (UniversalCoefficientRing r) B :=
    Algebra.restrictScalars (UniversalCoefficientRing r) C B
  have : IsScalarTower (UniversalCoefficientRing r) C B :=
    IsScalarTower.of_compHom (UniversalCoefficientRing r) C B
  intro hA x
  exact (AlgHom.coe_codRestrict _ _ hA x).trans (specializeClusterAlgebraAmbient_apply s r hdeg S x)

/-- The universal polynomial cluster algebra specializes into the initial chart of a classical
scalar-coefficient seed with the same matrix and degrees over a commutative ring. -/
noncomputable def specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra s.state.polynomial hdeg
    letI := Algebra.restrictScalars (UniversalCoefficientRing r) C (s.chartAlgebra S)
    (seedOf s.state r hdeg).clusterAlgebra S →ₐ[UniversalCoefficientRing r] s.chartAlgebra S :=
  letI := specializationAlgebra s.state.polynomial hdeg
  letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
  haveI : IsScalarTower (UniversalCoefficientRing r) C B :=
    IsScalarTower.of_compHom (UniversalCoefficientRing r) C B
  (specializeClusterAlgebraAmbient s r hdeg S).codRestrict
    ((s.chartAlgebra S).restrictScalars (UniversalCoefficientRing r)) fun x ↦ by
      rw [Subalgebra.mem_restrictScalars, specializeClusterAlgebraAmbient_apply,
        specializeChart_apply, s.laurentChart_mem_chartAlgebra_iff]
      exact mapRingHom_mem_partiallyLaurent _
        ((seedOf s.state r hdeg).laurentChartExpansion_mem_partiallyLaurent S _)

private theorem val_specializeClusterAlgebraToChart_eq_specializeChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (x : (seedOf s.state r hdeg).clusterAlgebra S) :
    (specializeClusterAlgebraToChart s r hdeg S x : B) =
      specializeChart s r hdeg S
        (Subalgebra.inclusion
          ((seedOf s.state r hdeg).clusterAlgebra_le_chartAlgebra_of_commRing S) x) :=
  val_codRestrict_specializeClusterAlgebraAmbient s r hdeg S (s.chartAlgebra S) _ x

/-- The ambient value of `specializeClusterAlgebraToChart` is obtained by expanding in the
universal chart, specializing the Laurent coefficients, and evaluating in the target seed's
initial chart. -/
@[simp]
theorem val_specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seedOf s.state r hdeg).clusterAlgebra S) :
    ((specializeClusterAlgebraToChart s r hdeg S x : s.chartAlgebra S) : B) =
      s.laurentChart (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seedOf s.state r hdeg).laurentChartExpansion S
          ⟨x.val, (seedOf s.state r hdeg).clusterAlgebra_le_chartAlgebra_of_commRing S
            x.property⟩)) := by
  obtain ⟨x, hx⟩ := x
  rw [val_specializeClusterAlgebraToChart_eq_specializeChart, specializeChart_apply,
    Subalgebra.inclusion_mk]

/-- Taking the Laurent chart expansion of a specialized element equals applying the coefficientwise
specialization homomorphism to its universal Laurent chart expansion. -/
@[simp]
theorem laurentChartExpansion_specializeClusterAlgebraToChart
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seedOf s.state r hdeg).clusterAlgebra S) :
    s.laurentChartExpansion S (specializeClusterAlgebraToChart s r hdeg S x) =
      AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize s.state.polynomial hdeg)
        ((seedOf s.state r hdeg).laurentChartExpansion S
          ⟨x.val, (seedOf s.state r hdeg).clusterAlgebra_le_chartAlgebra_of_commRing S
            x.property⟩) := by
  apply s.laurentChart_injective
  rw [s.laurentChart_laurentChartExpansion, val_specializeClusterAlgebraToChart]

/-- `specializeClusterAlgebraToChart` specializes scalars along `specialize`. -/
theorem specializeClusterAlgebraToChart_algebraMap
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (u : UniversalCoefficientRing r) :
    specializeClusterAlgebraToChart s r hdeg S (algebraMap _ _ u) =
      algebraMap C (s.chartAlgebra S) (specialize s.state.polynomial hdeg u) := by
  let := specializationAlgebra s.state.polynomial hdeg
  let : Algebra (UniversalCoefficientRing r) (s.chartAlgebra S) :=
    Algebra.restrictScalars (UniversalCoefficientRing r) C (s.chartAlgebra S)
  simpa only [Algebra.compHom_algebraMap_apply, RingHom.algebraMap_toAlgebra] using
    (specializeClusterAlgebraToChart s r hdeg S).commutes u

/-- `specializeClusterAlgebraToChart` maps each universal reached coordinate along `w` to the
corresponding reached coordinate along `w` in `s.chartAlgebra S`. -/
theorem specializeClusterAlgebraToChart_coordinate
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) {w : List K}
    {t₀ : Seed (CoefficientSystem.trivial _) row 1 _}
    {t : Seed (CoefficientSystem.trivial C) row 1 B}
    (ht₀ : (seedOf s.state r hdeg).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    specializeClusterAlgebraToChart s r hdeg S
      ⟨(t₀.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
        Seed.coordinate_mem_clusterAlgebra ht₀.reachable S i⟩ =
      ⟨(t.chart.monomial (Finsupp.single i 1) : B),
        ht.reachable.coordinate_mem_chartAlgebra_of_commRing S i⟩ := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebraToChart]
  rw [laurentChartExpansion_coordinate_of_isMutationWord s.state.exchange r _ _ ht₀ S i]
  exact ht.laurentChart_mapRingHom_laurentCoordOf r hdeg i

/-- `specializeClusterAlgebraToChart` maps each inverted universal frozen coordinate to the
corresponding inverted frozen coordinate of `s`. -/
theorem specializeClusterAlgebraToChart_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    specializeClusterAlgebraToChart s r hdeg S
      ⟨(((seedOf s.state r hdeg).chart.monomial
          (Finsupp.single j.val 1))⁻¹ : _),
        Seed.inv_frozen_mem_clusterAlgebra _ S hj⟩ =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_chartAlgebra S j hj⟩ := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebraToChart_eq_specializeChart]
  exact specializeChart_inv_frozen s r hdeg S j.val _

/-- For a classical scalar-coefficient seed admitting all finite mutation words, coefficient
specialization defines an algebra homomorphism into `s.clusterAlgebra S` over the universal
coefficient ring. Surjectivity after base change is
`baseChangeSpecializeClusterAlgebra_surjective`. -/
noncomputable def specializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra s.state.polynomial hdeg
    letI := Algebra.restrictScalars (UniversalCoefficientRing r) C (s.clusterAlgebra S)
    (seedOf s.state r hdeg).clusterAlgebra S →ₐ[UniversalCoefficientRing r] s.clusterAlgebra S :=
  letI := specializationAlgebra s.state.polynomial hdeg
  letI := Algebra.restrictScalars (UniversalCoefficientRing r) C B
  haveI : IsScalarTower (UniversalCoefficientRing r) C B :=
    IsScalarTower.of_compHom (UniversalCoefficientRing r) C B
  let s₀ := seedOf s.state r hdeg
  let f := specializeClusterAlgebraAmbient s r hdeg S
  f.codRestrict ((s.clusterAlgebra S).restrictScalars (UniversalCoefficientRing r)) fun x ↦ by
    rw [Subalgebra.mem_restrictScalars]
    refine s₀.clusterAlgebra_ringHom_mem_of_generators S f.toRingHom
      (s.clusterAlgebra S).toSubsemiring (fun a ↦ ?_) (fun t' ht' k ↦ ?_)
      (fun j ↦ ?_) (fun j hj ↦ ?_) x
    · simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
        Algebra.compHom_algebraMap_apply, RingHom.algebraMap_toAlgebra,
        Subalgebra.mem_toSubsemiring] using
        (s.clusterAlgebra S).algebraMap_mem (specialize s.state.polynomial hdeg a)
    · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht'
      obtain ⟨t, ht⟩ := hwords w
      simp only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Subalgebra.mem_toSubsemiring]
      rw [specializeClusterAlgebraAmbient_apply,
        ← val_specializeClusterAlgebraToChart_eq_specializeChart,
        specializeClusterAlgebraToChart_coordinate s r hdeg S hw ht (row k)]
      exact Seed.mutable_coordinate_mem_clusterAlgebra ht.reachable S k
    · simp only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Subalgebra.mem_toSubsemiring]
      rw [specializeClusterAlgebraAmbient_apply,
        ← val_specializeClusterAlgebraToChart_eq_specializeChart,
        specializeClusterAlgebraToChart_coordinate s r hdeg S (Seed.isMutationWord_nil_iff.mpr rfl)
          (Seed.isMutationWord_nil_iff.mpr rfl) j]
      exact s.frozen_coordinate_mem_clusterAlgebra S j
    · simp only [f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Subalgebra.mem_toSubsemiring]
      rw [specializeClusterAlgebraAmbient_apply,
        ← val_specializeClusterAlgebraToChart_eq_specializeChart,
        specializeClusterAlgebraToChart_inv_frozen s r hdeg S hj]
      exact s.inv_frozen_mem_clusterAlgebra S hj

/-- Evaluating `specializeClusterAlgebra` in `B` agrees with `specializeClusterAlgebraToChart`. -/
@[simp]
theorem val_specializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (x : (seedOf s.state r hdeg).clusterAlgebra S) :
    ((specializeClusterAlgebra s r hdeg hwords S x : s.clusterAlgebra S) : B) =
      ((specializeClusterAlgebraToChart s r hdeg S x : s.chartAlgebra S) : B) := by
  rw [val_specializeClusterAlgebraToChart_eq_specializeChart]
  exact val_codRestrict_specializeClusterAlgebraAmbient s r hdeg S (s.clusterAlgebra S) _ x

/-- `specializeClusterAlgebra` sends scalars through `specialize`. -/
theorem specializeClusterAlgebra_algebraMap
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) (u : UniversalCoefficientRing r) :
    specializeClusterAlgebra s r hdeg hwords S (algebraMap _ _ u) =
      algebraMap C (s.clusterAlgebra S) (specialize s.state.polynomial hdeg u) := by
  let := specializationAlgebra s.state.polynomial hdeg
  let : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.restrictScalars (UniversalCoefficientRing r) C (s.clusterAlgebra S)
  simpa only [Algebra.compHom_algebraMap_apply, RingHom.algebraMap_toAlgebra] using
    (specializeClusterAlgebra s r hdeg hwords S).commutes u

/-- `specializeClusterAlgebra` maps each universal reached coordinate along `w` to the
corresponding reached coordinate along `w` in `s.clusterAlgebra S`. -/
theorem specializeClusterAlgebra_coordinate
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) {w : List K}
    {t₀ : Seed (CoefficientSystem.trivial _) row 1 _}
    {t : Seed (CoefficientSystem.trivial C) row 1 B}
    (ht₀ : (seedOf s.state r hdeg).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    specializeClusterAlgebra s r hdeg hwords S
      ⟨(t₀.chart.monomial (Finsupp.single i 1) :
          FractionRing (LaurentRing (UniversalCoefficientRing r) I)),
        Seed.coordinate_mem_clusterAlgebra ht₀.reachable S i⟩ =
      ⟨(t.chart.monomial (Finsupp.single i 1) : B),
        Seed.coordinate_mem_clusterAlgebra ht.reachable S i⟩ := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebra]
  exact congrArg Subtype.val (specializeClusterAlgebraToChart_coordinate s r hdeg S ht₀ ht i)

/-- `specializeClusterAlgebra` maps each inverted universal frozen coordinate to the
corresponding inverted frozen coordinate of `s`. -/
theorem specializeClusterAlgebra_inv_frozen
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) {j : {i : I // i ∉ Set.range row}} (hj : j ∈ S) :
    specializeClusterAlgebra s r hdeg hwords S
      ⟨(((seedOf s.state r hdeg).chart.monomial
          (Finsupp.single j.val 1))⁻¹ : _),
        Seed.inv_frozen_mem_clusterAlgebra _ S hj⟩ =
      ⟨(((s.chart.monomial (Finsupp.single j.val 1))⁻¹ : Bˣ) : B),
        s.inv_frozen_mem_clusterAlgebra S hj⟩ := by
  apply Subtype.ext
  rw [val_specializeClusterAlgebra]
  exact congrArg Subtype.val (specializeClusterAlgebraToChart_inv_frozen s r hdeg S hj)

/-- For a classical scalar-coefficient seed admitting every mutation word, this surjective
`C`-algebra map sends `c ⊗ₜ x` to `c` times the coefficient specialization of `x` in
`s.clusterAlgebra S`. -/
noncomputable def baseChangeSpecializeClusterAlgebra
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra s.state.polynomial hdeg
    C ⊗[UniversalCoefficientRing r]
      (seedOf s.state r hdeg).clusterAlgebra S →ₐ[C] s.clusterAlgebra S :=
  letI := specializationAlgebra s.state.polynomial hdeg
  letI : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.restrictScalars (UniversalCoefficientRing r) C (s.clusterAlgebra S)
  haveI : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_compHom (UniversalCoefficientRing r) C (s.clusterAlgebra S)
  AlgHom.liftEquiv (UniversalCoefficientRing r) C _ (s.clusterAlgebra S)
    (specializeClusterAlgebra s r hdeg hwords S)

/-- Evaluating `baseChangeSpecializeClusterAlgebra` on a pure tensor scales the specialized
element. -/
@[simp]
theorem baseChangeSpecializeClusterAlgebra_tmul
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row})
    (c : C)
    (x : (seedOf s.state r hdeg).clusterAlgebra S) :
    letI := specializationAlgebra s.state.polynomial hdeg
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S (c ⊗ₜ x) =
      c • specializeClusterAlgebra s r hdeg hwords S x := by
  let := specializationAlgebra s.state.polynomial hdeg
  let : Algebra (UniversalCoefficientRing r) (s.clusterAlgebra S) :=
    Algebra.restrictScalars (UniversalCoefficientRing r) C (s.clusterAlgebra S)
  have : IsScalarTower (UniversalCoefficientRing r) C (s.clusterAlgebra S) :=
    IsScalarTower.of_compHom (UniversalCoefficientRing r) C (s.clusterAlgebra S)
  rw [baseChangeSpecializeClusterAlgebra, AlgHom.liftEquiv_tmul]

/-- Coefficientwise specialization of the universal Laurent expansion after extending
scalars to `C`. -/
noncomputable def baseChangeSpecializeClusterAlgebraExpansion
    (d : ExchangeData C row) (r : K → ℕ)
    (hdeg : ∀ k, (d.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra d.polynomial hdeg
    C ⊗[UniversalCoefficientRing r]
      (seedOf d r hdeg).clusterAlgebra S →ₐ[C] LaurentRing C I :=
  letI := specializationAlgebra d.polynomial hdeg
  let s₀ := seedOf d r hdeg
  AlgHom.liftEquiv (UniversalCoefficientRing r) C _ (LaurentRing C I)
    ((AddMonoidAlgebra.mapAlgHom (I →₀ ℤ) (Algebra.ofId (UniversalCoefficientRing r) C)).comp
      ((s₀.laurentChartExpansion S).comp
        (Subalgebra.inclusion (s₀.clusterAlgebra_le_chartAlgebra_of_commRing S))))

/-- On a pure tensor, the expanded base-change map specializes the universal Laurent
coefficients and multiplies them by the scalar in the left factor. -/
@[simp]
theorem baseChangeSpecializeClusterAlgebraExpansion_tmul
    (d : ExchangeData C row) (r : K → ℕ)
    (hdeg : ∀ k, (d.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) (c : C)
    (x : (seedOf d r hdeg).clusterAlgebra S) :
    letI := specializationAlgebra d.polynomial hdeg
    let s₀ := seedOf d r hdeg
    baseChangeSpecializeClusterAlgebraExpansion d r hdeg S (c ⊗ₜ x) =
      c • AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (specialize d.polynomial hdeg)
        (s₀.laurentChartExpansion S
          (Subalgebra.inclusion (s₀.clusterAlgebra_le_chartAlgebra_of_commRing S) x)) := by
  let := specializationAlgebra d.polynomial hdeg
  rw [baseChangeSpecializeClusterAlgebraExpansion, AlgHom.liftEquiv_tmul]
  simp only [AlgHom.comp_apply]
  exact congrArg (c • ·) (RingHom.congr_fun (toRingHom_mapAlgHom_specialize d.polynomial hdeg) _)

/-- Every expanded tensor has nonnegative exponents outside the mutable coordinates and the
selected frozen coordinates. -/
theorem baseChangeSpecializeClusterAlgebraExpansion_mem_partiallyLaurent
    (d : ExchangeData C row) (r : K → ℕ)
    (hdeg : ∀ k, (d.polynomial k).degree = r k)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra d.polynomial hdeg
    ∀ x : C ⊗[UniversalCoefficientRing r] (seedOf d r hdeg).clusterAlgebra S,
      baseChangeSpecializeClusterAlgebraExpansion d r hdeg S x ∈
        partiallyLaurent C (Set.range row ∪ Subtype.val '' S) := by
  let := specializationAlgebra d.polynomial hdeg
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [baseChangeSpecializeClusterAlgebraExpansion_tmul]
    exact Subalgebra.smul_mem _ (mapRingHom_mem_partiallyLaurent _
      ((seedOf d r hdeg).laurentChartExpansion_mem_partiallyLaurent S _)) _
  | add x y hx hy =>
    rw [← AlgHom.coe_toLinearMap (baseChangeSpecializeClusterAlgebraExpansion d r hdeg S),
      LinearMap.map_add, AlgHom.coe_toLinearMap]
    exact Subalgebra.add_mem _ hx hy

/-- For a target admitting all mutation words, the coefficientwise Laurent lift agrees
with expanding the cluster-valued specialization in the initial chart. -/
theorem baseChangeSpecializeClusterAlgebraExpansion_eq_comp
    (s : Seed (CoefficientSystem.trivial C) row 1 B) (r : K → ℕ)
    (hdeg : ∀ k, (s.state.polynomial k).degree = r k)
    (hwords : ∀ w : List K, ∃ t, s.IsMutationWord w t)
    (S : Set {i : I // i ∉ Set.range row}) :
    letI := specializationAlgebra s.state.polynomial hdeg
    baseChangeSpecializeClusterAlgebraExpansion s.state r hdeg S =
      ((s.laurentChartExpansion S).comp
        (Subalgebra.inclusion (s.clusterAlgebra_le_chartAlgebra_of_commRing S))).comp
          (baseChangeSpecializeClusterAlgebra s r hdeg hwords S) := by
  let := specializationAlgebra s.state.polynomial hdeg
  apply Algebra.TensorProduct.ext_ring
  apply AlgHom.ext
  intro x
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, baseChangeSpecializeClusterAlgebraExpansion_tmul,
    baseChangeSpecializeClusterAlgebra_tmul, one_smul]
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
    (ht₀ : (seedOf s.state r hdeg).IsMutationWord w t₀)
    (ht : s.IsMutationWord w t) (i : I) :
    letI := specializationAlgebra s.state.polynomial hdeg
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
    letI := specializationAlgebra s.state.polynomial hdeg
    baseChangeSpecializeClusterAlgebra s r hdeg hwords S
      (1 ⊗ₜ ⟨(((seedOf s.state r hdeg).chart.monomial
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
    letI := specializationAlgebra s.state.polynomial hdeg
    Function.Surjective (baseChangeSpecializeClusterAlgebra s r hdeg hwords S) := by
  let := specializationAlgebra s.state.polynomial hdeg
  let s₀ := seedOf s.state r hdeg
  let Φ := baseChangeSpecializeClusterAlgebra s r hdeg hwords S
  have hle : s.clusterAlgebra S ≤ Φ.range.map (Subalgebra.val (s.clusterAlgebra S)) := by
    refine (s.clusterAlgebra_le_iff S _).mpr ⟨fun t ht k ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · obtain ⟨w, hw⟩ := Seed.reachable_iff_exists_isMutationWord.mp ht
      let t₀ := (Seed.isTotal_admissible.mutationWord
        ⟨s₀, admissible_seed s.state.exchange _ _⟩ w).val
      have ht₀ : s₀.IsMutationWord w t₀ :=
        Seed.isTotal_admissible.isMutationWord_mutationWord
          ⟨s₀, admissible_seed s.state.exchange _ _⟩ w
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
