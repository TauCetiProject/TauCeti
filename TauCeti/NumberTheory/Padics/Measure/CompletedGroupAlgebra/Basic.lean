/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.FiniteAlgebra
public import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.ContinuousMap.LocallyConstant

/-!
# Measures on a compact group in its completed group algebra

For a compact, locally compact group `Γ` with continuous multiplication (in particular, a compact
topological group) and a topological commutative ring `R`, every open normal subgroup `U` of `Γ`
gives a finite discrete quotient `Γ ⧸ U`, and pushing a measure forward along
`Γ → Γ ⧸ U` gives its finite algebra projection in the group algebra `R[Γ ⧸ U]`. These projections
are compatible under the quotient maps `Γ ⧸ U → Γ ⧸ V` for `U ≤ V`, so they assemble, through the
universal property of the inverse limit, into an `R`-algebra homomorphism
`toCompletedGroupAlgebra : D(Γ, R) →ₐ[R] R[[Γ]]` from the convolution algebra of measures to the
completed group algebra. It sends the Dirac measure at `γ` to the group element `γ`.

The coefficients of the projection of `toCompletedGroupAlgebra μ` at level `U` are the measures of
the cosets of `U`, so integrating a function that factors through `Γ ⧸ U` is a finite sum against
them. When `Γ` is profinite such cylinder functions are dense, and hence the comparison map is
injective over every Hausdorff coefficient ring. For normed coefficients it is continuous from
the weak topology on measures to the inverse-limit topology on the completed group algebra.

For `ℤ_p` coefficients the comparison is moreover a homeomorphism. Integration against a cylinder
function is a finite combination of coordinates in the completed group algebra, and every
integral measure is `1`-Lipschitz, so integration against an arbitrary test function is a uniform
limit of such combinations. The same argument applies after extending coefficients along a
bounded continuous ring homomorphism `ℤ_p → K`, so these integrals are continuous on `ℤ_p[[Γ]]`.
Hence the weak topology is the one induced by the comparison, and the integral measures on a
profinite group are weakly compact because `ℤ_p[[Γ]]` is compact.

## Main definitions

* `AbstractMeasure.toCompletedGroupAlgebra`: the `R`-algebra homomorphism
  `D(Γ, R) →ₐ[R] TauCeti.completedGroupAlgebra R Γ` whose projection to every level `R[Γ ⧸ U]` is
  the finite algebra projection along `Γ → Γ ⧸ U`.

## Main results

* `AbstractMeasure.toCompletedGroupAlgebra_dirac`: the Dirac measure at `γ` goes to `γ`.
* `AbstractMeasure.apply_eq_sum_coeff_proj_toCompletedGroupAlgebra`: integration of a function
  factoring through `Γ ⧸ U` is the finite sum of its values against the coefficients at level `U`.
* `AbstractMeasure.toCompletedGroupAlgebra_injective`: for profinite `Γ` and Hausdorff `R`, a
  measure is determined by its image in the completed group algebra.
* `AbstractMeasure.toCompletedGroupAlgebra_surjective`: every element of `ℤ_p[[Γ]]` is the image
  of a unique integral measure.
* `AbstractMeasure.completedGroupAlgebraEquiv`: the resulting `ℤ_p`-algebra equivalence between
  integral measures and the completed group algebra.
* `AbstractMeasure.continuous_toCompletedGroupAlgebra`: for normed `R`, the comparison map is
  continuous for the weak topology on measures.
* `AbstractMeasure.continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply`: for a
  bounded continuous ring homomorphism `j : ℤ_p → K`, integrating a fixed continuous `K`-valued
  function against the coefficient extension along `j` is continuous on `ℤ_p[[Γ]]`.
* `AbstractMeasure.isHomeomorph_toCompletedGroupAlgebra_weak`: for `ℤ_p` coefficients, the
  comparison is a homeomorphism from the weak topology to the inverse-limit topology.
* `AbstractMeasure.isTopologicalRing_integralMeasures_weak`: integral measures form a
  topological ring for convolution and the weak topology.
* `AbstractMeasure.compactSpace_integralMeasures_weak`: integral measures on a profinite group
  are compact for the weak topology.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, §3.3,
  Proposition 3.16 and Remark 3.18.
-/

public noncomputable section

open ContinuousMap TauCeti

namespace AbstractMeasure

variable {Γ R : Type*} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]

section ContinuousMul

variable [ContinuousMul Γ] [LocallyCompactSpace Γ]

section TopologicalRing

variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The finite algebra projections of a measure along the quotient maps `Γ → Γ ⧸ U` are
compatible: for `U ≤ V`, pushing the projection at `U` forward along `Γ ⧸ U → Γ ⧸ V` gives the
projection at `V`. -/
theorem mapDomain_finiteProjectionAlgHom_quotientMk {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V)
    (μ : D(Γ, R)) :
    MonoidAlgebra.mapDomain (QuotientGroup.mapOfLE hUV)
        ((QuotientTopGroup.mk U.toSubgroup).finiteProjectionAlgHom μ) =
      (QuotientTopGroup.mk V.toSubgroup).finiteProjectionAlgHom μ := by
  -- The quotient map at `V` is the quotient map at `U` followed by the transition map.
  have hq : (QuotientTopGroup.mk V.toSubgroup).toContinuousMap =
      (⟨QuotientGroup.mapOfLE hUV, continuous_of_discreteTopology⟩ :
        C(Γ ⧸ U.toSubgroup, Γ ⧸ V.toSubgroup)).comp
        (QuotientTopGroup.mk U.toSubgroup).toContinuousMap := by
    ext
    simp
  apply MonoidAlgebra.coeff_injective
  rw [MonoidAlgebra.coeff_mapDomain, ContinuousMonoidHom.finiteProjectionAlgHom_apply,
    ContinuousMonoidHom.finiteProjectionAlgHom_apply, MonoidAlgebra.coeff_ofCoeff,
    MonoidAlgebra.coeff_ofCoeff, hq, finiteProjection_comp]
  rfl

/-- **Measures in the completed group algebra.** The `R`-algebra homomorphism from measures on a
compact group `Γ` to its completed group algebra `R[[Γ]]` whose projection to every level
`R[Γ ⧸ U]` is the finite algebra projection along the quotient map `Γ → Γ ⧸ U`
(`proj_toCompletedGroupAlgebra`). -/
def toCompletedGroupAlgebra : D(Γ, R) →ₐ[R] completedGroupAlgebra R Γ :=
  completedGroupAlgebra.lift R Γ
    (fun U ↦ (QuotientTopGroup.mk U.toSubgroup).finiteProjectionAlgHom)
    fun _ _ hUV μ ↦ mapDomain_finiteProjectionAlgHom_quotientMk hUV μ

/-- The projection of `toCompletedGroupAlgebra μ` to the level `R[Γ ⧸ U]` is the finite algebra
projection of `μ` along the quotient map. -/
@[simp]
theorem proj_toCompletedGroupAlgebra (U : OpenNormalSubgroup Γ) (μ : D(Γ, R)) :
    completedGroupAlgebra.proj R Γ U (toCompletedGroupAlgebra μ) =
      (QuotientTopGroup.mk U.toSubgroup).finiteProjectionAlgHom μ :=
  completedGroupAlgebra.proj_lift ..

/-- The Dirac measure at `γ` goes to the group element `γ` of the completed group algebra. -/
@[simp]
theorem toCompletedGroupAlgebra_dirac (γ : Γ) :
    toCompletedGroupAlgebra (dirac R γ) = completedGroupAlgebra.of R Γ γ := by
  ext U
  simp

/-- Integrating a function that factors through `Γ ⧸ U` as `g` is the finite sum of the values
of `g` against the coefficients of the projection of `toCompletedGroupAlgebra μ` at level `U`,
which are the measures of the cosets of `U`. -/
theorem apply_eq_sum_coeff_proj_toCompletedGroupAlgebra {U : OpenNormalSubgroup Γ}
    [Fintype (Γ ⧸ U.toSubgroup)] (μ : D(Γ, R)) {F : C(Γ, R)} {g : Γ ⧸ U.toSubgroup → R}
    (hF : g ∘ (↑) = ⇑F) :
    μ F = ∑ a, g a * (completedGroupAlgebra.proj R Γ U (toCompletedGroupAlgebra μ)).coeff a := by
  have hF' : F = (equivFnOfDiscrete.symm g).comp
      (QuotientTopGroup.mk U.toSubgroup).toContinuousMap := by
    ext x
    simp [← hF]
  rw [hF', apply_comp_eq_sum_finiteProjection]
  simp

end TopologicalRing

section Normed

variable [NormedCommRing R]

/-- The comparison map is continuous from the weak topology on measures to the inverse-limit
topology on the completed group algebra: each coefficient of each projection is the measure of
a coset, which depends continuously on the measure. -/
theorem continuous_toCompletedGroupAlgebra :
    @Continuous _ _ (WeakTopology (X := Γ) (R := R) (E := R)) _
      (toCompletedGroupAlgebra : D(Γ, R) →ₐ[R] completedGroupAlgebra R Γ) := by
  let : TopologicalSpace D(Γ, R) := WeakTopology
  refine completedGroupAlgebra.continuous_iff.mpr fun U a ↦ ?_
  simp only [proj_toCompletedGroupAlgebra, ContinuousMonoidHom.finiteProjectionAlgHom_coeff]
  exact (continuous_apply a).comp (continuous_finiteProjection _)

end Normed

/-! The comparison on products of Dirac measures. -/

example [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (x y : Γ)
    (U : OpenNormalSubgroup Γ) :
    completedGroupAlgebra.proj R Γ U (toCompletedGroupAlgebra (dirac R x * dirac R y)) =
      MonoidAlgebra.single ((x * y : Γ) : Γ ⧸ U.toSubgroup) 1 := by
  simp [dirac_mul_dirac]

end ContinuousMul

section TopologicalGroup

variable [IsTopologicalGroup Γ]

section TopologicalRing

variable [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- **Injectivity of the comparison.** Over a Hausdorff coefficient ring, a measure on a
profinite group is determined by its image in the completed group algebra. -/
theorem toCompletedGroupAlgebra_injective [T2Space R] [TotallyDisconnectedSpace Γ] :
    Function.Injective (toCompletedGroupAlgebra : D(Γ, R) →ₐ[R] completedGroupAlgebra R Γ) := by
  intro μ ν h
  -- The two measures agree on the dense set of functions factoring through a finite quotient.
  have hEqOn : Set.EqOn μ ν {F : C(Γ, R) |
      ∃ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → R), g ∘ (↑) = F} := by
    rintro F ⟨U, g, hF⟩
    let _ := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
    rw [apply_eq_sum_coeff_proj_toCompletedGroupAlgebra μ hF,
      apply_eq_sum_coeff_proj_toCompletedGroupAlgebra ν hF, h]
  exact AbstractMeasure.ext fun F ↦ congrFun
    (Continuous.ext_on (dense_setOf_comp_quotientMk R) μ.continuous ν.continuous hEqOn) F

end TopologicalRing

section PadicInt

variable {p : ℕ} [Fact p.Prime] [TotallyDisconnectedSpace Γ]

private def completedCylinderSum (x : completedGroupAlgebra ℤ_[p] Γ)
    (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → ℤ_[p]) : ℤ_[p] :=
  (completedGroupAlgebra.proj ℤ_[p] Γ U x).coeff.sum fun a c ↦ g a * c

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
private theorem completedCylinderSum_mapOfLE (x : completedGroupAlgebra ℤ_[p] Γ)
    {U V : OpenNormalSubgroup Γ} (hUV : U ≤ V) (g : Γ ⧸ V.toSubgroup → ℤ_[p]) :
    completedCylinderSum x V g =
      completedCylinderSum x U (g ∘ QuotientGroup.mapOfLE hUV) := by
  classical
  rw [completedCylinderSum, completedCylinderSum,
    ← completedGroupAlgebra.mapDomain_mapOfLE_proj hUV x]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add])

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] in
private theorem completedCylinderSum_eq_of_comp_eq (x : completedGroupAlgebra ℤ_[p] Γ)
    (U V : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → ℤ_[p])
    (h : Γ ⧸ V.toSubgroup → ℤ_[p])
    (hgh : ∀ y : Γ, g y = h y) :
    completedCylinderSum x U g = completedCylinderSum x V h := by
  rw [completedCylinderSum_mapOfLE x inf_le_left g,
    completedCylinderSum_mapOfLE x inf_le_right h]
  congr 1
  funext a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
  simpa using hgh y

private noncomputable def completedLocallyConstantValue
    (x : completedGroupAlgebra ℤ_[p] Γ) (φ : LocallyConstant Γ ℤ_[p]) : ℤ_[p] :=
  let hφ := φ.isLocallyConstant.exists_comp_quotientMk_eq
  completedCylinderSum x hφ.choose hφ.choose_spec.choose

omit [TotallyDisconnectedSpace Γ] in
private theorem completedLocallyConstantValue_eq
    (x : completedGroupAlgebra ℤ_[p] Γ) (φ : LocallyConstant Γ ℤ_[p])
    (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → ℤ_[p])
    (hφ : ∀ y : Γ, g y = φ y) :
    completedLocallyConstantValue x φ = completedCylinderSum x U g := by
  apply completedCylinderSum_eq_of_comp_eq
  intro y
  exact (congrFun
    (φ.isLocallyConstant.exists_comp_quotientMk_eq.choose_spec.choose_spec) y).trans (hφ y).symm

private noncomputable def completedLocallyConstantIntegral
    (x : completedGroupAlgebra ℤ_[p] Γ) : LocallyConstant Γ ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p] where
  toFun := completedLocallyConstantValue x
  map_add' φ ψ := by
    let hφ := φ.isLocallyConstant.exists_comp_quotientMk_eq
    let hψ := ψ.isLocallyConstant.exists_comp_quotientMk_eq
    let U := hφ.choose ⊓ hψ.choose
    let gφ := hφ.choose_spec.choose ∘ QuotientGroup.mapOfLE (inf_le_left : U ≤ hφ.choose)
    let gψ := hψ.choose_spec.choose ∘ QuotientGroup.mapOfLE (inf_le_right : U ≤ hψ.choose)
    have hφU : ∀ y : Γ, gφ y = φ y := fun y ↦ by
      simpa [gφ, U] using congrFun hφ.choose_spec.choose_spec y
    have hψU : ∀ y : Γ, gψ y = ψ y := fun y ↦ by
      simpa [gψ, U] using congrFun hψ.choose_spec.choose_spec y
    have h_add_value : completedLocallyConstantValue x (φ + ψ) =
        completedCylinderSum x U (gφ + gψ) :=
      completedLocallyConstantValue_eq x _ U _ fun y ↦ by
        rw [Pi.add_apply, hφU, hψU]
        exact congrArg (fun f : C(Γ, ℤ_[p]) ↦ f y)
          (map_add (LocallyConstant.toContinuousMapLinearMap ℤ_[p]) φ ψ) |>.symm
    rw [h_add_value,
      completedLocallyConstantValue_eq x φ U gφ hφU,
      completedLocallyConstantValue_eq x ψ U gψ hψU]
    simp [completedCylinderSum, add_mul]
  map_smul' c φ := by
    let hφ := φ.isLocallyConstant.exists_comp_quotientMk_eq
    let U := hφ.choose
    let g := hφ.choose_spec.choose
    have hφU : ∀ y : Γ, g y = φ y := fun y ↦ congrFun hφ.choose_spec.choose_spec y
    have h_smul_value : completedLocallyConstantValue x (c • φ) =
        completedCylinderSum x U (c • g) :=
      completedLocallyConstantValue_eq x _ U _ fun y ↦ by
        rw [Pi.smul_apply, hφU]
        exact congrArg (fun f : C(Γ, ℤ_[p]) ↦ f y)
          (map_smul (LocallyConstant.toContinuousMapLinearMap ℤ_[p]) c φ) |>.symm
    rw [h_smul_value,
      completedLocallyConstantValue_eq x φ U g hφU]
    simp only [completedCylinderSum, Pi.smul_apply, smul_eq_mul]
    rw [Finsupp.mul_sum]
    congr 1
    funext a c'
    simp only [RingHom.id_apply, mul_assoc]

omit [TotallyDisconnectedSpace Γ] in
private theorem completedLocallyConstantIntegral_eq
    (x : completedGroupAlgebra ℤ_[p] Γ) (φ : LocallyConstant Γ ℤ_[p])
    (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → ℤ_[p])
    (hφ : ∀ y : Γ, g y = φ y) :
    completedLocallyConstantIntegral x φ = completedCylinderSum x U g :=
  completedLocallyConstantValue_eq x φ U g hφ

omit [TotallyDisconnectedSpace Γ] in
private theorem norm_completedLocallyConstantIntegral_le
    (x : completedGroupAlgebra ℤ_[p] Γ) (φ : LocallyConstant Γ ℤ_[p]) :
    ‖completedLocallyConstantIntegral x φ‖ ≤
      1 * ‖LocallyConstant.toContinuousMapLinearMap ℤ_[p] φ‖ := by
  let hφ := φ.isLocallyConstant.exists_comp_quotientMk_eq
  let U := hφ.choose
  let g := hφ.choose_spec.choose
  have hφU : ∀ y : Γ, g y = φ y := fun y ↦ congrFun hφ.choose_spec.choose_spec y
  rw [one_mul, completedLocallyConstantIntegral_eq x φ U g hφU]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun a ha ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective a
  calc
    ‖g y * (completedGroupAlgebra.proj ℤ_[p] Γ U x).coeff y‖
        ≤ ‖g y‖ * 1 := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ ≤ ‖LocallyConstant.toContinuousMapLinearMap ℤ_[p] φ‖ := by
      rw [mul_one, hφU]
      exact (LocallyConstant.toContinuousMapLinearMap ℤ_[p] φ).norm_coe_le_norm y

private theorem dense_completedLocallyConstantTests :
    DenseRange (LocallyConstant.toContinuousMapLinearMap ℤ_[p] (X := Γ) (Y := ℤ_[p])) := by
  apply (dense_setOf_comp_quotientMk ℤ_[p]).mono
  rintro f ⟨U, g, hg⟩
  have hloc : IsLocallyConstant (f : Γ → ℤ_[p]) := by
    rw [← hg]
    exact (IsLocallyConstant.of_discrete g).comp_continuous QuotientGroup.continuous_mk
  exact ⟨⟨f, hloc⟩, rfl⟩

private noncomputable def ofCompletedGroupAlgebra
    (x : completedGroupAlgebra ℤ_[p] Γ) : D(Γ, ℤ_[p]) :=
  toCLMEquiv.symm <| (completedLocallyConstantIntegral x).extendOfBound
    (LocallyConstant.toContinuousMapLinearMap ℤ_[p]) 1 (norm_completedLocallyConstantIntegral_le x)

private theorem ofCompletedGroupAlgebra_apply_locallyConstant
    (x : completedGroupAlgebra ℤ_[p] Γ) (φ : LocallyConstant Γ ℤ_[p]) :
    ofCompletedGroupAlgebra x φ.toContinuousMap = completedLocallyConstantIntegral x φ := by
  rw [ofCompletedGroupAlgebra, coe_symm_toCLMEquiv]
  exact LinearMap.extendOfBound_apply _ _ _ _ dense_completedLocallyConstantTests φ

private theorem ofCompletedGroupAlgebra_apply_comp
    (x : completedGroupAlgebra ℤ_[p] Γ) (U : OpenNormalSubgroup Γ)
    (g : Γ ⧸ U.toSubgroup → ℤ_[p]) :
    ofCompletedGroupAlgebra x
        ((ContinuousMap.equivFnOfDiscrete.symm g).comp
          (QuotientTopGroup.mk U.toSubgroup).toContinuousMap) =
      completedCylinderSum x U g := by
  let φ : LocallyConstant Γ ℤ_[p] :=
    ⟨g ∘ (↑), (IsLocallyConstant.of_discrete g).comp_continuous
      QuotientGroup.continuous_mk⟩
  have hφ : (ContinuousMap.equivFnOfDiscrete.symm g).comp
      (QuotientTopGroup.mk U.toSubgroup).toContinuousMap =
      LocallyConstant.toContinuousMapLinearMap ℤ_[p] φ := by
    ext
    simp [φ]
  rw [hφ, LocallyConstant.toContinuousMapLinearMap_apply,
    ofCompletedGroupAlgebra_apply_locallyConstant]
  exact completedLocallyConstantIntegral_eq x φ U g fun _ ↦ rfl

private theorem proj_toCompletedGroupAlgebra_ofCompletedGroupAlgebra
    (x : completedGroupAlgebra ℤ_[p] Γ) (U : OpenNormalSubgroup Γ) :
    completedGroupAlgebra.proj ℤ_[p] Γ U
        (toCompletedGroupAlgebra (ofCompletedGroupAlgebra x)) =
      completedGroupAlgebra.proj ℤ_[p] Γ U x := by
  classical
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro a
  rw [proj_toCompletedGroupAlgebra, ContinuousMonoidHom.finiteProjectionAlgHom_coeff,
    finiteProjection_apply]
  have hfib : (QuotientTopGroup.mk U.toSubgroup).toContinuousMap.fiberIndicator
      (R := ℤ_[p]) a =
      (ContinuousMap.equivFnOfDiscrete.symm fun b ↦ if b = a then 1 else 0).comp
        (QuotientTopGroup.mk U.toSubgroup).toContinuousMap := by
    ext x : 1
    rw [fiberIndicator_apply, ContinuousMap.comp_apply,
      ContinuousMap.equivFnOfDiscrete_symm_apply]
  rw [hfib, ofCompletedGroupAlgebra_apply_comp]
  rw [completedCylinderSum]
  calc
    (completedGroupAlgebra.proj ℤ_[p] Γ U x).coeff.sum
        (fun b c ↦ (if b = a then 1 else 0) * c) =
        (if a = a then 1 else 0) *
          (completedGroupAlgebra.proj ℤ_[p] Γ U x).coeff a := by
      apply Finsupp.sum_eq_single a
      · intro b _ hba
        simp [hba]
      · simp
    _ = (completedGroupAlgebra.proj ℤ_[p] Γ U x).coeff a := by simp

/-- **Surjectivity of the measure comparison.** Every element of the completed group algebra
`ℤ_p[[Γ]]` of a profinite group is represented by an integral measure. -/
theorem toCompletedGroupAlgebra_surjective :
    Function.Surjective
      (toCompletedGroupAlgebra : D(Γ, ℤ_[p]) →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ) := by
  intro x
  refine ⟨ofCompletedGroupAlgebra x, ?_⟩
  apply completedGroupAlgebra.ext
  intro U
  exact proj_toCompletedGroupAlgebra_ofCompletedGroupAlgebra x U

/-- **Integral measures are the completed group algebra.** The canonical algebra equivalence
between integral measures on a profinite group and its completed group algebra. -/
noncomputable def completedGroupAlgebraEquiv :
    D(Γ, ℤ_[p]) ≃ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ :=
  AlgEquiv.ofBijective toCompletedGroupAlgebra
    ⟨toCompletedGroupAlgebra_injective, toCompletedGroupAlgebra_surjective⟩

/-- The integral-measure equivalence has `toCompletedGroupAlgebra` as its forward map. -/
@[simp]
theorem completedGroupAlgebraEquiv_apply (μ : D(Γ, ℤ_[p])) :
    completedGroupAlgebraEquiv μ = toCompletedGroupAlgebra μ :=
  AlgEquiv.ofBijective_apply _ _ _

/-- Forgetting invertibility of `completedGroupAlgebraEquiv` gives `toCompletedGroupAlgebra`. -/
@[simp]
theorem toAlgHom_completedGroupAlgebraEquiv :
    (completedGroupAlgebraEquiv (Γ := Γ) (p := p)).toAlgHom = toCompletedGroupAlgebra :=
  AlgEquiv.toAlgHom_ofBijective _ _

/-- `completedGroupAlgebraEquiv.symm` is a left inverse to `toCompletedGroupAlgebra`. -/
@[simp]
theorem completedGroupAlgebraEquiv_symm_toCompletedGroupAlgebra (μ : D(Γ, ℤ_[p])) :
    completedGroupAlgebraEquiv.symm (toCompletedGroupAlgebra μ) = μ :=
  completedGroupAlgebraEquiv.symm_apply_apply μ

/-- `toCompletedGroupAlgebra` is a right inverse to `completedGroupAlgebraEquiv.symm`. -/
@[simp]
theorem toCompletedGroupAlgebra_completedGroupAlgebraEquiv_symm
    (x : completedGroupAlgebra ℤ_[p] Γ) :
    toCompletedGroupAlgebra (completedGroupAlgebraEquiv.symm x) = x :=
  completedGroupAlgebraEquiv.apply_symm_apply x

/-- `completedGroupAlgebraEquiv.symm` sends the group element `γ` in `ℤ_p[[Γ]]` to
`dirac ℤ_[p] γ`. -/
@[simp]
theorem completedGroupAlgebraEquiv_symm_of (γ : Γ) :
    completedGroupAlgebraEquiv.symm (completedGroupAlgebra.of ℤ_[p] Γ γ) = dirac ℤ_[p] γ := by
  rw [← toCompletedGroupAlgebra_dirac, completedGroupAlgebraEquiv_symm_toCompletedGroupAlgebra]

section ExtendCoefficients

variable {K : Type*} [NormedCommRing K] [CompleteSpace K] [IsUltrametricDist K] {B : ℝ}
  [T2Space Γ]

/-- Integrating a function that factors through `Γ ⧸ U` as `g` against the coefficient extension
of a measure `μ` along `j` is the finite sum of the values of `g` against the images under `j` of
the coefficients of the projection of `toCompletedGroupAlgebra μ` at level `U`, which are the
measures of the cosets of `U`. -/
theorem extendCoefficients_apply_eq_sum_coeff_proj_toCompletedGroupAlgebra {O : Type*} [CommRing O]
    [TopologicalSpace O] [IsTopologicalRing O] (j : O →+* K) (hj : ∀ a, ‖j a‖ ≤ B) (μ : D(Γ, O))
    {U : OpenNormalSubgroup Γ} [Fintype (Γ ⧸ U.toSubgroup)] {F : C(Γ, K)}
    {g : Γ ⧸ U.toSubgroup → K} (hF : g ∘ (↑) = ⇑F) :
    extendCoefficients j hj μ F =
      ∑ a, g a * j ((completedGroupAlgebra.proj O Γ U (toCompletedGroupAlgebra μ)).coeff a) := by
  have hF' : F = (equivFnOfDiscrete.symm g).comp
      (QuotientTopGroup.mk U.toSubgroup).toContinuousMap := by
    ext y
    simp [← hF]
  rw [hF', extendCoefficients_apply_comp_eq_sum, proj_toCompletedGroupAlgebra,
    ContinuousMonoidHom.finiteProjectionAlgHom_apply, MonoidAlgebra.coeff_ofCoeff]

/-- **Integration is continuous on the completed group algebra.** For a bounded continuous ring
homomorphism `j : ℤ_p → K` into a complete ultrametric normed commutative ring and a continuous
function `f : Γ → K` on a profinite group, the integral of `f` against the coefficient extension
of the measure of `x ∈ ℤ_p[[Γ]]` depends continuously on `x`. -/
theorem continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply {j : ℤ_[p] →+* K}
    (hj : ∀ a, ‖j a‖ ≤ B) (hjc : Continuous j) (f : C(Γ, K)) :
    Continuous fun x : completedGroupAlgebra ℤ_[p] Γ ↦
      extendCoefficients j hj (completedGroupAlgebraEquiv.symm x) f := by
  -- On functions factoring through a finite quotient, the integral is a finite combination of
  -- the continuous coordinates of `x`.
  have hcyl : ∀ F ∈ {F : C(Γ, K) |
      ∃ (U : OpenNormalSubgroup Γ) (g : Γ ⧸ U.toSubgroup → K), g ∘ (↑) = F},
      Continuous fun x : completedGroupAlgebra ℤ_[p] Γ ↦
        extendCoefficients j hj (completedGroupAlgebraEquiv.symm x) F := by
    rintro F ⟨U, g, hF⟩
    let _ := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
    simp_rw [extendCoefficients_apply_eq_sum_coeff_proj_toCompletedGroupAlgebra j hj _ hF,
      toCompletedGroupAlgebra_completedGroupAlgebraEquiv_symm]
    exact continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (hjc.comp (completedGroupAlgebra.continuous_coeff_proj ℤ_[p] Γ U a))
  -- Every extended integral is bounded by `B` times the sup norm, so the density of such
  -- functions gives uniform approximation by continuous functions.
  refine continuous_of_uniform_approx_of_continuous fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  have hB : 0 < |B| + 1 := by positivity
  obtain ⟨F, hF, hfF⟩ :=
    (dense_setOf_comp_quotientMk K).exists_dist_lt f (div_pos hε hB)
  refine ⟨_, hcyl F hF, fun x ↦ hεu ?_⟩
  rw [dist_eq_norm, ← map_sub]
  refine (norm_extendCoefficients_apply_le _ j hj _).trans_lt ?_
  rw [← dist_eq_norm]
  calc B * dist f F ≤ |B| * dist f F := mul_le_mul_of_nonneg_right (le_abs_self B) dist_nonneg
    _ ≤ |B| * (ε / (|B| + 1)) := mul_le_mul_of_nonneg_left hfF.le (abs_nonneg B)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hB]
      nlinarith

end ExtendCoefficients

open Topology in
/-- **The comparison is a homeomorphism.** For a profinite group `Γ`, the comparison of integral
measures with the completed group algebra `ℤ_p[[Γ]]` is a homeomorphism from the weak topology on
measures to the inverse-limit topology. -/
theorem isHomeomorph_toCompletedGroupAlgebra_weak :
    @IsHomeomorph _ _ (WeakTopology (X := Γ) (R := ℤ_[p]) (E := ℤ_[p])) _
      (toCompletedGroupAlgebra : D(Γ, ℤ_[p]) →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ) := by
  -- Every test function integrates continuously for the topology induced by the comparison:
  -- this is the case `j = id` of integration on the completed group algebra.
  have heval (f : C(Γ, ℤ_[p])) :
      Continuous[.induced toCompletedGroupAlgebra inferInstance, _] fun μ : D(Γ, ℤ_[p]) ↦ μ f := by
    let : TopologicalSpace D(Γ, ℤ_[p]) := .induced toCompletedGroupAlgebra inferInstance
    have : T2Space Γ := IsTopologicalGroup.t2Space_iff_one_closed.2
      (by simpa using isClosed_connectedComponent (x := (1 : Γ)))
    have hj : ∀ a : ℤ_[p], ‖RingHom.id ℤ_[p] a‖ ≤ 1 := PadicInt.norm_le_one
    have hjc : Continuous (RingHom.id ℤ_[p]) := continuous_id
    have hto : Continuous
        (toCompletedGroupAlgebra : D(Γ, ℤ_[p]) →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ) :=
      continuous_induced_dom
    simpa [Function.comp_def, extendCoefficients_id] using
      (continuous_extendCoefficients_completedGroupAlgebraEquiv_symm_apply hj hjc f).comp hto
  have hle : .induced toCompletedGroupAlgebra inferInstance ≤
      WeakTopology (X := Γ) (R := ℤ_[p]) (E := ℤ_[p]) := by
    let : TopologicalSpace D(Γ, ℤ_[p]) := .induced toCompletedGroupAlgebra inferInstance
    exact continuous_iff_le_induced.mp (continuous_pi heval)
  let : TopologicalSpace D(Γ, ℤ_[p]) := WeakTopology
  have hind : IsInducing
      (toCompletedGroupAlgebra : D(Γ, ℤ_[p]) →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ) :=
    ⟨le_antisymm (continuous_iff_le_induced.mp continuous_toCompletedGroupAlgebra) hle⟩
  exact isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨⟨hind, toCompletedGroupAlgebra_injective⟩, toCompletedGroupAlgebra_surjective⟩

open Topology in
/-- Integral measures on a profinite group form a topological ring for the weak topology. -/
theorem _root_.TauCeti.isTopologicalRing_integralMeasures_weak :
    @IsTopologicalRing D(Γ, ℤ_[p]) WeakTopology _ := by
  let : TopologicalSpace D(Γ, ℤ_[p]) := WeakTopology
  have h := (isHomeomorph_toCompletedGroupAlgebra_weak (Γ := Γ) (p := p)).isEmbedding.isInducing
  let : IsTopologicalAddGroup D(Γ, ℤ_[p]) :=
    h.isTopologicalAddGroup (toCompletedGroupAlgebra (Γ := Γ) (R := ℤ_[p])).toAddMonoidHom
  let : ContinuousMul D(Γ, ℤ_[p]) := h.continuousMul
    (toCompletedGroupAlgebra (Γ := Γ) (R := ℤ_[p]))
  exact
    { continuous_add := continuous_add
      continuous_mul := continuous_mul
      continuous_neg := continuous_neg }

/-- **Weak compactness of integral measures.** The integral measures on a profinite group are
compact for the weak topology, being homeomorphic to the compact completed group algebra. -/
theorem compactSpace_integralMeasures_weak :
    @CompactSpace D(Γ, ℤ_[p]) (WeakTopology (X := Γ) (R := ℤ_[p]) (E := ℤ_[p])) :=
  let : TopologicalSpace D(Γ, ℤ_[p]) := WeakTopology
  (isHomeomorph_toCompletedGroupAlgebra_weak.homeomorph _).symm.compactSpace

end PadicInt

/-! The comparison on distinct points of a profinite group. -/

example [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Nontrivial R]
    [TotallyDisconnectedSpace Γ] {x y : Γ} (hxy : x ≠ y) :
    toCompletedGroupAlgebra (dirac R x) ≠ toCompletedGroupAlgebra (dirac R y) := by
  simpa using (completedGroupAlgebra.of_injective R Γ).ne hxy

end TopologicalGroup

end AbstractMeasure
