/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.SecondMoment.Terms
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Matrix
import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# Finiteness, discreteness, and orbit cutoffs for class unipotent lattices

Fix filling data `S` over a CM field `E` (`TauCeti.SecondMoment.Filling`), with `ϱ` hyperbolic
planes, definite index set `κ` with distinguished element `k₀`, prime `N`, level primes `p₀, p₁`,
and a CM type `Φ`. Building on the rescaled infinite embedding `S.ratToInf Φ : G(E) →* ∏_v G₁`,
class translates `S.translateByClassReps`, and class unipotent subgroups `U_c(M) = S.classUnipotent`
defined in `TauCeti.NumberTheory.SecondMoment.Terms`:

* At each infinite place `v`, `S.ratToInf Φ u v` lies in the real Bessel unipotent group `U₁` if
  and only if `u` belongs to the rational Bessel unipotent group `U(E)`
  (`TauCeti.SecondMoment.Filling.ratToInf_apply_mem_besselU_iff`).
* Because `E` is discrete in `𝔸[E]` and the lattice stabiliser `K` is entrywise integral, only
  finitely many `f`-submatrices of `S.ratToInf Φ γ`, for rational `γ` with `h_c⁻¹ γ_f h_{c'} ∈ K`,
  lie in a given compact set (`finite_inter_compact_of_mem_latticeStabilizer`, and in particular
  `finite_classUnipotent_inter_compact` for `u ∈ U_c(M)`).
* Consequently, the image of any subgroup of `U_c(M)` under `S.ratToInf Φ` is discrete in `∏_v G₁`
  (`discreteTopology_map_ratToInf`). When the open sets of `G₁` are measurable
  (`OpensMeasurableSpace`), this image is closed and countable and therefore admits a measurable
  orbit cutoff for counting measure (`hasOrbitCutoff_count_map_ratToInf`,
  `exists_cutoff_classUnipotent`).

## Main results

* `TauCeti.SecondMoment.Filling.ratToInf_apply_mem_besselU_iff`: at each infinite place `v`,
  `S.ratToInf Φ u v` lies in the real Bessel unipotent group iff `u` belongs to the rational Bessel
  unipotent group `U(E)`.
* `TauCeti.SecondMoment.Filling.finite_inter_compact_of_mem_latticeStabilizer`,
  `finite_classUnipotent_inter_compact`: compactness bounds at infinity meet the rational elements
  with integral class translates (and in particular `U_c(M)`) in finitely many matrices.
* `TauCeti.SecondMoment.Filling.discreteTopology_map_ratToInf`: the image of any subgroup of
  `U_c(M)` in `∏_v G₁` is discrete.
* `TauCeti.SecondMoment.Filling.hasOrbitCutoff_count_map_ratToInf`,
  `exists_cutoff_classUnipotent`: when open sets of `G₁` are measurable (`OpensMeasurableSpace`),
  there exists a measurable orbit cutoff on `∏_v G₁` for counting measure on the image of any
  subgroup of `U_c(M)`.

## References

* Adapted from `New.Filling.finite_classUnipotent_inter_compact`,
  `New.Filling.discreteTopology_map_ratToInf`, and `New.Filling.exists_cutoff_classUnipotent` in
  `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  revision `72fead102f663d5c7a407964a13dc0cf9d977207`, file
  `grh/src/New/Spanning/Unfolding/Setup.lean`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix MeasureTheory NumberField NumberField.IsCMField
open scoped ENNReal NumberField.AdeleRing

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

/-! ### Preservation of the Bessel unipotent subgroup -/

/-- At every infinite place `v`, `S.ratToInf Φ u v` lies in the real Bessel unipotent group if and
only if `u` belongs to the rational Bessel unipotent group `U(E)`. -/
@[simp high] -- before the general `mem_besselU`
theorem ratToInf_apply_mem_besselU_iff (Φ : CMType E)
    {u : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))} (v : InfinitePlace E) :
    S.ratToInf Φ u v ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)) ↔
      u ∈ besselU ϱ (middleGram (κ := κ) (S.N : E)) := by
  simp only [mem_besselU_iff_forall_le, S.ratToInf_apply_entry]
  refine forall₃_congr fun i j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    rw [div_self (S.basisScale_ne_zero Φ v i), mul_one, Matrix.one_apply_eq, Matrix.one_apply_eq,
      ← map_one (Φ.embedding v), (Φ.embedding v).injective.eq_iff]
  · simp [Matrix.one_apply_ne hij, S.basisScale_ne_zero Φ v i, S.basisScale_ne_zero Φ v j]

/-! ### Finiteness, discreteness, and orbit cutoffs -/

private theorem translateByClassReps_recover_fin (k₀ : κ) (c c' : S.Classes)
    (γ : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (S.N : E)))) :
    ((besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
      ((S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
      (((besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))⁻¹ :
        GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) =
      (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) := by
  have hGL : (besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E])) *
      (S.translateByClassReps k₀ c c' γ : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) *
      (besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))⁻¹ =
      GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (γ : GL (BesselIndex ϱ κ) E) := by
    simp only [translateByClassReps_def, Subgroup.coe_mul, Subgroup.coe_inv, coe_ratToFin]
    group
  simpa only [← Units.val_mul] using congrArg Units.val hGL

/-- Only finitely many tuples of `m × m` complex matrices in a compact set `C` arise as submatrices
on rows and columns `f` of `S.ratToInf Φ γ` for rational `γ ∈ G(E)` whose class translate
`h_c⁻¹ γ_f h_{c'}` lies in the lattice stabiliser `K`. -/
theorem finite_inter_compact_of_mem_latticeStabilizer (Φ : CMType E) (k₀ : κ) (c c' : S.Classes)
    {m : Type*} (f : m → BesselIndex ϱ κ)
    {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) :
    (C ∩ Set.range fun (γ : {γ | S.translateByClassReps k₀ c c' γ ∈ S.latticeStabilizer k₀})
      (v : InfinitePlace E) ↦
        ((S.ratToInf Φ γ.val v : GL (BesselIndex ϱ κ) ℂ) :
          Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix f f).Finite := by
  let unscale (A : InfinitePlace E → Matrix m m ℂ) :
      Matrix (Set.range f) (Set.range f) (InfiniteAdeleRing E) :=
    Matrix.of fun a b v ↦ (Φ.completionRingEquiv v).symm
      (A v (Set.rangeSplitting f a) (Set.rangeSplitting f b) *
        S.basisScale Φ v a.val / S.basisScale Φ v b.val)
  have hcont_unscale : Continuous unscale :=
    continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_pi fun v ↦
      (Φ.isometry_completionRingEquiv_symm v).continuous.comp <|
        ((((continuous_apply v).matrix_elem
          (Set.rangeSplitting f a) (Set.rangeSplitting f b)).mul
          continuous_const).div_const _)
  let L : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E])
  let R : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E] :=
    (((besselLatticeBasis κ k₀ ϱ S.π * (S.classRep k₀ c' : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]))⁻¹ :
      GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E])
  let recover (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) 𝔸ᶠ[E]) :
      Matrix (Set.range f) (Set.range f) 𝔸ᶠ[E] :=
    (L * M * R).submatrix Subtype.val Subtype.val
  have hcont_recover : Continuous recover :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      ((continuous_const.mul continuous_id).mul continuous_const).matrix_elem a.val b.val
  have (w : HeightOneSpectrum (𝓞 E)) : CompactSpace (w.adicCompletionIntegers E) :=
    w.compactSpace_adicCompletionIntegers
  have hD₂ := ((FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix
    (m := BesselIndex ϱ κ) (n := BesselIndex ϱ κ)).image hcont_recover
  let build (X : Matrix (Set.range f) (Set.range f) E) (v : InfinitePlace E) (i j : m) : ℂ :=
    Φ.embedding v (X ⟨f i, i, rfl⟩ ⟨f j, j, rfl⟩) *
      (S.basisScale Φ v (f j) / S.basisScale Φ v (f i))
  refine ((GlobalNumberFields.finite_setOf_map_mem_of_isCompact_prod
    (hC.image hcont_unscale) hD₂).image build).subset ?_
  rintro _ ⟨hC_mem, ⟨γ, hγK⟩, rfl⟩
  refine ⟨((γ : GL (BesselIndex ϱ κ) E) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).submatrix Subtype.val Subtype.val,
    ⟨⟨_, hC_mem, ?_⟩,
      ⟨_, Set.mem_matrix.2 fun r s ↦ (S.mem_latticeStabilizer_iff).1 hγK r s, ?_⟩⟩,
    ?_⟩
  · ext a b
    funext v
    apply (Φ.completionRingEquiv v).injective
    simp only [unscale, Matrix.of_apply, Matrix.map_apply, Matrix.submatrix_apply,
      RingEquiv.apply_symm_apply, InfiniteAdeleRing.algebraMap_apply,
      CMType.completionRingEquiv_apply, CMType.completionEmbedding_coe,
      Set.apply_rangeSplitting f, S.ratToInf_apply_entry]
    field_simp [S.basisScale_ne_zero Φ v a.val, S.basisScale_ne_zero Φ v b.val]
  · ext a b
    simp only [recover, L, R, Matrix.submatrix_apply, Matrix.map_apply,
      S.translateByClassReps_recover_fin k₀ c c' γ, GeneralLinearGroup.map_apply]
  · funext v i j
    simp only [build, Matrix.submatrix_apply, S.ratToInf_apply_entry]

/-- Only finitely many tuples of `m × m` complex matrices in a compact set `C` arise as submatrices
on rows and columns `f` of `S.ratToInf Φ u` for `u ∈ U_c(M)`. -/
theorem finite_classUnipotent_inter_compact (Φ : CMType E) (k₀ : κ) (c : S.Classes)
    {m : Type*} (f : m → BesselIndex ϱ κ)
    {C : Set (InfinitePlace E → Matrix m m ℂ)} (hC : IsCompact C) :
    (C ∩ Set.range fun (u : S.classUnipotent k₀ c) (v : InfinitePlace E) ↦
      ((S.ratToInf Φ u v : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ).submatrix f f).Finite := by
  refine (S.finite_inter_compact_of_mem_latticeStabilizer Φ k₀ c c f hC).subset ?_
  rintro _ ⟨hC_mem, u, rfl⟩
  exact ⟨hC_mem, ⟨u.val, S.principalLevel_le_latticeStabilizer k₀
    ((S.mem_classUnipotent_iff).1 u.property).2⟩, rfl⟩

/-- The image of any subgroup `K` of `U_c(M)` under `S.ratToInf Φ` is discrete in `∏_v G₁`. -/
instance discreteTopology_map_ratToInf (Φ : CMType E) (k₀ : κ) {c : S.Classes}
    (K : Subgroup (S.classUnipotent k₀ c)) :
    DiscreteTopology (K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))) := by
  let Γ : Subgroup (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
    K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))
  let toMatrices (γ : Γ) (v : InfinitePlace E) :
      Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ :=
    ((γ.val v : GL (BesselIndex ϱ κ) ℂ) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
  have h_inj : Function.Injective toMatrices := fun γ γ' h ↦
    Subtype.ext (funext fun v ↦ Subtype.ext (Units.ext (congrFun h v)))
  have h_cont : Continuous toMatrices :=
    continuous_pi fun v ↦ Units.continuous_val.comp
      (continuous_subtypeVal.comp ((continuous_apply v).comp continuous_subtypeVal))
  refine h_cont.discrete_of_tendsto_cofinite_cocompact
    (tendsto_cofinite_cocompact_iff.2 fun C hC ↦ ?_)
  refine (S.finite_classUnipotent_inter_compact Φ k₀ c id hC).of_injOn (f := toMatrices) ?_
    h_inj.injOn
  rintro ⟨_, u, hu, rfl⟩ hγ
  refine ⟨hγ, u, ?_⟩
  funext v
  simp [toMatrices, Matrix.submatrix_id_id, MonoidHom.domRestrict_apply]

/-- The counting measure on the image in `∏_v G₁` of any subgroup `K` of `U_c(M)` under
`S.ratToInf Φ` admits an orbit cutoff on `∏_v G₁` when open sets of `G₁` are measurable: this image
is discrete, hence closed and countable. -/
instance hasOrbitCutoff_count_map_ratToInf
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (Φ : CMType E) (k₀ : κ) {c : S.Classes} (K : Subgroup (S.classUnipotent k₀ c)) :
    HasOrbitCutoff
      (Measure.count :
        Measure (K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))))
      (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) := by
  let Γ := K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : IsClosed (Γ : Set (InfinitePlace E →
      unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))) :=
    Γ.isClosed_of_discreteTopology
  exact Subgroup.hasOrbitCutoff_of_isClosed (Measure.count : Measure Γ)

/-- For any subgroup `K` of `U_c(M)`, when open sets of `G₁` are measurable, its image in `∏_v G₁`
under `S.ratToInf Φ` admits an orbit cutoff `β : (∏_v G₁) → ℝ≥0∞` for counting measure, so that
`∑' u : K, β (S.ratToInf Φ u * y) = 1` for every `y`. -/
theorem exists_cutoff_classUnipotent
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
    (Φ : CMType E) (k₀ : κ) {c : S.Classes} (K : Subgroup (S.classUnipotent k₀ c)) :
    ∃ β : (InfinitePlace E → unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) → ℝ≥0∞,
      IsOrbitCutoff (H := K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c)))
        Measure.count β ∧
      (∀ y, ∑' u : K, β (S.ratToInf Φ u * y) = 1) := by
  let Γ := K.map ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c))
  have h_inj : Function.Injective ((S.ratToInf Φ).domRestrict (S.classUnipotent k₀ c)) :=
    (S.ratToInf_injective Φ).comp Subtype.val_injective
  obtain ⟨β, hβ⟩ := (S.hasOrbitCutoff_count_map_ratToInf Φ k₀ K).exists_isOrbitCutoff
  refine ⟨β, hβ, fun y ↦ ?_⟩
  calc ∑' u : K, β (S.ratToInf Φ u * y)
      = ∑' γ : Γ, β (γ • y) := (K.equivMapOfInjective _ h_inj).tsum_eq fun γ ↦ β (γ • y)
    _ = 1 := (isOrbitCutoff_count_iff.1 hβ).2 y

end TauCeti.SecondMoment.Filling
