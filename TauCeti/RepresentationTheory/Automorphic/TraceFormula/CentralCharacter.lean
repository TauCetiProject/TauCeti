/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.MeasureTheory.Group.OrbitCutoff.ConjugacyClass
public import TauCeti.MeasureTheory.Group.QuotientMeasure.Discrete
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.InvariantFunction
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Quotient
import TauCeti.RepresentationTheory.Automorphic.TraceFormula.Geometric
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact

/-!
# The geometric side of the trace formula with a central character

Let `G` be a second countable locally compact Hausdorff group, `Z` a closed central subgroup, and
`φ : Λ → G` a homomorphism such that the image of `Λ` in `G ⧸ Z` is discrete. In the applications
`G` is the group of adelic points of a reductive group, `Λ` the group of rational points, and `Z`
the group of adelic points of the centre. Let `f` be a function on `G` that transforms under `Z` by
the inverse of a unitary character `ω` which is trivial on `φ(Λ) ∩ Z`. Then `f (x⁻¹ φ(δ) x)` depends
only on the class of `δ` in `Λ' = Λ / φ⁻¹(Z)` and on the class of `x` in `G ⧸ Z`, although `f` does
not descend to `G ⧸ Z`. The sum over `Λ'` of these functions is the diagonal of the kernel by which
`f` acts on the functions on `φ(Λ) \ G` with central character `ω`. This file computes its integral
over `φ(Λ) Z \ G` as a sum over the conjugacy classes of `Λ'`:

`∫_{φ(Λ)Z\G} ∑_δ f (x⁻¹ φ(δ) x) dx = ∑_[γ] c_γ⁻¹ vol (φ(Λ_γ) Z \ T_γ) ∫_{T_γ\G} f (x⁻¹ φ(γ) x) dx`.

Here `T_γ` is a closed subgroup of the centralizer of `φ(γ)` in `G` that contains `Z`, we write
`Λ_γ = φ⁻¹(T_γ)`, and `c_γ` is the index of the image of `Λ_γ` in the centralizer of the class of
`γ` in `Λ'`, which has to be finite. Even if `T_γ` is the full centralizer, `c_γ` need not be `1`:
an element of `Λ` can commute with `γ` modulo `φ⁻¹(Z)` without commuting with it.

All that is used of the behaviour of `f` under `Z` is that `f` is invariant under `φ(Λ) ∩ Z`.
The integrals over `φ(Λ) Z \ G` and `T_γ \ G` are formed as integrals over quotients of `G ⧸ Z`, by
the image of `Λ` and by `T_γ / Z`, and expressed by cutoff measures
(`MeasureTheory.Measure.cutoffMeasure`). If a finite right invariant measure `ρ` on `φ(Λ) Z \ G` is
given instead, as in the definition of the space of square-integrable functions with central
character `ω`, then some Haar measure on `G ⧸ Z` induces `ρ`.

## Main definitions

* `MonoidHom.mapQuotientComap`: the embedding `Λ / φ⁻¹(Z) → G ⧸ Z` induced by `φ`.
* `MonoidHom.orbitalIntegrand`: the function `f (x⁻¹ φ(δ) x)` of `δ ∈ Λ / φ⁻¹(Z)` and `x ∈ G ⧸ Z`.
* `MonoidHom.orbitRelQuotientMk`: the map from `φ(Λ) Z \ G` to the quotient of `G ⧸ Z` by `Λ`.

## Main results

* `MonoidHom.lintegral_tsum_enorm_orbitalIntegrand_lt_top`: absolute convergence, for a compact
  quotient and `f` continuous of compact support modulo `Z`.
* `MonoidHom.hasSum_orbitalIntegral_of_lintegral_lt_top`: the displayed formula for a set of
  conjugacy classes, given absolute convergence. The quotient need not be compact.
* `MonoidHom.hasSum_orbitalIntegral`: the displayed formula for a compact quotient.
* `MonoidHom.exists_isHaarMeasure_measurePreserving_orbitRelQuotientMk`: a nonzero finite right
  invariant measure on `φ(Λ) Z \ G` comes from a Haar measure on `G ⧸ Z`.
* `MonoidHom.hasSum_orbitalIntegral_integral_out`: the displayed formula for an integral with
  respect to a given measure on `φ(Λ) Z \ G`.

## References

* J. Arthur, *An introduction to the trace formula*, in: Harmonic analysis, the trace formula, and
  Shimura varieties, Clay Math. Proc. 4 (2005), §1.
* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §16.
-/

public section

open MeasureTheory Measure MulAction Set

open scoped ENNReal Pointwise

namespace MonoidHom

variable {G Λ E : Type*} [Group G] [Group Λ] (φ : Λ →* G) {Z : Subgroup G} [Z.Normal]

section Algebra

variable (Z) in
/-- The homomorphism `Λ / φ⁻¹(Z) → G ⧸ Z` induced by `φ : Λ → G`. It is injective
(`MonoidHom.mapQuotientComap_injective`). For a subgroup `Z` that need not be normal, the map of
coset spaces is `TauCeti.QuotientGroup.mapComap`. -/
def mapQuotientComap : Λ ⧸ Z.comap φ →* G ⧸ Z := QuotientGroup.map (Z.comap φ) Z φ le_rfl

/-- The embedding `Λ / φ⁻¹(Z) → G ⧸ Z` sends the class of `δ` to the class of `φ δ`. -/
@[simp]
theorem mapQuotientComap_mk (δ : Λ) : φ.mapQuotientComap Z δ = (φ δ : G ⧸ Z) := (rfl)

variable (Z) in
/-- The homomorphism `Λ / φ⁻¹(Z) → G ⧸ Z` induced by `φ` is injective. -/
theorem mapQuotientComap_injective : Function.Injective (φ.mapQuotientComap Z) :=
  (QuotientGroup.map_injective_iff _ _ _ _).2 le_rfl

variable (Z) in
/-- The image of `Λ` in `G ⧸ Z` is the image of `φ(Λ) Z`. -/
theorem range_mapQuotientComap :
    (φ.mapQuotientComap Z).range = (φ.range ⊔ Z).map (QuotientGroup.mk' Z) := by
  rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
  ext q
  simp [QuotientGroup.exists_mk]

/-- For a subgroup `T` of `G` that contains `Z`, the elements of `Λ / φ⁻¹(Z)` that are sent into
`T / Z` are the classes of the elements of `φ⁻¹(T)`. -/
theorem comap_mapQuotientComap_map_mk' {T : Subgroup G} (hZT : Z ≤ T) :
    (T.map (QuotientGroup.mk' Z)).comap (φ.mapQuotientComap Z) =
      (T.comap φ).map (QuotientGroup.mk' (Z.comap φ)) := by
  refine Subgroup.comap_injective (QuotientGroup.mk'_surjective (Z.comap φ)) ?_
  have h : (φ.mapQuotientComap Z).comp (QuotientGroup.mk' (Z.comap φ)) =
      (QuotientGroup.mk' Z).comp φ := MonoidHom.ext fun _ ↦ φ.mapQuotientComap_mk _
  rw [Subgroup.comap_comap, h, ← Subgroup.comap_comap, Subgroup.comap_map_eq_self (by simpa),
    Subgroup.comap_map_eq_self (by simpa using Subgroup.comap_mono hZT)]

/-- **The integrand of the orbital integrals with a central character.** Let `Z` be central in `G`,
and let `f` be a function on `G` that is invariant under left multiplication by `φ(Λ) ∩ Z`. This is
the function `f (x⁻¹ φ(δ) x)` of the classes of `δ` in `Λ / φ⁻¹(Z)` and of `x` in `G ⧸ Z`. -/
def orbitalIntegrand (hZ : Z ≤ Subgroup.center G) (f : G → E)
    (hf : ∀ δ, φ δ ∈ Z → ∀ x, f (φ δ * x) = f x) : Λ ⧸ Z.comap φ → G ⧸ Z → E :=
  Quotient.lift₂ (fun δ x ↦ f (x⁻¹ * φ δ * x)) fun δ x δ' x' hδ hx ↦ by
    have hz : φ (δ⁻¹ * δ') ∈ Z := QuotientGroup.leftRel_apply.1 hδ
    have hw := Subgroup.mem_center_iff.1 (hZ (QuotientGroup.leftRel_apply.1 hx))
    obtain ⟨w, rfl⟩ : ∃ w, x' = x * w := ⟨x⁻¹ * x', by simp⟩
    obtain ⟨d, rfl⟩ : ∃ d, δ' = δ * d := ⟨δ⁻¹ * δ', by simp⟩
    rw [inv_mul_cancel_left] at hw hz
    have h : (x * w)⁻¹ * φ (δ * d) * (x * w) = φ d * (x⁻¹ * φ δ * x) := by
      calc (x * w)⁻¹ * φ (δ * d) * (x * w) = w⁻¹ * (x⁻¹ * φ δ * φ d * x * w) := by
            simp [mul_assoc]
        _ = φ d * (x⁻¹ * φ δ * x) := by
            rw [hw, inv_mul_cancel_left, Subgroup.mem_center_iff.1 (hZ hz), mul_assoc, mul_assoc]
    rw [h, hf _ hz]

variable (hZ : Z ≤ Subgroup.center G) {f : G → E} (hf : ∀ δ, φ δ ∈ Z → ∀ x, f (φ δ * x) = f x)

omit [Z.Normal] in
/-- The value of `MonoidHom.orbitalIntegrand` on the classes of `δ` and `x`. -/
@[simp]
theorem orbitalIntegrand_mk (δ : Λ) (x : G) :
    φ.orbitalIntegrand hZ f hf δ x = f (x⁻¹ * φ δ * x) :=
  (rfl)

/-- The value of the integrand is unchanged if `δ` is conjugated by `ν` and `x` is translated by the
image of `ν`. -/
theorem orbitalIntegrand_conj (ν δ : Λ ⧸ Z.comap φ) (x : G ⧸ Z) :
    φ.orbitalIntegrand hZ f hf (ν * δ * ν⁻¹) (φ.mapQuotientComap Z ν * x) =
      φ.orbitalIntegrand hZ f hf δ x := by
  induction ν using QuotientGroup.induction_on with | _ ν
  induction δ using QuotientGroup.induction_on with | _ δ
  induction x using QuotientGroup.induction_on with | _ x
  rw [mapQuotientComap_mk, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, orbitalIntegrand_mk, orbitalIntegrand_mk]
  simp [mul_assoc]

/-- The integrand for `δ` is left invariant under `T / Z`, for a subgroup `T` of the centralizer of
`φ(δ)`. -/
theorem orbitalIntegrand_mul_left {δ : Λ} {T : Subgroup G} (hT : T ≤ Subgroup.centralizer {φ δ})
    {h : G ⧸ Z} (hh : h ∈ T.map (QuotientGroup.mk' Z)) (x : G ⧸ Z) :
    φ.orbitalIntegrand hZ f hf δ (h * x) = φ.orbitalIntegrand hZ f hf δ x := by
  obtain ⟨t, ht, rfl⟩ := hh
  induction x using QuotientGroup.induction_on with | _ x
  rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, orbitalIntegrand_mk, orbitalIntegrand_mk]
  exact congrArg f (Subgroup.conj_smul_eq_of_le_centralizer hT ⟨t, ht⟩ x)

end Algebra

section Integral

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [IsClosed (Z : Set G)]
  (hZ : Z ≤ Subgroup.center G) {f : G → E} (hf : ∀ δ, φ δ ∈ Z → ∀ x, f (φ δ * x) = f x)

omit [Group Λ] [TopologicalSpace G] [MeasurableSpace G] in
/-- The image in `G ⧸ Z` of a subgroup of the centralizer of `g` centralizes the image of `g`. -/
private theorem map_mk'_le_centralizer {T : Subgroup G} {g : G}
    (hT : T ≤ Subgroup.centralizer {g}) :
    T.map (QuotientGroup.mk' Z) ≤ Subgroup.centralizer {(g : G ⧸ Z)} := by
  refine (Subgroup.map_mono hT).trans ?_
  simpa using Subgroup.map_centralizer_le_centralizer_image {g} (QuotientGroup.mk' Z)

omit [Z.Normal] [LocallyCompactSpace G] [T2Space G] [IsClosed (Z : Set G)] in
/-- For measurable `f`, the integrand is a measurable function on `G ⧸ Z`. -/
theorem measurable_orbitalIntegrand [MeasurableSpace E] (hfm : Measurable f) (δ : Λ ⧸ Z.comap φ) :
    Measurable (φ.orbitalIntegrand hZ f hf δ) := by
  induction δ using QuotientGroup.induction_on with | _ δ
  refine QuotientGroup.measurable_from_quotient.2 ?_
  simp only [Function.comp_def, orbitalIntegrand_mk]
  fun_prop

variable [DiscreteTopology (φ.mapQuotientComap Z).range]
  (μ : Measure (G ⧸ Z)) [μ.IsHaarMeasure] [NormedAddCommGroup E]

omit [Z.Normal] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [IsClosed (Z : Set G)] in
/-- For continuous `f`, the integrand is a continuous function on `G ⧸ Z`. -/
theorem continuous_orbitalIntegrand [ContinuousMul G] [ContinuousInv G] (hfc : Continuous f)
    (δ : Λ ⧸ Z.comap φ) : Continuous (φ.orbitalIntegrand hZ f hf δ) := by
  induction δ using QuotientGroup.induction_on with | _ δ
  refine (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 ?_
  simp only [Function.comp_def, orbitalIntegrand_mk]
  fun_prop

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [IsClosed (Z : Set G)] in
/-- **Local finiteness of the sum on the diagonal.** If `f` has compact support modulo `Z`, then
only finitely many elements of `Λ / φ⁻¹(Z)` have an integrand that is not zero somewhere on a given
compact subset of `G ⧸ Z`. -/
theorem finite_setOf_exists_orbitalIntegrand_ne_zero
    (hfK : ∃ K, IsCompact K ∧ Function.support f ⊆ K * (Z : Set G)) {C : Set (G ⧸ Z)}
    (hC : IsCompact C) : {δ | ∃ x ∈ C, φ.orbitalIntegrand hZ f hf δ x ≠ 0}.Finite := by
  obtain ⟨K, hK, hKf⟩ := hfK
  have hCK : IsCompact (C * (QuotientGroup.mk '' K) * C⁻¹ : Set (G ⧸ Z)) :=
    (hC.mul (hK.image QuotientGroup.continuous_mk)).mul hC.inv
  refine (((φ.mapQuotientComap Z).range.finite_preimage_coe_of_isCompact hCK).preimage
    (MonoidHom.ofInjective (φ.mapQuotientComap_injective Z)).injective.injOn).subset ?_
  rintro δ ⟨x, hx, h⟩
  induction δ using QuotientGroup.induction_on with | _ δ
  induction x using QuotientGroup.induction_on with | _ x
  obtain ⟨k, hk, z, hz, hkz⟩ := hKf h
  refine ⟨x * k, ⟨x, hx, k, ⟨k, hk, rfl⟩, rfl⟩, (x : G ⧸ Z)⁻¹, Set.inv_mem_inv.2 hx, ?_⟩
  have h_mk : (k : G ⧸ Z) = (x : G ⧸ Z)⁻¹ * φ δ * x := by
    rw [← QuotientGroup.mk_mul_of_mem k hz]
    exact congrArg QuotientGroup.mk hkz
  rw [MonoidHom.ofInjective_apply, mapQuotientComap_mk]
  simp [h_mk, mul_assoc]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [IsClosed (Z : Set G)] in
/-- If `f` has compact support modulo `Z`, then the integrands for the elements of `Λ / φ⁻¹(Z)` are
summable at each point: only finitely many of them are not zero. -/
theorem summable_orbitalIntegrand
    (hfK : ∃ K, IsCompact K ∧ Function.support f ⊆ K * (Z : Set G)) (x : G ⧸ Z) :
    Summable fun δ ↦ φ.orbitalIntegrand hZ f hf δ x :=
  summable_of_hasFiniteSupport <| (φ.finite_setOf_exists_orbitalIntegrand_ne_zero hZ hf hfK
    (isCompact_singleton (x := x))).subset fun _ h ↦ ⟨x, rfl, h⟩

/-- **Absolute convergence on the diagonal.** Let the quotient of `G ⧸ Z` by the image of `Λ` be
compact, and let `f` be continuous of compact support modulo `Z`. Then the sum of
`‖f (x⁻¹ φ(δ) x)‖` over `δ ∈ Λ / φ⁻¹(Z)` has finite integral over the quotient. -/
theorem lintegral_tsum_enorm_orbitalIntegrand_lt_top
    [CompactSpace (orbitRel.Quotient (φ.mapQuotientComap Z).range (G ⧸ Z))]
    (hfc : Continuous f) (hfK : ∃ K, IsCompact K ∧ Function.support f ⊆ K * (Z : Set G)) :
    ∫⁻ x, ∑' δ, ‖φ.orbitalIntegrand hZ f hf δ x‖ₑ
      ∂(φ.mapQuotientComap Z).range.cutoffMeasure μ < ∞ := by
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have : CompactSpace ((G ⧸ Z) ⧸ (φ.mapQuotientComap Z).range) :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel _).compactSpace
  -- the sum is invariant under the image of `Λ`, and it is bounded on a compact set `C` of
  -- representatives, where it is a finite sum of continuous functions
  obtain ⟨C, hC, hΛC⟩ := (QuotientGroup.compactSpace_iff_exists_isCompact_coe_mul_eq_univ
    (Γ := (φ.mapQuotientComap Z).range)).1 inferInstance
  have h_finite := φ.finite_setOf_exists_orbitalIntegrand_ne_zero hZ hf hfK hC
  choose B hB using fun δ ↦
    hC.exists_bound_of_continuousOn (φ.continuous_orbitalIntegrand hZ hf hfc δ).continuousOn
  refine (lintegral_mono (g := fun _ ↦ ∑ δ ∈ h_finite.toFinset, ENNReal.ofReal (B δ))
    fun x ↦ ?_).trans_lt (lintegral_const_lt_top (by simp))
  obtain ⟨_, ⟨ν, rfl⟩, c, hc, rfl⟩ := hΛC.ge (mem_univ x)
  simp only
  rw [← (MulAut.conj ν).toEquiv.tsum_eq, tsum_eq_sum (s := h_finite.toFinset) fun δ hδ ↦ ?_]
  · refine Finset.sum_le_sum fun δ _ ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((φ.orbitalIntegrand_conj hZ hf ν δ c).symm ▸ hB δ c hc)
  · rw [eNorm_eq_zero]
    by_contra h
    exact hδ (h_finite.mem_toFinset.2 ⟨c, hc, φ.orbitalIntegrand_conj hZ hf ν δ c ▸ h⟩)

/-- Let `T` be a closed subgroup of the centralizer of `φ(γ)` that contains `Z`, such that the image
of `φ⁻¹(T)` in `Λ / φ⁻¹(Z)` has finite index in the centralizer of `γ`. If `φ(Λ) Z \ G` is compact,
then `T / Z` is unimodular. -/
private theorem isMulRightInvariant_of_le_centralizer
    [CompactSpace (orbitRel.Quotient (φ.mapQuotientComap Z).range (G ⧸ Z))] {γ : Λ}
    {T : Subgroup G} (hT : IsClosed (T : Set G)) (hZT : Z ≤ T)
    (hTγ : T ≤ Subgroup.centralizer {φ γ})
    [((T.comap φ).map (QuotientGroup.mk' (Z.comap φ))).IsFiniteRelIndex
      (Subgroup.centralizer {(γ : Λ ⧸ Z.comap φ)})]
    (η : Measure (T.map (QuotientGroup.mk' Z))) [η.IsHaarMeasure] : η.IsMulRightInvariant := by
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have : CompactSpace ((G ⧸ Z) ⧸ (φ.mapQuotientComap Z).range) :=
    (QuotientGroup.quotientRightRelHomeomorphQuotientLeftRel _).compactSpace
  have hTc := QuotientGroup.isClosed_map_mk'_of_le hT hZT
  have := hTc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : (T.map (QuotientGroup.mk' Z)).IsFiniteRelIndex
      ((φ.mapQuotientComap Z).range ⊓ Subgroup.centralizer {(φ γ : G ⧸ Z)}) := by
    rw [← Subgroup.map_comap_eq, ← φ.mapQuotientComap_mk, ← image_singleton,
      Subgroup.comap_centralizer_image_of_injective (φ.mapQuotientComap_injective Z),
      ← Subgroup.isFiniteRelIndex_comap_iff,
      φ.comap_mapQuotientComap_map_mk' hZT]
    infer_instance
  have := (φ.mapQuotientComap Z).range.compactSpace_quotient_subgroupOf_of_le_centralizer
    (γ := (φ γ : G ⧸ Z)) ⟨γ, φ.mapQuotientComap_mk _⟩ hTc (map_mk'_le_centralizer hTγ)
  exact ((φ.mapQuotientComap Z).range.subgroupOf
    (T.map (QuotientGroup.mk' Z))).isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure

variable [NormedSpace ℝ E]

/-- **Expansion over a set of conjugacy classes.** Let `C` be a set of conjugacy classes of
`Λ / φ⁻¹(Z)`, such that the sum of `‖f (x⁻¹ φ(δ) x)‖` over the elements `δ` of these classes has
finite integral over the quotient of `G ⧸ Z` by the image of `Λ`. Choose a representative `γ c ∈ Λ`
of each `c ∈ C`, a closed subgroup `T c` of the centralizer of `φ(γ c)` that contains `Z` such that
the image of `φ⁻¹(T c)` in the centralizer of the class of `γ c` has finite index, and a Haar
measure on `T c / Z` that is also right invariant. The integral of the sum of `f (x⁻¹ φ(δ) x)` is
the unconditionally convergent sum over `c ∈ C` of the inverse of this index, times the volume of
the quotient of `T c / Z` by the elements that come from `Λ`, times the integral of
`f (x⁻¹ φ(γ c) x)` over the quotient of `G ⧸ Z` by `T c / Z`. -/
theorem hasSum_orbitalIntegral_of_lintegral_lt_top [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hfm : Measurable f)
    {C : Set (ConjClasses (Λ ⧸ Z.comap φ))} {γ : C → Λ}
    (hγ : ∀ c, ConjClasses.mk (γ c : Λ ⧸ Z.comap φ) = c)
    (h_fin : ∫⁻ x, ∑' δ : ConjClasses.mk ⁻¹' C, ‖φ.orbitalIntegrand hZ f hf δ x‖ₑ
      ∂(φ.mapQuotientComap Z).range.cutoffMeasure μ < ∞)
    {T : C → Subgroup G} (hT : ∀ c, IsClosed (T c : Set G)) (hZT : ∀ c, Z ≤ T c)
    (hTγ : ∀ c, T c ≤ Subgroup.centralizer {φ (γ c)})
    [∀ c, (((T c).comap φ).map (QuotientGroup.mk' (Z.comap φ))).IsFiniteRelIndex
      (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)})]
    (η : ∀ c, Measure ((T c).map (QuotientGroup.mk' Z))) [∀ c, (η c).IsHaarMeasure]
    [∀ c, (η c).IsMulRightInvariant] :
    HasSum (fun c ↦
        ((((T c).comap φ).map (QuotientGroup.mk' (Z.comap φ))).relIndex
          (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)}) : ℝ)⁻¹ •
        (covolume ((φ.mapQuotientComap Z).range.subgroupOf
          ((T c).map (QuotientGroup.mk' Z))) ((T c).map (QuotientGroup.mk' Z)) (η c)).toReal •
          ∫ x, φ.orbitalIntegrand hZ f hf (γ c) x ∂(η c).cutoffMeasure μ)
      (∫ x, ∑' δ : ConjClasses.mk ⁻¹' C, φ.orbitalIntegrand hZ f hf δ x
        ∂(φ.mapQuotientComap Z).range.cutoffMeasure μ) := by
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have h_comap (c : C) := φ.comap_mapQuotientComap_map_mk' (hZT c)
  have (c : C) : (((T c).map (QuotientGroup.mk' Z)).comap
      (φ.mapQuotientComap Z)).IsFiniteRelIndex
      (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)}) := h_comap c ▸ inferInstance
  have h := (φ.mapQuotientComap Z).hasSum_smul_integral_cutoffMeasure_integral_tsum
    (φ.mapQuotientComap_injective Z) μ hγ (k := φ.orbitalIntegrand hZ f hf)
    (fun c ↦ φ.measurable_orbitalIntegrand hZ hf hfm _)
    (fun c ν x ↦ φ.orbitalIntegrand_conj hZ hf ν _ x) h_fin
    (fun c ↦ QuotientGroup.isClosed_map_mk'_of_le (hT c) (hZT c)) (fun c ↦ ?_)
    (fun c t ht x ↦ φ.orbitalIntegrand_mul_left hZ hf (hTγ c) ht x) η
  · simpa only [h_comap] using h
  · rw [← Subgroup.comap_centralizer_image_of_injective (φ.mapQuotientComap_injective Z),
      image_singleton, mapQuotientComap_mk]
    exact Subgroup.comap_mono (map_mk'_le_centralizer (hTγ c))

/-- **The geometric side of the trace formula with a central character, for a compact quotient.**
Let the quotient of `G ⧸ Z` by the image of `Λ` be compact, and let `f` be continuous of compact
support modulo `Z`. Then the expansion of
`MonoidHom.hasSum_orbitalIntegral_of_lintegral_lt_top` holds for the set of all conjugacy classes of
`Λ / φ⁻¹(Z)`, and the groups `T c / Z` are automatically unimodular. -/
theorem hasSum_orbitalIntegral
    [CompactSpace (orbitRel.Quotient (φ.mapQuotientComap Z).range (G ⧸ Z))]
    [SecondCountableTopology E]
    (hfc : Continuous f) (hfK : ∃ K, IsCompact K ∧ Function.support f ⊆ K * (Z : Set G))
    {γ : ConjClasses (Λ ⧸ Z.comap φ) → Λ} (hγ : ∀ c, ConjClasses.mk (γ c : Λ ⧸ Z.comap φ) = c)
    {T : ConjClasses (Λ ⧸ Z.comap φ) → Subgroup G} (hT : ∀ c, IsClosed (T c : Set G))
    (hZT : ∀ c, Z ≤ T c) (hTγ : ∀ c, T c ≤ Subgroup.centralizer {φ (γ c)})
    [∀ c, (((T c).comap φ).map (QuotientGroup.mk' (Z.comap φ))).IsFiniteRelIndex
      (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)})]
    (η : ∀ c, Measure ((T c).map (QuotientGroup.mk' Z))) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦
        ((((T c).comap φ).map (QuotientGroup.mk' (Z.comap φ))).relIndex
          (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)}) : ℝ)⁻¹ •
        (covolume ((φ.mapQuotientComap Z).range.subgroupOf
          ((T c).map (QuotientGroup.mk' Z))) ((T c).map (QuotientGroup.mk' Z)) (η c)).toReal •
          ∫ x, φ.orbitalIntegrand hZ f hf (γ c) x ∂(η c).cutoffMeasure μ)
      (∫ x, ∑' δ, φ.orbitalIntegrand hZ f hf δ x
        ∂(φ.mapQuotientComap Z).range.cutoffMeasure μ) := by
  borelize E
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have (c : ConjClasses (Λ ⧸ Z.comap φ)) : (η c).IsMulRightInvariant :=
    φ.isMulRightInvariant_of_le_centralizer (hT c) (hZT c) (hTγ c) (η c)
  have h_fin := φ.lintegral_tsum_enorm_orbitalIntegrand_lt_top hZ hf μ hfc hfK
  have h := φ.hasSum_orbitalIntegral_of_lintegral_lt_top hZ hf μ hfc.measurable (C := univ)
    (γ := fun c ↦ γ c) (fun c ↦ hγ c) (by
      simpa only [preimage_univ, fun x ↦ tsum_univ fun δ ↦ ‖φ.orbitalIntegrand hZ f hf δ x‖ₑ]
        using h_fin) (fun c ↦ hT c) (fun c ↦ hZT c) (fun c ↦ hTγ c) fun c ↦ η c
  simp only [preimage_univ, fun x ↦ tsum_univ fun δ ↦ φ.orbitalIntegrand hZ f hf δ x] at h
  exact (Equiv.Set.univ _).symm.hasSum_iff.2 h

end Integral

section Quotient

variable (Z) in
/-- The map from `φ(Λ) Z \ G` to the quotient of `G ⧸ Z` by the image of `Λ`, induced by the
projection `G → G ⧸ Z`. -/
def orbitRelQuotientMk : orbitRel.Quotient (φ.range ⊔ Z : Subgroup G) G →
    orbitRel.Quotient (φ.mapQuotientComap Z).range (G ⧸ Z) :=
  MulActionHom.orbitRelQuotientMap (σ := fun h : (φ.range ⊔ Z : Subgroup G) ↦
    (⟨(h : G), φ.range_mapQuotientComap Z ▸ Subgroup.mem_map_of_mem _ h.property⟩ :
      (φ.mapQuotientComap Z).range))
    { toFun x := (x : G ⧸ Z)
      map_smul' _ _ := rfl }

/-- The map induced by `G → G ⧸ Z` sends the orbit of `x` to the orbit of the class of `x`. -/
@[simp]
theorem orbitRelQuotientMk_mk (x : G) :
    φ.orbitRelQuotientMk Z (Quotient.mk _ x) = Quotient.mk _ (x : G ⧸ Z) :=
  MulActionHom.orbitRelQuotientMap_mk _ x

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
variable (Z) in
/-- The map from `φ(Λ) Z \ G` to the quotient of `G ⧸ Z` by the image of `Λ` is continuous. -/
theorem continuous_orbitRelQuotientMk : Continuous (φ.orbitRelQuotientMk Z) :=
  MulActionHom.continuous_orbitRelQuotientMap _ QuotientGroup.continuous_mk

omit [IsTopologicalGroup G] in
variable (Z) in
/-- If `φ(Λ) Z \ G` is compact, then so is the quotient of `G ⧸ Z` by the image of `Λ`. -/
theorem compactSpace_orbitRelQuotient_range_mapQuotientComap
    [CompactSpace (orbitRel.Quotient (φ.range ⊔ Z : Subgroup G) G)] :
    CompactSpace (orbitRel.Quotient (φ.mapQuotientComap Z).range (G ⧸ Z)) := by
  refine Function.Surjective.compactSpace (f := φ.orbitRelQuotientMk Z)
    (φ.continuous_orbitRelQuotientMk Z) fun q ↦ ?_
  induction q using Quotient.inductionOn with | _ x
  induction x using QuotientGroup.induction_on with | _ x
  exact ⟨Quotient.mk _ x, φ.orbitRelQuotientMk_mk x⟩

variable (Z) in
/-- If `Λ` is countable and `φ(Λ) Z` is closed in `G`, then the image of `Λ` in `G ⧸ Z` is
discrete. -/
theorem discreteTopology_range_mapQuotientComap [LocallyCompactSpace G] [IsClosed (Z : Set G)]
    [Countable Λ] (h : IsClosed ((φ.range ⊔ Z : Subgroup G) : Set G)) :
    DiscreteTopology (φ.mapQuotientComap Z).range := by
  have hc : IsClosed ((φ.mapQuotientComap Z).range : Set (G ⧸ Z)) := by
    rw [φ.range_mapQuotientComap Z]
    exact QuotientGroup.isClosed_map_mk'_of_le h le_sup_right
  have := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : Countable (φ.mapQuotientComap Z).range :=
    (φ.mapQuotientComap Z).rangeRestrict_surjective.countable
  exact Group.discreteTopology_of_countable _

variable [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [IsClosed (Z : Set G)]
  [DiscreteTopology (φ.mapQuotientComap Z).range]
  (ρ : Measure (orbitRel.Quotient (φ.range ⊔ Z : Subgroup G) G))

/-- **The Haar measure attached to an invariant measure.** Every nonzero finite measure on
`φ(Λ) Z \ G` that is invariant under right translation by `G` corresponds to the quotient measure of
a Haar measure on `G ⧸ Z` by the counting measure on the image of `Λ`. -/
theorem exists_isHaarMeasure_measurePreserving_orbitRelQuotientMk
    [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient (φ.range ⊔ Z : Subgroup G) G) ρ]
    [IsFiniteMeasure ρ] [NeZero ρ] :
    ∃ μ : Measure (G ⧸ Z), μ.IsHaarMeasure ∧ MeasurePreserving (φ.orbitRelQuotientMk Z) ρ
      ((count : Measure (φ.mapQuotientComap Z).range).quotientMeasure μ) := by
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have hp : Measurable (φ.orbitRelQuotientMk Z) := measurable_from_quotient.2 <| by
    simpa only [Function.comp_def, orbitRelQuotientMk_mk] using
      measurable_quotient_mk''.comp (QuotientGroup.continuous_mk (N := Z)).measurable
  have : SMulInvariantMeasure (G ⧸ Z)ᵐᵒᵖ
      (orbitRel.Quotient (φ.mapQuotientComap Z).range (G ⧸ Z))
      (ρ.map (φ.orbitRelQuotientMk Z)) := by
    refine ⟨fun g s hs ↦ ?_⟩
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    induction g using QuotientGroup.induction_on with | _ g
    have h (q) : MulOpposite.op (g : G ⧸ Z) • φ.orbitRelQuotientMk Z q =
        φ.orbitRelQuotientMk Z (MulOpposite.op g • q) := by
      induction q using Quotient.inductionOn with | _ x
      rw [orbitRel.Quotient.smul_mk, orbitRelQuotientMk_mk, orbitRelQuotientMk_mk,
        orbitRel.Quotient.smul_mk]
      rfl
    rw [map_apply hp (hs.preimage (measurable_const_smul _)), map_apply hp hs,
      ← measure_preimage_smul ρ (MulOpposite.op g) (φ.orbitRelQuotientMk Z ⁻¹' s)]
    simp only [preimage_preimage, h]
  have : NeZero (ρ.map (φ.orbitRelQuotientMk Z)) :=
    ⟨fun h ↦ NeZero.ne ρ ((map_eq_zero_iff hp.aemeasurable).1 h)⟩
  obtain ⟨μ, hμ, h⟩ :=
    (φ.mapQuotientComap Z).range.exists_isHaarMeasure_quotientMeasureEqMeasurePreimage
    (ρ.map (φ.orbitRelQuotientMk Z))
  exact ⟨μ, hμ, hp, ((φ.mapQuotientComap Z).range.quotientMeasure_count_eq μ _).symm⟩

variable {ρ} {μ : Measure (G ⧸ Z)} [μ.IsHaarMeasure] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DiscreteTopology (φ.mapQuotientComap Z).range] [μ.IsHaarMeasure] in
/-- Let the measure `ρ` on `φ(Λ) Z \ G` correspond to the quotient measure of `μ` by the counting
measure on the image of `Λ`. The integral with respect to `ρ` of a function on `G ⧸ Z` that is left
invariant under the image of `Λ` is its integral for the cutoff measure of `μ`. -/
theorem integral_out_eq_integral_cutoffMeasure
    (hρ : MeasurePreserving (φ.orbitRelQuotientMk Z) ρ
      ((count : Measure (φ.mapQuotientComap Z).range).quotientMeasure μ))
    {F : G ⧸ Z → E} (hF : StronglyMeasurable F)
    (hF_inv : ∀ (h : (φ.mapQuotientComap Z).range) x, F (h • x) = F x) :
    ∫ q, F (q.out : G) ∂ρ = ∫ x, F x ∂(φ.mapQuotientComap Z).range.cutoffMeasure μ := by
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have hF' := (hF.comp_out_of_smul_invariant hF_inv).aestronglyMeasurable
    (μ := (count : Measure (φ.mapQuotientComap Z).range).quotientMeasure μ)
  have h := integral_quotientMeasure hF'
  simp only [TauCeti.MulAction.apply_out_mk_of_smul_invariant hF_inv] at h
  rw [← h, ← hρ.map_eq, integral_map hρ.aemeasurable (hρ.map_eq.symm ▸ hF')]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  have hq : φ.orbitRelQuotientMk Z q = Quotient.mk _ ((q.out : G) : G ⧸ Z) := by
    rw [← orbitRelQuotientMk_mk, Quotient.out_eq]
  exact ((congrArg (fun r ↦ F r.out) hq).trans
    (TauCeti.MulAction.apply_out_mk_of_smul_invariant hF_inv _)).symm

/-- **The geometric side of the trace formula with a central character**, for a given measure. Let
`φ(Λ) Z \ G` be compact, with a measure `ρ` that corresponds to the quotient measure of a Haar
measure `μ` on `G ⧸ Z`; by `MonoidHom.exists_isHaarMeasure_measurePreserving_orbitRelQuotientMk`
there is such a `μ` if `ρ` is finite, right invariant and not zero. Then the expansion of
`MonoidHom.hasSum_orbitalIntegral` computes the integral with respect to `ρ` of the sum of
`f (x⁻¹ φ(δ) x)` over `δ ∈ Λ / φ⁻¹(Z)`. -/
theorem hasSum_orbitalIntegral_integral_out [SecondCountableTopology E]
    [CompactSpace (orbitRel.Quotient (φ.range ⊔ Z : Subgroup G) G)]
    (hρ : MeasurePreserving (φ.orbitRelQuotientMk Z) ρ
      ((count : Measure (φ.mapQuotientComap Z).range).quotientMeasure μ))
    (hZ : Z ≤ Subgroup.center G) {f : G → E} (hf : ∀ δ, φ δ ∈ Z → ∀ x, f (φ δ * x) = f x)
    (hfc : Continuous f) (hfK : ∃ K, IsCompact K ∧ Function.support f ⊆ K * (Z : Set G))
    {γ : ConjClasses (Λ ⧸ Z.comap φ) → Λ} (hγ : ∀ c, ConjClasses.mk (γ c : Λ ⧸ Z.comap φ) = c)
    {T : ConjClasses (Λ ⧸ Z.comap φ) → Subgroup G} (hT : ∀ c, IsClosed (T c : Set G))
    (hZT : ∀ c, Z ≤ T c) (hTγ : ∀ c, T c ≤ Subgroup.centralizer {φ (γ c)})
    [∀ c, (((T c).comap φ).map (QuotientGroup.mk' (Z.comap φ))).IsFiniteRelIndex
      (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)})]
    (η : ∀ c, Measure ((T c).map (QuotientGroup.mk' Z))) [∀ c, (η c).IsHaarMeasure] :
    HasSum (fun c ↦
        ((((T c).comap φ).map (QuotientGroup.mk' (Z.comap φ))).relIndex
          (Subgroup.centralizer {(γ c : Λ ⧸ Z.comap φ)}) : ℝ)⁻¹ •
        (covolume ((φ.mapQuotientComap Z).range.subgroupOf
          ((T c).map (QuotientGroup.mk' Z))) ((T c).map (QuotientGroup.mk' Z)) (η c)).toReal •
          ∫ x, φ.orbitalIntegrand hZ f hf (γ c) x ∂(η c).cutoffMeasure μ)
      (∫ q, ∑' δ, φ.orbitalIntegrand hZ f hf δ (q.out : G) ∂ρ) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  borelize E
  have : PolishSpace G := TauCeti.polishSpace_of_weaklyLocallyCompactSpace G
  have : BorelSpace (G ⧸ Z) := inferInstance
  have := φ.compactSpace_orbitRelQuotient_range_mapQuotientComap Z
  have : Countable (Λ ⧸ Z.comap φ) :=
    have := (φ.mapQuotientComap Z).range.countable_of_discreteTopology
    ((φ.mapQuotientComap Z).rangeRestrict_injective_iff.2
      (φ.mapQuotientComap_injective Z)).countable
  have hm : StronglyMeasurable fun x ↦ ∑' δ, φ.orbitalIntegrand hZ f hf δ x :=
    stronglyMeasurable_of_tendsto Filter.atTop (fun s ↦ s.stronglyMeasurable_fun_sum fun δ _ ↦
      (φ.measurable_orbitalIntegrand hZ hf hfc.measurable δ).stronglyMeasurable)
      (tendsto_pi_nhds.2 fun x ↦
        (φ.summable_orbitalIntegrand hZ hf hfK x).hasSum)
  rw [φ.integral_out_eq_integral_cutoffMeasure hρ hm]
  · exact φ.hasSum_orbitalIntegral hZ hf μ hfc hfK hγ hT hZT hTγ η
  · rintro ⟨_, ν, rfl⟩ x
    rw [← (MulAut.conj ν).toEquiv.tsum_eq]
    exact tsum_congr fun δ ↦ φ.orbitalIntegrand_conj hZ hf ν δ x

end Quotient

end MonoidHom
