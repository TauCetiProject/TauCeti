/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Evaluation
public import TauCeti.Geometry.Manifold.DeRham.CircleMapDecomposition
public import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.DegreeOne
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Connected.TypeTags

/-!
# The components of the Sobolev gauge group and its decomposition

Let `M` be a compact connected manifold of dimension `n`, and let `G` be the gauge group of class
`H^(s + 1)` of the Seiberg–Witten equations (`TauCeti.SeibergWitten.SobolevGaugeGroup`), the group
of circle-valued maps `v e^{i f}` with `v` smooth and `f` of class `H^(s + 1)`.

**Components.** The periods `(2πi)⁻¹ ∫_c dlog v` of the smooth factor do not depend on the
presentation `v e^{i f}`, and define a homomorphism from `G` onto `Hom(H₁(M; ℤ), ℤ)`. Its kernel is
the group of the maps `e^{i f}`, which is open and connected. So the identity component of `G`
consists of the maps `e^{i f}`, and the component group of `G` is `Hom(H₁(M; ℤ), ℤ) = H¹(M; ℤ)`.
This holds for every real `s`.

**Decomposition.** Let `n < 2 (s + 1)`, so that functions of class `H^(s + 1)` are continuous, and
fix a base point `x₀`. Let `E₀` be the closed subspace of the functions `f` of class `H^(s + 1)`
with `f x₀ = 0`, and let `u₁, …, u_b` be smooth circle-valued maps with `uⱼ x₀ = 1` whose periods
form the integral period basis, `b = dim H¹_dR(M)`. This basis exists because the homology of a
compact manifold is finitely generated (`TauCeti.addGroup_fg_singularHomology_of_isManifold`). Then

`S¹ × ℤᵇ × E₀ ≃ G`,   `(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}`,

is an isomorphism of topological groups. The components of `g ∈ G` are its value `c = g x₀`, its
periods `mⱼ` on the integral homology classes, and the exponent `f` of what remains. The
decomposition of the group of smooth circle-valued maps is `TauCeti.circleMapEquiv`.

The exponents are normalized by their value at `x₀`, and not by their mean: the maps `e^{i f}` with
`f` of mean zero do not take the value `1` at `x₀` in general.

The manifold lives in `Type`, as in the classification of circle-valued maps by their periods, which
uses singular homology.

## Main definitions

* `TauCeti.SeibergWitten.SobolevGaugeGroup.periodHom`: the periods of a gauge transformation.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.componentGroupEquiv`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.componentGroupEquivCohomology`: the component group is
  `Hom(H₁(M; ℤ), ℤ)`, and `H¹(M; ℤ)`.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.decomposition`: the isomorphism `S¹ × ℤᵇ × E₀ ≃ G`.

## Main results

* `TauCeti.SeibergWitten.SobolevGaugeGroup.ker_periodHom`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.connectedComponentOfOne_eq_range_exp`: the kernel of the
  periods and the identity component are the group of the maps `e^{i f}`.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.decomposition_symm_apply_fst`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.toAdd_decomposition_symm_apply_snd_fst`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.exp_decomposition_symm_apply_snd_snd`: the components of
  a gauge transformation.

## References

* C. Okonek and A. Teleman, *Seiberg–Witten invariants for manifolds with b⁺ = 1, and the
  universal wall crossing formula*, arXiv:alg-geom/9603003: proof of Lemma 5, p. 6 (the
  components of the group of smooth gauge transformations).
* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory Topology
open scoped Manifold ContDiff

namespace TauCeti.SeibergWitten.SobolevGaugeGroup

open SquareChartPartition TauCeti.Manifold deRhamCohomology

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι : Type*} [Fintype ι]
  {A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x} {s : ℝ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Periods and components -/

variable (A s) in
/-- **The periods of a gauge transformation**: the homomorphism from the gauge group of class
`H^(s + 1)` to `Hom(H₁(M; ℤ), ℤ)` which sends `v e^{i f}` to the periods
`c ↦ (2πi)⁻¹ ∫_c dlog v` of the smooth map `v`. -/
def periodHom : SobolevGaugeGroup A s →*
    Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ) :=
  lift (circlePeriodHom I₀ M) 1 (fun _ _ ↦ .all _ _) fun g ↦ by
    rw [circlePeriodHom_circleExp, one_apply]

/-- The periods of a smooth gauge transformation. -/
@[simp]
theorem periodHom_ofSmooth (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    periodHom A s (ofSmooth A s v) = circlePeriodHom I₀ M v :=
  lift_ofSmooth _ _ _ _ v

/-- The periods of `e^{i f}` vanish. -/
@[simp]
theorem periodHom_exp (f : Multiplicative (A.sobolevSpace (s + 1))) :
    periodHom A s (exp A s f) = 1 :=
  lift_exp _ _ _ _ f

/-- The periods of a constant gauge transformation vanish. -/
@[simp]
theorem periodHom_const (z : Circle) : periodHom A s (const A s z) = 1 := by
  rw [const_apply, periodHom_ofSmooth, circlePeriodHom_const]

/-- **The gauge transformations with vanishing periods** are the maps `e^{i f}`. -/
theorem ker_periodHom : (periodHom A s).ker = (exp A s).range := by
  refine le_antisymm (fun g hg ↦ ?_) ?_
  · obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
    rw [MonoidHom.mem_ker, map_mul, periodHom_exp, mul_one, periodHom_ofSmooth] at hg
    obtain ⟨h, hh, hv⟩ := circlePeriodHom_eq_one_iff.1 hg
    let h' : C^∞⟮I₀, M; ℝ⟯ := ⟨h, hh⟩
    have hv' : v = h'.circleExp :=
      ContMDiffMap.ext fun x ↦ (hv x).trans (h'.circleExp_apply x).symm
    exact ⟨.ofAdd (smoothToSobolev A (s + 1) h') * .ofAdd f, by
      rw [hv', ofSmooth_circleExp, map_mul]⟩
  · rintro _ ⟨f, rfl⟩
    exact periodHom_exp f

/-- Every homomorphism `H₁(M; ℤ) → ℤ` is the period homomorphism of a gauge transformation. -/
theorem periodHom_surjective [PathConnectedSpace M] : Function.Surjective (periodHom A s) :=
  fun p ↦ (circlePeriodHom_surjective (I := I₀) p).elim fun v hv ↦
    ⟨ofSmooth A s v, (periodHom_ofSmooth v).trans hv⟩

/-- **The identity component of the gauge group** consists of the maps `e^{i f}`, for `f` of class
`H^(s + 1)`. -/
theorem connectedComponentOfOne_eq_range_exp :
    Subgroup.connectedComponentOfOne (SobolevGaugeGroup A s) = (exp A s).range :=
  (MonoidHom.range_eq_connectedComponentOfOne continuous_exp
    (by rw [MonoidHom.coe_range]; exact isOpenMap_exp.isOpen_range)
    (by rw [Subgroup.connectedComponentOfOne_eq_top, top_sup_eq])).symm

variable (A s) in
/-- **The component group of the gauge group is `Hom(H₁(M; ℤ), ℤ)`**: two gauge transformations of
class `H^(s + 1)` lie in the same component exactly when they have the same periods, and every
integral homomorphism of `H₁(M; ℤ)` occurs. -/
def componentGroupEquiv [PathConnectedSpace M] :
    SobolevGaugeGroup A s ⧸ Subgroup.connectedComponentOfOne (SobolevGaugeGroup A s) ≃*
      Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq
    (connectedComponentOfOne_eq_range_exp.trans ker_periodHom.symm)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ periodHom_surjective)

/-- The isomorphism of `TauCeti.SeibergWitten.SobolevGaugeGroup.componentGroupEquiv` sends the
component of a gauge transformation to its periods. -/
@[simp]
theorem componentGroupEquiv_mk [PathConnectedSpace M] (g : SobolevGaugeGroup A s) :
    componentGroupEquiv A s (QuotientGroup.mk g) = periodHom A s g :=
  (rfl)

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

variable (A s) in
/-- **The component group of the gauge group is `H¹(M; ℤ)`**: the component of a gauge
transformation `v e^{i f}` corresponds to the class whose Kronecker pairing with `c ∈ H₁(M; ℤ)` is
the period `(2πi)⁻¹ ∫_c dlog v`
(`TauCeti.SeibergWitten.SobolevGaugeGroup.singularKronecker_componentGroupEquivCohomology_mk`). -/
def componentGroupEquivCohomology [PathConnectedSpace M] :
    SobolevGaugeGroup A s ⧸ Subgroup.connectedComponentOfOne (SobolevGaugeGroup A s) ≃*
      Multiplicative ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) 1) :=
  (componentGroupEquiv A s).trans
    -- The homology of `singularChains ℤ` is by definition a value of the singular homology functor.
    (AddEquiv.toMultiplicative ((TopCat.of M).singularCohomologyOneAddEquivOfHomologyLinearEquiv
      (R := 𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ)) (LinearEquiv.refl ℤ _)).symm)

/-- The Kronecker pairing of the class of the component of a gauge transformation with a homology
class is the period. -/
@[simp]
theorem singularKronecker_componentGroupEquivCohomology_mk [PathConnectedSpace M]
    (g : SobolevGaugeGroup A s) (c : ((singularChains ℤ).obj (.of M)).homology 1) :
    (TopCat.of M).singularKronecker ℤ 1
      (componentGroupEquivCohomology A s (QuotientGroup.mk g)).toAdd c =
        (periodHom A s g).toAdd c :=
  (TopCat.of M).singularKronecker_singularCohomologyOneAddEquivOfHomologyLinearEquiv_symm
    (R := 𝟙_ (ModuleCat.{0} ℤ)) _ (LinearEquiv.refl ℤ _) _ c

/-! ### The decomposition -/

section Decomposition

variable [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)]
  (hs : finrank ℝ (CoordinateSpace n) < 2 * (s + 1)) {x₀ : M}
  {u : Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) →
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯}

/-- The homomorphism `(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` behind
`TauCeti.SeibergWitten.SobolevGaugeGroup.decomposition`. -/
private def decompositionHom (x₀ : M)
    (u : Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
        Multiplicative (A.evalL hs x₀).ker →* SobolevGaugeGroup A s where
  toFun p := const A s p.1 * ofSmooth A s (∏ j, u j ^ p.2.1.toAdd j) *
    exp A s (.ofAdd (p.2.2.toAdd : A.sobolevSpace (s + 1)))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, Submodule.coe_add, ofAdd_add, map_mul]
    ac_rfl

omit [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)] in
private theorem decompositionHom_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
      Multiplicative (A.evalL hs x₀).ker) :
    decompositionHom hs x₀ u p = const A s p.1 * ofSmooth A s (∏ j, u j ^ p.2.1.toAdd j) *
      exp A s (.ofAdd (p.2.2.toAdd : A.sobolevSpace (s + 1))) :=
  rfl

omit [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)] in
/-- The value of `c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` at the base point is `c`. -/
private theorem toContinuousMap_decompositionHom_apply_self (hu₀ : ∀ j, u j x₀ = 1)
    (p : Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
      Multiplicative (A.evalL hs x₀).ker) :
    toContinuousMap A hs (decompositionHom hs x₀ u p) x₀ = p.1 := by
  have hf : A.continuousSection hs (p.2.2.toAdd : A.sobolevSpace (s + 1)) x₀ = 0 :=
    (A.evalL_apply hs x₀ _).symm.trans (LinearMap.mem_ker.1 p.2.2.toAdd.property)
  simp [decompositionHom_apply, hu₀, hf]

/-- The periods of `c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` are the homomorphism with coordinates `mⱼ`. -/
private theorem periodHom_decompositionHom
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (integralPeriodBasis I₀ M j))
    (p : Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
      Multiplicative (A.evalL hs x₀).ker) :
    periodHom A s (decompositionHom hs x₀ u p) =
      .ofAdd ((integralPeriodBasis I₀ M).equivFun.symm p.2.1.toAdd) := by
  simp only [decompositionHom_apply, map_mul, periodHom_const, periodHom_ofSmooth, periodHom_exp,
    one_mul, mul_one, circlePeriodHom_prod_zpow hu]

/-- The periods of `c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` on the integral homology classes are the `mⱼ`. -/
private theorem toAdd_periodHom_decompositionHom_integralHomologyClass
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (integralPeriodBasis I₀ M j))
    (p : Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
      Multiplicative (A.evalL hs x₀).ker) (j : Fin (finrank ℝ (deRhamCohomology I₀ M 1))) :
    (periodHom A s (decompositionHom hs x₀ u p)).toAdd (integralHomologyClass I₀ M j) =
      p.2.1.toAdd j := by
  rw [periodHom_decompositionHom hs hu, toAdd_ofAdd, ← integralPeriodBasis_repr_apply,
    ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- **The decomposition map is injective.** -/
private theorem decompositionHom_injective (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (integralPeriodBasis I₀ M j)) :
    Function.Injective (decompositionHom (A := A) hs x₀ u) := by
  refine (injective_iff_map_eq_one _).2 fun ⟨c, m, f⟩ h ↦ ?_
  -- Evaluating at the base point gives `c = 1`, and the periods give `m = 0`.
  obtain rfl : c = 1 := by
    have h₀ := toContinuousMap_decompositionHom_apply_self hs hu₀ (c, m, f)
    rwa [h, map_one, one_apply, eq_comm] at h₀
  obtain rfl : m = 1 := by
    have h₁ := periodHom_decompositionHom hs hu (1, m, f)
    rw [h, map_one, eq_comm, ofAdd_eq_one, LinearEquiv.map_eq_zero_iff] at h₁
    exact toAdd_eq_zero.1 h₁
  -- So `e^{i f} = 1`, where `f` is continuous and vanishes at `x₀`: both `f` and `0` lift the
  -- constant map `1` through `t ↦ e^{i t}`.
  have hf (x : M) : Circle.exp (A.continuousSection hs (f.toAdd : A.sobolevSpace (s + 1)) x) =
      Circle.exp 0 := by
    have hx := congrArg (fun w ↦ toContinuousMap A hs w x) h
    simpa [decompositionHom_apply] using hx
  have hf₀ : A.continuousSection hs (f.toAdd : A.sobolevSpace (s + 1)) x₀ = 0 :=
    (A.evalL_apply hs x₀ _).symm.trans (LinearMap.mem_ker.1 f.toAdd.property)
  have hf' : (fun x ↦ (A.continuousSection hs (f.toAdd : A.sobolevSpace (s + 1)) x : ℝ)) =
      fun _ ↦ 0 :=
    Circle.isCoveringMap_exp.eq_of_comp_eq
      ((A.continuous_continuousSection_trivial hs).comp (Continuous.prodMk_right _))
      continuous_const (funext hf) x₀ hf₀
  have hf₁ : (f.toAdd : A.sobolevSpace (s + 1)) = 0 :=
    A.continuousSection_injective hs (hf'.trans (map_zero (A.continuousSection hs)).symm)
  exact Prod.ext rfl (Prod.ext rfl (toAdd_eq_zero.1 (Subtype.ext hf₁)))

/-- **The decomposition map is surjective.** -/
private theorem decompositionHom_surjective (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (integralPeriodBasis I₀ M j)) :
    Function.Surjective (decompositionHom (A := A) hs x₀ u) := by
  intro g
  obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
  obtain ⟨⟨c, m, h⟩, rfl⟩ := (circleMapEquiv x₀ u hu₀ hu).surjective v
  have hh : (h.toAdd : C^∞⟮I₀, M; ℝ⟯) x₀ = 0 := mem_smoothVanishingIdeal_iff.1 h.toAdd.property
  -- The value `r` of `f` at the base point moves to the constant factor.
  set r : ℝ := A.continuousSection hs f x₀
  let k : A.sobolevSpace (s + 1) :=
    smoothToSobolev A (s + 1) (h.toAdd : C^∞⟮I₀, M; ℝ⟯) + f -
      smoothToSobolev A (s + 1) (ContMDiffMap.const r)
  have hk (x : M) : A.continuousSection hs k x = (h.toAdd : C^∞⟮I₀, M; ℝ⟯) x +
      A.continuousSection hs f x - r := by
    simp [k]
  refine ⟨(c * Circle.exp r, m, .ofAdd ⟨k, ?_⟩), toContinuousMap_injective hs ?_⟩
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, evalL_apply, hk, hh]
    simp [r]
  · ext1 x
    simp only [decompositionHom_apply, map_mul, mul_apply, toContinuousMap_const_apply,
      toContinuousMap_ofSmooth_apply, toContinuousMap_exp_apply, toAdd_ofAdd, hk,
      circleMapEquiv_apply, ContMDiffMap.coe_prod, Finset.prod_apply, ContMDiffMap.coe_zpow,
      Pi.pow_apply, Circle.exp_sub, Circle.exp_add, div_eq_mul_inv]
    calc _ = c * (∏ j, u j x ^ m.toAdd j) * Circle.exp ((h.toAdd : C^∞⟮I₀, M; ℝ⟯) x) *
          Circle.exp (A.continuousSection hs f x) * (Circle.exp r * (Circle.exp r)⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, mul_one]

omit [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)] in
private theorem continuous_decompositionHom :
    Continuous (decompositionHom (A := A) hs x₀ u) :=
  ((SobolevGaugeGroup.continuous_const.comp continuous_fst).mul
    ((continuous_of_discreteTopology (f := fun m : Multiplicative
      (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ↦
        ofSmooth A s (∏ j, u j ^ m.toAdd j))).comp continuous_snd.fst)).mul
    (continuous_exp.comp (continuous_ofAdd.comp (continuous_subtypeVal.comp
      (continuous_toAdd.comp continuous_snd.snd))))

omit [PathConnectedSpace M] [AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1)] in
/-- **The decomposition map is open.** It suffices to find small preimages of the elements `e^{i f}`
with `f` small, and `e^{i f}` is the image of `(e^{i f(x₀)}, 0, f - f(x₀))`. -/
private theorem isOpenMap_decompositionHom : IsOpenMap (decompositionHom (A := A) hs x₀ u) := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_
  let K : ℝ →L[ℝ] A.sobolevSpace (s + 1) :=
    (A.ofContMDiffSection (s + 1) ∘ₗ ContMDiffSection.trivialConst I₀ M ∞).toContinuousLinearMap
  have hK (t : ℝ) (x : M) : A.continuousSection hs (K t) x = t := by
    simp [K]
  let P : A.sobolevSpace (s + 1) →L[ℝ] (A.evalL hs x₀).ker :=
    (A.evalL hs x₀).projKerOfRightInverse K fun t ↦ (A.evalL_apply hs x₀ _).trans (hK t x₀)
  let j : Multiplicative (A.sobolevSpace (s + 1)) → Circle ×
      Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
        Multiplicative (A.evalL hs x₀).ker :=
    fun f ↦ (Circle.exp (A.evalL hs x₀ f.toAdd), 1, .ofAdd (P f.toAdd))
  have hj : Continuous j := (Circle.exp.continuous.comp
    ((A.evalL hs x₀).continuous.comp continuous_toAdd)).prodMk
      (continuous_const.prodMk (continuous_ofAdd.comp (P.continuous.comp continuous_toAdd)))
  have hj₁ : j 1 = 1 := by
    refine Prod.ext ?_ (Prod.ext rfl (toAdd_eq_zero.1 (Subtype.ext ?_)))
    · simp [j]
    · simp [j, P]
  have hφ : exp A s = decompositionHom hs x₀ u ∘ j := by
    refine funext fun f ↦ toContinuousMap_injective hs (ContinuousMap.ext fun x ↦ ?_)
    have hx : A.continuousSection hs (P f.toAdd : A.sobolevSpace (s + 1)) x =
        A.continuousSection hs f.toAdd x - A.evalL hs x₀ f.toAdd := by
      rw [ContinuousLinearMap.coe_projKerOfRightInverse_apply, map_sub, Pi.sub_apply, hK]
    simp [j, decompositionHom_apply, hx]
  calc 𝓝 (1 : SobolevGaugeGroup A s) = Filter.map (exp A s) (𝓝 1) := by
        rw [(isOpenMap_exp (A := A) (s := s)).map_nhds_eq continuous_exp.continuousAt, map_one]
    _ = Filter.map (decompositionHom hs x₀ u) (Filter.map j (𝓝 1)) := by
        rw [hφ, Filter.map_map]
    _ ≤ Filter.map (decompositionHom hs x₀ u) (𝓝 1) :=
        Filter.map_mono (hj₁ ▸ hj.tendsto 1)

end Decomposition

section Decomposition

variable [PathConnectedSpace M] (hs : finrank ℝ (CoordinateSpace n) < 2 * (s + 1))

/-- **The decomposition of the gauge group of class `H^(s + 1)`**, for a compact path-connected
manifold `M` with `dim M < 2 (s + 1)`: for a base point `x₀` and smooth circle-valued maps `uⱼ` with
`uⱼ x₀ = 1` whose periods are the integral period basis, the map
`(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` is an isomorphism of topological groups `S¹ × ℤᵇ × E₀ ≃ G`,
where `E₀` is the space of functions `f` of class `H^(s + 1)` with `f x₀ = 0`. The based generators
`TauCeti.basedCircleGenerator` are such a family.

The integral period basis is defined when `H₁(M; ℤ)` is finitely generated, which holds since `M` is
a compact manifold (`TauCeti.addGroup_fg_singularHomology_of_isManifold`). -/
def decomposition (x₀ : M)
    (u : Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (hu₀ : ∀ j, u j x₀ = 1)
    (hu :
      haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
        addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
      ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (integralPeriodBasis I₀ M j)) :
    Circle × Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
        Multiplicative (A.evalL hs x₀).ker ≃ₜ* SobolevGaugeGroup A s :=
  haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  let e := MulEquiv.ofBijective (decompositionHom (A := A) hs x₀ u)
    ⟨decompositionHom_injective hs hu₀ hu, decompositionHom_surjective hs hu₀ hu⟩
  { e with
    continuous_toFun := continuous_decompositionHom hs
    continuous_invFun := e.toEquiv.continuous_symm_iff.2 (isOpenMap_decompositionHom hs) }

variable {x₀ : M}
  {u : Fin (finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 1)) →
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯}
  (hu₀ : ∀ j, u j x₀ = 1)
  (hu :
    haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
      addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
    ∀ j, circlePeriodHom 𝓘(ℝ, CoordinateSpace n) M (u j) =
      .ofAdd (integralPeriodBasis 𝓘(ℝ, CoordinateSpace n) M j))

/-- The value of the decomposition: `(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}`. -/
@[simp]
theorem decomposition_apply (p : Circle ×
    Multiplicative (Fin (finrank ℝ (deRhamCohomology I₀ M 1)) → ℤ) ×
      Multiplicative (A.evalL hs x₀).ker) :
    decomposition hs x₀ u hu₀ hu p = const A s p.1 * ofSmooth A s (∏ j, u j ^ p.2.1.toAdd j) *
      exp A s (.ofAdd (p.2.2.toAdd : A.sobolevSpace (s + 1))) :=
  (rfl)

/-- The constant component of a gauge transformation is its value at the base point. -/
@[simp]
theorem decomposition_symm_apply_fst (g : SobolevGaugeGroup A s) :
    ((decomposition hs x₀ u hu₀ hu).symm g).1 = toContinuousMap A hs g x₀ := by
  conv_rhs => rw [← (decomposition hs x₀ u hu₀ hu).apply_symm_apply g]
  exact (toContinuousMap_decompositionHom_apply_self hs hu₀ _).symm

/-- The lattice component of a gauge transformation consists of its periods on the integral homology
classes. -/
@[simp]
theorem toAdd_decomposition_symm_apply_snd_fst (g : SobolevGaugeGroup A s)
    (j : Fin (finrank ℝ (deRhamCohomology I₀ M 1))) :
    haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
      addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
    ((decomposition hs x₀ u hu₀ hu).symm g).2.1.toAdd j =
      (periodHom A s g).toAdd (integralHomologyClass I₀ M j) := by
  have : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
    addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
  obtain ⟨p, rfl⟩ := (decomposition hs x₀ u hu₀ hu).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply, decomposition_apply, ← decompositionHom_apply]
  exact (toAdd_periodHom_decompositionHom_integralHomologyClass hs hu p j).symm

/-- The exponent component of a gauge transformation `g`: the map `e^{i f}` is `g` divided by its
value at the base point and by the product `∏ⱼ uⱼ^(mⱼ)` of the generators to its periods `mⱼ` on the
integral homology classes. -/
@[simp]
theorem exp_decomposition_symm_apply_snd_snd (g : SobolevGaugeGroup A s) :
    haveI : AddGroup.FG (((singularChains ℤ).obj (.of M)).homology 1) :=
      addGroup_fg_singularHomology_of_isManifold 𝓘(ℝ, CoordinateSpace n) 1
    exp A s (.ofAdd (((decomposition hs x₀ u hu₀ hu).symm g).2.2.toAdd :
      A.sobolevSpace (s + 1))) =
        g * (const A s (toContinuousMap A hs g x₀))⁻¹ *
          (ofSmooth A s (∏ j, u j ^ (periodHom A s g).toAdd (integralHomologyClass I₀ M j)))⁻¹ := by
  have h := decomposition_apply hs hu₀ hu ((decomposition hs x₀ u hu₀ hu).symm g)
  rw [ContinuousMulEquiv.apply_symm_apply, decomposition_symm_apply_fst] at h
  simp only [toAdd_decomposition_symm_apply_snd_fst] at h
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  conv_rhs => rw [h]
  ac_rfl

end Decomposition

end TauCeti.SeibergWitten.SobolevGaugeGroup
