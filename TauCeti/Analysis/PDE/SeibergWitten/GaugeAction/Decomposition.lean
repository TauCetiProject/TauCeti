/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Evaluation
public import TauCeti.Geometry.Manifold.DeRham.CircleMapDecomposition
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.DegreeOne
import TauCeti.Topology.Algebra.Group.Connected

/-!
# The components of the Sobolev gauge group and its decomposition

Let `M` be a compact connected manifold of dimension `n`, and let `G` be the gauge group of class
`H^(s + 1)` of the Seiberg–Witten equations (`TauCeti.SeibergWitten.SobolevGaugeGroup`), the
quotient of the formal products `v e^{i f}`, with `v` a smooth circle-valued map and `f` of class
`H^(s + 1)`, by the relations `(v e^{i g}) e^{i f} = v e^{i (g + f)}` for smooth `g`. For
`n < 2 (s + 1)` its elements are continuous circle-valued maps
(`TauCeti.SeibergWitten.SobolevGaugeGroup.toContinuousMap_injective`).

**Components.** The periods `(2πi)⁻¹ ∫_c dlog v` of the smooth factor do not depend on the
presentation `v e^{i f}`, and define a homomorphism from `G` onto `Hom(H₁(M; ℤ), ℤ)`. Its kernel is
the range of the exponential map `f ↦ e^{i f}` of `G`, which is the identity component of `G`
(`TauCeti.SeibergWitten.SobolevGaugeGroup.connectedComponentOfOne_eq_range_exp`). So the component
group of `G` is `Hom(H₁(M; ℤ), ℤ) = H¹(M; ℤ)`. This holds for every real `s`.

**Decomposition.** Let `n < 2 (s + 1)`, so that functions of class `H^(s + 1)` are continuous, and
fix a base point `x₀`. Let `E₀` be the closed subspace of the functions `f` of class `H^(s + 1)`
with `f x₀ = 0`, and let `u₁, …, u_b` be smooth circle-valued maps with `uⱼ x₀ = 1` whose periods
form a basis of `Hom(H₁(M; ℤ), ℤ)`, `b = dim H¹_dR(M)`; for instance the integral period basis,
which exists because the homology of a compact manifold is finitely generated
(`TauCeti.addGroup_fg_singularHomology_of_isManifold`). Then

`S¹ × ℤᵇ × E₀ ≃ G`,   `(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}`,

is an isomorphism of topological groups. The components of `g ∈ G` are its value `c = g x₀`, the
coordinates `mⱼ` of its periods in the basis, and the exponent `f` of what remains. The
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

* `TauCeti.SeibergWitten.SobolevGaugeGroup.ker_periodHom`: the kernel of the periods is the range of
  the exponential map.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.decomposition_symm_apply_fst`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.toAdd_decomposition_symm_apply_snd_fst`,
  `TauCeti.SeibergWitten.SobolevGaugeGroup.exp_decomposition_symm_apply_snd_snd`: the components of
  a gauge transformation.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.decomposition_symm_exp`: the components of `e^{i f}`.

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

open SquareChartPartition TauCeti.Manifold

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

/-- **The gauge transformations with vanishing periods** are the range of the exponential map. -/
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

variable (A s) in
/-- **The component group of the gauge group is `Hom(H₁(M; ℤ), ℤ)`**: two gauge transformations of
class `H^(s + 1)` lie in the same component exactly when they have the same periods, and every
integral homomorphism of `H₁(M; ℤ)` occurs. -/
def componentGroupEquiv [PathConnectedSpace M] :
    SobolevGaugeGroup A s ⧸ Subgroup.connectedComponentOfOne (SobolevGaugeGroup A s) ≃*
      Multiplicative (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ) :=
  QuotientGroup.liftEquiv _ periodHom_surjective
    (connectedComponentOfOne_eq_range_exp.trans ker_periodHom.symm)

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

variable {κ : Type*} [Fintype κ] (hs : finrank ℝ (CoordinateSpace n) < 2 * (s + 1)) {x₀ : M}
  {B : Basis κ ℤ (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ)}
  {u : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓡 1, Circle⟯}

/-- The homomorphism `(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` behind
`TauCeti.SeibergWitten.SobolevGaugeGroup.decomposition`. -/
private def decompositionHom (x₀ : M) (u : κ → C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    Circle × Multiplicative (κ → ℤ) × Multiplicative (A.evalL hs x₀).ker →*
      SobolevGaugeGroup A s where
  toFun p := const A s p.1 * ofSmooth A s (∏ j, u j ^ p.2.1.toAdd j) *
    exp A s (.ofAdd (p.2.2.toAdd : A.sobolevSpace (s + 1)))
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib, Submodule.coe_add, ofAdd_add, map_mul]
    ac_rfl

private theorem decompositionHom_apply (p : Circle × Multiplicative (κ → ℤ) ×
    Multiplicative (A.evalL hs x₀).ker) :
    decompositionHom hs x₀ u p = const A s p.1 * ofSmooth A s (∏ j, u j ^ p.2.1.toAdd j) *
      exp A s (.ofAdd (p.2.2.toAdd : A.sobolevSpace (s + 1))) :=
  rfl

/-- The value of `c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` at the base point is `c`. -/
private theorem toContinuousMap_decompositionHom_apply_self (hu₀ : ∀ j, u j x₀ = 1)
    (p : Circle × Multiplicative (κ → ℤ) × Multiplicative (A.evalL hs x₀).ker) :
    toContinuousMap A hs (decompositionHom hs x₀ u p) x₀ = p.1 := by
  have hf : A.continuousSection hs (p.2.2.toAdd : A.sobolevSpace (s + 1)) x₀ = 0 :=
    (A.evalL_apply hs x₀ _).symm.trans (LinearMap.mem_ker.1 p.2.2.toAdd.property)
  simp [decompositionHom_apply, hu₀, hf]

/-- The periods of `c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` are the homomorphism with coordinates `mⱼ`. -/
private theorem periodHom_decompositionHom
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (B j))
    (p : Circle × Multiplicative (κ → ℤ) × Multiplicative (A.evalL hs x₀).ker) :
    periodHom A s (decompositionHom hs x₀ u p) = .ofAdd (B.equivFun.symm p.2.1.toAdd) := by
  simp only [decompositionHom_apply, map_mul, periodHom_const, periodHom_ofSmooth, periodHom_exp,
    one_mul, mul_one, circlePeriodHom_prod_zpow hu]

/-- **The decomposition map is injective.** -/
private theorem decompositionHom_injective [PreconnectedSpace M] (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (B j)) :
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

private theorem continuous_decompositionHom :
    Continuous (decompositionHom (A := A) hs x₀ u) :=
  ((SobolevGaugeGroup.continuous_const.comp continuous_fst).mul
    ((continuous_of_discreteTopology (f := fun m : Multiplicative (κ → ℤ) ↦
        ofSmooth A s (∏ j, u j ^ m.toAdd j))).comp continuous_snd.fst)).mul
    (continuous_exp.comp (continuous_ofAdd.comp (continuous_subtypeVal.comp
      (continuous_toAdd.comp continuous_snd.snd))))

/-- The decomposition map sends `(e^{i f(x₀)}, 0, f - f(x₀))` to `e^{i f}`. -/
private theorem decompositionHom_evalL_projKerEvalL
    (f : Multiplicative (A.sobolevSpace (s + 1))) :
    decompositionHom hs x₀ u (Circle.exp (A.evalL hs x₀ f.toAdd), 1,
      .ofAdd (A.projKerEvalL hs x₀ f.toAdd)) = exp A s f := by
  refine toContinuousMap_injective hs (ContinuousMap.ext fun x ↦ ?_)
  simp [decompositionHom_apply]

/-- **The decomposition map is open.** It suffices to find small preimages of the elements `e^{i f}`
with `f` small, and `e^{i f}` is the image of `(e^{i f(x₀)}, 0, f - f(x₀))`. -/
private theorem isOpenMap_decompositionHom : IsOpenMap (decompositionHom (A := A) hs x₀ u) := by
  refine IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_
  let j : Multiplicative (A.sobolevSpace (s + 1)) → Circle ×
      Multiplicative (κ → ℤ) × Multiplicative (A.evalL hs x₀).ker :=
    fun f ↦ (Circle.exp (A.evalL hs x₀ f.toAdd), 1, .ofAdd (A.projKerEvalL hs x₀ f.toAdd))
  have hj : Continuous j := (Circle.exp.continuous.comp
    ((A.evalL hs x₀).continuous.comp continuous_toAdd)).prodMk
      (continuous_const.prodMk (continuous_ofAdd.comp
        ((A.projKerEvalL hs x₀).continuous.comp continuous_toAdd)))
  have hj₁ : j 1 = 1 := by
    refine Prod.ext ?_ (Prod.ext rfl (toAdd_eq_zero.1 (Subtype.ext ?_)))
    · simp [j]
    · simp [j]
  have hφ : exp A s = decompositionHom hs x₀ u ∘ j :=
    funext fun f ↦ (decompositionHom_evalL_projKerEvalL hs f).symm
  calc 𝓝 (1 : SobolevGaugeGroup A s) = Filter.map (exp A s) (𝓝 1) := by
        rw [(isOpenMap_exp (A := A) (s := s)).map_nhds_eq continuous_exp.continuousAt, map_one]
    _ = Filter.map (decompositionHom hs x₀ u) (Filter.map j (𝓝 1)) := by
        rw [hφ, Filter.map_map]
    _ ≤ Filter.map (decompositionHom hs x₀ u) (𝓝 1) :=
        Filter.map_mono (hj₁ ▸ hj.tendsto 1)

/-- **The decomposition map is surjective.** Its range is open, so it contains the identity
component, which is the kernel of the periods; and it contains elements with arbitrary periods. -/
private theorem decompositionHom_surjective
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (B j)) :
    Function.Surjective (decompositionHom (A := A) hs x₀ u) := by
  intro g
  have hker : (periodHom A s).ker ≤ (decompositionHom (A := A) hs x₀ u).range := by
    rw [ker_periodHom, ← connectedComponentOfOne_eq_range_exp]
    refine Subgroup.connectedComponentOfOne_le_of_isOpen ?_
    rw [MonoidHom.coe_range]
    exact (isOpenMap_decompositionHom hs).isOpen_range
  let p : Circle × Multiplicative (κ → ℤ) × Multiplicative (A.evalL hs x₀).ker :=
    (1, .ofAdd (B.equivFun (periodHom A s g).toAdd), 1)
  have hp : periodHom A s g = periodHom A s (decompositionHom hs x₀ u p) := by
    rw [periodHom_decompositionHom hs hu, toAdd_ofAdd, LinearEquiv.symm_apply_apply, ofAdd_toAdd]
  obtain ⟨q, hq⟩ := hker ((MonoidHom.div_mem_ker_iff _).2 hp)
  exact ⟨q * p, by rw [map_mul, hq, div_mul_cancel]⟩

variable [PreconnectedSpace M]

/-- **The decomposition of the gauge group of class `H^(s + 1)`**, for a compact connected manifold
`M` with `dim M < 2 (s + 1)`: for a base point `x₀`, a basis `B` of `Hom(H₁(M; ℤ), ℤ)` and smooth
circle-valued maps `uⱼ` with `uⱼ x₀ = 1` and periods `Bⱼ`, the map
`(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}` is an isomorphism of topological groups `S¹ × ℤᵇ × E₀ ≃ G`,
where `E₀` is the space of functions `f` of class `H^(s + 1)` with `f x₀ = 0`.

For the integral period basis `TauCeti.deRhamCohomology.integralPeriodBasis`, the based generators
`TauCeti.basedCircleGenerator` are such a family. This basis is defined when `H₁(M; ℤ)` is finitely
generated, which holds since `M` is a compact manifold
(`TauCeti.addGroup_fg_singularHomology_of_isManifold`). -/
def decomposition (x₀ : M)
    (B : Basis κ ℤ (((singularChains ℤ).obj (.of M)).homology 1 →+ ℤ))
    (u : κ → C^∞⟮I₀, M; 𝓡 1, Circle⟯) (hu₀ : ∀ j, u j x₀ = 1)
    (hu : ∀ j, circlePeriodHom I₀ M (u j) = .ofAdd (B j)) :
    Circle × Multiplicative (κ → ℤ) × Multiplicative (A.evalL hs x₀).ker ≃ₜ*
      SobolevGaugeGroup A s :=
  let e := MulEquiv.ofBijective (decompositionHom (A := A) hs x₀ u)
    ⟨decompositionHom_injective hs hu₀ hu, decompositionHom_surjective hs hu⟩
  { e with
    continuous_toFun := continuous_decompositionHom hs
    continuous_invFun := e.toEquiv.continuous_symm_iff.2 (isOpenMap_decompositionHom hs) }

variable (hu₀ : ∀ j, u j x₀ = 1)
  (hu : ∀ j, circlePeriodHom 𝓘(ℝ, CoordinateSpace n) M (u j) = .ofAdd (B j))

/-- The value of the decomposition: `(c, m, f) ↦ c · ∏ⱼ uⱼ^(mⱼ) · e^{i f}`. -/
@[simp]
theorem decomposition_apply (p : Circle × Multiplicative (κ → ℤ) ×
    Multiplicative (A.evalL hs x₀).ker) :
    decomposition hs x₀ B u hu₀ hu p = const A s p.1 * ofSmooth A s (∏ j, u j ^ p.2.1.toAdd j) *
      exp A s (.ofAdd (p.2.2.toAdd : A.sobolevSpace (s + 1))) :=
  (rfl)

/-- The constant component of a gauge transformation is its value at the base point. -/
@[simp]
theorem decomposition_symm_apply_fst (g : SobolevGaugeGroup A s) :
    ((decomposition hs x₀ B u hu₀ hu).symm g).1 = toContinuousMap A hs g x₀ := by
  conv_rhs => rw [← (decomposition hs x₀ B u hu₀ hu).apply_symm_apply g]
  exact (toContinuousMap_decompositionHom_apply_self hs hu₀ _).symm

/-- The lattice component of a gauge transformation consists of the coordinates of its periods in
the basis `B`. For the integral period basis these are its periods on the integral homology classes
(`TauCeti.deRhamCohomology.integralPeriodBasis_repr_apply`). -/
@[simp]
theorem toAdd_decomposition_symm_apply_snd_fst (g : SobolevGaugeGroup A s) (j : κ) :
    ((decomposition hs x₀ B u hu₀ hu).symm g).2.1.toAdd j = B.repr (periodHom A s g).toAdd j := by
  obtain ⟨p, rfl⟩ := (decomposition hs x₀ B u hu₀ hu).surjective g
  rw [ContinuousMulEquiv.symm_apply_apply, decomposition_apply, ← decompositionHom_apply,
    periodHom_decompositionHom hs hu, toAdd_ofAdd, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

/-- The components of the exponential `e^{i f}` are `e^{i f(x₀)}`, `0` and `f - f(x₀)`. -/
@[simp]
theorem decomposition_symm_exp (f : Multiplicative (A.sobolevSpace (s + 1))) :
    (decomposition hs x₀ B u hu₀ hu).symm (exp A s f) =
      (Circle.exp (A.evalL hs x₀ f.toAdd), 1, .ofAdd (A.projKerEvalL hs x₀ f.toAdd)) :=
  (decomposition hs x₀ B u hu₀ hu).symm_apply_eq.2 (decompositionHom_evalL_projKerEvalL hs f).symm

/-- The exponent component of a gauge transformation `g`: the map `e^{i f}` is `g` divided by its
value at the base point and by the product `∏ⱼ uⱼ^(mⱼ)` of the generators to the coordinates `mⱼ` of
its periods in the basis `B`. -/
@[simp]
theorem exp_decomposition_symm_apply_snd_snd (g : SobolevGaugeGroup A s) :
    exp A s (.ofAdd (((decomposition hs x₀ B u hu₀ hu).symm g).2.2.toAdd :
      A.sobolevSpace (s + 1))) =
        g * (const A s (toContinuousMap A hs g x₀))⁻¹ *
          (ofSmooth A s (∏ j, u j ^ B.repr (periodHom A s g).toAdd j))⁻¹ := by
  have h := decomposition_apply hs hu₀ hu ((decomposition hs x₀ B u hu₀ hu).symm g)
  rw [ContinuousMulEquiv.apply_symm_apply, decomposition_symm_apply_fst] at h
  simp only [toAdd_decomposition_symm_apply_snd_fst] at h
  rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  conv_rhs => rw [h]
  ac_rfl

end Decomposition

end TauCeti.SeibergWitten.SobolevGaugeGroup
