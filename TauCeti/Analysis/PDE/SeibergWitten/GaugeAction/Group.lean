/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Circle
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Topology.Connected.TypeTags

/-!
# The Sobolev gauge group of the Seiberg–Witten equations

Let `M` be a compact manifold modelled on `ℝⁿ`, and let `n < 2 s`. A circle-valued map of class
`H^(s + 1)` on `M` is a product `v e^{i f}` of a smooth circle-valued map `v`, which represents its
homotopy class, and the exponential of a real function `f` of class `H^(s + 1)`. The factors are
unique up to `(v, f) ↦ (v e^{i g}, f - g)` for smooth `g`. This file defines the gauge group of
class `H^(s + 1)` by this presentation,

`G = (C^∞(M, S¹) × H^(s + 1)(M)) / {(e^{i g}, -g) | g ∈ C^∞(M)}`,

with the quotient topology for the discrete topology on the smooth factor
(`TauCeti.SeibergWitten.SobolevGaugeGroup`). It is a commutative topological group in which the
smooth maps embed as an abstract group, and the exponential `f ↦ e^{i f}` is continuous and open; so
its image is an open subgroup, with the topology coming from `H^(s + 1)`. This image is the identity
component of `G`. The description of the elements of `G` as functions on `M` is not used here; for
`n < 2 (s + 1)` it is `TauCeti.SeibergWitten.SobolevGaugeGroup.toContinuousMap`.

The group acts continuously on the configurations `(a, ψ)` of class `H^s`, pairs of a one-form and a
section of a complex vector bundle `W → M`, by

`v e^{i f} · (a, ψ) = (a - 2 (λ_v + df), v e^{i f} ψ)`,   `λ_v = -i dlog v`.

The change of `a` is governed by the logarithmic derivative
`v e^{i f} ↦ λ_v + df`, a continuous homomorphism from `G` to `H^s(T*M)`.

## Main definitions

* `TauCeti.SeibergWitten.SobolevGaugeGroup`: the gauge group of class `H^(s + 1)`.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.ofSmooth`, `TauCeti.SeibergWitten.SobolevGaugeGroup.exp`:
  the smooth circle-valued maps, and the maps `e^{i f}`, in the gauge group.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.const`: the constant gauge transformations.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.lift`: homomorphisms out of the gauge group.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.logDeriv`: the logarithmic derivative.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.irreducibleConfigurations`: the irreducible
  configurations, those with nonzero spinor, as a gauge-invariant subset.

## Main results

* `TauCeti.SeibergWitten.SobolevGaugeGroup.ofSmooth_injective`: smooth maps embed.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.isOpenMap_exp`: the exponential map is open.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.connectedComponentOfOne_eq_range_exp`: the identity
  component is the range of the exponential map.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.hom_ext`: homomorphisms out of the gauge group are
  determined on the smooth maps and on the maps `e^{i f}`.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.smul_fst`: the action on one-forms.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.const_smul`: the action of the constants.
* The instances `MulAction` and `ContinuousSMul` of the gauge group on configurations.

## References

* J. W. Morgan, *The Seiberg–Witten Equations and Applications to the Topology of Smooth
  Four-Manifolds*, Mathematical Notes 44, Princeton University Press, 1996, Chapter 4.
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (gauge groups and spaces of connections of Sobolev class).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SeibergWitten

open BundleDistribution SquareChartPartition TauCeti.Manifold CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (s : ℝ)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### The gauge group -/

namespace SobolevGaugeGroup

/-- The homomorphism `g ↦ (e^{i g}, -g)` from smooth functions, whose range consists of the
relations of the Sobolev gauge group: an implementation detail of
`TauCeti.SeibergWitten.SobolevGaugeGroup`. -/
def relationHom : Multiplicative C^∞⟮I₀, M; ℝ⟯ →*
    C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1)) :=
  (MonoidHom.mk' (fun g ↦ g.toAdd.circleExp) fun g h ↦
    ContMDiffMap.circleExp_add g.toAdd h.toAdd).prod
      (AddMonoidHom.toMultiplicative (-(smoothToSobolev A (s + 1)).toAddMonoidHom))

/-- The relation of a smooth function `g` is `(e^{i g}, -g)`. -/
theorem relationHom_ofAdd (g : C^∞⟮I₀, M; ℝ⟯) :
    relationHom A s (.ofAdd g) = (g.circleExp, .ofAdd (-smoothToSobolev A (s + 1) g)) :=
  (rfl)

end SobolevGaugeGroup

/-- **The gauge group of class `H^(s + 1)`**: the products `v e^{i f}` of a smooth circle-valued map
`v` and the exponential of a function `f ∈ H^(s + 1)`, that is the pairs `(v, f)` modulo
`(v e^{i g}, f) ~ (v, g + f)` for smooth `g`. -/
def SobolevGaugeGroup : Type _ :=
  (C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1))) ⧸
    (SobolevGaugeGroup.relationHom A s).range

namespace SobolevGaugeGroup

instance : CommGroup (SobolevGaugeGroup A s) :=
  inferInstanceAs (CommGroup (_ ⧸ (relationHom A s).range))

/-- The topology of the gauge group: the quotient topology, for the discrete topology on the smooth
circle-valued maps. The topology of `H^(s + 1)` is seen through the exponential map, which is
continuous and open (`TauCeti.SeibergWitten.SobolevGaugeGroup.isOpenMap_exp`). -/
instance : TopologicalSpace (SobolevGaugeGroup A s) :=
  letI : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  inferInstanceAs (TopologicalSpace (_ ⧸ (relationHom A s).range))

instance : IsTopologicalGroup (SobolevGaugeGroup A s) :=
  letI : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  haveI : DiscreteTopology C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⟨rfl⟩
  inferInstanceAs (IsTopologicalGroup (_ ⧸ (relationHom A s).range))

/-- The class of a pair `(v, f)`, which is `v e^{i f}`
(`TauCeti.SeibergWitten.SobolevGaugeGroup.ofSmooth_mul_exp`). -/
private def mk : C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1)) →*
    SobolevGaugeGroup A s :=
  QuotientGroup.mk' (relationHom A s).range

/-- Smooth circle-valued maps as gauge transformations of class `H^(s + 1)`. -/
def ofSmooth : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* SobolevGaugeGroup A s :=
  (mk A s).comp (.inl _ _)

/-- The gauge transformations `e^{i f}`. -/
def exp : Multiplicative (A.sobolevSpace (s + 1)) →* SobolevGaugeGroup A s :=
  (mk A s).comp (.inr _ _)

variable {A s}

/-! The defining properties of the quotient map `mk`, transported from
`QuotientGroup.mk'` along the definition of `TauCeti.SeibergWitten.SobolevGaugeGroup`. -/

/-- The discrete topology on the smooth circle-valued maps, the one in the definition of the
topology of the gauge group. -/
private local instance instTopologicalSpaceCircleMap :
    TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥

private local instance instDiscreteTopologyCircleMap :
    DiscreteTopology C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⟨rfl⟩

/-- The map `(v, f) ↦ v e^{i f}` is an open quotient map, transported from
`QuotientGroup.isOpenQuotientMap_mk`: by definition, the topology of the gauge group is the quotient
topology, for the discrete topology on the smooth circle-valued maps. The topological lemmas below
use only this property. -/
private theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk A s) :=
  QuotientGroup.isOpenQuotientMap_mk (N := (relationHom A s).range)

private theorem mk_surjective : Function.Surjective (mk A s) :=
  QuotientGroup.mk'_surjective _

private theorem mk_eq_mk_iff
    {p q : C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1))} :
    mk A s p = mk A s q ↔ ∃ r ∈ (relationHom A s).range, p * r = q :=
  QuotientGroup.mk'_eq_mk' _

private theorem mk_eq_one_iff
    {p : C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1))} :
    mk A s p = 1 ↔ p ∈ (relationHom A s).range :=
  QuotientGroup.eq_one_iff p

private theorem ofSmooth_apply (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) : ofSmooth A s v = mk A s (v, 1) := by
  rw [ofSmooth, MonoidHom.comp_apply, MonoidHom.inl_apply]

private theorem exp_apply (f : Multiplicative (A.sobolevSpace (s + 1))) :
    exp A s f = mk A s (1, f) := by
  rw [exp, MonoidHom.comp_apply, MonoidHom.inr_apply]

/-- The gauge transformation `v e^{i f}` is the class of the pair `(v, f)`. -/
private theorem ofSmooth_mul_exp (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯)
    (f : Multiplicative (A.sobolevSpace (s + 1))) :
    ofSmooth A s v * exp A s f = mk A s (v, f) := by
  rw [ofSmooth_apply, exp_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- On smooth functions the two definitions of `e^{i g}` agree. -/
theorem ofSmooth_circleExp (g : C^∞⟮I₀, M; ℝ⟯) :
    ofSmooth A s g.circleExp = exp A s (.ofAdd (smoothToSobolev A (s + 1) g)) := by
  rw [ofSmooth_apply, exp_apply, mk_eq_mk_iff]
  -- The relation `(e^{-i g}, g)` carries `(e^{i g}, 0)` to `(1, g)`.
  refine ⟨relationHom A s (.ofAdd (-g)), ⟨_, rfl⟩, ?_⟩
  rw [relationHom_ofAdd, Prod.mk_mul_mk, ← ContMDiffMap.circleExp_add, add_neg_cancel,
    ContMDiffMap.circleExp_zero, one_mul, map_neg (smoothToSobolev A (s + 1)), neg_neg]

/-- **Smooth circle-valued maps embed into the gauge group of class `H^(s + 1)`.** -/
theorem ofSmooth_injective : Function.Injective (ofSmooth A s) := by
  refine (injective_iff_map_eq_one _).2 fun v hv ↦ ?_
  rw [ofSmooth_apply, mk_eq_one_iff] at hv
  obtain ⟨g, hg⟩ := hv
  -- `v = e^{i g}` for a smooth function `g` which vanishes in `H^(s + 1)`.
  rw [← ofAdd_toAdd g, relationHom_ofAdd, Prod.mk.injEq] at hg
  have h₁ : g.toAdd = 0 := smoothToSobolev_injective A (s + 1)
    ((neg_eq_zero.1 (ofAdd_eq_one.1 hg.2)).trans (map_zero _).symm)
  rw [← hg.1, h₁, ContMDiffMap.circleExp_zero]

/-- Every gauge transformation of class `H^(s + 1)` is `v e^{i f}`. -/
theorem exists_eq_ofSmooth_mul_exp (g : SobolevGaugeGroup A s) :
    ∃ v f, g = ofSmooth A s v * exp A s (.ofAdd f) := by
  obtain ⟨⟨v, f⟩, rfl⟩ := mk_surjective g
  exact ⟨v, f.toAdd, by rw [ofAdd_toAdd, ofSmooth_mul_exp]⟩

variable (A s) in
/-- The constant gauge transformations, as a homomorphism from the circle. -/
def const : Circle →* SobolevGaugeGroup A s :=
  (ofSmooth A s).comp
    { toFun := ContMDiffMap.const
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The gauge transformation of `z` is that of the constant map with value `z`. -/
theorem const_apply (z : Circle) : const A s z = ofSmooth A s (ContMDiffMap.const z) :=
  (rfl)

/-- Distinct constants are distinct gauge transformations. -/
theorem const_injective [Nonempty M] : Function.Injective (const A s) := fun z w h ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  rw [const_apply, const_apply] at h
  exact congrArg (fun v : C^∞⟮I₀, M; 𝓡 1, Circle⟯ ↦ v x₀) (ofSmooth_injective h)

/-- The exponential map is continuous. -/
theorem continuous_exp : Continuous (exp A s) := by
  have h : ⇑(exp A s) = mk A s ∘ Prod.mk 1 := funext fun f ↦ exp_apply f
  rw [h]
  exact isOpenQuotientMap_mk.continuous.comp (Continuous.prodMk_right 1)

/-- The exponential of a constant function is a constant gauge transformation. -/
@[simp]
theorem exp_smoothToSobolev_const (t : ℝ) :
    exp A s (.ofAdd (smoothToSobolev A (s + 1) (ContMDiffMap.const t))) =
      const A s (Circle.exp t) := by
  rw [← ofSmooth_circleExp, const_apply]
  exact congrArg _ (ContMDiffMap.ext fun x ↦ by simp)

/-- The constant gauge transformations depend continuously on the constant. -/
protected theorem continuous_const : Continuous (const A s) := by
  -- It suffices to check this after `Circle.exp`, where the constants are exponentials.
  refine (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.2 ?_
  have h : const A s ∘ Circle.exp = fun t ↦ exp A s (.ofAdd
      ((A.ofContMDiffSection (s + 1) ∘ₗ ContMDiffSection.trivialConst I₀ M ∞) t)) :=
    funext fun t ↦ by
      rw [Function.comp_apply, ← exp_smoothToSobolev_const, smoothToSobolev_const,
        LinearMap.comp_apply]
  rw [h]
  exact continuous_exp.comp (continuous_ofAdd.comp (LinearMap.continuous_of_finiteDimensional _))

/-- **The exponential map is open.** -/
theorem isOpenMap_exp : IsOpenMap (exp A s) := by
  have h : ⇑(exp A s) = mk A s ∘ Prod.mk 1 := funext fun f ↦ exp_apply f
  rw [h]
  refine isOpenQuotientMap_mk.isOpenMap.comp fun U hU ↦ ?_
  rw [← Set.singleton_prod]
  exact (isOpen_discrete _).prod hU

/-- **The identity component of the gauge group** is the range of the exponential map. -/
theorem connectedComponentOfOne_eq_range_exp :
    Subgroup.connectedComponentOfOne (SobolevGaugeGroup A s) = (exp A s).range :=
  (MonoidHom.range_eq_connectedComponentOfOne continuous_exp
    (by rw [MonoidHom.coe_range]; exact isOpenMap_exp.isOpen_range)
    (by rw [Subgroup.connectedComponentOfOne_eq_top, top_sup_eq])).symm

/-- **Homomorphisms out of the gauge group.** Commuting homomorphisms on the smooth circle-valued
maps and on `H^(s + 1)` which agree on `e^{i g}` for smooth `g` glue to one on the gauge group. -/
def lift {G : Type*} [Monoid G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g))) :
    SobolevGaugeGroup A s →* G :=
  QuotientGroup.lift _ (φ.noncommCoprod χ hc) (by
    rintro _ ⟨g, rfl⟩
    rw [MonoidHom.mem_ker, ← ofAdd_toAdd g, relationHom_ofAdd, MonoidHom.noncommCoprod_apply,
      h, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one])

/-- The glued homomorphism on the class of a pair, transported from `QuotientGroup.lift_mk'`. -/
private theorem lift_mk {G : Type*} [Monoid G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g)))
    (p : C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1))) :
    lift φ χ hc h (mk A s p) = φ.noncommCoprod χ hc p :=
  QuotientGroup.lift_mk' _ _ p

/-- The glued homomorphism on the smooth circle-valued maps. -/
@[simp]
theorem lift_ofSmooth {G : Type*} [Monoid G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g)))
    (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) : lift φ χ hc h (ofSmooth A s v) = φ v := by
  rw [ofSmooth_apply, lift_mk, MonoidHom.noncommCoprod_apply, map_one, mul_one]

/-- The glued homomorphism on the maps `e^{i f}`. -/
@[simp]
theorem lift_exp {G : Type*} [Monoid G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g)))
    (f : Multiplicative (A.sobolevSpace (s + 1))) : lift φ χ hc h (exp A s f) = χ f := by
  rw [exp_apply, lift_mk, MonoidHom.noncommCoprod_apply, map_one, one_mul]

/-- **Homomorphisms out of the gauge group are determined** by their values on the smooth
circle-valued maps and on the maps `e^{i f}`. -/
@[ext]
theorem hom_ext {G : Type*} [Monoid G] {φ ψ : SobolevGaugeGroup A s →* G}
    (h₁ : φ.comp (ofSmooth A s) = ψ.comp (ofSmooth A s))
    (h₂ : φ.comp (exp A s) = ψ.comp (exp A s)) : φ = ψ := by
  ext g
  obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
  rw [map_mul, map_mul, ← MonoidHom.comp_apply, h₁, ← MonoidHom.comp_apply φ, h₂,
    MonoidHom.comp_apply, MonoidHom.comp_apply]

/-- A function on `G × P` is continuous when its restrictions to the sets `v e^{i f}`, for fixed
smooth `v`, are. -/
theorem continuous_of_forall_ofSmooth_mul_exp {P Y : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] {φ : SobolevGaugeGroup A s × P → Y}
    (h : ∀ v, Continuous fun q : A.sobolevSpace (s + 1) × P ↦
      φ (ofSmooth A s v * exp A s (.ofAdd q.1), q.2)) : Continuous φ := by
  refine (isOpenQuotientMap_mk.prodMap (IsOpenQuotientMap.id (X := P))).continuous_comp_iff.1 ?_
  refine (Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff'.1
    (continuous_prod_of_discrete_left.2 fun v ↦ (h v).congr fun q ↦ ?_)
  exact congrArg (fun g ↦ φ (g, q.2)) (ofSmooth_mul_exp v (.ofAdd q.1))

/-! ### The logarithmic derivative -/

variable (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) ((CoordinateSpace n →L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)

/-- **The logarithmic derivative on the gauge group**, `v e^{i f} ↦ λ_v + df`, with
`λ_v = -i dlog v`: a homomorphism from the gauge group of class `H^(s + 1)` to `H^s(T*M)`. -/
def logDeriv : SobolevGaugeGroup A s →* Multiplicative (B.sobolevSpace s) :=
  lift
    (MonoidHom.mk' (fun v ↦ .ofAdd (sobolevCircleLogDeriv B s v)) (sobolevCircleLogDeriv_mul B s))
    (AddMonoidHom.toMultiplicative ((CovariantDerivative.trivial (I := I₀) (M := M)
      ℝ).sobolevCovariantDerivativeCLM A B (le_refl (s + 1))).toLinearMap.toAddMonoidHom)
    (fun _ _ ↦ .all _ _) (fun g ↦ congrArg Multiplicative.ofAdd
      (sobolevCircleLogDeriv_circleExp A B s g))

/-- The logarithmic derivative of a smooth map `v` is `λ_v`. -/
@[simp]
theorem logDeriv_ofSmooth (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) :
    logDeriv B (ofSmooth A s v) = .ofAdd (sobolevCircleLogDeriv B s v) :=
  lift_ofSmooth _ _ _ _ v

/-- The logarithmic derivative of `e^{i f}` is `df`. -/
@[simp]
theorem logDeriv_exp (f : Multiplicative (A.sobolevSpace (s + 1))) :
    logDeriv B (exp A s f) = .ofAdd ((CovariantDerivative.trivial (I := I₀) (M := M)
      ℝ).sobolevCovariantDerivativeCLM A B le_rfl f.toAdd) :=
  lift_exp _ _ _ _ f

/-- The logarithmic derivative of a constant gauge transformation vanishes. -/
@[simp]
theorem logDeriv_const (z : Circle) : logDeriv B (const A s z) = 1 := by
  rw [const_apply, logDeriv_ofSmooth, sobolevCircleLogDeriv_const, ofAdd_zero]

/-- The logarithmic derivative is continuous from the gauge group of class `H^(s + 1)` to
`H^s(T*M)`. -/
theorem continuous_logDeriv : Continuous (logDeriv (A := A) (s := s) B) := by
  refine (continuous_of_forall_ofSmooth_mul_exp (P := Unit) (φ := fun q ↦ logDeriv B q.1)
    fun v ↦ ?_).comp (Continuous.prodMk_left ())
  simp only [map_mul, logDeriv_exp]
  exact continuous_const.mul (continuous_ofAdd.comp
    ((ContinuousLinearMap.continuous _).comp continuous_fst))

/-! ### The action on configurations -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, ContinuousConstSMul ℂ (W x)] [FiberBundle F W] [VectorBundle ℝ F W] [VectorBundle ℂ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, CoordinateSpace n)]
  (C : SquareChartPartition ν 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)
  [hs : Fact (finrank ℝ (CoordinateSpace n) < 2 * s)]

/-- The action of the gauge group on configurations, as a homomorphism to permutations. -/
def toPermHom : SobolevGaugeGroup A s →* Equiv.Perm (B.sobolevSpace s × C.sobolevSpace s) :=
  lift
    (MonoidHom.toHomPerm
      { toFun := sobolevCircleTransform B C s
        map_one' := funext (sobolevCircleTransform_one B C s)
        map_mul' := fun v w ↦ funext (sobolevCircleTransform_mul B C s v w) })
    (MonoidHom.toHomPerm
      { toFun := fun f ↦ sobolevGaugeTransform A B C hs.out f.toAdd
        map_one' := funext (sobolevGaugeTransform_zero A B C hs.out)
        map_mul' := fun f g ↦ funext (sobolevGaugeTransform_add A B C hs.out f.toAdd g.toAdd) })
    (fun v f ↦ Equiv.ext
      (sobolevCircleTransform_sobolevGaugeTransform_comm A B C hs.out v f.toAdd))
    (fun g ↦ Equiv.ext (congrFun (sobolevCircleTransform_circleExp A B C hs.out g)))

/-- **The action of the gauge group of class `H^(s + 1)` on configurations of class `H^s`**,
`v e^{i f} · (a, ψ) = (a - 2 (λ_v + df), v e^{i f} ψ)`. -/
instance : MulAction (SobolevGaugeGroup A s) (B.sobolevSpace s × C.sobolevSpace s) :=
  MulAction.compHom _ (toPermHom B C)

/-- The permutation of a gauge transformation is its action. -/
@[simp]
theorem toPermHom_apply (g : SobolevGaugeGroup A s) (p : B.sobolevSpace s × C.sobolevSpace s) :
    toPermHom B C g p = g • p :=
  (rfl)

variable {B C}

/-- Smooth maps act by `v · (a, ψ) = (a - 2 λ_v, v ψ)`. -/
theorem ofSmooth_smul (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) (p : B.sobolevSpace s × C.sobolevSpace s) :
    ofSmooth A s v • p = sobolevCircleTransform B C s v p := by
  rw [← toPermHom_apply]
  -- `toPermHom` is `lift` of two homomorphisms `MonoidHom.toHomPerm`, whose permutations apply as
  -- the underlying transformations. The homomorphisms into `Function.End` take values in functions,
  -- so rewriting inside `toPermHom` produces motives which are not type-correct.
  exact DFunLike.congr_fun (lift_ofSmooth _ _ _ _ v) p

/-- The maps `e^{i f}` act by `e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`. -/
theorem exp_smul (f : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    exp A s (.ofAdd f) • p = sobolevGaugeTransform A B C hs.out f p := by
  rw [← toPermHom_apply]
  -- As in `TauCeti.SeibergWitten.SobolevGaugeGroup.ofSmooth_smul`.
  exact DFunLike.congr_fun (lift_exp _ _ _ _ (.ofAdd f)) p

/-- A gauge transformation `g` changes the one-form `a` to `a - 2 λ_g`, where `λ_g` is the
logarithmic derivative of `g`. -/
theorem smul_fst (g : SobolevGaugeGroup A s) (p : B.sobolevSpace s × C.sobolevSpace s) :
    (g • p).1 = p.1 - (2 : ℝ) • (logDeriv B g).toAdd := by
  obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
  simp only [mul_smul, exp_smul, ofSmooth_smul, map_mul, logDeriv_ofSmooth, logDeriv_exp,
    toAdd_mul, toAdd_ofAdd, sobolevCircleTransform_apply, sobolevGaugeTransform_apply, smul_add]
  abel

/-! ### Constant gauge transformations on configurations -/

/-- A constant `z = x + i y` acts on spinors by `ψ ↦ x ψ + y i ψ`, and trivially on one-forms. -/
theorem const_smul (z : Circle) (p : B.sobolevSpace s × C.sobolevSpace s) :
    const A s z • p =
      (p.1, (z : ℂ).re • p.2 + (z : ℂ).im • C.sobolevComplexStructureL s p.2) := by
  rw [const_apply, ofSmooth_smul, sobolevCircleTransform_apply, sobolevCircleLogDeriv_const,
    smul_zero, sub_zero]
  refine congrArg (Prod.mk _) ((C.denseRange_ofContMDiffSection s).induction_on
    (p := fun ψ ↦ C.sobolevSpaceMapEquiv C (ContMDiffMap.const z).circleSMulSectionEquiv s ψ =
      (z : ℂ).re • ψ + (z : ℂ).im • C.sobolevComplexStructureL s ψ) p.2
    (isClosed_eq (ContinuousLinearEquiv.continuous _) ((continuous_const_smul _).add
      ((continuous_const_smul _).comp (C.sobolevComplexStructureL s).continuous))) fun σ ↦ ?_)
  have hσ : (ContMDiffMap.const z).circleSMulSectionEquiv σ = (z : ℂ).re • σ +
      (z : ℂ).im • ContMDiffSection.clmApply ⟨_, contMDiff_smulIEquiv_bundle⟩ σ := by
    ext x
    simp only [ContMDiffMap.circleSMulSectionEquiv_apply, ContMDiffMap.const_apply,
      ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContMDiffSection.clmApply_apply, ContMDiffSection.coeFn_mk, ContinuousLinearEquiv.coe_coe,
      Complex.smulIEquiv_apply]
    exact (Complex.re_smul_add_im_smul _ _).symm
  rw [sobolevSpaceMapEquiv_ofContMDiffSection, sobolevComplexStructureL_ofContMDiffSection, hσ,
    map_add, map_smul, map_smul]

/-! ### Irreducible configurations -/

/-- Gauge transformations preserve the reducible configurations, those with zero spinor. -/
@[simp]
theorem smul_snd_eq_zero_iff {g : SobolevGaugeGroup A s}
    {p : B.sobolevSpace s × C.sobolevSpace s} : (g • p).2 = 0 ↔ p.2 = 0 := by
  have key (g : SobolevGaugeGroup A s) (p : B.sobolevSpace s × C.sobolevSpace s) (hp : p.2 = 0) :
      (g • p).2 = 0 := by
    obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
    simp only [mul_smul, exp_smul, ofSmooth_smul, sobolevCircleTransform_apply,
      sobolevGaugeTransform_apply, hp, ContinuousLinearMap.affineExp_zero_right, map_zero]
  exact ⟨fun h ↦ by simpa using key g⁻¹ _ h, key g p⟩

variable (A s B C) in
/-- **The irreducible configurations** of class `H^s`, those with nonzero spinor, as a subset
invariant under the gauge group. -/
def irreducibleConfigurations :
    SubMulAction (SobolevGaugeGroup A s) (B.sobolevSpace s × C.sobolevSpace s) where
  carrier := {p | p.2 ≠ 0}
  smul_mem' _ _ hp := smul_snd_eq_zero_iff.not.2 hp

/-- A configuration is irreducible when its spinor is not zero. -/
@[simp]
theorem mem_irreducibleConfigurations {p : B.sobolevSpace s × C.sobolevSpace s} :
    p ∈ irreducibleConfigurations A s B C ↔ p.2 ≠ 0 :=
  Iff.rfl

/-- The irreducible configurations are open. -/
theorem isOpen_irreducibleConfigurations :
    IsOpen (irreducibleConfigurations A s B C : Set (B.sobolevSpace s × C.sobolevSpace s)) :=
  isOpen_ne.preimage continuous_snd

/-- The action of the gauge group on configurations is jointly continuous. -/
instance : ContinuousSMul (SobolevGaugeGroup A s) (B.sobolevSpace s × C.sobolevSpace s) where
  continuous_smul := continuous_of_forall_ofSmooth_mul_exp fun v ↦
    ((continuous_sobolevCircleTransform B C s v).comp
      (contDiff_sobolevGaugeTransform (k := 0) A B C hs.out).continuous).congr fun q ↦ by
        rw [mul_smul, exp_smul, ofSmooth_smul, Function.comp_apply]

end SobolevGaugeGroup

end SeibergWitten

end TauCeti
