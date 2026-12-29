/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.GaugeAction.Circle
import Mathlib.GroupTheory.NoncommCoprod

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
its image is an open subgroup, with the topology coming from `H^(s + 1)`. The description of the
elements of `G` as functions on `M` is not used, and not proved, here.

The group acts continuously on the configurations `(a, ψ)` of class `H^s`, pairs of a one-form and a
section of a complex vector bundle `W → M`, by

`v e^{i f} · (a, ψ) = (a - 2 (λ_v + df), v e^{i f} ψ)`,   `λ_v = -i dlog v`.

The change of `a` is governed by the logarithmic derivative
`v e^{i f} ↦ λ_v + df`, a continuous homomorphism from `G` to `H^s(T*M)`.

## Main definitions

* `TauCeti.SeibergWitten.SobolevGaugeGroup`: the gauge group of class `H^(s + 1)`.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.ofSmooth`, `TauCeti.SeibergWitten.SobolevGaugeGroup.exp`:
  the smooth circle-valued maps, and the maps `e^{i f}`, in the gauge group.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.lift`: homomorphisms out of the gauge group.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.logDeriv`: the logarithmic derivative.

## Main results

* `TauCeti.SeibergWitten.SobolevGaugeGroup.ofSmooth_injective`: smooth maps embed.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.isOpenMap_exp`: the exponential map is open.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.hom_ext`: homomorphisms out of the gauge group are
  determined on the smooth maps and on the maps `e^{i f}`.
* `TauCeti.SeibergWitten.SobolevGaugeGroup.smul_fst`: the action on one-forms.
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

/-- The homomorphism `g ↦ (e^{i g}, -g)` from smooth functions, whose range consists of the
relations of the Sobolev gauge group. -/
def gaugeRelationHom : Multiplicative C^∞⟮I₀, M; ℝ⟯ →*
    C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1)) :=
  (MonoidHom.mk' (fun g ↦ g.toAdd.circleExp) fun g h ↦
    ContMDiffMap.circleExp_add g.toAdd h.toAdd).prod
      (AddMonoidHom.toMultiplicative (-(smoothToSobolev A (s + 1)).toAddMonoidHom))

/-- The relation of a smooth function `g` is `(e^{i g}, -g)`. -/
theorem gaugeRelationHom_ofAdd (g : C^∞⟮I₀, M; ℝ⟯) :
    gaugeRelationHom A s (.ofAdd g) = (g.circleExp, .ofAdd (-smoothToSobolev A (s + 1) g)) :=
  (rfl)

/-- **The gauge group of class `H^(s + 1)`**: the products `v e^{i f}` of a smooth circle-valued map
`v` and the exponential of a function `f ∈ H^(s + 1)`, that is the pairs `(v, f)` modulo
`(v e^{i g}, f) ~ (v, g + f)` for smooth `g`. -/
def SobolevGaugeGroup : Type _ :=
  (C^∞⟮I₀, M; 𝓡 1, Circle⟯ × Multiplicative (A.sobolevSpace (s + 1))) ⧸ (gaugeRelationHom A s).range

namespace SobolevGaugeGroup

instance : CommGroup (SobolevGaugeGroup A s) :=
  inferInstanceAs (CommGroup (_ ⧸ (gaugeRelationHom A s).range))

/-- The topology of the gauge group: the quotient topology, for the discrete topology on the smooth
circle-valued maps. The topology of `H^(s + 1)` is seen through the exponential map, which is
continuous and open (`TauCeti.SeibergWitten.SobolevGaugeGroup.isOpenMap_exp`). -/
instance : TopologicalSpace (SobolevGaugeGroup A s) :=
  letI : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  inferInstanceAs (TopologicalSpace (_ ⧸ (gaugeRelationHom A s).range))

instance : IsTopologicalGroup (SobolevGaugeGroup A s) :=
  letI : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  haveI : DiscreteTopology C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⟨rfl⟩
  inferInstanceAs (IsTopologicalGroup (_ ⧸ (gaugeRelationHom A s).range))

/-- Smooth circle-valued maps as gauge transformations of class `H^(s + 1)`. -/
def ofSmooth : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* SobolevGaugeGroup A s :=
  (QuotientGroup.mk' (gaugeRelationHom A s).range).comp (.inl _ _)

/-- The gauge transformations `e^{i f}`. -/
def exp : Multiplicative (A.sobolevSpace (s + 1)) →* SobolevGaugeGroup A s :=
  (QuotientGroup.mk' (gaugeRelationHom A s).range).comp (.inr _ _)

variable {A s}

/-- On smooth functions the two definitions of `e^{i g}` agree. -/
theorem ofSmooth_circleExp (g : C^∞⟮I₀, M; ℝ⟯) :
    ofSmooth A s g.circleExp = exp A s (.ofAdd (smoothToSobolev A (s + 1) g)) := by
  refine QuotientGroup.eq.2 ⟨.ofAdd (-g), ?_⟩
  refine Prod.ext ((eq_inv_of_mul_eq_one_left ?_).trans (mul_one _).symm) ?_
  · exact (ContMDiffMap.circleExp_add (-g) g).symm.trans (by simp)
  · exact congrArg Multiplicative.ofAdd (by simp)

/-- **Smooth circle-valued maps embed into the gauge group of class `H^(s + 1)`.** -/
theorem ofSmooth_injective : Function.Injective (ofSmooth A s) := by
  refine (injective_iff_map_eq_one _).2 fun v hv ↦ ?_
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff (N := (gaugeRelationHom A s).range)
    (v, (1 : Multiplicative (A.sobolevSpace (s + 1))))).1 hv
  -- `v = e^{i g}` for a smooth function `g` which vanishes in `H^(s + 1)`.
  have h₀ : smoothToSobolev A (s + 1) g.toAdd = 0 :=
    neg_eq_zero.1 (congrArg (fun q ↦ q.2.toAdd) hg)
  have h₁ : g.toAdd = 0 := smoothToSobolev_injective A (s + 1) (h₀.trans (map_zero _).symm)
  have h₂ : g.toAdd.circleExp = v := congrArg Prod.fst hg
  rw [← h₂, h₁, ContMDiffMap.circleExp_zero]

/-- Every gauge transformation of class `H^(s + 1)` is `v e^{i f}`. -/
theorem exists_eq_ofSmooth_mul_exp (g : SobolevGaugeGroup A s) :
    ∃ v f, g = ofSmooth A s v * exp A s (.ofAdd f) := by
  obtain ⟨⟨v, f⟩, rfl⟩ := QuotientGroup.mk'_surjective (gaugeRelationHom A s).range g
  exact ⟨v, f.toAdd, congrArg (QuotientGroup.mk' (gaugeRelationHom A s).range)
    (Prod.ext (mul_one v).symm (one_mul f).symm)⟩

/-- The exponential map is continuous. -/
theorem continuous_exp : Continuous (exp A s) :=
  letI : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  QuotientGroup.continuous_mk.comp (Continuous.prodMk_right 1)

/-- **The exponential map is open.** -/
theorem isOpenMap_exp : IsOpenMap (exp A s) :=
  letI : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  haveI : DiscreteTopology C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⟨rfl⟩
  QuotientGroup.isOpenMap_coe.comp fun U hU ↦ by
    have h : MonoidHom.inr C^∞⟮I₀, M; 𝓡 1, Circle⟯ (Multiplicative (A.sobolevSpace (s + 1))) '' U =
        {1} ×ˢ U := Set.singleton_prod.symm
    rw [h]
    exact (isOpen_discrete _).prod hU

/-- **Homomorphisms out of the gauge group.** Commuting homomorphisms on the smooth circle-valued
maps and on `H^(s + 1)` which agree on `e^{i g}` for smooth `g` glue to one on the gauge group. -/
def lift {G : Type*} [Group G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g))) :
    SobolevGaugeGroup A s →* G :=
  QuotientGroup.lift _ (φ.noncommCoprod χ hc) (by
    rintro _ ⟨g, rfl⟩
    refine (congrArg (· * _) (h g.toAdd)).trans ?_
    exact (map_mul χ _ _).symm.trans ((congrArg χ (mul_inv_cancel _)).trans (map_one χ)))

/-- The glued homomorphism on the smooth circle-valued maps. -/
@[simp]
theorem lift_ofSmooth {G : Type*} [Group G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g)))
    (v : C^∞⟮I₀, M; 𝓡 1, Circle⟯) : lift φ χ hc h (ofSmooth A s v) = φ v :=
  (congrArg (φ v * ·) (map_one χ)).trans (mul_one _)

/-- The glued homomorphism on the maps `e^{i f}`. -/
@[simp]
theorem lift_exp {G : Type*} [Group G] (φ : C^∞⟮I₀, M; 𝓡 1, Circle⟯ →* G)
    (χ : Multiplicative (A.sobolevSpace (s + 1)) →* G) (hc : ∀ v f, Commute (φ v) (χ f))
    (h : ∀ g : C^∞⟮I₀, M; ℝ⟯, φ g.circleExp = χ (.ofAdd (smoothToSobolev A (s + 1) g)))
    (f : Multiplicative (A.sobolevSpace (s + 1))) : lift φ χ hc h (exp A s f) = χ f :=
  (congrArg (· * χ f) (map_one φ)).trans (one_mul _)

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
  let : TopologicalSpace C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⊥
  have : DiscreteTopology C^∞⟮I₀, M; 𝓡 1, Circle⟯ := ⟨rfl⟩
  have hπ := (QuotientGroup.isOpenQuotientMap_mk (N := (gaugeRelationHom A s).range)).prodMap
    (IsOpenQuotientMap.id (X := P))
  refine (hπ.isQuotientMap.continuous_iff.2 ?_ : Continuous φ)
  refine (Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff'.1
    (continuous_prod_of_discrete_left.2 fun v ↦ (h v).congr fun q ↦ ?_)
  refine congrArg (fun g ↦ φ (g, q.2)) (congrArg (QuotientGroup.mk' (gaugeRelationHom A s).range)
    (Prod.ext (mul_one v) (one_mul (Multiplicative.ofAdd q.1))))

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
    ofSmooth A s v • p = sobolevCircleTransform B C s v p :=
  DFunLike.congr_fun (lift_ofSmooth _ _ _ _ v : toPermHom B C (ofSmooth A s v) = _) p

/-- The maps `e^{i f}` act by `e^{i f} · (a, ψ) = (a - 2 df, e^{i f} ψ)`. -/
theorem exp_smul (f : A.sobolevSpace (s + 1)) (p : B.sobolevSpace s × C.sobolevSpace s) :
    exp A s (.ofAdd f) • p = sobolevGaugeTransform A B C hs.out f p :=
  DFunLike.congr_fun (lift_exp _ _ _ _ (.ofAdd f) : toPermHom B C (exp A s (.ofAdd f)) = _) p

/-- A gauge transformation `g` changes the one-form `a` to `a - 2 λ_g`, where `λ_g` is the
logarithmic derivative of `g`. -/
theorem smul_fst (g : SobolevGaugeGroup A s) (p : B.sobolevSpace s × C.sobolevSpace s) :
    (g • p).1 = p.1 - (2 : ℝ) • (logDeriv B g).toAdd := by
  obtain ⟨v, f, rfl⟩ := exists_eq_ofSmooth_mul_exp g
  simp only [mul_smul, exp_smul, ofSmooth_smul, map_mul, logDeriv_ofSmooth, logDeriv_exp,
    toAdd_mul, toAdd_ofAdd, sobolevCircleTransform_apply, sobolevGaugeTransform_apply, smul_add]
  abel

/-- The action of the gauge group on configurations is jointly continuous. -/
instance : ContinuousSMul (SobolevGaugeGroup A s) (B.sobolevSpace s × C.sobolevSpace s) where
  continuous_smul := continuous_of_forall_ofSmooth_mul_exp fun v ↦
    ((continuous_sobolevCircleTransform B C s v).comp
      (contDiff_sobolevGaugeTransform (k := 0) A B C hs.out).continuous).congr fun q ↦ by
        rw [mul_smul, exp_smul, ofSmooth_smul]
        rfl

end SobolevGaugeGroup

end SeibergWitten

end TauCeti
