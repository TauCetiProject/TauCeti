/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorField.Regularity
/-!
# The pullback of a covariant derivative

For a continuous map `f : N → M` and a covariant derivative `cov` on a vector bundle `B` over
`M`, a section of the pullback bundle `f *ᵖ B` is a section of `B` along `f`, and covariant
differentiation along `f` (`CovariantDerivative.alongMap`) is a covariant derivative on
`f *ᵖ B`: `CovariantDerivative.pullback cov f`. For an isometric immersion `f` of Riemannian
manifolds and the Levi-Civita connection of the target, this is the pullback ambient connection
on `f *ᵖ TM` from which the second fundamental form, the shape operator and the normal
connection are obtained.

The differentiability hypotheses of a covariant derivative concern the total-space section
`T% σ` of the pullback bundle. In the preferred trivialization of the pullback bundle, which is the
pullback of the preferred trivialization of `B` at `f x`, its coordinate reading agrees near `x`
with the coordinate reading `sectionCoord` used by `alongMap`
(`TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback`). Hence the
additivity and Leibniz laws of `alongMap` give those of the pullback.

The pullback of a smooth connection along a smooth map is smooth
(`CovariantDerivative.contMDiffCovariantDerivative_pullback`). Near a point `x`, expand a section
`V` along `f` in a local frame `(eᵢ)` of `B` at `f x`, `V = ∑ cᵢ (eᵢ ∘ f)`. Then

`∇_v V = ∑ (dcᵢ(v) eᵢ(f x) + cᵢ(x) ∇_{df(v)} eᵢ)`

(`CovariantDerivative.alongMap_eq_sum_localFrame`), and each term is smooth in `x` when `V`, `f`
and the direction field are (`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`).

## Main declarations

* `CovariantDerivative.pullback`: the pullback of a covariant derivative along a continuous map.
* `CovariantDerivative.pullback_apply`: it is covariant differentiation along the map.
* `CovariantDerivative.pullback_apply_comp`: on a pulled-back section it is the ambient covariant
  derivative composed with the differential of the map.
* `CovariantDerivative.alongMap_eq_sum_localFrame`: covariant differentiation along a map in a
  local frame of the target bundle.
* `CovariantDerivative.contMDiffCovariantDerivative_pullback`: the pullback of a smooth connection
  along a smooth map is smooth.

## References

* C. Bär, [*Differential Geometry*, Section 2.4, Proposition 2.4.4]
  (https://www.math.uni-potsdam.de/fileadmin/user_upload/Prof-Geometrie/Dokumente/Lehre/Lehrmaterialien/DiffGeo.pdf):
  covariant differentiation of vector fields along maps.
-/

public section
open Bundle
open scoped Manifold Topology
noncomputable section
namespace CovariantDerivative
open TauCeti.Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [FiniteDimensional 𝕜 F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module 𝕜 (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul 𝕜 (B x)]
  [FiberBundle F₀ B] [VectorBundle 𝕜 F₀ B] [ContMDiffVectorBundle 1 F₀ B I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} [TopologicalSpace N] [ChartedSpace G N]

variable (cov : CovariantDerivative I F₀ B) (f : C(N, M))

/-- The pullback of a covariant derivative `cov` on `B` along a continuous map `f`: the covariant
derivative on the pullback bundle `f *ᵖ B` given by covariant differentiation along `f`. -/
def pullback : CovariantDerivative J F₀ ((f : N → M) *ᵖ B) where
  toFun σ x := cov.alongMap J f σ x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ ↦ cov.alongMap_add f _ _
        (mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f hσ)
        (mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f hσ')
      leibniz := fun hσ hg _ ↦ cov.alongMap_smul f _ _ hg
        (mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback f hσ) }

/-- The pullback of a covariant derivative is covariant differentiation along the map. -/
@[simp]
theorem pullback_apply (σ : ∀ x, ((f : N → M) *ᵖ B) x) (x : N) :
    cov.pullback (J := J) f σ x = cov.alongMap J f σ x :=
  (rfl)

/-- For a map differentiable at `x` and a section of `B` differentiable into the total space at
`f x`, the pullback covariant derivative of the pulled-back section is the covariant derivative of
the section composed with the differential of the map. -/
theorem pullback_apply_comp {X : ∀ y, B y} {x : N} (hf : MDifferentiableAt J I f x)
    (hX : MDifferentiableAt I (I.prod 𝓘(𝕜, F₀)) (T% X) (f x)) :
    cov.pullback (J := J) f (fun y ↦ X (f y)) x = (cov X (f x)).comp (mfderiv J I f x) :=
  cov.alongMap_pullback f hf hX

/-- **Covariant differentiation along a map in a local frame.** If `g x` lies in the base set of
a trivialization of `B` with local frame `(eᵢ)`, and `V = ∑ cᵢ (eᵢ ∘ g)` is a section along `g`
differentiable at `x`, then `∇_v V = ∑ (dcᵢ(v) eᵢ(g x) + cᵢ(x) ∇_{dg(v)} eᵢ)`. -/
theorem alongMap_eq_sum_localFrame {g : N → M} {V : ∀ y, B (g y)} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι 𝕜 F₀) {a : M} {x : N} (hg : MDifferentiableAt J I g x)
    (hV : MDifferentiableAt J (I.prod 𝓘(𝕜, F₀)) (fun y ↦ TotalSpace.mk' F₀ (g y) (V y)) x)
    (ha : g x ∈ (trivializationAt F₀ B a).baseSet) (v : TangentSpace J x) :
    cov.alongMap J g V x v = ∑ i,
      (mvfderiv J (fun y ↦ b.repr (sectionCoord 𝕜 (F := F₀) g V a y) i) x v •
          (trivializationAt F₀ B a).localFrame b i (g x) +
        b.repr (sectionCoord 𝕜 (F := F₀) g V a x) i •
          cov ((trivializationAt F₀ B a).localFrame b i) (g x) (mfderiv J I g x v)) := by
  let e := trivializationAt F₀ B a
  let c i := fun y ↦ b.repr (sectionCoord 𝕜 (F := F₀) g V a y) i
  have hc (i) : MDifferentiableAt J 𝓘(𝕜, 𝕜) (c i) x :=
    mdifferentiableAt_repr_sectionCoord g V b (mdifferentiableAt_sectionCoord g V hV ha) i
  have he (i) : MDifferentiableAt I (I.prod 𝓘(𝕜, F₀)) (T% (e.localFrame b i)) (g x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds ha)
  have hcoord (i) := mdifferentiableAt_sectionCoord g (fun y ↦ e.localFrame b i (g y))
    ((he i).comp x hg) (mem_baseSet_trivializationAt F₀ B (g x))
  rw [cov.alongMap_congr g V
      (eventually_eq_sum_repr_sectionCoord_smul_localFrame g V b hg.continuousAt ha),
    cov.alongMap_fun_sum, sum_apply]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cov.alongMap_fun_smul g _ (c i) (hc i) (hcoord i), cov.alongMap_pullback g hg (he i)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, add_comm, c, e]
  · intro i _
    simpa only [sectionCoord_fun_smul] using (hc i).smul (hcoord i)

end CovariantDerivative

/-! ### Smoothness of the pullback connection -/

namespace CovariantDerivative

open Filter TauCeti.Manifold
open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] [ContMDiffVectorBundle ∞ F₀ B I]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  (cov : CovariantDerivative I F₀ B) [ContMDiffCovariantDerivative cov ∞]

/-- **Smoothness of covariant differentiation along a map.** For a smooth connection on `B`, a map
`g`, a section `V` of `B` along `g` and a vector field `X` on the source, all smooth at `x`, the
section `y ↦ ∇_{X y} V` along `g` is smooth at `x`. This is the form for arbitrary bundles and
smooth data of `CovariantDerivative.contMDiffAt_alongMap_apply`, which treats tangent fields along
`g` with finite regularity. -/
theorem contMDiffAt_alongMap_apply_of_contMDiffAt {g : N → M} {V : ∀ y, B (g y)} {x : N}
    (hg : ContMDiffAt J I ∞ g x)
    (hV : ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) ∞ (fun y ↦ TotalSpace.mk' F₀ (g y) (V y)) x)
    {X : Π y : N, TangentSpace J y} (hX : CMDiffAt ∞ (T% X) x) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) ∞
      (fun y ↦ TotalSpace.mk' F₀ (g y) (cov.alongMap J g V y (X y))) x := by
  have : ContMDiffVectorBundle 1 F₀ B I := .of_le (n := ∞) (by simp)
  let e := trivializationAt F₀ B (g x)
  let b := Module.finBasis ℝ F₀
  have ha : g x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (g x)
  -- The coefficients `cᵢ` of `V` in the local frame `(eᵢ)` of `e`.
  let c i := fun y ↦ b.repr (sectionCoord ℝ (F := F₀) g V (g x) y) i
  have hc (i) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ (c i) x :=
    (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (contMDiffAt_sectionCoord g V hV ha)
  -- The covariant derivative of `eᵢ` along `dg(X)`, a section along `g`.
  have hcov (i) : ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) ∞ (fun y ↦ TotalSpace.mk' F₀ (g y)
      (cov (e.localFrame b i) (g y) (mfderiv J I g y (X y)))) x := by
    have : ContMDiffCovariantDerivativeOn F₀ ∞ cov.toFun e.baseSet :=
      cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) e.open_baseSet
    have : ContMDiffVectorBundle (∞ + 1) F₀ B I :=
      by simpa using (inferInstance : ContMDiffVectorBundle ∞ F₀ B I)
    have hϕ := ((ContMDiffCovariantDerivativeOn.contMDiff (cov := cov.toFun)
      (e.contMDiffOn_localFrame_baseSet (∞ + 1) b i)).contMDiffAt
        (e.open_baseSet.mem_nhds ha)).comp x hg
    exact hϕ.clm_bundle_apply ((hg.contMDiffAt_tangentMap (m := ∞) (by simp)).comp x hX)
  -- Near `x`, the coordinates of `∇_X V` in `e` are those of `∑ (dcᵢ(X) eᵢ + cᵢ ∇_{dg(X)} eᵢ)`.
  have heq : sectionCoord ℝ (F := F₀) g (fun y ↦ cov.alongMap J g V y (X y)) (g x) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, (mvfderiv J (c i) y (X y) • b i + c i y • sectionCoord ℝ (F := F₀) g
        (fun y ↦ cov (e.localFrame b i) (g y) (mfderiv J I g y (X y))) (g x) y) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds ha),
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hV.of_le (by simp)),
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hg.of_le (by simp))]
      with y hy hVy hgy
    rw [sectionCoord_apply, cov.alongMap_eq_sum_localFrame b (hgy.mdifferentiableAt one_ne_zero)
      (hVy.mdifferentiableAt one_ne_zero) hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul, sectionCoord_apply, e.localFrame_apply_of_mem_baseSet b hy,
      basisAt_apply b hy, e.continuousLinearMapAt_symmL hy]
    simp only [c, e, sectionCoord_apply]
  rw [← contMDiffWithinAt_univ]
  refine (contMDiffWithinAt_sectionCoord_iff g _ hg.contMDiffWithinAt ha).1 ?_
  rw [contMDiffWithinAt_univ]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  refine contMDiffAt_finsetSum fun i _ ↦ ?_
  exact ((((hc i).contMDiffAt_mvfderiv_apply (p := (X x : TangentBundle J N)) (by simp)).comp x
    hX).smul contMDiffAt_const).add ((hc i).smul (contMDiffAt_sectionCoord g _ (hcov i) ha))

/-- **The pullback of a smooth connection along a smooth map is smooth.** -/
theorem contMDiffCovariantDerivative_pullback [FiniteDimensional ℝ F] [T2Space N]
    {f : C(N, M)} (hf : ContMDiff J I ∞ f) :
    ContMDiffCovariantDerivative (cov.pullback (J := J) f) ∞ := by
  have : ContMDiffVectorBundle ∞ F₀ ((f : N → M) *ᵖ B) J :=
    Bundle.Pullback.contMDiffVectorBundle hf
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  rw [contMDiffOn_univ] at hσ ⊢
  -- Test against smooth vector fields `X`, and read sections of `f *ᵖ B` as sections along `f`.
  refine (contMDiff_hom_iff _).2 fun X hX x ↦ ?_
  rw [Bundle.Pullback.contMDiffAt_iff f (hf x)]
  refine ⟨contMDiffAt_id, ?_⟩
  exact cov.contMDiffAt_alongMap_apply_of_contMDiffAt (hf x)
    ((Bundle.Pullback.contMDiffAt_iff f (hf x)).1 (hσ.of_le (by simp) x)).2 (hX x)

end CovariantDerivative
