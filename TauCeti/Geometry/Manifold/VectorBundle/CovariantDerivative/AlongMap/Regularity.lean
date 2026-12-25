/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Regularity of covariant differentiation along maps

For a section `V = ∑ cᵢ (eᵢ ∘ g)` of a bundle `B` along a map `g`, written in a local frame
`(eᵢ)` of `B`, covariant differentiation along `g` is

`∇_v V = ∑ (dcᵢ(v) eᵢ(g x) + cᵢ(x) ∇_{dg(v)} eᵢ)`

(`CovariantDerivative.alongMap_eq_sum_localFrame`). Hence differentiating along a `C^(n + 1)` map
a section which is `C^(n + 1)`, in the direction of a `C^n` vector field, gives a `C^n` section
(`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`). It is enough that the connection
is `C^n` on some neighbourhood of the image point contained in the base set of the preferred
trivialization of `B` there
(`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffCovariantDerivativeOn`).

Fixed trivializations of `B` and of the tangent bundle of the target compute the covariant
derivative along a map as `dw + Γ(w, dφ)`, with `w` the coordinate reading of the section, `φ` the
chart reading of the map and `Γ` the bundle Christoffel map
(`CovariantDerivative.alongMap_apply_of_mem_baseSet`). This gives regularity up to the boundary of
the source (`CovariantDerivative.mdifferentiableAt_alongMap_apply`), since the frame expansion uses
the full manifold derivative and does not require a curve through the source point.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 2.
-/

public section

open Bundle FiberBundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

open TauCeti.Manifold

section Frame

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
  (cov : CovariantDerivative I F₀ B)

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

end Frame

section Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : M → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
  [∀ x, IsTopologicalAddGroup (B x)] [∀ x, ContinuousSMul ℝ (B x)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B]
  {F G N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  (cov : CovariantDerivative I F₀ B) {n : ℕ∞ω}
  [ContMDiffVectorBundle 1 F₀ B I] [ContMDiffVectorBundle (n + 1) F₀ B I]

/-- **Regularity of covariant differentiation along a map**, for a connection known to be `C^n`
on a neighbourhood `u` of `g x` contained in the base set of the preferred trivialization at `g x`.
For a map `g` and a section `V` of `B` along `g` which are `C^(n + 1)` at `x`, and a vector field
`X` on the source which is `C^n` at `x`, the section `y ↦ ∇_{X y} V` along `g` is `C^n` at `x`. The
manifolds need not be Hausdorff. For a connection which is `C^n` on a Hausdorff manifold see
`contMDiffAt_alongMap_apply_of_contMDiffAt`. -/
theorem contMDiffAt_alongMap_apply_of_contMDiffCovariantDerivativeOn [IsManifold I 1 M]
    {g : N → M} {V : ∀ y, B (g y)} {x : N} {u : Set M} (hu : u ∈ 𝓝 (g x))
    (hue : u ⊆ (trivializationAt F₀ B (g x)).baseSet)
    (hcov : ContMDiffCovariantDerivativeOn F₀ n cov.toFun u)
    (hg : ContMDiffAt J I (n + 1) g x)
    (hV : ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) (n + 1) (fun y ↦ TotalSpace.mk' F₀ (g y) (V y)) x)
    {X : Π y : N, TangentSpace J y} (hX : CMDiffAt n (T% X) x) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) n
      (fun y ↦ TotalSpace.mk' F₀ (g y) (cov.alongMap J g V y (X y))) x := by
  have : ContMDiffVectorBundle n F₀ B I := .of_le (n := n + 1) le_self_add
  have hgn : ContMDiffAt J I n g x := hg.of_le le_self_add
  let e := trivializationAt F₀ B (g x)
  let b := Module.finBasis ℝ F₀
  have ha : g x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (g x)
  -- The coefficients `cᵢ` of `V` in the local frame `(eᵢ)` of `e`.
  let c i := fun y ↦ b.repr (sectionCoord ℝ (F := F₀) g V (g x) y) i
  have hc (i) : ContMDiffAt J 𝓘(ℝ, ℝ) (n + 1) (c i) x :=
    (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (contMDiffAt_sectionCoord g V hV ha)
  -- The covariant derivative of `eᵢ` along `dg(X)`, a section along `g`.
  have hsec (i) : ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) n (fun y ↦ TotalSpace.mk' F₀ (g y)
      (cov (e.localFrame b i) (g y) (mfderiv J I g y (X y)))) x := by
    have hϕ := ((ContMDiffCovariantDerivativeOn.contMDiff (cov := cov.toFun)
      ((e.contMDiffOn_localFrame_baseSet (n + 1) b i).mono hue)).contMDiffAt hu).comp x hgn
    exact hϕ.clm_bundle_apply ((hg.contMDiffAt_tangentMap (m := n) le_rfl).comp x hX)
  -- Near `x`, the coordinates of `∇_X V` in `e` are those of `∑ (dcᵢ(X) eᵢ + cᵢ ∇_{dg(X)} eᵢ)`.
  have heq : sectionCoord ℝ (F := F₀) g (fun y ↦ cov.alongMap J g V y (X y)) (g x) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, (mvfderiv J (c i) y (X y) • b i + c i y • sectionCoord ℝ (F := F₀) g
        (fun y ↦ cov (e.localFrame b i) (g y) (mfderiv J I g y (X y))) (g x) y) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds ha),
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hV.of_le le_add_self),
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hg.of_le le_add_self)]
      with y hy hVy hgy
    rw [sectionCoord_apply, cov.alongMap_eq_sum_localFrame b (hgy.mdifferentiableAt one_ne_zero)
      (hVy.mdifferentiableAt one_ne_zero) hy, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul, sectionCoord_apply, e.localFrame_apply_of_mem_baseSet b hy,
      basisAt_apply b hy, e.continuousLinearMapAt_symmL hy]
    simp only [c, e, sectionCoord_apply]
  rw [← contMDiffWithinAt_univ]
  refine (contMDiffWithinAt_sectionCoord_iff g _ hgn.contMDiffWithinAt ha).1 ?_
  rw [contMDiffWithinAt_univ]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  refine contMDiffAt_finsetSum fun i _ ↦ ?_
  exact ((((hc i).contMDiffAt_mvfderiv_apply (p := (X x : TangentBundle J N)) le_rfl).comp x
    hX).smul contMDiffAt_const).add
      (((hc i).of_le le_self_add).smul (contMDiffAt_sectionCoord g _ (hsec i) ha))

/-- **Regularity of covariant differentiation along a map.** For a `C^n` connection on a
`C^(n + 1)` bundle `B`, a map `g` and a section `V` of `B` along `g` which are `C^(n + 1)` at `x`,
and a vector field `X` on the source which is `C^n` at `x`, the section `y ↦ ∇_{X y} V` along `g`
is `C^n` at `x`. This also holds at boundary and corner points of the source. -/
theorem contMDiffAt_alongMap_apply_of_contMDiffAt [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]
    {g : N → M} {V : ∀ y, B (g y)} {x : N}
    (hg : ContMDiffAt J I (n + 1) g x)
    (hV : ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) (n + 1) (fun y ↦ TotalSpace.mk' F₀ (g y) (V y)) x)
    {X : Π y : N, TangentSpace J y} (hX : CMDiffAt n (T% X) x) :
    ContMDiffAt J (I.prod 𝓘(ℝ, F₀)) n
      (fun y ↦ TotalSpace.mk' F₀ (g y) (cov.alongMap J g V y (X y))) x :=
  cov.contMDiffAt_alongMap_apply_of_contMDiffCovariantDerivativeOn
    ((trivializationAt F₀ B (g x)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F₀ B (g x)))
    subset_rfl
    (cov.contMDiffCovariantDerivativeOn_of_isOpen (trivializationAt F₀ B (g x)).open_baseSet)
    hg hV hX

end Bundle

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N} {x : M} {a : N}

section TargetBundle

variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : N → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ y, AddCommGroup (B y)] [∀ y, Module ℝ (B y)] [∀ y, TopologicalSpace (B y)]
  [∀ y, IsTopologicalAddGroup (B y)] [∀ y, ContinuousSMul ℝ (B y)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B] {V : Π y : M, B (f y)}

section Coordinates

variable [IsManifold J 1 N] [ContMDiffVectorBundle 1 F₀ B J]
  (cov : CovariantDerivative J F₀ B)

/-- **Covariant differentiation along a map in fixed trivializations.** Let `e` be the preferred
trivialization of `B` and `eT` the preferred tangent trivialization of the target at a point `a`,
with `f x` in both base sets. The covariant derivative along `f` is the derivative of the
coordinate reading `g` of `V` in `e`, plus the bundle Christoffel map of `e` and `eT` applied to
`g` and to the derivative of the chart reading of `f`. -/
theorem alongMap_apply_of_mem_baseSet
    (hV : MDifferentiableAt I (J.prod 𝓘(ℝ, F₀)) (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x)
    (ha : f x ∈ (trivializationAt F₀ B a).baseSet)
    (haT : f x ∈ (trivializationAt F (TangentSpace J) a).baseSet) (v : TangentSpace I x) :
    let e := trivializationAt F₀ B a
    let g := sectionCoord ℝ (F := F₀) f V a
    cov.alongMap I f V x v = e.symmL ℝ (f x) (mvfderiv I g x v +
      bundleChristoffelMap (e := e) (Module.finBasis ℝ F₀) (trivializationAt F (TangentSpace J) a)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (g x)
          (mvfderiv I (extChartAt J a ∘ f) x v)) := by
  classical
  dsimp only
  have hp := Bundle.contMDiffAt_proj (IB := J) (F := F₀) (n := 1) B
    (p := TotalSpace.mk' F₀ (f x) (V x))
  have hf := (hp.mdifferentiableAt one_ne_zero).comp x hV
  let e := trivializationAt F₀ B a
  let eT := trivializationAt F (TangentSpace J) a
  let b := Module.finBasis ℝ F₀
  let g := sectionCoord ℝ (F := F₀) f V a
  let X := e.localFrame b
  let c i := (b.coord i).toContinuousLinearMap ∘ g
  let w := mfderiv I J f x v
  let u := eT.continuousLinearMapAt ℝ (f x) w
  have hg : MDifferentiableAt I 𝓘(ℝ, F₀) g x :=
    mdifferentiableAt_sectionCoord f V hV ha
  have hread : mvfderiv I (extChartAt J a ∘ f) x v = u := by
    rw [mvfderiv_comp_apply x (mdifferentiableAt_extChartAt haT) hf]
    exact congrArg (fun L : TangentSpace J (f x) →L[ℝ] F ↦ L w)
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := J) haT).symm
  have hsum : ∑ i, mvfderiv I (c i) x v • X i (f x) =
      e.symmL ℝ (f x) (mvfderiv I g x v) := by
    conv_rhs => rw [← b.sum_repr (mvfderiv I g x v), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [c, X]
      rw [(b.coord i).toContinuousLinearMap.mvfderiv_comp_apply hg v, map_smul,
        symmL_basis_eq_localFrame b]
      simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, e]
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have hΓ : e.symmL ℝ (f x) (bundleChristoffelMap b eT hcov (f x) (g x) u) =
      ∑ i, c i x • cov (X i) (f x) w := by
    rw [symmL_bundleChristoffelMap_eq_sum b eT hcov ha, eT.symmL_continuousLinearMapAt haT w]
    simp only [c, X, Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [cov.alongMap_eq_sum_localFrame (g := f) b hf hV ha v, hread, map_add, ← hsum, hΓ,
    ← Finset.sum_add_distrib]
  simp only [c, X, w, e, g, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply]

/-- Near `x`, the covariant derivative along `f` of a `C¹` section `V` of `B` along `f` in the
direction of any tangent vector `v`, read in the preferred trivialization of `B` at `f x`, is
`dw(v) + Γ(w, dφ(v))`. Here `w` is the coordinate reading of `V`, `φ` the chart reading of `f`, and
`Γ` the bundle Christoffel map of the preferred trivializations of `B` and of the tangent bundle
at `f x`. -/
theorem eventually_continuousLinearMapAt_alongMap_eq [IsManifold I 1 M]
    (hV : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 1 (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x) :
    letI e := trivializationAt F₀ B (f x)
    letI Γ := bundleChristoffelMap (e := e) (Module.finBasis ℝ F₀)
      (trivializationAt F (TangentSpace J) (f x)) (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI w := sectionCoord ℝ (F := F₀) f V (f x)
    ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      e.continuousLinearMapAt ℝ (f y) (cov.alongMap I f V y v) = mvfderiv I w y v +
        Γ (f y) (w y) (mvfderiv I (extChartAt J (f x) ∘ f) y v) := by
  let e := trivializationAt F₀ B (f x)
  let eT := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hf : ContinuousAt f x :=
    ((Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hV).continuousAt
  have hV₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hV
  filter_upwards [hf.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
    hf.preimage_mem_nhds (eT.open_baseSet.mem_nhds heT), hV₁] with y hy hyT hVy v
  rw [cov.alongMap_apply_of_mem_baseSet (hVy.mdifferentiableAt one_ne_zero) hy hyT,
    e.continuousLinearMapAt_symmL hy]

/-- Near `x`, the covariant derivative along `f` of a `C¹` section `V` of `B` along `f` in the
direction of a vector field `Y`, read in the preferred trivialization of `B` at `f x`, is
`dw(Y) + Γ(w, dφ(Y))`. Here `w` is the coordinate reading of `V`, `φ` the chart reading of `f`, and
`Γ` the bundle Christoffel map of the preferred trivializations of `B` and of the tangent bundle
at `f x`. -/
theorem sectionCoord_alongMap_eventuallyEq [IsManifold I 1 M]
    (hV : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 1 (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x)
    (Y : Π y : M, TangentSpace I y) :
    letI e := trivializationAt F₀ B (f x)
    letI Γ := bundleChristoffelMap (e := e) (Module.finBasis ℝ F₀)
      (trivializationAt F (TangentSpace J) (f x)) (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI w := sectionCoord ℝ (F := F₀) f V (f x)
    sectionCoord ℝ (F := F₀) f (fun y ↦ cov.alongMap I f V y (Y y)) (f x) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I w y (Y y) +
        Γ (f y) (w y) (mvfderiv I (extChartAt J (f x) ∘ f) y (Y y)) :=
  (cov.eventually_continuousLinearMapAt_alongMap_eq hV).mono fun y h ↦ by
    rw [sectionCoord_apply]; exact h (Y y)

end Coordinates

variable [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold J ∞ N] [T2Space N]
  [ContMDiffVectorBundle ∞ F₀ B J]
  (cov : CovariantDerivative J F₀ B)
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]

/-- Differentiating a section `V` of `B` along `f` which is `C²` at `x` (as a map into the total
space), in the direction of a vector field differentiable at `x`, gives a section along `f`
differentiable at `x`. This also holds at boundary and corner points of the source. -/
theorem mdifferentiableAt_alongMap_apply (hn : 1 ≤ n)
    (hV : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 2 (fun y ↦ TotalSpace.mk' F₀ (f y) (V y)) x)
    {X : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x) :
    MDifferentiableAt I (J.prod 𝓘(ℝ, F₀))
      (fun y ↦ TotalSpace.mk' F₀ (f y) (cov.alongMap I f V y (X y))) x := by
  let e := trivializationAt F₀ B (f x)
  let eT := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hn₁ : n + 1 ≤ ∞ := by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 by simp]
    gcongr
    exact ENat.LEInfty.out
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have : IsManifold J (n + 1) N := .of_le hn₁
  have : ContMDiffVectorBundle 1 F₀ B J := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 2 F₀ B J := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (n + 1) F₀ B J := .of_le hn₁
  have : ContMDiffVectorBundle n F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have hf : ContMDiffAt I J 2 f x :=
    (Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hV
  have hfd : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hw := contMDiffAt_sectionCoord f V hV he
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 (extChartAt J (f x) ∘ f) x :=
    contMDiffAt_extChartAt.comp x hf
  have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := n) e.open_baseSet
  have hΓ := ((TauCeti.Manifold.contMDiffOn_bundleChristoffelMap (n := n) (Module.finBasis ℝ F₀)
    eT (cov.isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
      ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨he, heT⟩)).mdifferentiableAt
        (zero_lt_one.trans_le hn).ne'
  refine (mdifferentiableAt_sectionCoord_iff f _ hfd he).1 ?_
  exact ((TauCeti.mdifferentiableAt_mvfderiv_apply hw le_rfl hX).add
    (((hΓ.comp x hfd).clm_apply (hw.mdifferentiableAt (by norm_num))).clm_apply
      (TauCeti.mdifferentiableAt_mvfderiv_apply hφ le_rfl hX))).congr_of_eventuallyEq
    (cov.sectionCoord_alongMap_eventuallyEq (hV.of_le (by norm_num)) X)

end TargetBundle

variable [FiniteDimensional ℝ F] [IsManifold I 1 M] [IsManifold J ∞ N] [T2Space N]
  (cov : CovariantDerivative J F (TangentSpace J : N → Type _))
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]
  {V : Π y : M, TangentSpace J (f y)}

/-- Differentiating a tangent field along a map loses one derivative of the map and field.
This also holds at boundary and corner points of the source. This is the tangent-bundle case of
`CovariantDerivative.contMDiffAt_alongMap_apply_of_contMDiffAt`. -/
theorem contMDiffAt_alongMap_apply
    (hV : ContMDiffAt I J.tangent (n + 1) (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt n (T% X) x) :
    ContMDiffAt I J.tangent n
      (fun y ↦ TotalSpace.mk' F (f y) (cov.alongMap I f V y (X y))) x := by
  have : IsManifold J (n + 1 + 1) N := .of_le (n := ∞) (by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 + 1 by simp]
    gcongr
    exact ENat.LEInfty.out)
  have : ContMDiffVectorBundle (n + 1) F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact cov.contMDiffAt_alongMap_apply_of_contMDiffAt
    ((Bundle.contMDiffAt_proj (IB := J) (F := F) (TangentSpace J)).comp x hV) hV hX

end CovariantDerivative
