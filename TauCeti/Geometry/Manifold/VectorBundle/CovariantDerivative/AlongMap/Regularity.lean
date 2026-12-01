/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Regularity of covariant differentiation along maps

A fixed target trivialization computes the covariant derivative of a section of a vector bundle
along a map: in the trivialization `e` of the bundle and the tangent trivialization at a point
`a` of the target, the coordinate reading of the derivative is `dg + Γ(g, dφ)`, where `g` is the
coordinate reading of the section, `φ` the chart reading of the map and `Γ` the Christoffel map
of the connection in these trivializations
(`CovariantDerivative.alongMap_apply_of_mem_baseSet_bundle`). Hence differentiating a `C^(n+1)`
section along a `C^n` vector field gives a `C^n` section along the map
(`CovariantDerivative.contMDiffAt_alongMap_apply_bundle`); for tangent fields along a map these
are `CovariantDerivative.alongMap_apply_of_mem_baseSet` and
`CovariantDerivative.contMDiffAt_alongMap_apply`. This gives regularity up to the boundary of the
source, since the frame expansion uses the full manifold derivative and does not require a curve
through the source point.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 2.
-/

public section

open Bundle FiberBundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  {f : M → N} {V : Π y : M, TangentSpace J (f y)} {x : M} {a : N}

section Bundle

variable {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {B : N → Type*} [TopologicalSpace (TotalSpace F₀ B)]
  [∀ y, AddCommGroup (B y)] [∀ y, Module ℝ (B y)] [∀ y, TopologicalSpace (B y)]
  [∀ y, IsTopologicalAddGroup (B y)] [∀ y, ContinuousSMul ℝ (B y)]
  [FiberBundle F₀ B] [VectorBundle ℝ F₀ B]
  {W : Π y : M, B (f y)}

section Coordinates

variable [IsManifold J 2 N] [ContMDiffVectorBundle 1 F₀ B J] (cov : CovariantDerivative J F₀ B)

omit [FiniteDimensional ℝ F] in
/-- In a fixed bundle trivialization `e` and the tangent trivialization at `a`, the covariant
derivative of a section `W` along a map `f` is the derivative of the coordinate reading `g` of `W`
plus the bundle Christoffel map applied to `g` and to the derivative of the chart reading of `f`. -/
theorem alongMap_apply_of_mem_baseSet_bundle
    (hW : MDifferentiableAt I (J.prod 𝓘(ℝ, F₀)) (fun y ↦ TotalSpace.mk' F₀ (f y) (W y)) x)
    (ha : f x ∈ (trivializationAt F₀ B a).baseSet)
    (haT : f x ∈ (trivializationAt F (TangentSpace J) a).baseSet) (v : TangentSpace I x) :
    let e := trivializationAt F₀ B a
    let g := sectionCoord ℝ (F := F₀) f W a
    cov.alongMap I f W x v = e.symmL ℝ (f x) (mvfderiv I g x v +
      bundleChristoffelMap (Module.finBasis ℝ F₀) (trivializationAt F (TangentSpace J) a)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (g x)
          (mvfderiv I (extChartAt J a ∘ f) x v)) := by
  classical
  dsimp only
  have hp := Bundle.contMDiffAt_proj (IB := J) (F := F₀) (n := 1) B
    (p := TotalSpace.mk' F₀ (f x) (W x))
  have hf := (hp.mdifferentiableAt one_ne_zero).comp x hW
  let e := trivializationAt F₀ B a
  let eT := trivializationAt F (TangentSpace J) a
  let b := Module.finBasis ℝ F₀
  let g := sectionCoord ℝ (F := F₀) f W a
  let X := e.localFrame b
  let c i := (b.coord i).toContinuousLinearMap ∘ g
  let w := mfderiv I J f x v
  let u := eT.continuousLinearMapAt ℝ (f x) w
  have hg : MDifferentiableAt I 𝓘(ℝ, F₀) g x :=
    mdifferentiableAt_sectionCoord f W hW ha
  have hX (i) : MDifferentiableAt J (J.prod 𝓘(ℝ, F₀)) (T% (X i)) (f x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds ha)
  have hc (i) : MDifferentiableAt I 𝓘(ℝ, ℝ) (c i) x :=
    mdifferentiableAt_repr_sectionCoord f W b hg i
  have hWeq : ∀ᶠ y in 𝓝 x, W y = ∑ i, c i y • X i (f y) :=
    eventually_eq_sum_repr_sectionCoord_smul_localFrame f W b hf.continuousAt ha
  have hread : mvfderiv I (extChartAt J a ∘ f) x v = u := by
    rw [mvfderiv_comp_apply x (mdifferentiableAt_extChartAt haT) hf]
    exact congrArg (fun L : TangentSpace J (f x) →L[ℝ] F ↦ L w)
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := J) haT).symm
  have hsum : ∑ i, mvfderiv I (c i) x v • X i (f x) = e.symmL ℝ (f x) (mvfderiv I g x v) := by
    conv_rhs => rw [← b.sum_repr (mvfderiv I g x v), map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [c, X]
      rw [(b.coord i).toContinuousLinearMap.mvfderiv_comp_apply hg v, map_smul,
        symmL_basis_eq_localFrame b ha]
      simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, e]
  have hΓ : e.symmL ℝ (f x) (bundleChristoffelMap b eT
      (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (g x) u) =
        ∑ i, c i x • cov (X i) (f x) w := by
    rw [symmL_bundleChristoffelMap_eq_sum b eT _ ha, eT.symmL_continuousLinearMapAt haT w]
    simp only [c, X, Function.comp_apply, LinearMap.coe_toContinuousLinearMap', e]
  have hcoord (i) := mdifferentiableAt_sectionCoord f (fun y ↦ X i (f y)) ((hX i).comp x hf)
    (mem_baseSet_trivializationAt F₀ B (f x))
  rw [cov.alongMap_congr f W hWeq, cov.alongMap_fun_sum, sum_apply,
    hread, map_add, ← hsum, hΓ, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cov.alongMap_fun_smul f _ (c i) (hc i) (hcoord i), cov.alongMap_pullback f hf (hX i)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, add_comm, w]
  · intro i _
    simpa only [sectionCoord_fun_smul] using (hc i).smul (hcoord i)

omit [FiniteDimensional ℝ F] in
/-- Near `x`, the covariant derivative along `f` of a `C¹` section `W` in the direction of a
vector field `Y`, read in the trivializations of the bundle and of the tangent bundle at `f x`, is
`dg(Y) + Γ(g, dφ(Y))`. Here `g` and `φ` are the readings of `W` and of `f`, and `Γ` is the bundle
Christoffel map in these trivializations. -/
theorem sectionCoord_alongMap_eventuallyEq_bundle [IsManifold I 1 M]
    (hW : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) 1 (fun y ↦ TotalSpace.mk' F₀ (f y) (W y)) x)
    (Y : Π y : M, TangentSpace I y) :
    letI e := trivializationAt F₀ B (f x)
    letI Γ := bundleChristoffelMap (Module.finBasis ℝ F₀)
      (trivializationAt F (TangentSpace J) (f x)) (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI g := sectionCoord ℝ (F := F₀) f W (f x)
    sectionCoord ℝ (F := F₀) f (fun y ↦ cov.alongMap I f W y (Y y)) (f x) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I g y (Y y) +
        Γ (f y) (g y) (mvfderiv I (extChartAt J (f x) ∘ f) y (Y y)) := by
  let e := trivializationAt F₀ B (f x)
  let eT := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hf : ContinuousAt f x :=
    ((Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hW).continuousAt
  have hW₁ := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hW
  filter_upwards [hf.preimage_mem_nhds (e.open_baseSet.mem_nhds he),
    hf.preimage_mem_nhds (eT.open_baseSet.mem_nhds heT), hW₁] with y hy hyT hWy
  rw [sectionCoord_apply,
    cov.alongMap_apply_of_mem_baseSet_bundle (hWy.mdifferentiableAt one_ne_zero) hy hyT,
    e.continuousLinearMapAt_symmL hy]

end Coordinates

variable [IsManifold I 1 M] [IsManifold J ∞ N] [T2Space N] [ContMDiffVectorBundle ∞ F₀ B J]
  (cov : CovariantDerivative J F₀ B)
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]

/-- Differentiating a section along a map loses one derivative of the map and the section. This
also holds at boundary and corner points of the source. -/
theorem contMDiffAt_alongMap_apply_bundle
    (hW : ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) (n + 1) (fun y ↦ TotalSpace.mk' F₀ (f y) (W y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt n (T% X) x) :
    ContMDiffAt I (J.prod 𝓘(ℝ, F₀)) n
      (fun y ↦ TotalSpace.mk' F₀ (f y) (cov.alongMap I f W y (X y))) x := by
  let e := trivializationAt F₀ B (f x)
  let eT := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F₀ B (f x)
  have heT : f x ∈ eT.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hn : n + 1 ≤ ∞ := by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 by simp]
    gcongr
    exact ENat.LEInfty.out
  have : IsManifold J (n + 1) N := .of_le hn
  have : ContMDiffVectorBundle (n + 1) F₀ B J := .of_le hn
  have : ContMDiffVectorBundle n F₀ B J := .of_le (le_self_add.trans hn)
  have : ContMDiffVectorBundle n F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have hf : ContMDiffAt I J (n + 1) f x :=
    (Bundle.contMDiffAt_proj (IB := J) (F := F₀) B).comp x hW
  have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := n) e.open_baseSet
  have hΓ := (TauCeti.Manifold.contMDiffOn_bundleChristoffelMap (n := n) (Module.finBasis ℝ F₀) eT
    (cov.isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
      ((e.open_baseSet.inter eT.open_baseSet).mem_nhds ⟨he, heT⟩)
  have hfn := hf.of_le (show n ≤ n + 1 from le_self_add)
  have hg := contMDiffAt_sectionCoord f W hW he
  have hφ : ContMDiffAt I 𝓘(ℝ, F) (n + 1) (extChartAt J (f x) ∘ f) x :=
    contMDiffAt_extChartAt.comp x hf
  have hdg := (hg.contMDiffAt_mvfderiv_apply (p := (X x : TangentBundle I M)) le_rfl).comp x hX
  have hdφ := (hφ.contMDiffAt_mvfderiv_apply (p := (X x : TangentBundle I M)) le_rfl).comp x hX
  refine ContMDiffWithinAt.contMDiffAt (s := Set.univ) ?_ Filter.univ_mem
  apply (contMDiffWithinAt_sectionCoord_iff f _ hfn.contMDiffWithinAt he).1
  refine (hdg.add (((hΓ.comp x hfn).clm_apply (hg.of_le le_self_add)).clm_apply hdφ))
    |>.congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
  exact cov.sectionCoord_alongMap_eventuallyEq_bundle (hW.of_le le_add_self) X

end Bundle

section Coordinates

variable [IsManifold J 2 N]
  (cov : CovariantDerivative J F (TangentSpace J : N → Type _))

/-- In a fixed target tangent trivialization, the covariant derivative along a map is the
derivative of the coordinate reading plus the Christoffel term in that trivialization. -/
theorem alongMap_apply_of_mem_baseSet
    (hV : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    (ha : f x ∈ (trivializationAt F (TangentSpace J) a).baseSet) (v : TangentSpace I x) :
    let e := trivializationAt F (TangentSpace J) a
    let g := sectionCoord ℝ (F := F) f V a
    cov.alongMap I f V x v = e.symmL ℝ (f x) (mvfderiv I g x v +
      christoffelMap (e := e) (Module.finBasis ℝ F)
        (cov.isCovariantDerivativeOn (s := e.baseSet)) (f x) (g x)
          (mvfderiv I (extChartAt J a ∘ f) x v)) := by
  dsimp only
  rw [christoffelMap_eq_bundleChristoffelMap]
  exact cov.alongMap_apply_of_mem_baseSet_bundle hV ha ha v

/-- Near `x`, the covariant derivative along `f` of a `C¹` tangent field `V` in the direction of a
vector field `Y`, read in the chart of `N` at `f x`, is `dw(Y) + Γ(w, dφ(Y))`. Here `w` and `φ` are
the chart readings of `V` and of `f`, and `Γ` is the Christoffel map of the chart. -/
theorem sectionCoord_alongMap_eventuallyEq [IsManifold I 1 M]
    (hV : ContMDiffAt I J.tangent 1 (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    (Y : Π y : M, TangentSpace I y) :
    letI e := trivializationAt F (TangentSpace J) (f x)
    letI Γ := christoffelMap (e := e) (Module.finBasis ℝ F)
      (cov.isCovariantDerivativeOn (s := e.baseSet))
    letI w := sectionCoord ℝ (F := F) f V (f x)
    sectionCoord ℝ (F := F) f (fun y ↦ cov.alongMap I f V y (Y y)) (f x) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I w y (Y y) +
        Γ (f y) (w y) (mvfderiv I (extChartAt J (f x) ∘ f) y (Y y)) := by
  rw [christoffelMap_eq_bundleChristoffelMap]
  exact cov.sectionCoord_alongMap_eventuallyEq_bundle hV Y

end Coordinates

variable [IsManifold I 1 M] [IsManifold J ∞ N] [T2Space N]
  (cov : CovariantDerivative J F (TangentSpace J : N → Type _))
  {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]

/-- Differentiating a tangent field along a map loses one derivative of the map and field.
This also holds at boundary and corner points of the source. -/
theorem contMDiffAt_alongMap_apply
    (hV : ContMDiffAt I J.tangent (n + 1) (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    {X : Π y : M, TangentSpace I y} (hX : CMDiffAt n (T% X) x) :
    ContMDiffAt I J.tangent n
      (fun y ↦ TotalSpace.mk' F (f y) (cov.alongMap I f V y (X y))) x :=
  cov.contMDiffAt_alongMap_apply_bundle hV hX

/-- Differentiating a tangent field `V` along `f` which is `C²` at `x` (as a map into the tangent
bundle), in the direction of a vector field differentiable at `x`, gives a field along `f`
differentiable at `x`. This also holds at boundary and corner points of the source. -/
theorem mdifferentiableAt_alongMap_apply (hn : 1 ≤ n)
    (hV : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (V y)) x)
    {X : Π y : M, TangentSpace I y}
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x) :
    MDifferentiableAt I J.tangent
      (fun y ↦ TotalSpace.mk' F (f y) (cov.alongMap I f V y (X y))) x := by
  let e := trivializationAt F (TangentSpace J) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have : IsManifold J (2 + 1) N := .of_le (n := ∞) (by simp)
  have : IsManifold J (n + 1 + 1) N := .of_le (n := ∞) (by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 + 1 by simp]
    gcongr
    exact ENat.LEInfty.out)
  have : ContMDiffVectorBundle 2 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle (n + 1) F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have hf : ContMDiffAt I J 2 f x :=
    (Bundle.contMDiffAt_proj (IB := J) (F := F) (TangentSpace J)).comp x hV
  have hfd : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  have hw := contMDiffAt_sectionCoord f V hV he
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 (extChartAt J (f x) ∘ f) x :=
    contMDiffAt_extChartAt.comp x hf
  have := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := n) e.open_baseSet
  have hΓ := ((contMDiffOn_christoffelMap (e := e) (n := n) (Module.finBasis ℝ F)
    (cov.isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
      (e.open_baseSet.mem_nhds he)).mdifferentiableAt (zero_lt_one.trans_le hn).ne'
  refine (mdifferentiableAt_sectionCoord_iff f _ hfd he).1 ?_
  exact ((TauCeti.mdifferentiableAt_mvfderiv_apply hw le_rfl hX).add
    (((hΓ.comp x hfd).clm_apply (hw.mdifferentiableAt (by norm_num))).clm_apply
      (TauCeti.mdifferentiableAt_mvfderiv_apply hφ le_rfl hX))).congr_of_eventuallyEq
    (cov.sectionCoord_alongMap_eventuallyEq (hV.of_le (by norm_num)) X)

end CovariantDerivative
