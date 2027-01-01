/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Exact
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic
import TauCeti.Algebra.Exact.Split
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.WeakWhitney
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The splitting of the Atiyah sequence by a connection

Let `π : P → B` be a smooth principal bundle whose structure group `G` is a real Lie group with Lie
algebra `𝔤`, and let `0 → ad(P) → TP ⧸ G → TB → 0` be its Atiyah sequence, with injection
`j [x, ξ] = -[ξ♯(x)]` (`TauCeti.AtiyahBundle.adjointInclusion`) and anchor `[v] ↦ dπ v`
(`TauCeti.AtiyahBundle.anchor`). A connection form `A` splits this sequence on both sides.

* **The connection map** `κ : TP ⧸ G → ad(P)` (`TauCeti.AtiyahBundle.connectionMap`) sends the
  class of a tangent vector `v` at `x` to `[x, A_x v]`
  (`TauCeti.AtiyahBundle.connectionMap_mk`). It is well defined because `A` is equivariant, and it
  is a smooth map of vector bundles (`TauCeti.AtiyahBundle.contMDiff_connectionMap`). Since `A`
  reproduces the generators of fundamental vector fields, `κ (j ξ) = -ξ`
  (`TauCeti.AtiyahBundle.connectionMap_adjointInclusion`): with the sign convention for `j`,
  `-κ` is a left inverse of `j`.
* **The horizontal splitting** `s : TB → TP ⧸ G` (`TauCeti.AtiyahBundle.horizontalSplitting`) sends
  a tangent vector `u` of the base to the class of its horizontal lift: if `v` is horizontal, then
  `s (dπ v) = [v]` (`TauCeti.AtiyahBundle.horizontalSplitting_mfderiv_proj`). It is a right
  inverse of the anchor (`TauCeti.AtiyahBundle.anchor_horizontalSplitting`), it is a smooth map of
  vector bundles (`TauCeti.AtiyahBundle.contMDiff_horizontalSplitting`), and it is the unique right
  inverse of the anchor whose image lies in the kernel of `κ`
  (`TauCeti.AtiyahBundle.eq_horizontalSplitting_iff`).

Together they decompose every vector of `TP ⧸ G` as `w = s (anchor w) - j (κ w)`
(`TauCeti.AtiyahBundle.horizontalSplitting_anchor_sub_adjointInclusion_connectionMap`). In
particular a connection form is determined by its horizontal splitting
(`TauCeti.AtiyahBundle.eq_of_horizontalSplitting_eq`).

In the charts at a point `a` of the base, with the preferred section `σₐ` of `P` at `a`, the
connection map reads `(u, X) ↦ A (dσₐ u + X♯)`, the value of `A` on the tangent vector with
invariant coordinates `(u, X)` along `σₐ`; this gives the smoothness of both maps.

## Main definitions

* `TauCeti.AtiyahBundle.connectionMap`: the map `TP ⧸ G → ad(P)` of a connection form.
* `TauCeti.AtiyahBundle.horizontalSplitting`: the map `TB → TP ⧸ G` of a connection form.
* `TauCeti.AtiyahBundle.horizontalSplittingSection`: the section `b ↦ s (X b)` of the Atiyah
  bundle of a smooth vector field `X` on the base.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §11.1, pp. 99–100 (principal connections as splittings of the Atiyah sequence).
* K. C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, London Mathematical
  Society Lecture Note Series 213, Cambridge University Press, 2005, §5.2 (connections in
  transitive Lie algebroids as splittings of the Atiyah sequence).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj fiberCoord)
open TauCeti.PrincipalBundle

namespace TauCeti.AtiyahBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G]
  [ContMDiffFiberBundle ∞ G P IB IG] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-! ### The connection map in charts -/

variable (IB IG G P) in
/-- The connection map of `A` in the charts at `a`, over the point `y` of the base: the value of
`A` on the tangent vector with invariant coordinates `(u, X)` at the point of the preferred section
at `a` over `y`, read in the adjoint module. -/
private def connectionCoord (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (a y : B) : EB × AdjointModule IG G →L[ℝ] AdjointModule IG G :=
  (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap.comp
    ((SmoothForm.degreeOneEquiv A (preferredSection G P a y)).comp (invariantLift IB IG G P a y))

omit [PrincipalBundle G P] [FiniteDimensional ℝ EB] in
private theorem connectionCoord_apply (a y : B) (c : EB × AdjointModule IG G) :
    connectionCoord IB IG G P A a y c =
      AdjointModule.of (A.val (preferredSection G P a y) ![invariantLift IB IG G P a y c]) := by
  rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
  rfl

omit [FiniteDimensional ℝ EB] in
/-- **The connection map in charts.** Along the preferred section `σ` at `a`, the value of an
equivariant form `A` on the tangent vector with the invariant coordinates of `v` is the value of
`A` on `v`, moved by the fibre coordinate of the base point of `v`. -/
private theorem connectionCoord_invariantCoord
    (hA : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v]))
    {a : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P a).baseSet) (hx' : proj G P x ∈ (chartAt HB a).source)
    (v : TangentSpace (IB.prod IG) x) :
    connectionCoord IB IG G P A a (proj G P x) (invariantCoord IB IG a x v) =
      fiberCoord G P a x • AdjointModule.of (A.val x ![v]) := by
  set s := preferredSection G P a (proj G P x)
  have hs : proj G P s = proj G P x := proj_preferredSection hx
  -- `x` is the translate `s · g` by its fibre coordinate `g`, and `v` the translate of a tangent
  -- vector at `s`.
  suffices key : ∀ z, op (fiberCoord G P a x) • s = z → ∀ w : TangentSpace (IB.prod IG) z,
      connectionCoord IB IG G P A a (proj G P x) (invariantCoord IB IG a z w) =
        fiberCoord G P a x • AdjointModule.of (A.val z ![w]) from
    key x (op_fiberCoord_smul_preferredSection hx) v
  rintro _ rfl w
  obtain ⟨u, rfl⟩ := ((Diffeomorph.constSmul (IB.prod IG) 1 (op (fiberCoord G P a x))
    ).mfderivToContinuousLinearEquiv (by simp) s).surjective w
  rw [Diffeomorph.mfderivToContinuousLinearEquiv_apply, Diffeomorph.coe_constSmul,
    invariantCoord_mfderiv_op_smul (by rw [hs]; exact hx), connectionCoord_apply,
    invariantLift_invariantCoord hx hx', hA, AdjointModule.smul_of]
  exact congrArg AdjointModule.of
    (Lie.adjointContinuousLinearMap_adjointContinuousLinearMap_inv _ _).symm

omit [PrincipalBundle G P] [FiniteDimensional ℝ EB] in
/-- On the invariant coordinates `(0, X)` of a fundamental vector, the connection map in charts
of a form reproducing the generators of fundamental vector fields is `X`. -/
private theorem connectionCoord_zero_prod
    (hA : ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
      A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ)
    (a y : B) (X : AdjointModule IG G) :
    connectionCoord IB IG G P A a y (0, X) = X := by
  rw [connectionCoord_apply, invariantLift_apply, map_zero, map_zero, zero_add, hA,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The connection map in the charts at `a` depends smoothly on the base point. -/
private theorem contMDiffAt_connectionCoord {a y : B} (hy : y ∈ (trivializationAt G P a).baseSet)
    (hy' : y ∈ (chartAt HB a).source) :
    ContMDiffAt IB 𝓘(ℝ, EB × AdjointModule IG G →L[ℝ] AdjointModule IG G) ∞
      (connectionCoord IB IG G P A a) y := by
  refine contMDiffAt_clm_apply.2 fun c ↦ ?_
  have h := (SmoothForm.tangentBundleMap A).contMDiff.contMDiffAt.comp y
    ((contMDiffAt_invariantLift hy hy' c).comp y (contMDiffAt_id.prodMk contMDiffAt_const))
  -- The Lie algebra is the model space `EG` by definition.
  refine ((show EG →L[ℝ] AdjointModule IG G from
    (AdjointModule.of (I := IG) (G := G)).toContinuousLinearMap).contMDiff.contMDiffAt.comp y
      h).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
  simp only [Function.comp_apply, SmoothForm.tangentBundleMap_apply, id_eq]
  rw [connectionCoord_apply]
  -- The sides differ only by the coercion `⇑(AdjointModule.of : EG →L[ℝ] _) = ⇑AdjointModule.of`
  -- (`ContinuousLinearEquiv.coe_coe`), applied to an argument whose type is a synonym of `EG`
  -- (`Trivial _ EG x` and `GroupLieAlgebra IG G` both unfold to `EG`), so the lemma cannot be
  -- rewritten with.
  rfl

/-! ### The connection map -/

omit [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] in
/-- In the preferred chart at `a`, the class `[x, X]` of the adjoint bundle has coordinate `g • X`,
where `g` is the fibre coordinate of `x` at `a`. -/
private theorem trivializationAt_adjointBundle_mk_snd {a : B} {x : ManifoldTotalSpace G P}
    (hx : proj G P x ∈ (trivializationAt G P a).baseSet) (X : AdjointModule IG G) :
    (trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) a
        ⟨proj G P x, AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd X⟩).2 =
      fiberCoord G P a x • X := by
  rw [AssociatedBundle.trivializationAt_mk_snd hx, ← ManifoldTotalSpace.fiberCoord_homeomorph,
    TotalSpace.eta, Homeomorph.apply_symm_apply]

variable (IB) in
/-- The **connection map** `κ : TP ⧸ G → ad(P)` of a `𝔤`-valued one-form `A` on the total space of
`P`. For an equivariant `A`, such as a connection form, it sends the class of a tangent vector `v`
at `x` to `[x, A_x v]` (`TauCeti.AtiyahBundle.connectionMap_mk`). It is defined by its expression
in the charts at the base point. -/
def connectionMap (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (b : B) :
    AtiyahBundle IB IG G P b →L[ℝ] AdjointBundle IG G P b :=
  ((trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b).symmL ℝ b).comp
    ((connectionCoord IB IG G P A b b).comp
      ((trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b).continuousLinearMapAt
        ℝ b))

/-- **The connection map on classes**: for an equivariant form `A`, `κ [v] = [x, A_x v]` for every
tangent vector `v` at `x`. -/
theorem connectionMap_mk
    (hA : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v]))
    (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    connectionMap IB A (proj G P x) (mk IB IG x v) =
      AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G P).symm x).snd
        (AdjointModule.of (A.val x ![v])) := by
  have hb := mem_baseSet_trivializationAt G P (proj G P x)
  have hbA := mem_baseSet_trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P)
    (proj G P x)
  have hbad := mem_baseSet_trivializationAt (AdjointModule IG G) (AdjointBundle IG G P)
    (proj G P x)
  rw [connectionMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbA, trivializationAt_mk hb,
    connectionCoord_invariantCoord hA hb (mem_chart_source HB (proj G P x)),
    ← trivializationAt_adjointBundle_mk_snd hb, Trivialization.symmL_apply _ hbad,
    Trivialization.symm_apply_apply_mk _ hbad]

/-- **The connection map inverts the inclusion of the adjoint bundle up to sign**: for a form `A`
reproducing the generators of fundamental vector fields, `κ (j ξ) = -ξ`. -/
theorem connectionMap_adjointInclusion
    (hA : ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
      A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ)
    (b : B) (ξ : AdjointBundle IG G P b) :
    connectionMap IB A b (adjointInclusion b ξ) = -ξ := by
  have hbA := mem_baseSet_trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  have hbad := mem_baseSet_trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) b
  rw [connectionMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbA,
    trivializationAt_adjointInclusion_snd (mem_baseSet_trivializationAt G P b),
    connectionCoord_zero_prod hA, ← (Trivialization.linear ℝ _ hbad).map_neg,
    Trivialization.symmL_apply _ hbad, Trivialization.symm_apply_apply_mk _ hbad]

/-- In the preferred charts at `a` the connection map of an equivariant form is the connection map
in charts. -/
private theorem trivializationAt_connectionMap_snd
    (hA : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v]))
    {a b : B} (hb : b ∈ (trivializationAt G P a).baseSet) (hb' : b ∈ (chartAt HB a).source)
    (w : AtiyahBundle IB IG G P b) :
    (trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) a
        ⟨b, connectionMap IB A b w⟩).2 =
      connectionCoord IB IG G P A a b
        (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a ⟨b, w⟩).2 := by
  induction w using induction_on with | h x v => ?_
  rw [connectionMap_mk hA, trivializationAt_adjointBundle_mk_snd hb, trivializationAt_mk hb,
    connectionCoord_invariantCoord hA hb hb']

variable (IB) in
/-- **The connection map of an equivariant form is smooth**, as a map of vector bundles. -/
theorem contMDiff_connectionMap
    (hA : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v])) :
    ContMDiff (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod 𝓘(ℝ, AdjointModule IG G)) ∞
      (fun w : TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) ↦
        TotalSpace.mk' (AdjointModule IG G) (E := AdjointBundle IG G P) w.proj
          (connectionMap IB A w.proj w.snd)) :=
  contMDiff_bundleMap_of_contMDiffOn_coordinates (fun b ↦ connectionMap IB A b) fun a ↦
    ⟨connectionCoord IB IG G P A a, fun y hy ↦ by
      have hy' := hy.1
      rw [baseSet_trivializationAt] at hy'
      exact (contMDiffAt_connectionCoord hy'.1 hy'.2).contMDiffWithinAt, fun b hb w ↦ by
      have hb' := hb.1
      rw [baseSet_trivializationAt] at hb'
      exact trivializationAt_connectionMap_snd hA hb'.1 hb'.2 w⟩

/-! ### The horizontal splitting -/

/-- The vector of the Atiyah bundle with coordinates `(u, 0)` in the charts at `b`, for the
coordinates `u` of a tangent vector of the base, is a lift of that tangent vector along the
anchor. -/
private theorem anchor_symmL_inl (b : B) (u : TangentSpace IB b) :
    anchor b ((trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b).symmL ℝ b
      ((trivializationAt EB (TangentSpace IB) b).continuousLinearMapAt ℝ b u, 0)) = u := by
  set eT := trivializationAt EB (TangentSpace IB) b
  set eA := trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b
  have hbT : b ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ b
  have hbA : b ∈ eA.baseSet := mem_baseSet_trivializationAt _ _ b
  have h := trivializationAt_anchor_snd (IB := IB) (mem_baseSet_trivializationAt G P b)
    (mem_chart_source HB b) (eA.symmL ℝ b (eT.continuousLinearMapAt ℝ b u, 0))
  rw [Trivialization.symmL_apply _ hbA,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hbT] at h ⊢
  rw [Trivialization.apply_mk_symm _ hbA] at h
  -- Both sides have the same coordinates in the chart at `b`.
  exact (eT.linearEquivAt ℝ b hbT).injective h

variable (IB) in
/-- The **horizontal splitting** `s : TB → TP ⧸ G` of a `𝔤`-valued one-form `A` on the total space
of `P`. For a connection form it sends a tangent vector of the base to the class of any of its
horizontal lifts (`TauCeti.AtiyahBundle.horizontalSplitting_mfderiv_proj`). It is the projection
`w ↦ w + j (κ w)` along the adjoint bundle, applied to a lift `w` of `u` along the anchor; here
`w` is the vector with coordinates `(u, 0)` in the charts at the base point. -/
def horizontalSplitting (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (b : B) :
    TangentSpace IB b →L[ℝ] AtiyahBundle IB IG G P b :=
  (ContinuousLinearMap.id ℝ (AtiyahBundle IB IG G P b) +
      (adjointInclusion b).comp (connectionMap IB A b)).comp
    (((trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) b).symmL ℝ b).comp
      ((ContinuousLinearMap.inl ℝ EB (AdjointModule IG G)).comp
        ((trivializationAt EB (TangentSpace IB) b).continuousLinearMapAt ℝ b)))

/-- **The horizontal splitting is a right inverse of the anchor**: `anchor (s u) = u`. This holds
for every one-form `A`. -/
@[simp]
theorem anchor_horizontalSplitting (b : B) (u : TangentSpace IB b) :
    anchor b (horizontalSplitting IB A b u) = u := by
  simp only [horizontalSplitting, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inl_apply, map_add, anchor_adjointInclusion,
    add_zero]
  exact anchor_symmL_inl b u

section Reproduction

variable (hA : ∀ (x : ManifoldTotalSpace G P) (ξ : GroupLieAlgebra IG G),
  A.val x ![rightFundamentalVectorField (IB.prod IG) ξ x] = ξ)
include hA

/-- **The horizontal splitting takes values in the kernel of the connection map**: `κ (s u) = 0`,
for a form reproducing the generators of fundamental vector fields. -/
theorem connectionMap_horizontalSplitting (b : B) (u : TangentSpace IB b) :
    connectionMap IB A b (horizontalSplitting IB A b u) = 0 := by
  simp only [horizontalSplitting, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, map_add, connectionMap_adjointInclusion hA, add_neg_cancel]

/-- With the sign convention for `j`, `-κ` is a left inverse of `j`, for a form reproducing the
generators of fundamental vector fields. -/
private theorem neg_connectionMap_comp_adjointInclusion (b : B) :
    (-(connectionMap IB A b).toLinearMap) ∘ₗ (adjointInclusion b).toLinearMap = LinearMap.id :=
  LinearMap.ext fun ξ ↦ by simp [connectionMap_adjointInclusion hA]

/-- **The decomposition of the Atiyah bundle by a connection**: every vector `w` of `TP ⧸ G` is
`s (anchor w) - j (κ w)`, for a form reproducing the generators of fundamental vector fields. -/
theorem horizontalSplitting_anchor_sub_adjointInclusion_connectionMap (b : B)
    (w : AtiyahBundle IB IG G P b) :
    horizontalSplitting IB A b (anchor b w) - adjointInclusion b (connectionMap IB A b w) = w := by
  have h := Function.Exact.apply_add_apply_eq_self (exact_adjointInclusion_anchor b)
    (neg_connectionMap_comp_adjointInclusion hA b) (s := (horizontalSplitting IB A b).toLinearMap)
    (LinearMap.ext (anchor_horizontalSplitting b))
    (LinearMap.ext (by simp [connectionMap_horizontalSplitting hA])) w
  rwa [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, map_neg, neg_add_eq_sub] at h

/-- **Characterization of the horizontal splitting**: it is the unique right inverse of the anchor
with values in the kernel of the connection map. -/
theorem eq_horizontalSplitting_iff (b : B) (τ : TangentSpace IB b →L[ℝ] AtiyahBundle IB IG G P b) :
    τ = horizontalSplitting IB A b ↔
      (anchor b).comp τ = ContinuousLinearMap.id ℝ _ ∧ (connectionMap IB A b).comp τ = 0 := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ContinuousLinearMap.coe_injective ?_⟩
  · rintro rfl
    exact ⟨ContinuousLinearMap.ext (anchor_horizontalSplitting b),
      ContinuousLinearMap.ext (connectionMap_horizontalSplitting hA b)⟩
  · exact Function.Exact.section_eq_of_comp_eq_zero (exact_adjointInclusion_anchor b)
      (neg_connectionMap_comp_adjointInclusion hA b)
      (congrArg ContinuousLinearMap.toLinearMap h₁)
      (LinearMap.ext fun u ↦ by simpa using DFunLike.congr_fun h₂ u)
      (LinearMap.ext (anchor_horizontalSplitting b))
      (LinearMap.ext (by simp [connectionMap_horizontalSplitting hA]))

/-- In the preferred charts at `a`, the horizontal splitting sends `u` to `(u, -κₐ (u, 0))`, where
`κₐ` is the connection map in charts. -/
private theorem trivializationAt_horizontalSplitting_snd
    (hA' : ∀ (g : G) (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x),
      A.val (op g • x) ![mfderiv (IB.prod IG) (IB.prod IG) (fun y ↦ op g • y) x v] =
        Lie.adjointContinuousLinearMap (I := IG) g⁻¹ (A.val x ![v]))
    {a b : B} (hb : b ∈ (trivializationAt G P a).baseSet) (hb' : b ∈ (chartAt HB a).source)
    (u : TangentSpace IB b) :
    (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
        ⟨b, horizontalSplitting IB A b u⟩).2 =
      ((ContinuousLinearMap.inl ℝ EB (AdjointModule IG G)) -
          (ContinuousLinearMap.inr ℝ EB (AdjointModule IG G)).comp
            ((connectionCoord IB IG G P A a b).comp
              (ContinuousLinearMap.inl ℝ EB (AdjointModule IG G))))
        (trivializationAt EB (TangentSpace IB) a ⟨b, u⟩).2 := by
  set c := (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
    ⟨b, horizontalSplitting IB A b u⟩).2
  -- The first coordinate is that of `anchor (s u) = u`, and `κ (s u) = 0` reads `κₐ c = 0`.
  have h₁ : c.1 = (trivializationAt EB (TangentSpace IB) a ⟨b, u⟩).2 := by
    rw [← trivializationAt_anchor_snd hb hb', anchor_horizontalSplitting]
  have h₂ : connectionCoord IB IG G P A a b c = 0 := by
    have hba : b ∈ (trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) a).baseSet := by
      rwa [AssociatedBundle.baseSet_trivializationAt]
    rw [← trivializationAt_connectionMap_snd hA' hb hb', connectionMap_horizontalSplitting hA,
      (Trivialization.linear ℝ _ hba).map_zero]
  have hc : c = ((trivializationAt EB (TangentSpace IB) a ⟨b, u⟩).2, 0) + (0, c.2) := by
    rw [Prod.mk_add_mk, add_zero, zero_add, ← h₁]
  rw [hc, map_add, connectionCoord_zero_prod hA, add_eq_zero_iff_neg_eq] at h₂
  rw [hc, ← h₂]
  simp

end Reproduction

/-- **The horizontal splitting of a connection lifts horizontally**: if `v` is a horizontal tangent
vector at `x`, then `s (dπ v)` is the class of `v`. -/
theorem horizontalSplitting_mfderiv_proj (hA : IsConnectionForm A) {x : ManifoldTotalSpace G P}
    {v : TangentSpace (IB.prod IG) x} (hv : v ∈ horizontalDistribution A x) :
    horizontalSplitting IB A (proj G P x) (mfderiv (IB.prod IG) IB (proj G P) x v) =
      mk IB IG x v := by
  have h := horizontalSplitting_anchor_sub_adjointInclusion_connectionMap
    hA.apply_rightFundamentalVectorField (proj G P x) (mk IB IG x v)
  have h₀ : AdjointModule.of (I := IG) (G := G) (A.val x ![v]) = 0 :=
    (map_eq_zero_iff _ AdjointModule.of.injective).2 (mem_horizontalDistribution.1 hv)
  rwa [anchor_mk, connectionMap_mk hA.apply_mfderiv_op_smul, h₀, AssociatedBundle.mk_zero,
    map_zero, sub_zero] at h

variable (IB) in
/-- **The horizontal splitting of a connection is smooth**, as a map of vector bundles. -/
theorem contMDiff_horizontalSplitting (hA : IsConnectionForm A) :
    ContMDiff (IB.prod 𝓘(ℝ, EB)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (fun u : TangentBundle IB B ↦
        TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G P) u.proj
          (horizontalSplitting IB A u.proj u.snd)) :=
  contMDiff_bundleMap_of_contMDiffOn_coordinates (fun b ↦ horizontalSplitting IB A b) fun a ↦
    ⟨fun b ↦ (ContinuousLinearMap.inl ℝ EB (AdjointModule IG G)) -
        (ContinuousLinearMap.inr ℝ EB (AdjointModule IG G)).comp
          ((connectionCoord IB IG G P A a b).comp
            (ContinuousLinearMap.inl ℝ EB (AdjointModule IG G))), fun y hy ↦ by
      have hy' := hy.2
      rw [baseSet_trivializationAt] at hy'
      have h := contMDiffAt_connectionCoord (A := A) hy'.1 hy'.2
      exact (contMDiffAt_const.sub (contMDiffAt_const.clm_comp
        (h.clm_comp contMDiffAt_const))).contMDiffWithinAt, fun b hb u ↦ by
      have hb' := hb.2
      rw [baseSet_trivializationAt] at hb'
      exact trivializationAt_horizontalSplitting_snd hA.apply_rightFundamentalVectorField
        hA.apply_mfderiv_op_smul hb'.1 hb'.2 u⟩

/-- The **horizontal splitting of a vector field**: the smooth section `b ↦ s (X b)` of the Atiyah
bundle, for the horizontal splitting `s` of a connection form `A`. -/
def horizontalSplittingSection (hA : IsConnectionForm A)
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) :
    Cₛ^∞⟮IB; EB × AdjointModule IG G, AtiyahBundle IB IG G P⟯ where
  toFun b := horizontalSplitting IB A b (X b)
  contMDiff_toFun := (contMDiff_horizontalSplitting IB hA).comp X.contMDiff

@[simp]
theorem horizontalSplittingSection_apply (hA : IsConnectionForm A)
    (X : Cₛ^∞⟮IB; EB, (TangentSpace IB : B → Type _)⟯) (b : B) :
    horizontalSplittingSection hA X b = horizontalSplitting IB A b (X b) :=
  (rfl)

/-- **A connection form is determined by its horizontal splitting.** -/
theorem eq_of_horizontalSplitting_eq {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    (h : ∀ b, horizontalSplitting IB A b = horizontalSplitting IB A' b) : A = A' := by
  refine SmoothForm.tangentBundleMap_injective (ContMDiffMap.ext fun ⟨x, v⟩ ↦ ?_)
  -- The decompositions of `[v]` for `A` and `A'` have the same horizontal part.
  have hj := (horizontalSplitting_anchor_sub_adjointInclusion_connectionMap
    hA.apply_rightFundamentalVectorField (proj G P x) (mk IB IG x v)).trans
      (horizontalSplitting_anchor_sub_adjointInclusion_connectionMap
        hA'.apply_rightFundamentalVectorField (proj G P x) (mk IB IG x v)).symm
  rw [h, sub_right_inj] at hj
  have hω := adjointInclusion_injective (IB := IB) _ hj
  rw [connectionMap_mk hA.apply_mfderiv_op_smul, connectionMap_mk hA'.apply_mfderiv_op_smul] at hω
  rw [SmoothForm.tangentBundleMap_apply, SmoothForm.tangentBundleMap_apply]
  exact AdjointModule.of.injective ((AssociatedBundle.mk_bijective (G := G) _).1 hω)

end TauCeti.AtiyahBundle
