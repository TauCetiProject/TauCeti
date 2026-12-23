/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Exact
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The Atiyah sequence of a trivial principal bundle

For the trivial principal bundle `B × G` the Atiyah bundle is the direct sum `TB ⊕ (B × 𝔤)`: the
class of a tangent vector `(u, w)` at `(b, g)` corresponds to `u` and to the vector `w` moved to the
identity of `G` by a right translation (`TauCeti.AtiyahBundle.trivialEquiv_mk`). This is a smooth
isomorphism of vector bundles (`TauCeti.AtiyahBundle.contMDiff_trivialEquiv` and
`TauCeti.AtiyahBundle.contMDiff_trivialEquiv_symm`). It turns the Atiyah sequence into the split
sequence of the direct sum: the anchor becomes the first projection
(`TauCeti.AtiyahBundle.trivialEquiv_apply_fst`), and the inclusion of the adjoint bundle takes
values in the second summand (`TauCeti.AtiyahBundle.trivialEquiv_adjointInclusion_mk`).

The splitting `u ↦ (u, 0)` is the one given by the unit section `b ↦ (b, 1)`: it sends `u` to the
class of the derivative of the unit section along `u`
(`TauCeti.AtiyahBundle.quotientMk_mfderiv_unitSection`).

## Main definitions

* `TauCeti.AtiyahBundle.trivialEquiv`: the isomorphism from the fibre at `b` of the Atiyah bundle of
  `B × G` to `T_b B × 𝔤`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18(1)–(2), pp. 98–99 (the Atiyah bundle of a general principal bundle).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj trivialFiberCoord unitSection)
open TauCeti.PrincipalBundle

namespace TauCeti.AtiyahBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]

variable (IB IG G) in
/-- The fibre at `b` of the Atiyah bundle of the trivial principal bundle `B × G` is
`T_b B × 𝔤`. The class of a tangent vector corresponds to its component along `B` and to its
component along `G`, moved to the identity by a right translation
(`TauCeti.AtiyahBundle.trivialEquiv_mk`). -/
def trivialEquiv (b : B) : AtiyahBundle IB IG G (Bundle.Trivial B G) b ≃L[ℝ]
    TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b :=
  -- The fibre is a type synonym of the model fibre `EB × 𝔤`.
  show (EB × AdjointModule IG G) ≃L[ℝ] TangentSpace IB b × AdjointModule IG G from
    ((trivializationAt EB (TangentSpace IB) b).continuousLinearEquivAt ℝ b
      (mem_baseSet_trivializationAt EB (TangentSpace IB) b)).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ (AdjointModule IG G))

/-- The first component of `TauCeti.AtiyahBundle.trivialEquiv` is the anchor. -/
@[simp]
theorem trivialEquiv_apply_fst (b : B) (w : AtiyahBundle IB IG G (Bundle.Trivial B G) b) :
    (trivialEquiv IB IG G b w).1 = anchor b w := by
  induction w using induction_on with | h x v => ?_
  rw [anchor_mk, mk_def, invariantCoord_apply]
  have hx := mem_baseSet_trivializationAt EB (TangentSpace IB) (proj G (Bundle.Trivial B G) x)
  -- The first component of `trivialEquiv` inverts the tangent chart at the base point.
  exact (congrArg ((trivializationAt EB (TangentSpace IB) _).continuousLinearEquivAt ℝ _ hx).symm
    (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hx _)).trans
      (ContinuousLinearEquiv.symm_apply_apply _ _)

/-- **The Atiyah bundle of a trivial bundle.** The class of a tangent vector `v` corresponds to its
component along `B`, and to its component along `G` moved to the identity by a right
translation. -/
theorem trivialEquiv_mk (x : ManifoldTotalSpace G (Bundle.Trivial B G))
    (v : TangentSpace (IB.prod IG) x) :
    trivialEquiv IB IG G (proj G (Bundle.Trivial B G) x) (mk IB IG x v) =
      (mfderiv (IB.prod IG) IB (proj G (Bundle.Trivial B G)) x v,
        AdjointModule.of ((mulRightInvariantVectorFieldEquiv IG (trivialFiberCoord B G x)).symm
          (mfderiv (IB.prod IG) IG (trivialFiberCoord B G) x v))) := by
  refine Prod.ext (by rw [trivialEquiv_apply_fst, anchor_mk]) ?_
  rw [mk_def, invariantCoord_apply, ManifoldTotalSpace.fiberCoord_trivial]
  rfl

/-- In every preferred chart of the Atiyah bundle of a trivial bundle, the component along `𝔤` is
the second component of `TauCeti.AtiyahBundle.trivialEquiv`. -/
theorem trivializationAt_snd_eq_trivialEquiv (a b : B)
    (w : AtiyahBundle IB IG G (Bundle.Trivial B G) b) :
    (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G (Bundle.Trivial B G)) a
      ⟨b, w⟩).2.2 = (trivialEquiv IB IG G b w).2 := by
  induction w using induction_on with | h x v => ?_
  rw [trivializationAt_mk (mem_univ _), trivialEquiv_mk, invariantCoord_apply,
    ManifoldTotalSpace.fiberCoord_trivial]

/-- The preferred charts at `a` of the Atiyah bundle of a trivial bundle and of `TB ⊕ (B × 𝔤)`
correspond under `TauCeti.AtiyahBundle.trivialEquiv`. -/
theorem trivializationAt_trivialEquiv {a b : B} (hb : b ∈ (chartAt HB a).source)
    (w : AtiyahBundle IB IG G (Bundle.Trivial B G) b) :
    (trivializationAt (EB × AdjointModule IG G)
        (fun b : B ↦ TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b) a
          ⟨b, trivialEquiv IB IG G b w⟩).2 =
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G (Bundle.Trivial B G)) a
        ⟨b, w⟩).2 := by
  refine Prod.ext ?_ (trivializationAt_snd_eq_trivialEquiv a b w).symm
  rw [← trivializationAt_anchor (mem_univ b) hb w, ← trivialEquiv_apply_fst]
  rfl

variable (IB IG G B) in
/-- The isomorphism from the Atiyah bundle of the trivial bundle `B × G` to `TB ⊕ (B × 𝔤)` is
smooth. -/
theorem contMDiff_trivialEquiv :
    ContMDiff (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (fun w : TotalSpace (EB × AdjointModule IG G)
          (AtiyahBundle IB IG G (Bundle.Trivial B G)) ↦
        TotalSpace.mk' (EB × AdjointModule IG G)
          (E := fun b : B ↦ TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b) w.proj
          (trivialEquiv IB IG G w.proj w.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun b ↦ trivialEquiv IB IG G b)
    (ContinuousLinearMap.id ℝ (EB × AdjointModule IG G)) fun a b hb w ↦ by
      have hb' := hb.1
      rw [baseSet_trivializationAt (IB := IB) (IG := IG)] at hb'
      exact trivializationAt_trivialEquiv hb'.2 w

variable (IB IG G B) in
/-- The inverse isomorphism from `TB ⊕ (B × 𝔤)` to the Atiyah bundle of the trivial bundle `B × G`
is smooth. -/
theorem contMDiff_trivialEquiv_symm :
    ContMDiff (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (fun w : TotalSpace (EB × AdjointModule IG G)
          (fun b : B ↦ TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b) ↦
        TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G (Bundle.Trivial B G))
          w.proj ((trivialEquiv IB IG G w.proj).symm w.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun b ↦ (trivialEquiv IB IG G b).symm)
    (ContinuousLinearMap.id ℝ (EB × AdjointModule IG G)) fun a b hb w ↦ by
      have hb' := hb.2
      rw [baseSet_trivializationAt (IB := IB) (IG := IG)] at hb'
      have h := trivializationAt_trivialEquiv hb'.2 ((trivialEquiv IB IG G b).symm w)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.symm

/-- For a trivial bundle the inclusion of the adjoint bundle takes values in the summand `𝔤`: the
class `[x, X]` goes to `(0, -Ad_g X)`, where `g` is the component of `x` in `G`. -/
theorem trivialEquiv_adjointInclusion_mk (x : ManifoldTotalSpace G (Bundle.Trivial B G))
    (X : GroupLieAlgebra IG G) :
    trivialEquiv IB IG G (proj G (Bundle.Trivial B G) x) (adjointInclusion (IB := IB) _
        (AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm x).snd
          (AdjointModule.of X))) =
      (0, -(trivialFiberCoord B G x • AdjointModule.of X)) := by
  have hx : proj G (Bundle.Trivial B G) x ∈ (trivializationAt G (Bundle.Trivial B G)
    (proj G (Bundle.Trivial B G) x)).baseSet := mem_univ _
  rw [adjointInclusion_mk, ← map_neg]
  refine Prod.ext ?_ ?_
  · have : ContMDiffFiberBundle 1 G (Bundle.Trivial B G) IB IG := .of_le (n := ∞) (by simp)
    rw [trivialEquiv_apply_fst, anchor_mk, map_neg, mfderiv_proj_rightFundamentalVectorField,
      neg_zero]
  · rw [← trivializationAt_snd_eq_trivialEquiv (proj G (Bundle.Trivial B G) x),
      trivializationAt_mk hx, map_neg, invariantCoord_rightFundamentalVectorField hx,
      ManifoldTotalSpace.fiberCoord_trivial, Prod.neg_mk]

/-- **The splitting of a trivial bundle.** The class of the derivative of the unit section
`b ↦ (b, 1)` along `u` is the vector `(u, 0)` of `TB ⊕ (B × 𝔤)`. -/
theorem quotientMk_mfderiv_unitSection (b : B) (u : TangentSpace IB b) :
    quotientMk IB IG G (Bundle.Trivial B G)
        ⟨unitSection B G b, mfderiv IB (IB.prod IG) (unitSection B G) b u⟩ =
      ⟨b, (trivialEquiv IB IG G b).symm (u, 0)⟩ := by
  have hs : MDifferentiableAt IB (IB.prod IG) (unitSection B G) b :=
    (ManifoldTotalSpace.contMDiff_unitSection (n := 1)).mdifferentiableAt one_ne_zero
  set v := mfderiv IB (IB.prod IG) (unitSection B G) b u
  have h₁ : (show EB from mfderiv (IB.prod IG) IB (proj G (Bundle.Trivial B G))
      (unitSection B G b) v) = u := by
    have h := mfderiv_comp_apply b ((ManifoldTotalSpace.contMDiff_proj 1 G (Bundle.Trivial B G)
      IB IG).mdifferentiableAt one_ne_zero) hs u
    rw [show proj G (Bundle.Trivial B G) ∘ unitSection B G = id from
      funext ManifoldTotalSpace.proj_unitSection, mfderiv_id] at h
    exact h.symm
  have h₂ : mfderiv (IB.prod IG) IG (trivialFiberCoord B G) (unitSection B G b) v = 0 := by
    have h := mfderiv_comp_apply b ((ManifoldTotalSpace.contMDiff_trivialFiberCoord (n := 1)
      (IB := IB) (IF := IG)).mdifferentiableAt one_ne_zero) hs u
    rw [show trivialFiberCoord B G ∘ unitSection B G = fun _ ↦ 1 from
      funext ManifoldTotalSpace.trivialFiberCoord_unitSection, mfderiv_const] at h
    exact h.symm
  -- The base point of the class is `b` only propositionally.
  have key : ∀ b' : B, b' = b → ∀ w : AtiyahBundle IB IG G (Bundle.Trivial B G) b',
      (show EB × AdjointModule IG G from trivialEquiv IB IG G b' w) = ((show EB from u), 0) →
      TotalSpace.mk' (EB × AdjointModule IG G) b' w =
        ⟨b, (trivialEquiv IB IG G b).symm (u, 0)⟩ := by
    rintro _ rfl w hw
    exact congrArg _ ((ContinuousLinearEquiv.eq_symm_apply _).2 hw)
  rw [quotientMk_mk]
  refine key _ (ManifoldTotalSpace.proj_unitSection b) _ ?_
  rw [trivialEquiv_mk, h₂, map_zero, map_zero]
  exact Prod.ext h₁ rfl

end TauCeti.AtiyahBundle
