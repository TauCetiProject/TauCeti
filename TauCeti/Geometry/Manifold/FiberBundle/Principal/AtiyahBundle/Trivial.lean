/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Exact
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Trivial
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

The inclusion `u ↦ (u, 0)` of the first summand splits the anchor
(`TauCeti.AtiyahBundle.anchor_trivialEquiv_symm`). This splitting is the one given by the unit
section `b ↦ (b, 1)`: it sends `u` to the class of the derivative of the unit section along `u`
(`TauCeti.AtiyahBundle.quotientMk_mfderiv_unitSection`).

## Main definitions

* `TauCeti.AtiyahBundle.trivialEquiv`: the isomorphism from the fibre at `b` of the Atiyah bundle of
  `B × G` to `T_b B × 𝔤`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18(1)–(2), pp. 98–99 (the tangent and vertical bundles of a principal bundle, from
  which the Atiyah sequence is obtained by passing to the quotient by `G`).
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

/-- On a vector `(u, X)` of the model fibre, `trivialEquiv` inverts the tangent chart at `b` in the
first component and is the identity in the second. -/
private theorem trivialEquiv_def (b : B) (c : EB × AdjointModule IG G) :
    trivialEquiv IB IG G b (show AtiyahBundle IB IG G (Bundle.Trivial B G) b from c) =
      ((trivializationAt EB (TangentSpace IB) b).symmL ℝ b c.1, c.2) :=
  -- The fibre is a type synonym of the model fibre `EB × 𝔤`, so the components of `trivialEquiv`
  -- are, by unfolding it, the inverse of the tangent chart and the identity.
  Prod.ext (congrArg (· c.1) (Trivialization.symm_continuousLinearEquivAt_eq _
    (mem_baseSet_trivializationAt EB (TangentSpace IB) b))) rfl

/-- The first component of `TauCeti.AtiyahBundle.trivialEquiv` is the anchor. -/
@[simp]
theorem trivialEquiv_apply_fst (b : B) (w : AtiyahBundle IB IG G (Bundle.Trivial B G) b) :
    (trivialEquiv IB IG G b w).1 = anchor b w := by
  induction w using induction_on with | h x v => ?_
  rw [anchor_mk, mk_def, invariantCoord_apply]
  exact (congrArg Prod.fst (trivialEquiv_def _ _)).trans
    (Trivialization.symmL_continuousLinearMapAt _
      (mem_baseSet_trivializationAt EB (TangentSpace IB) (proj G (Bundle.Trivial B G) x)) _)

/-- The anchor of the vector corresponding to `(u, X)` under `TauCeti.AtiyahBundle.trivialEquiv` is
`u`. In particular `u ↦ (u, 0)` splits the anchor. -/
@[simp]
theorem anchor_trivialEquiv_symm (b : B)
    (p : TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b) :
    anchor b ((trivialEquiv IB IG G b).symm p) = p.1 := by
  rw [← trivialEquiv_apply_fst, ContinuousLinearEquiv.apply_symm_apply]

/-- **The Atiyah bundle of a trivial bundle.** The class of a tangent vector `v` corresponds to its
component along `B`, and to its component along `G` moved to the identity by a right
translation. -/
@[simp]
theorem trivialEquiv_mk (x : ManifoldTotalSpace G (Bundle.Trivial B G))
    (v : TangentSpace (IB.prod IG) x) :
    trivialEquiv IB IG G (proj G (Bundle.Trivial B G) x) (mk IB IG x v) =
      (mfderiv (IB.prod IG) IB (proj G (Bundle.Trivial B G)) x v,
        AdjointModule.of ((mulRightInvariantVectorFieldEquiv IG (trivialFiberCoord B G x)).symm
          (mfderiv (IB.prod IG) IG (trivialFiberCoord B G) x v))) := by
  refine Prod.ext (by rw [trivialEquiv_apply_fst, anchor_mk]) ?_
  rw [mk_def, invariantCoord_apply, ManifoldTotalSpace.fiberCoord_trivial]
  dsimp only
  exact congrArg Prod.snd (trivialEquiv_def _ _)

/-- In every preferred chart of the Atiyah bundle of a trivial bundle, the component along `𝔤` is
the second component of `TauCeti.AtiyahBundle.trivialEquiv`. -/
theorem trivializationAt_snd_snd_eq_trivialEquiv_snd (a b : B)
    (w : AtiyahBundle IB IG G (Bundle.Trivial B G) b) :
    (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G (Bundle.Trivial B G)) a
      ⟨b, w⟩).2.2 = (trivialEquiv IB IG G b w).2 := by
  induction w using induction_on with | h x v => ?_
  rw [trivializationAt_mk (mem_univ _), trivialEquiv_mk, invariantCoord_apply,
    ManifoldTotalSpace.fiberCoord_trivial]

/-- The preferred charts at `a` of the Atiyah bundle of a trivial bundle and of `TB ⊕ (B × 𝔤)`
correspond under `TauCeti.AtiyahBundle.trivialEquiv`. -/
theorem trivializationAt_trivialEquiv_snd {a b : B} (hb : b ∈ (chartAt HB a).source)
    (w : AtiyahBundle IB IG G (Bundle.Trivial B G) b) :
    (trivializationAt (EB × AdjointModule IG G)
        (fun b : B ↦ TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b) a
          ⟨b, trivialEquiv IB IG G b w⟩).2 =
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G (Bundle.Trivial B G)) a
        ⟨b, w⟩).2 := by
  have hb' : b ∈ (trivializationAt EB (TangentSpace IB) a).baseSet := by simpa using hb
  have he := Bundle.Trivial.eq_trivialization B (AdjointModule IG G)
    (trivializationAt (AdjointModule IG G) (Bundle.Trivial B (AdjointModule IG G)) a)
  rw [FiberBundle.trivializationAt_prod, ← Prod.mk.eta (p := trivialEquiv IB IG G b w),
    Trivialization.prod_apply' ℝ hb' (he ▸ mem_univ b),
    Trivialization.continuousLinearEquivAt_apply, Trivialization.continuousLinearEquivAt_apply]
  dsimp only
  refine Prod.ext ?_ ?_
  · rw [trivialEquiv_apply_fst, trivializationAt_anchor_snd (mem_univ b) hb w]
  · rw [he, Bundle.Trivial.trivialization_apply, trivializationAt_snd_snd_eq_trivialEquiv_snd]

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
      exact trivializationAt_trivialEquiv_snd hb'.2 w

variable (IB IG G B) in
/-- The inverse isomorphism from `TB ⊕ (B × 𝔤)` to the Atiyah bundle of the trivial bundle `B × G`
is smooth. -/
theorem contMDiff_trivialEquiv_symm :
    ContMDiff (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (fun w : TotalSpace (EB × AdjointModule IG G)
          (fun b : B ↦ TangentSpace IB b × Bundle.Trivial B (AdjointModule IG G) b) ↦
        TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G (Bundle.Trivial B G))
          w.proj ((trivialEquiv IB IG G w.proj).symm w.snd)) :=
  contMDiff_bundle_symm (trivialEquiv IB IG G) (contMDiff_trivialEquiv IB IG G B)

/-- For a trivial bundle the inclusion of the adjoint bundle takes values in the summand `𝔤`: the
class `[x, X]` goes to `(0, -Ad_g X)`, where `g` is the component of `x` in `G`. -/
theorem trivialEquiv_adjointInclusion_mk (x : ManifoldTotalSpace G (Bundle.Trivial B G))
    (X : GroupLieAlgebra IG G) :
    trivialEquiv IB IG G (proj G (Bundle.Trivial B G) x) (adjointInclusion (IB := IB) _
        (AssociatedBundle.mk G ((ManifoldTotalSpace.homeomorph G (Bundle.Trivial B G)).symm x).snd
          (AdjointModule.of X))) =
      (0, -(trivialFiberCoord B G x • AdjointModule.of X)) := by
  refine Prod.ext (by rw [trivialEquiv_apply_fst, anchor_adjointInclusion]) ?_
  rw [← trivializationAt_snd_snd_eq_trivialEquiv_snd (proj G (Bundle.Trivial B G) x),
    trivializationAt_adjointInclusion_snd (mem_univ _),
    AssociatedBundle.trivializationAt_mk_snd (mem_univ _),
    ← ManifoldTotalSpace.fiberCoord_homeomorph, Homeomorph.apply_symm_apply,
    ManifoldTotalSpace.fiberCoord_trivial]

/-- **The splitting of a trivial bundle.** The class of the derivative of the unit section
`b ↦ (b, 1)` along `u` is the vector `(u, 0)` of `TB ⊕ (B × 𝔤)`. -/
theorem quotientMk_mfderiv_unitSection (b : B) (u : TangentSpace IB b) :
    quotientMk IB IG G (Bundle.Trivial B G)
        ⟨unitSection B G b, mfderiv IB (IB.prod IG) (unitSection B G) b u⟩ =
      ⟨b, (trivialEquiv IB IG G b).symm (u, 0)⟩ := by
  -- The unit section is the preferred section of the trivial bundle.
  rw [← preferredSection_trivial (G := G) b]
  set v := mfderiv IB (IB.prod IG) (preferredSection G (Bundle.Trivial B G) b) b u
  have h₁ := mfderiv_proj_mfderiv_preferredSection (G := G) (P := Bundle.Trivial B G) (IG := IG)
    (x := b) (mem_univ b) u
  have h₂ := mfderiv_fiberCoord_mfderiv_preferredSection (G := G) (P := Bundle.Trivial B G)
    (IG := IG) (x := b) (mem_univ b) u
  rw [ManifoldTotalSpace.fiberCoord_trivial] at h₂
  -- The base point `b'` of the class is `b` only propositionally, so its image under `trivialEquiv`
  -- lies in `T_{b'} B × 𝔤` and `(u, 0)` in `T_b B × 𝔤`. Both are the model fibre `EB × 𝔤` by
  -- definition of the tangent space, and there they are compared.
  have key : ∀ b' : B, b' = b → ∀ w : AtiyahBundle IB IG G (Bundle.Trivial B G) b',
      (show EB × AdjointModule IG G from trivialEquiv IB IG G b' w) = ((show EB from u), 0) →
      TotalSpace.mk' (EB × AdjointModule IG G) b' w =
        ⟨b, (trivialEquiv IB IG G b).symm (u, 0)⟩ := by
    rintro _ rfl w hw
    exact congrArg _ ((ContinuousLinearEquiv.eq_symm_apply _).2 hw)
  rw [quotientMk_mk]
  refine key _ (proj_preferredSection (mem_univ b)) _ ?_
  rw [trivialEquiv_mk, h₂, map_zero, map_zero]
  exact Prod.ext h₁ rfl

end TauCeti.AtiyahBundle
