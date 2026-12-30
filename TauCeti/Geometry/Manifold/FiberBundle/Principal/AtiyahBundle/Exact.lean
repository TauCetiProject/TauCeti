/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AtiyahBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The Atiyah sequence of a principal bundle

Let `π : P → B` be a smooth principal bundle whose structure group `G` is a real Lie group with Lie
algebra `𝔤`. This file constructs the **Atiyah sequence**

`0 → ad(P) → TP ⧸ G → TB → 0`

of smooth vector bundles over `B`, and proves that it is exact in every fibre. The bundle `TP ⧸ G`
is `TauCeti.AtiyahBundle` and `ad(P)` is `TauCeti.AdjointBundle`.

* The second map, the **anchor**, sends the class of `v` to `dπ v`.
* The first map `j` sends `[x, X]` to the class of `-X♯(x)`, for the fundamental vector field `X♯`
  of `X ∈ 𝔤`. The sign is the convention for which `j` is to be compatible with brackets: the
  invariant field `x ↦ ξ(x)♯(x)` of a section `ξ` of `ad(P)` corresponds to `-j(ξ)`.

In the preferred charts, with model fibres `𝔤`, `EB × 𝔤` and `EB`, the maps are the constant maps
`X ↦ (0, -X)` and `(u, X) ↦ u`, which gives their smoothness.

## Main definitions

* `TauCeti.AtiyahBundle.anchor`: the map `TP ⧸ G → TB`.
* `TauCeti.AtiyahBundle.adjointInclusion`: the map `ad(P) → TP ⧸ G`.

## Main results

* `TauCeti.AtiyahBundle.contMDiff_anchor` and `TauCeti.AtiyahBundle.contMDiff_adjointInclusion`:
  both maps are smooth.
* `TauCeti.AtiyahBundle.anchor_mk`, `TauCeti.AtiyahBundle.adjointInclusion_mk` and
  `TauCeti.AtiyahBundle.mk_adjointInclusion_mk`: the values of the two maps on classes.
* `TauCeti.AtiyahBundle.adjointInclusion_injective`,
  `TauCeti.AtiyahBundle.exact_adjointInclusion_anchor` and
  `TauCeti.AtiyahBundle.anchor_surjective`: the sequence is exact.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.18(1)–(2), pp. 98–99 (the tangent and vertical bundles of a principal bundle, from
  which the Atiyah sequence is obtained by passing to the quotient by `G`).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
open TauCeti.Lie (AdjointModule)
open TauCeti.ManifoldTotalSpace (proj)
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

/-! ### The projection to the tangent bundle of the base -/

/-- The **anchor** `TP ⧸ G → TB`, which sends the class of `v` to `dπ v`. -/
def anchor (b : B) : AtiyahBundle IB IG G P b →L[ℝ] TangentSpace IB b :=
  -- The fibre is a type synonym of the model fibre `EB × 𝔤`.
  show (EB × AdjointModule IG G) →L[ℝ] TangentSpace IB b from
    ((trivializationAt EB (TangentSpace IB) b).symmL ℝ b).comp
      (ContinuousLinearMap.fst ℝ EB (AdjointModule IG G))

/-- The value of the anchor on a vector `(u, X)` of the model fibre is the tangent vector with
coordinates `u` in the preferred chart. -/
private theorem anchor_def (b : B) (c : EB × AdjointModule IG G) :
    anchor b (show AtiyahBundle IB IG G P b from c) =
      (trivializationAt EB (TangentSpace IB) b).symmL ℝ b c.1 :=
  -- The fibre is a type synonym of the model fibre `EB × 𝔤`, so this unfolds `anchor`.
  rfl

/-- The anchor sends the class of a tangent vector `v` to `dπ v`. -/
@[simp]
theorem anchor_mk (x : ManifoldTotalSpace G P) (v : TangentSpace (IB.prod IG) x) :
    anchor (proj G P x) (mk IB IG x v) = mfderiv (IB.prod IG) IB (proj G P) x v := by
  rw [mk_def, invariantCoord_apply]
  exact (anchor_def _ _).trans (Trivialization.symmL_continuousLinearMapAt _
    (mem_baseSet_trivializationAt EB (TangentSpace IB) (proj G P x)) _)

/-- In the preferred charts at `a` the anchor is the first projection `EB × 𝔤 → EB`. -/
theorem trivializationAt_anchor_snd {a b : B}
    (hb : b ∈ (trivializationAt G P a).baseSet) (hb' : b ∈ (chartAt HB a).source)
    (w : AtiyahBundle IB IG G P b) :
    (trivializationAt EB (TangentSpace IB) a ⟨b, anchor b w⟩).2 =
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a ⟨b, w⟩).2.1 := by
  induction w using induction_on with | h x v => ?_
  rw [anchor_mk, trivializationAt_mk hb, invariantCoord_apply]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
    (e := trivializationAt EB (TangentSpace IB) a) (by simpa using hb') _).symm

variable (IB IG G P) in
/-- The anchor is a smooth map of vector bundles. -/
theorem contMDiff_anchor :
    ContMDiff (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) IB.tangent ∞
      (fun w : TotalSpace (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) ↦
        (⟨w.proj, anchor w.proj w.snd⟩ : TangentBundle IB B)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun b ↦ anchor b)
    (ContinuousLinearMap.fst ℝ EB (AdjointModule IG G)) fun a b hb w ↦ by
      rw [baseSet_trivializationAt] at hb
      exact trivializationAt_anchor_snd hb.1.1 hb.1.2 w

/-- The anchor is surjective on every fibre. -/
theorem anchor_surjective (b : B) :
    Surjective (anchor b : AtiyahBundle IB IG G P b → TangentSpace IB b) := by
  -- By `anchor_def`, the anchor is the first projection followed by the inverse of a chart.
  exact (Trivialization.symmL_bijective ℝ _
    (mem_baseSet_trivializationAt EB (TangentSpace IB) b)).surjective.comp
    (LinearMap.fst_surjective (R := ℝ) (M := EB) (M₂ := AdjointModule IG G))

/-! ### The inclusion of the adjoint bundle -/

/-- The inclusion `j : ad(P) → TP ⧸ G` of the adjoint bundle. It sends `[p, X]` to the class of the
negative `-X♯(p)` of the fundamental vector of `X`. -/
def adjointInclusion (b : B) : AdjointBundle IG G P b →L[ℝ] AtiyahBundle IB IG G P b :=
  -- Both fibres are type synonyms of the model fibres `𝔤` and `EB × 𝔤`.
  show AdjointModule IG G →L[ℝ] EB × AdjointModule IG G from
    -ContinuousLinearMap.inr ℝ EB (AdjointModule IG G)

/-- **The inclusion of the adjoint bundle by fundamental vectors**: `j [x, X] = -[X♯(x)]`. -/
@[simp]
theorem adjointInclusion_mk (x : ManifoldTotalSpace G P) (X : GroupLieAlgebra IG G) :
    adjointInclusion (IB := IB) (proj G P x) (AssociatedBundle.mk G
        ((ManifoldTotalSpace.homeomorph G P).symm x).snd (AdjointModule.of X)) =
      -mk IB IG x (rightFundamentalVectorField (IB.prod IG) X x) := by
  rw [mk_def, invariantCoord_rightFundamentalVectorField
    (mem_baseSet_trivializationAt G P (proj G P x)), AssociatedBundle.mk_def,
    ← ManifoldTotalSpace.fiberCoord_homeomorph, Homeomorph.apply_symm_apply]
  -- Both sides are the vector `(0, -Y)` of the model fibre `EB × 𝔤`.
  exact Prod.ext rfl rfl

/-- **The inclusion of the adjoint bundle at a point of a fibre**: for a point `p` of the fibre of
`P` over `b`, `j [p, X]` is the class of the tangent vector `-X♯(p)`. The equality is in the total
space of `TP ⧸ G`, because the class lies over the base point of `p` in the charted total space,
which is `b` only propositionally. -/
theorem mk_adjointInclusion_mk {b : B} (p : P b) (X : GroupLieAlgebra IG G) :
    TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G P) b
        (adjointInclusion b (AssociatedBundle.mk G p (AdjointModule.of X))) =
      quotientMk IB IG G P ⟨ManifoldTotalSpace.homeomorph G P ⟨b, p⟩,
        -rightFundamentalVectorField (IB.prod IG) X
          (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩)⟩ := by
  suffices key : ∀ z : TotalSpace G P,
      TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G P) z.proj
          (adjointInclusion z.proj (AssociatedBundle.mk G z.snd (AdjointModule.of X))) =
        quotientMk IB IG G P ⟨ManifoldTotalSpace.homeomorph G P z,
          -rightFundamentalVectorField (IB.prod IG) X (ManifoldTotalSpace.homeomorph G P z)⟩ from
    key ⟨b, p⟩
  intro z
  obtain ⟨x, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).symm.surjective z
  rw [adjointInclusion_mk, ← map_neg, Homeomorph.apply_symm_apply, quotientMk_mk]

/-- In the preferred charts at `a` the inclusion of the adjoint bundle is the map `X ↦ (0, -X)` from
`𝔤` to `EB × 𝔤`. -/
theorem trivializationAt_adjointInclusion_snd {a b : B}
    (hb : b ∈ (trivializationAt G P a).baseSet) (w : AdjointBundle IG G P b) :
    (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
        ⟨b, adjointInclusion b w⟩).2 =
      (0, -(trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) a ⟨b, w⟩).2) := by
  -- Write `w` as a class `[z, X]`, where the point `z` of `P` comes from the charted total space.
  suffices key : ∀ (z : TotalSpace G P) (X : GroupLieAlgebra IG G),
      z.proj ∈ (trivializationAt G P a).baseSet →
      (trivializationAt (EB × AdjointModule IG G) (AtiyahBundle IB IG G P) a
          ⟨z.proj, adjointInclusion z.proj (AssociatedBundle.mk G z.snd (AdjointModule.of X))⟩).2 =
        (0, -(trivializationAt (AdjointModule IG G) (AdjointBundle IG G P) a
          ⟨z.proj, AssociatedBundle.mk G z.snd (AdjointModule.of X)⟩).2) by
    obtain ⟨p, X, rfl⟩ := AssociatedBundle.exists_mk w
    obtain ⟨X, rfl⟩ := AdjointModule.of.surjective X
    exact key ⟨b, p⟩ X hb
  intro z X hz
  obtain ⟨x, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).symm.surjective z
  rw [adjointInclusion_mk, ← map_neg, trivializationAt_mk hz, map_neg,
    invariantCoord_rightFundamentalVectorField hz, AssociatedBundle.trivializationAt_mk_snd hz,
    ← ManifoldTotalSpace.fiberCoord_homeomorph, Homeomorph.apply_symm_apply, Prod.neg_mk, neg_zero]

variable (IB IG G P) in
/-- The inclusion of the adjoint bundle is a smooth map of vector bundles. -/
theorem contMDiff_adjointInclusion :
    ContMDiff (IB.prod 𝓘(ℝ, AdjointModule IG G)) (IB.prod 𝓘(ℝ, EB × AdjointModule IG G)) ∞
      (fun w : TotalSpace (AdjointModule IG G) (AdjointBundle IG G P) ↦
        TotalSpace.mk' (EB × AdjointModule IG G) (E := AtiyahBundle IB IG G P) w.proj
          (adjointInclusion w.proj w.snd)) :=
  contMDiff_bundleMap_of_constant_coordinates (fun b ↦ adjointInclusion b)
    (-ContinuousLinearMap.inr ℝ EB (AdjointModule IG G)) fun a b hb w ↦ by
      have hb' := hb.2
      rw [baseSet_trivializationAt (IB := IB) (IG := IG)] at hb'
      rw [trivializationAt_adjointInclusion_snd hb'.1 w]
      simp

/-! ### Exactness -/

/-- The inclusion of the adjoint bundle is injective on every fibre. -/
theorem adjointInclusion_injective (b : B) :
    Injective (adjointInclusion b : AdjointBundle IG G P b → AtiyahBundle IB IG G P b) := by
  -- By definition `adjointInclusion b` is the negative of the inclusion of `𝔤` in `EB × 𝔤`.
  exact neg_injective.comp
    (LinearMap.inr_injective (R := ℝ) (M := EB) (M₂ := AdjointModule IG G))

/-- **Exactness of the Atiyah sequence** at `TP ⧸ G`: the kernel of the anchor is the image of the
adjoint bundle. -/
theorem exact_adjointInclusion_anchor (b : B) :
    Exact (adjointInclusion b : AdjointBundle IG G P b → AtiyahBundle IB IG G P b) (anchor b) := by
  have h : Exact (-LinearMap.inr ℝ EB (AdjointModule IG G))
      (LinearMap.fst ℝ EB (AdjointModule IG G)) := by
    rw [LinearMap.exact_iff, LinearMap.range_neg]
    exact Exact.inr_fst.linearMap_ker_eq
  -- By definition `adjointInclusion b` is the negative of the inclusion of `𝔤` in `EB × 𝔤`, and
  -- `anchor b` is the first projection followed by the inverse of a chart.
  exact (Injective.comp_exact_iff_exact
    (i := ((trivializationAt EB (TangentSpace IB) b).symmL ℝ b).toLinearMap)
    (Trivialization.symmL_bijective ℝ _
      (mem_baseSet_trivializationAt EB (TangentSpace IB) b)).injective).2 h

/-- The anchor vanishes on the adjoint bundle. -/
@[simp]
theorem anchor_adjointInclusion (b : B) (ξ : AdjointBundle IG G P b) :
    anchor b (adjointInclusion (IB := IB) b ξ) = 0 :=
  (exact_adjointInclusion_anchor b).apply_apply_eq_zero ξ

end TauCeti.AtiyahBundle
