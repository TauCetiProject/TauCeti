/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Flow
public import TauCeti.Geometry.Manifold.Submersion.Fiber
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.Family

/-!
# Ehresmann's fibration theorem

Let `f : P → B` be a proper smooth submersion between finite-dimensional boundaryless
Hausdorff manifolds, with `P` σ-compact, as it is when `B` is second-countable. This file proves
that `f` is locally trivial over its range. If `B` is connected, `f` is surjective unless `P` is
empty, and it is a smooth fibre bundle whose model fibre is the fibre `f⁻¹(b₀)` over any chosen
point `b₀`, with its regular-fibre manifold structure `TauCeti.regularFiberChartedSpace`.

Fix `b` in `B` and choose an Ehresmann connection on `f`. In a chart `e` at `b`, a vector `d` of
the model space gives a constant field, which is cut off by a bump function to a compactly supported
field `X_d` on `B` (`TauCeti.bumpChartField`). The time-one flow of `X_d` carries `b` to
`e⁻¹(e b + d)` when `d` is small. As `f` is proper, the horizontal lift `X_d^h` is complete, and its
time-one flow covers that of `X_d`; it therefore carries the fibre over `b` onto the fibre over
`e⁻¹(e b + d)`. The fields `X_d^h` depend linearly on `d`, so their flows are jointly smooth in `d`
and the point. With `d = e y - e b` this gives the local product
`(y, p) ↦ φ^(X_d^h)_1 p` from `U × f⁻¹(b)` onto `f⁻¹(U)`, where `U` is a coordinate ball at `b`.
This is transport along the radial paths of the ball.

No connectedness of `B` is used so far: around every point `b` of its range, the map `f` is a
product with its own fibre over `b` (`Manifold.IsSubmersion.exists_trivialization_regularFiber`).
Over a connected base, a diffeomorphism of `P` carrying `f⁻¹(b₀)` onto `f⁻¹(b)`
(`Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`) replaces the model fibre
`f⁻¹(b)` by `f⁻¹(b₀)`, which gives an atlas of `f` with one model fibre.

## Main definitions

* `Manifold.IsSubmersion.fibrationAtlas`: over a connected base, an atlas of smooth trivializations
  of a proper submersion with model fibre `f⁻¹(b₀)`.

## Main results

* `Manifold.IsSubmersion.exists_trivialization_regularFiber`: local triviality around a point
  `b` of the range of `f`, with model fibre `f⁻¹(b)`, over an arbitrary base.
* `Manifold.IsSubmersion.isContMDiff_fibrationAtlas`: the trivializations of the atlas are
  diffeomorphisms onto their images, so `TauCeti.MapFiber.Atlas.contMDiffFiberBundle` and
  `TauCeti.MapFiber.Atlas.totalSpaceDiffeomorph` apply.
* `Manifold.IsSubmersion.exists_contMDiffFiberBundle_of_isProperMap`: **Ehresmann's fibration
  theorem**. The fibres of `f` form a smooth fibre bundle with model fibre `f⁻¹(b₀)`, whose charted
  total space is diffeomorphic to `P` by `⟨b, p⟩ ↦ p`.
* `Manifold.IsSubmersion.nonempty_diffeomorph_regularFiber`: any two fibres of a proper submersion
  to a connected base are diffeomorphic.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), Lemma 9.2 (Ehresmann's fibration theorem).
* C. Ehresmann, *Les connexions infinitésimales dans un espace fibré différentiable*, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
-/

public section

open Bundle Set Filter Function Manifold Module Topology
open scoped Manifold ContDiff

namespace Manifold.IsSubmersion

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
  [IsManifold I ∞ P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B] [IsManifold J ∞ B]
  [BoundarylessManifold J B]
  {f : P → B}

/-- **Radial transport.** Around every point `b` of the base of a proper submersion there are an
open set `U` and smooth families `Φ y`, `Ψ y` of mutually inverse maps of `P`, for `y ∈ U`, such
that `Φ y` carries the fibre over `b` into the fibre over `y` and `Ψ y` carries it back. -/
private theorem exists_radialTransport [BoundarylessManifold I P] (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (b : B) :
    ∃ (U : Set B) (Φ Ψ : B × P → P), IsOpen U ∧ b ∈ U ∧
      ContMDiffOn (J.prod I) I ∞ Φ (U ×ˢ univ) ∧ ContMDiffOn (J.prod I) I ∞ Ψ (U ×ˢ univ) ∧
      (∀ y p, Ψ (y, Φ (y, p)) = p) ∧ (∀ y p, Φ (y, Ψ (y, p)) = p) ∧
      (∀ y ∈ U, ∀ p, f p = b → f (Φ (y, p)) = y) ∧
      ∀ y ∈ U, ∀ p, f p = y → f (Ψ (y, p)) = b := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨D, hD⟩ := hf.exists_isEhresmannConnection (m := ⊤) (by simp)
  obtain ⟨ρ, hρ, -⟩ := exists_contDiffBump_extChartAt_subset (I := J)
    (BoundarylessManifold.isInteriorPoint (x := b)) univ_mem
  let e := extChartAt J b
  -- The coordinate field `X d` in the direction `d`, and its horizontal lift `Y d`.
  let X (d : F) : Π y : B, TangentSpace J y := bumpChartField b ρ d
  let Y (d : F) : Π p : P, TangentSpace I p := hD.horizontalLiftField (X d)
  have hX (d : F) : CMDiff ∞ (T% (X d)) := contMDiff_bumpChartField d (n := ∞) (by simp) hρ
  have hX1 (d : F) : CMDiff 1 (T% (X d)) := (hX d).of_le (by simp)
  have hXc (d : F) : IsCompleteVectorField (X d) :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off (hX1 d)
      (isCompact_extChartAt_symm_image_closedBall hρ) fun _ hp ↦ bumpChartField_eq_zero d hp
  have hY1 (d : F) : CMDiff 1 (T% (Y d)) :=
    (hD.contMDiff_horizontalLiftField hf.contMDiff (by simp) (hX d)).of_le (by simp)
  have hYc (d : F) : IsCompleteVectorField (Y d) :=
    hD.isCompleteVectorField_horizontalLiftField hfp (hX1 d) (hY1 d) (hXc d)
  -- The fields depend linearly on `d`, so the flows of their lifts are jointly smooth.
  have hflow (t : ℝ) : ContMDiff (𝓘(ℝ, F).prod I) I ∞
      (fun z : F × P ↦ flowOf (Y z.1) t z.2) := by
    simpa only [bumpChartFieldL_apply] using hD.contMDiff_flowOf_horizontalLiftField_clm
      (X := bumpChartFieldL b ρ) hf.contMDiff (by simpa only [bumpChartFieldL_apply] using hX)
      (by simpa only [bumpChartFieldL_apply] using hYc) t
  -- The flow at time one of `X (e y - e b)` moves `b` to `y`.
  have hbase {y : B} (hy : y ∈ e.source) (hyr : e y ∈ Metric.ball (e b) ρ.rIn) :
      flowOf (X (e y - e b)) 1 b = y := by
    have : IsManifold J 2 B := .of_le (n := ∞) (by simp)
    rw [flowOf_apply]
    exact maximalIntegralCurve_bumpChartField_extChartAt_sub hρ hy hyr
  let U := e.source ∩ e ⁻¹' Metric.ball (e b) ρ.rIn
  have hδ : ContMDiffOn (J.prod I) (𝓘(ℝ, F).prod I) ∞
      (fun z : B × P ↦ (e z.1 - e b, z.2)) (U ×ˢ univ) := by
    refine .prodMk ((ContMDiffOn.sub ?_ contMDiffOn_const)) contMDiffOn_snd
    exact (contMDiffOn_extChartAt (x := b) (n := ∞)).comp contMDiffOn_fst fun z hz ↦
      extChartAt_source J b ▸ hz.1.1
  refine ⟨U, fun z ↦ flowOf (Y (e z.1 - e b)) 1 z.2, fun z ↦ flowOf (Y (e z.1 - e b)) (-1) z.2,
    (continuousOn_extChartAt b).isOpen_inter_preimage (isOpen_extChartAt_source b)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source b, Metric.mem_ball_self ρ.rIn_pos⟩,
    (hflow 1).comp_contMDiffOn hδ, (hflow (-1)).comp_contMDiffOn hδ,
    fun y p ↦ flowOf_neg_flowOf (hY1 _) ((hYc _).mem_flowDomain 1 p), fun y p ↦ ?_,
    fun y hy p hp ↦ ?_, fun y hy p hp ↦ ?_⟩
  · simpa only [neg_neg] using flowOf_neg_flowOf (hY1 _) ((hYc _).mem_flowDomain (-1) p)
  · dsimp only
    rw [hD.apply_flowOf_horizontalLiftField hfp (hX1 _) (hY1 _), hp, hbase hy.1 hy.2]
  · dsimp only
    rw [hD.apply_flowOf_horizontalLiftField hfp (hX1 _) (hY1 _), hp]
    calc flowOf (X (e y - e b)) (-1) y
        = flowOf (X (e y - e b)) (-1) (flowOf (X (e y - e b)) 1 b) := by rw [hbase hy.1 hy.2]
      _ = b := flowOf_neg_flowOf (hX1 _) ((hXc _).mem_flowDomain 1 b)

variable [I.Boundaryless]

/-- Local triviality of a proper submersion around `b`, with model fibre `f⁻¹(b₀)`, for a
diffeomorphism `Θ` of `P` carrying `f⁻¹(b₀)` onto `f⁻¹(b)`. As a trivialization is a total function,
the model fibre must have a point if `P` has one. -/
private theorem exists_trivialization_of_diffeomorph (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (b₀ b : B) (hne : P → Nonempty {p : P // f p = b₀}) (Θ : P ≃ₘ⟮I, I⟯ P)
    (hΘ : ∀ p, f (Θ p) = b ↔ f p = b₀) :
    letI := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (x := b₀)) (hf.isRegularValue (by simp) b₀)
    ∃ t : Trivialization {p : P // f p = b₀} f, b ∈ t.baseSet ∧
      ContMDiffOn I (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) ∞ t t.source ∧
      ContMDiffOn (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) I ∞
        t.toOpenPartialHomeomorph.symm t.target := by
  classical
  let := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (x := b₀)) (hf.isRegularValue (by simp) b₀)
  obtain ⟨U, Φ, Ψ, hU, hbU, hΦ, hΨ, hΨΦ, hΦΨ, hfΦ, hfΨ⟩ := hf.exists_radialTransport hfp b
  -- The fibre coordinate of `p`, read in `P`, and its lift to the fibre over `b₀`.
  let c (p : P) : P := Θ.symm (Ψ (f p, p))
  have hc {p : P} (hp : f p ∈ U) : f (c p) = b₀ := by
    rw [← hΘ, Θ.apply_symm_apply]
    exact hfΨ _ hp p rfl
  let κ (p : P) : {p : P // f p = b₀} := if h : f (c p) = b₀ then ⟨c p, h⟩ else (hne p).some
  have hκ {p : P} (hp : f p ∈ U) : (κ p).val = c p := by simp only [κ, dite_eq_left (hc hp)]
  have hsrc : IsOpen (f ⁻¹' U) := hU.preimage hf.contMDiff.continuous
  have hto : ContMDiffOn I (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) ∞
      (fun p ↦ (f p, κ p)) (f ⁻¹' U) := by
    refine hf.contMDiff.contMDiffOn.prodMk ((isSmoothEmbedding_coe_regularFiber (by simp)
      hf.contMDiff _ _).contMDiffOn_iff_comp.2 ?_)
    refine ContMDiffOn.congr (Θ.symm.contMDiff.comp_contMDiffOn (hΨ.comp
      (hf.contMDiff.prodMk contMDiff_id).contMDiffOn fun p hp ↦ ⟨hp, mem_univ _⟩))
      fun p hp ↦ hκ hp
  have hinv : ContMDiffOn (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) I ∞
      (fun z : B × {p : P // f p = b₀} ↦ Φ (z.1, Θ z.2.val)) (U ×ˢ univ) :=
    hΦ.comp (contMDiff_fst.prodMk (Θ.contMDiff.comp
      ((isSmoothEmbedding_coe_regularFiber (by simp) hf.contMDiff _ _).contMDiff.comp
        contMDiff_snd))).contMDiffOn fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hfinv {z : B × {p : P // f p = b₀}} (hz : z.1 ∈ U) : f (Φ (z.1, Θ z.2.val)) = z.1 :=
    hfΦ _ hz _ ((hΘ _).2 z.2.property)
  refine ⟨
    { toFun := fun p ↦ (f p, κ p)
      invFun := fun z ↦ Φ (z.1, Θ z.2.val)
      source := f ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun p hp ↦ ⟨hp, mem_univ _⟩
      map_target' := fun z hz ↦ mem_preimage.2 <| by rw [hfinv hz.1]; exact hz.1
      left_inv' := fun p hp ↦ by
        simp only [hκ hp, c, Θ.apply_symm_apply, hΦΨ]
      right_inv' := fun z hz ↦ by
        have h := hfinv hz.1
        refine Prod.ext h (Subtype.ext ?_)
        dsimp only
        rw [hκ (h.symm ▸ hz.1)]
        simp only [c, h, hΨΦ, Θ.symm_apply_apply]
      open_source := hsrc
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := hto.continuousOn
      continuousOn_invFun := hinv.continuousOn
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ ↦ rfl }, hbU, hto, hinv⟩

/-- **A proper submersion is locally trivial.** Around every point `b` of its range, a proper
smooth submersion `f` has a trivialization with model fibre `f⁻¹(b)` which is a diffeomorphism onto
its image. The base need not be connected. -/
theorem exists_trivialization_regularFiber (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    {b : B} (hb : b ∈ range f) :
    letI := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (x := b)) (hf.isRegularValue (by simp) b)
    ∃ t : Trivialization {p : P // f p = b} f, b ∈ t.baseSet ∧
      ContMDiffOn I (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) ∞ t t.source ∧
      ContMDiffOn (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) I ∞
        t.toOpenPartialHomeomorph.symm t.target :=
  hf.exists_trivialization_of_diffeomorph hfp b b (fun _ ↦ hb.elim fun p hp ↦ ⟨p, hp⟩)
    (Diffeomorph.refl I P ∞) fun _ ↦ Iff.rfl

variable [PreconnectedSpace B]

omit [I.Boundaryless] in
/-- Over a connected base, some diffeomorphism of `P` carries the fibre over `x` onto that over
`y`. -/
private theorem exists_diffeomorph_apply_eq_iff [BoundarylessManifold I P]
    (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f) (x y : B) :
    ∃ Θ : P ≃ₘ⟮I, I⟯ P, ∀ p, f (Θ p) = y ↔ f p = x := by
  obtain ⟨Θ, ψ, hΘ, rfl⟩ := hf.exists_diffeomorph_semiconj hfp x y
  exact ⟨Θ, fun p ↦ by rw [hΘ p]; exact ψ.injective.eq_iff⟩

/-- Local triviality over a connected base, with the model fibre `f⁻¹(b₀)` at every point. -/
private theorem exists_trivialization_fixedFiber (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (b₀ b : B) :
    letI := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (x := b₀)) (hf.isRegularValue (by simp) b₀)
    ∃ t : Trivialization {p : P // f p = b₀} f, b ∈ t.baseSet ∧
      ContMDiffOn I (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) ∞ t t.source ∧
      ContMDiffOn (J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)) I ∞
        t.toOpenPartialHomeomorph.symm t.target :=
  let ⟨Θ, hΘ⟩ := hf.exists_diffeomorph_apply_eq_iff hfp b₀ b
  hf.exists_trivialization_of_diffeomorph hfp b₀ b (fun p ↦
    let ⟨Θ', hΘ'⟩ := hf.exists_diffeomorph_apply_eq_iff hfp (f p) b₀
    ⟨Θ' p, (hΘ' p).2 rfl⟩) Θ hΘ

/-- **The atlas of Ehresmann's fibration theorem**: for a proper smooth submersion `f` to
a connected base, smooth trivializations of `f` around every point of the base, all with model
fibre `f⁻¹(b₀)`. -/
noncomputable def fibrationAtlas (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (b₀ : B) : MapFiber.Atlas (MapFiber f b₀) f :=
  .ofTrivAt (fun b ↦ (hf.exists_trivialization_fixedFiber hfp b₀ b).choose) fun b ↦
    (hf.exists_trivialization_fixedFiber hfp b₀ b).choose_spec.1

/-- The trivializations of `fibrationAtlas` are diffeomorphisms onto their images, for the
regular-fibre manifold structure on the model fibre `f⁻¹(b₀)`. -/
theorem isContMDiff_fibrationAtlas (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (b₀ : B) :
    letI := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (x := b₀)) (hf.isRegularValue (by simp) b₀)
    (hf.fibrationAtlas hfp b₀).IsContMDiff ∞ J
      𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ) I := by
  let := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (x := b₀)) (hf.isRegularValue (by simp) b₀)
  have h (b : B) := (hf.exists_trivialization_fixedFiber hfp b₀ b).choose_spec.2
  constructor <;> intro t ht <;> rw [fibrationAtlas, MapFiber.Atlas.charts_ofTrivAt] at ht <;>
    obtain ⟨b, rfl⟩ := ht
  exacts [(h b).1, (h b).2]

/-- **Ehresmann's fibration theorem.** Let `f : P → B` be a proper smooth submersion
between finite-dimensional boundaryless Hausdorff manifolds, with `P` σ-compact and `B`
connected, and let `b₀ : B`. For some smooth atlas of dimension `dim P - dim B` on the fibre
`f⁻¹(b₀)`, for which its inclusion in `P` is a smooth embedding, the fibres of `f` with their
subspace topologies form a smooth fibre bundle with model fibre `f⁻¹(b₀)`, and its charted total
space is diffeomorphic to `P` by `⟨b, p⟩ ↦ p`. If `P` is not empty, `f` is automatically
surjective. -/
theorem exists_contMDiffFiberBundle_of_isProperMap (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (b₀ : B) :
    ∃ (_ : ChartedSpace (Fin (finrank ℝ E - finrank ℝ F) → ℝ) (MapFiber f b₀))
      (_ : FiberBundle (MapFiber f b₀) (MapFiber f)),
      IsManifold 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ) ∞ (MapFiber f b₀) ∧
      IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ) I ∞
        (Subtype.val : MapFiber f b₀ → P) ∧
      ContMDiffFiberBundle ∞ (MapFiber f b₀) (MapFiber f) J
        𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ) ∧
      ∃ φ : ManifoldTotalSpace (MapFiber f b₀) (MapFiber f)
          ≃ₘ^∞⟮J.prod 𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ), I⟯ P,
        ∀ x, φ x =
          ((ManifoldTotalSpace.homeomorph (MapFiber f b₀) (MapFiber f)).symm x).snd.val := by
  let := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (x := b₀)) (hf.isRegularValue (by simp) b₀)
  have hA := hf.isContMDiff_fibrationAtlas hfp b₀
  let A := hf.fibrationAtlas hfp b₀
  exact ⟨inferInstance, A.fiberBundle, isManifold_regularFiber (by simp) hf.contMDiff _ _,
    isSmoothEmbedding_coe_regularFiber (by simp) hf.contMDiff _ _, A.contMDiffFiberBundle hA,
    A.totalSpaceDiffeomorph hA, fun x ↦ by
      rw [A.totalSpaceDiffeomorph_apply hA, MapFiber.totalSpaceHomeomorph_apply]⟩

/-- **Any two fibres of a proper submersion onto a connected base are diffeomorphic**, for their
regular-fibre manifold structures. -/
theorem nonempty_diffeomorph_regularFiber (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (x y : B) :
    letI := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (x := x)) (hf.isRegularValue (by simp) x)
    letI := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (x := y)) (hf.isRegularValue (by simp) y)
    Nonempty ({p : P // f p = x} ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ),
      𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ F) → ℝ)⟯ {p : P // f p = y}) := by
  let hx := hf.isRegularValue (by simp) x
  let hy := hf.isRegularValue (by simp) y
  let _ := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (x := x)) hx
  let _ := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (x := y)) hy
  obtain ⟨Θ, hΘ⟩ := hf.exists_diffeomorph_apply_eq_iff hfp x y
  exact ⟨{
    toEquiv := Θ.toEquiv.subtypeEquiv fun p ↦ (hΘ p).symm
    contMDiff_toFun := (isSmoothEmbedding_coe_regularFiber (by simp) hf.contMDiff _
      hy).contMDiff_iff_comp.2 (Θ.contMDiff.comp (isSmoothEmbedding_coe_regularFiber (by simp)
        hf.contMDiff _ hx).contMDiff)
    contMDiff_invFun := (isSmoothEmbedding_coe_regularFiber (by simp) hf.contMDiff _
      hx).contMDiff_iff_comp.2 (Θ.symm.contMDiff.comp (isSmoothEmbedding_coe_regularFiber (by simp)
        hf.contMDiff _ hy).contMDiff) }⟩

end Manifold.IsSubmersion
