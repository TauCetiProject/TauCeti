/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sard.Transversality.Relative.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.TubularNeighborhood.Retraction
import TauCeti.Topology.UniformSpace.Compact

/-!
# Relative transversality up to homotopy

Let `f : Q → P` be a continuous map from a Hausdorff σ-compact manifold into a compact manifold
without boundary, `C ⊆ Q` closed, and `g : Z → P` a smooth topological embedding. If `f` is smooth
on a neighbourhood of `C` and transverse to `g` at the points of `C`, then `f` is homotopic
relative to `C` to a smooth map transverse to `g`, by a homotopy whose tracks stay in any given
neighbourhood `D` of the diagonal of `P`. This is the transversality homotopy theorem in its
relative form.

For sources with boundary or corners the hypotheses and conclusions concern each stratum, and
transversality along `C` is needed on the boundary strata too: for `Q = [0, 1]`, `C = {0}`, `P` a
circle, `Z` a point and `f` an immersion with `f 0 ∈ range g`, `f` is transverse to `g` on the
interior, but for every map agreeing with `f` at `0` the restriction to the boundary stratum `{0}`
meets `g` without being transverse to it.

## Main results

* `ContinuousMap.exists_contMDiff_homotopyRel_of_dense`: `f` is homotopic relative to `C` to a
  smooth map with a property `T`, whenever `T` holds for a dense set of the perturbations
  `q ↦ r (e (h q) + β q • s)` of every smooth map `h` agreeing with `f` near `C`.
* `ContinuousMap.exists_contMDiff_homotopyRel_transverse`: the relative transversality homotopy
  theorem for a source without boundary.
* `ContinuousMap.exists_contMDiff_homotopyRel_transverse_halfSpace`: the same for a source
  modelled on a half-space, on the interior and the boundary separately.
* `ContinuousMap.exists_contMDiff_homotopyRel_transverse_quadrant`: the same for a source
  modelled on a quadrant, on each depth stratum.
* `ContinuousMap.exists_contMDiff_homotopyRel_transverse_of_range_eq`: the same for a source over
  a model on `ℝᵈ` whose range is cut out by the nonnegativity of some coordinates.

## Implementation notes

The proof smooths `f` relative to a closed neighbourhood of `C` and then perturbs the smoothed map
`h` to `q ↦ r (e (h q) + β q • s)`, through a submersive tubular retraction `r` of an embedding
`e : P → V` and a cutoff `β` vanishing exactly on `C`. Generic small `s` give a map transverse to
`g`, and shrinking `s` to `0` gives the homotopy.

## References

* V. Guillemin, A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 2, §3
  (the extension theorem).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.36 (transversality homotopy theorem).
-/

public section

noncomputable section

open Function Metric Module Set Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace ContinuousMap

/-- Moving `v` by `c • s` with `c ∈ [0, 1]` and `‖s‖ < ε` stays within `ε` of `v`: the case of
`Convex.add_smul_mem` for the ball of radius `ε` about `v`. -/
private theorem dist_add_smul_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c ε : ℝ}
    (hc : c ∈ Icc 0 1) {s : V} (hs : ‖s‖ < ε) (v : V) : dist (v + c • s) v < ε :=
  (convex_ball v ε).add_smul_mem (mem_ball_self ((norm_nonneg s).trans_lt hs))
    (by simpa [dist_eq_norm] using hs) hc

/-- Transversality to `g` of the restriction of a map to a subset `S`, at a point `x` of `S` where
the map agrees near `x` with a map `f` whose restriction is transverse to `g` at `x`. -/
private theorem sup_range_mfderiv_comp_subtypeVal_eq_top_of_eventuallyEq
    {EP HP P EZ HZ Z ES HS M : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IP : ModelWithCorners ℝ EP HP} {IZ : ModelWithCorners ℝ EZ HZ}
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace P] [ChartedSpace HP P]
    [TopologicalSpace Z] [ChartedSpace HZ Z] [TopologicalSpace M] {S : Set M}
    [ChartedSpace HS S] {g : Z → P} {h f : M → P} {x : S} (hx : h =ᶠ[𝓝 (x : M)] f) {z : Z}
    (hz : h x = g z)
    (htr : f x = g z →
      (mfderiv IS IP (fun y : S ↦ f y) x).range ⊔
        (((tangentSpaceCast IP (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) :
    (mfderiv IS IP (fun y : S ↦ h y) x).range ⊔
      (((tangentSpaceCast IP (g z) (h x)).toContinuousLinearMap).comp
        (mfderiv IZ IP g z)).range = ⊤ := by
  have hE : (fun y : S ↦ h y) =ᶠ[𝓝 x] fun y ↦ f y :=
    hx.comp_tendsto continuous_subtypeVal.continuousAt
  exact hE.sup_range_mfderiv_tangentSpaceCast_eq_top_iff.2 (htr (hE.eq_of_nhds.symm.trans hz))

variable {EQ HQ Q EP HP P EZ HZ Z : Type*}
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ] [TopologicalSpace HQ]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [TopologicalSpace HP]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ] [TopologicalSpace HZ]
  {IQ : ModelWithCorners ℝ EQ HQ} {IP : ModelWithCorners ℝ EP HP} {IZ : ModelWithCorners ℝ EZ HZ}
  [IP.Boundaryless] [IZ.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] [T2Space Q] [SigmaCompactSpace Q]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P] [CompactSpace P]
  [TopologicalSpace Z] [ChartedSpace HZ Z] [IsManifold IZ ∞ Z]
  {g : Z → P}

omit [T2Space Q] [SigmaCompactSpace Q] [T2Space P] [CompactSpace P] in
/-- The homotopy `t ↦ r (e (h q) + (t * β q) • s)` from `h` to its retracted perturbation, for a
parameter `s` within the uniform radius of the retraction: it is fixed on the zeros of `β`, and its
tracks stay `D`-close to `h`. -/
private theorem exists_homotopyRel_retractFamily {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {D : Set (P × P)} {e : P → V} {r : V → P} {W : Set V} {ε : ℝ}
    (hr : ContinuousOn r W) (he : Continuous e) (hre : ∀ y, r (e y) = y)
    (hεW : ∀ y v, dist v (e y) < ε → v ∈ W ∧ (r v, y) ∈ D) (h : C(Q, P)) {β : Q → ℝ}
    (hβ : Continuous β) (hβI : ∀ q, β q ∈ Icc 0 1) {s : V} (hs : ‖s‖ < ε) :
    ∃ F : h.HomotopyRel ⟨fun q ↦ r (e (h q) + β q • s), hr.comp_continuous
        ((he.comp h.continuous).add (hβ.smul continuous_const))
        fun q ↦ (hεW (h q) _ (dist_add_smul_lt (hβI q) hs _)).1⟩
        {q | β q = 0},
      ∀ t q, (F (t, q), h q) ∈ D := by
  have hball (t : I) (q : Q) : dist (e (h q) + ((t : ℝ) * β q) • s) (e (h q)) < ε :=
    dist_add_smul_lt ⟨mul_nonneg (unitInterval.nonneg t) (hβI q).1,
      (mul_le_of_le_one_left (hβI q).1 (unitInterval.le_one t)).trans (hβI q).2⟩ hs _
  refine ⟨{ toFun := fun p ↦ r (e (h p.2) + ((p.1 : ℝ) * β p.2) • s)
            continuous_toFun := hr.comp_continuous
              ((he.comp (h.continuous.comp continuous_snd)).add
                (((continuous_subtypeVal.comp continuous_fst).mul
                  (hβ.comp continuous_snd)).smul continuous_const))
              fun p ↦ (hεW _ _ (hball p.1 p.2)).1
            map_zero_left := fun q ↦ by simp [hre]
            map_one_left := fun q ↦ by simp
            prop' := fun t q hq ↦ by simp [hq.out, hre] }, fun t q ↦ (hεW _ _ (hball t q)).2⟩

/-- **Relative homotopy to a smooth map with a generic property.** Let `f : Q → P` be a continuous
map from a Hausdorff σ-compact manifold into a compact Hausdorff manifold without boundary, smooth
on a neighbourhood of a closed set `C ⊆ Q`, and let `T` be a property of maps `Q → P`. Suppose that
for every smooth `h : Q → P` agreeing with `f` near `C`, every smooth `e : P → ℝⁿ` with a retraction
`r` (`r ∘ e = id`) which is a smooth submersion on an open set `W`, and every smooth `β : Q → ℝ`
with `β ≥ 0` whose zeros lie in `C`, the property `T` holds for the perturbations
`q ↦ r (e (h q) + β q • s)` with `s` in a dense subset of any open set `O` of parameters for which
`e (h q) + β q • s` stays in `W`. Then `f` is homotopic relative to `C` to a smooth map `f'` with
`T f'`, by a homotopy whose tracks stay in a given neighbourhood `D` of the diagonal of `P`. If `Q`
is empty, `T f` is assumed as well. -/
theorem exists_contMDiff_homotopyRel_of_dense {T : (Q → P) → Prop} (f : C(Q, P))
    {C U : Set Q} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C) (hfU : ContMDiffOn IQ IP ∞ f U)
    {D : Set (P × P)} (hD : D ∈ 𝓝ˢ (diagonal P)) (hT₀ : IsEmpty Q → T f)
    (hT : ∀ h : Q → P, ContMDiff IQ IP ∞ h → (∀ q ∈ C, h =ᶠ[𝓝 q] f) →
      ∀ (n : ℕ) (e : P → EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin n) → P) (W : Set _),
      IsOpen W → ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) IP ∞ r W →
      (∀ v ∈ W, Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) IP r v)) →
      (∀ y, r (e y) = y) → ContMDiff IP 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e →
      ∀ β : Q → ℝ, ContMDiff IQ 𝓘(ℝ) ∞ β → (∀ q, 0 ≤ β q) → (∀ q, β q = 0 → q ∈ C) →
      ∀ O : Opens (EuclideanSpace ℝ (Fin n)), (∀ q, ∀ s ∈ O, e (h q) + β q • s ∈ W) →
      Dense {s : O | T fun q ↦ r (e (h q) + β q • (s : EuclideanSpace ℝ (Fin n)))}) :
    ∃ f' : C(Q, P), ContMDiff IQ IP ∞ f' ∧ T f' ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨f, fun x ↦ isEmptyElim x, hT₀ hQ, .refl f C, fun _ x ↦ isEmptyElim x⟩
  have : Nonempty P := ⟨f hQ.some⟩
  obtain ⟨D₁, hD₁, hD₁D⟩ := TauCeti.exists_mem_nhdsSet_diagonal_comp_subset hD
  have hD₁D' (a b) (hab : (a, b) ∈ D₁) : (a, b) ∈ D :=
    hD₁D ⟨b, hab, subset_of_mem_nhdsSet hD₁ (mem_diagonal b)⟩
  -- Smooth `f` relative to the closure of an open `O ⊇ C` inside the interior of `U`.
  have : LocallyCompactSpace Q := Manifold.locallyCompact_of_finiteDimensional IQ
  obtain ⟨O, hO, hCO, hOU⟩ :=
    normal_exists_closure_subset hC isOpen_interior (subset_interior_iff_mem_nhdsSet.2 hU)
  obtain ⟨h, hh, F₁, hF₁⟩ := f.exists_contMDiff_homotopyRel ⊤ isClosed_closure
    (isOpen_interior.mem_nhdsSet.2 hOU) (hfU.mono interior_subset) hD₁
  have hhC (q) (hq : q ∈ C) : (h : Q → P) =ᶠ[𝓝 q] f :=
    Filter.mem_of_superset (hO.mem_nhds (hCO hq)) fun x hx ↦
      (F₁.fst_eq_snd (subset_closure hx)).symm
  -- Embed `P`, retract, and cut off along `C`.
  obtain ⟨n, ⟨e⟩⟩ : ∃ n : ℕ, Nonempty (TauCeti.SmoothEmbedding IP 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ P
      (EuclideanSpace ℝ (Fin n))) := TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact
  obtain ⟨W, hW, -, r, hr, hre, hsub, ε, hε, hεW⟩ :=
    e.exists_contMDiffOn_retraction_pos_forall_dist_lt hD₁
  obtain ⟨β, hβ, hβI, hβC, -⟩ :=
    exists_contMDiff_zero_iff_one_iff_of_isClosed IQ (n := ⊤) hC isClosed_empty (disjoint_empty C)
  have hβI' (q : Q) : β q ∈ Icc 0 1 := hβI (mem_range_self q)
  have hβs (q : Q) (s : EuclideanSpace ℝ (Fin n)) (hs : ‖s‖ < ε) :
      e (h q) + β q • s ∈ W :=
    (hεW (h q) _ (dist_add_smul_lt (hβI' q) hs _)).1
  -- A good parameter in the ball of radius `ε`.
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball 0 ε, isOpen_ball⟩
  have : Nonempty B := ⟨⟨0, mem_ball_self hε⟩⟩
  obtain ⟨⟨s, hsB⟩, hs⟩ := (hT h hh hhC n e r W hW hr
    (fun v hv ↦ (hsub v hv).surjective_mfderiv (by simp)) hre e.contMDiff β hβ
    (fun q ↦ (hβI' q).1) (fun q hq ↦ (hβC q).2 hq) B
    (fun q s hs ↦ hβs q s (mem_ball_zero_iff.1 hs))).nonempty
  obtain ⟨F₂, hF₂⟩ := exists_homotopyRel_retractFamily hr.continuousOn e.contMDiff.continuous hre
    hεW h hβ.continuous hβI' (mem_ball_zero_iff.1 hsB)
  -- Both homotopies are fixed on `C`, which lies in `closure O` and in the zero set of `β`.
  let G₁ : f.HomotopyRel h C := ⟨F₁.toHomotopy, fun t q hq ↦ F₁.prop' t q (subset_closure (hCO hq))⟩
  let G₂ : h.HomotopyRel _ C := ⟨F₂.toHomotopy, fun t q hq ↦ F₂.prop' t q ((hβC q).1 hq)⟩
  refine ⟨_, hr.comp_contMDiff ((e.contMDiff.comp hh).add (hβ.smul contMDiff_const))
      fun q ↦ hβs q s (mem_ball_zero_iff.1 hsB), hs,
    G₁.trans G₂, fun t x ↦ ?_⟩
  rw [HomotopyRel.trans_apply]
  split_ifs
  · exact hD₁D' _ _ (hF₁ _ x)
  · exact hD₁D ⟨_, hF₂ _ x, by simpa only [HomotopyWith.apply_one] using hF₁ 1 x⟩

/-- **Relative transversality homotopy theorem.** Let `f : Q → P` be a continuous map from a
Hausdorff σ-compact manifold without boundary over a finite-dimensional model into a compact
Hausdorff manifold without boundary, `C ⊆ Q` closed, and `g : Z → P` a smooth topological embedding
of a manifold without boundary. If `f` is smooth on a neighbourhood `U` of `C` and transverse to `g`
at the points of `C`, then `f` is homotopic relative to `C` to a smooth map transverse to `g`, by a
homotopy whose tracks stay in a given neighbourhood `D` of the diagonal. -/
theorem exists_contMDiff_homotopyRel_transverse [IQ.Boundaryless] (f : C(Q, P)) {C U : Set Q}
    (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C) (hfU : ContMDiffOn IQ IP ∞ f U) (hg : ContMDiff IZ IP ∞ g)
    (hgi : IsEmbedding g)
    (htr : ∀ q ∈ C, ∀ z, f q = g z →
      (mfderiv IQ IP f q).range ⊔
        (((tangentSpaceCast IP (g z) (f q)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤)
    {D : Set (P × P)} (hD : D ∈ 𝓝ˢ (diagonal P)) :
    ∃ f' : C(Q, P), ContMDiff IQ IP ∞ f' ∧
      (∀ q z, f' q = g z →
        (mfderiv IQ IP f' q).range ⊔
          (((tangentSpaceCast IP (g z) (f' q)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  refine f.exists_contMDiff_homotopyRel_of_dense (T := fun f' ↦ ∀ q z, f' q = g z →
      (mfderiv IQ IP f' q).range ⊔
        (((tangentSpaceCast IP (g z) (f' q)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤) hC hU hfU hD (fun _ q ↦ isEmptyElim q)
    fun h hh hhC n e r W hW hr hrs hre he β hβ hβ0 hβC O hOW ↦ ?_
  simpa only [Prod.forall] using hh.dense_setOf_forall_transverse_retractFamily hW hr hrs hre he
    hβ hβ0 hOW hg hgi (by simp) fun q z hq hqz ↦
      Filter.EventuallyEq.sup_range_mfderiv_tangentSpaceCast_eq_top_iff (hhC q (hβC q hq)) |>.2
        (htr q (hβC q hq) z (Filter.EventuallyEq.eq_of_nhds (hhC q (hβC q hq)) ▸ hqz))

section Strata

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]

/-- **Relative transversality homotopy theorem for a manifold with boundary.** The analogue of
`ContinuousMap.exists_contMDiff_homotopyRel_transverse` for a source `M` modelled on the half-space
`𝓡∂ (d + 1)`: if `f` is smooth near `C` and its restrictions to the interior and to the boundary of
`M` are transverse to `g` at the points of `C`, then `f` is homotopic relative to `C`, within `D`,
to a smooth map whose restrictions to the interior and to the boundary are transverse to `g`. -/
theorem exists_contMDiff_homotopyRel_transverse_halfSpace
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M] (f : C(M, P))
    {C U : Set M} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C) (hfU : ContMDiffOn (𝓡∂ (d + 1)) IP ∞ f U)
    (hg : ContMDiff IZ IP ∞ g) (hgi : IsEmbedding g)
    (hint : ∀ x : (𝓡∂ (d + 1)).interior M, (x : M) ∈ C → ∀ z, f x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP (fun x : (𝓡∂ (d + 1)).interior M ↦ f x)
          x).range ⊔
        (((tangentSpaceCast IP (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤)
    (hbd : ∀ x : (𝓡∂ (d + 1)).boundary M, (x : M) ∈ C → ∀ z, f x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP (fun x : (𝓡∂ (d + 1)).boundary M ↦ f x)
          x).range ⊔
        (((tangentSpaceCast IP (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤)
    {D : Set (P × P)} (hD : D ∈ 𝓝ˢ (diagonal P)) :
    ∃ f' : C(M, P), ContMDiff (𝓡∂ (d + 1)) IP ∞ f' ∧
      (∀ (x : (𝓡∂ (d + 1)).interior M) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP (fun x : (𝓡∂ (d + 1)).interior M ↦ f' x)
            x).range ⊔
          (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) ∧
      (∀ (x : (𝓡∂ (d + 1)).boundary M) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP (fun x : (𝓡∂ (d + 1)).boundary M ↦ f' x)
            x).range ⊔
          (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  obtain ⟨f', hf', ⟨hi, hb⟩, F, hF⟩ := f.exists_contMDiff_homotopyRel_of_dense
    (T := fun f' : M → P ↦
      (∀ (x : (𝓡∂ (d + 1)).interior M) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) IP (fun x : (𝓡∂ (d + 1)).interior M ↦ f' x)
            x).range ⊔
          (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) ∧
      ∀ (x : (𝓡∂ (d + 1)).boundary M) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) IP (fun x : (𝓡∂ (d + 1)).boundary M ↦ f' x)
            x).range ⊔
          (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤)
    hC hU hfU hD (fun hM ↦ ⟨fun x ↦ (hM.false x).elim, fun x ↦ (hM.false x).elim⟩)
    fun h hh hhC n e r W hW hr hrs hre he β hβ hβ0 hβC O hOW ↦ by
      simpa only [Prod.forall] using hh.dense_setOf_forall_transverse_retractFamily_halfSpace hW hr
        hrs hre he hβ hβ0 hOW hg hgi (by simp)
        (fun x z hq hqz ↦ sup_range_mfderiv_comp_subtypeVal_eq_top_of_eventuallyEq
          (hhC x (hβC x hq)) hqz (hint x (hβC x hq) z))
        fun x z hq hqz ↦ sup_range_mfderiv_comp_subtypeVal_eq_top_of_eventuallyEq
          (hhC x (hβC x hq)) hqz (hbd x (hβC x hq) z)
  exact ⟨f', hf', hi, hb, F, hF⟩

/-- **Relative transversality homotopy theorem for a manifold over a region model.** The analogue
of `ContinuousMap.exists_contMDiff_homotopyRel_transverse` for a source `M` over a model `IM` on
`ℝᵈ` whose range is cut out by the nonnegativity of the coordinates of `T`. As there, `M` is
Hausdorff and σ-compact, `P` is a compact Hausdorff manifold without boundary, `C` is closed and
`g` is a smooth topological embedding. If `f` is smooth on a neighbourhood `U` of `C` and its
restriction to every depth stratum of `M` is transverse to `g` at the points of `C`, then `f` is
homotopic relative to `C` to a smooth map whose restriction to every depth stratum is transverse
to `g`, by a homotopy `F` with `(F (t, x), f x) ∈ D` for all `t` and `x`, for the given
neighbourhood `D` of the diagonal. The strata carry the charts of
`TauCeti.depthStratumChartedSpaceOfRangeEq`. -/
theorem exists_contMDiff_homotopyRel_transverse_of_range_eq {G : Type*} [TopologicalSpace G]
    {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) G} {T : Set (Fin d)} [ChartedSpace G M]
    [IsManifold IM ∞ M] (hI : range IM = {z | ∀ i ∈ T, 0 ≤ z i}) (f : C(M, P)) {C U : Set M}
    (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C) (hfU : ContMDiffOn IM IP ∞ f U) (hg : ContMDiff IZ IP ∞ g)
    (hgi : IsEmbedding g)
    (htr : ∀ k, letI := TauCeti.depthStratumChartedSpaceOfRangeEq k M hI
      ∀ x : IM.depthStratum M k, (x : M) ∈ C → ∀ z, f x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : IM.depthStratum M k ↦ f x) x).range ⊔
          (((tangentSpaceCast IP (g z) (f x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤)
    {D : Set (P × P)} (hD : D ∈ 𝓝ˢ (diagonal P)) :
    ∃ f' : C(M, P), ContMDiff IM IP ∞ f' ∧
      (∀ k, letI := TauCeti.depthStratumChartedSpaceOfRangeEq k M hI
        ∀ (x : IM.depthStratum M k) z, f' x = g z →
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
              (fun x : IM.depthStratum M k ↦ f' x) x).range ⊔
            (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
              (mfderiv IZ IP g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  have : IsManifold IM 1 M := .of_le (n := ∞) (by simp)
  refine f.exists_contMDiff_homotopyRel_of_dense
    (T := fun f' : M → P ↦ ∀ k, letI := TauCeti.depthStratumChartedSpaceOfRangeEq k M hI
      ∀ (x : IM.depthStratum M k) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : IM.depthStratum M k ↦ f' x) x).range ⊔
          (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤)
    hC hU hfU hD (fun hM _ x ↦ (hM.false x).elim)
    fun h hh hhC n e r W hW hr hrs hre he β hβ hβ0 hβC O hOW ↦ ?_
  simpa only [Prod.forall] using hh.dense_setOf_forall_transverse_retractFamily_of_range_eq hI hW
    hr hrs hre he hβ hβ0 hOW hg hgi (by simp) fun k x z hq hqz ↦
      let _ := TauCeti.depthStratumChartedSpaceOfRangeEq k M hI
      sup_range_mfderiv_comp_subtypeVal_eq_top_of_eventuallyEq (hhC x (hβC x hq)) hqz
        (htr k x (hβC x hq) z)

/-- **Relative transversality homotopy theorem for a manifold with corners.** The analogue of
`ContinuousMap.exists_contMDiff_homotopyRel_transverse` for a source `M` modelled on the quadrant
`𝓡c d`, under the same hypotheses: if `f` is smooth on a neighbourhood `U` of `C` and its
restriction to every depth stratum of `M` is transverse to `g` at the points of `C`, then `f` is
homotopic relative to `C` to a smooth map whose restriction to every depth stratum is transverse
to `g`, by a homotopy `F` with `(F (t, x), f x) ∈ D` for all `t` and `x`. -/
theorem exists_contMDiff_homotopyRel_transverse_quadrant [ChartedSpace (EuclideanQuadrant d) M]
    [IsManifold (𝓡c d) ∞ M] (f : C(M, P)) {C U : Set M} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C)
    (hfU : ContMDiffOn (𝓡c d) IP ∞ f U) (hg : ContMDiff IZ IP ∞ g) (hgi : IsEmbedding g)
    (htr : ∀ k, ∀ x : (𝓡c d).depthStratum M k, (x : M) ∈ C → ∀ z, f x = g z →
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
          (fun x : (𝓡c d).depthStratum M k ↦ f x) x).range ⊔
        (((tangentSpaceCast IP (g z) (f x)).toContinuousLinearMap).comp
          (mfderiv IZ IP g z)).range = ⊤)
    {D : Set (P × P)} (hD : D ∈ 𝓝ˢ (diagonal P)) :
    ∃ f' : C(M, P), ContMDiff (𝓡c d) IP ∞ f' ∧
      (∀ k, ∀ (x : (𝓡c d).depthStratum M k) z, f' x = g z →
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (d - k))) IP
            (fun x : (𝓡c d).depthStratum M k ↦ f' x) x).range ⊔
          (((tangentSpaceCast IP (g z) (f' x)).toContinuousLinearMap).comp
            (mfderiv IZ IP g z)).range = ⊤) ∧
      ∃ F : f.HomotopyRel f' C, ∀ t x, (F (t, x), f x) ∈ D := by
  -- The quadrant instance on each stratum is the region one, `TauCeti.depthStratumChartedSpace_eq`.
  obtain ⟨f', hf', htr', F, hF⟩ := f.exists_contMDiff_homotopyRel_transverse_of_range_eq
    (ModelWithCorners.range_modelWithCornersEuclideanQuadrant_eq d) hC hU hfU hg hgi
    (fun k ↦ by rw [← TauCeti.depthStratumChartedSpace_eq k M]; exact htr k) hD
  refine ⟨f', hf', fun k ↦ ?_, F, hF⟩
  have := htr' k
  rwa [← TauCeti.depthStratumChartedSpace_eq k M] at this

end Strata

end ContinuousMap
