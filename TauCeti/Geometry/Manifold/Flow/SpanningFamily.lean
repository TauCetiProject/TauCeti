/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.VectorField.Chart.Spanning
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.RegularValue.Partial

/-!
# Spanning vector fields and their submersive flow families

To move a map `f : N → M` in every direction of `M` at once near a compact set `K ⊆ M`, take
finitely many compactly supported vector fields `V 0, …, V (k - 1)` whose values span the tangent
space at every point of `K`, and flow along all of them: the family of maps
`(t, y) ↦ orderedFlowOf V t (f y)`, `t ∈ ℝᵏ`, where
`TauCeti.orderedFlowOf V t = φ^(V 0)_(t 0) ∘ ⋯ ∘ φ^(V (k-1))_(t (k-1))` composes their flows. This
file shows that the family is a submersion near the times zero.

* **Spanning fields.** On a finite-dimensional Hausdorff boundaryless smooth manifold, for a
  compact set `K` inside an open set `U`, there are finitely many smooth vector fields vanishing
  outside one compact subset of `U` whose values at each point of `K` span its tangent space
  (`TauCeti.exists_span_range_eq_top_of_isCompact`, in
  `TauCeti.Geometry.Manifold.VectorField.Chart.Spanning`). The fields are complete
  (`TauCeti.isCompleteVectorField_of_isCompact_of_eq_zero_off`), and their ordered flows are the
  identity outside the compact set (`TauCeti.orderedFlowOf_eq_self_of_forall_eq_zero`).
* **Smoothness.** For a `C^n` map `f` from a normed space and `C^n` fields vanishing outside one
  compact set, the family is `C^n` (`TauCeti.contMDiff_orderedFlowOf_comp`).
* **The family of a map.** At `(0, z)` the derivative of the family in the times is
  `τ ↦ ∑ i, τ i • V i (f z)` (`TauCeti.mfderiv_orderedFlowOf_zero_apply`). So for complete `C¹`
  fields whose values at `f z` span, the derivative of the family at `(0, z)` is onto, whatever
  the derivative of `f` (`TauCeti.surjective_mfderiv_orderedFlowOf_comp`). For smooth `f` with a
  boundaryless source, the family is therefore a submersion at every point of a neighbourhood of
  `(0, z)` (`TauCeti.eventually_isSubmersionAt_orderedFlowOf_comp`). Together with the spanning
  fields this gives, for every smooth `f`, compactly supported fields whose flow family is a
  submersion near the times zero over all of `f⁻¹(K)`
  (`TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`).
* **Independent fields.** Dually, for complete `C^n` fields, `1 ≤ n`, whose values at `x` are
  linearly independent, `t ↦ orderedFlowOf V t x` is an immersion near the times zero
  (`TauCeti.eventually_isImmersionAt_orderedFlowOf`): its derivative there is injective
  (`TauCeti.injective_mfderiv_orderedFlowOf_zero`).

On a compact manifold the fields can be taken spanning everywhere, and then the derivative of
`t ↦ orderedFlowOf V t x` in the times is onto for all `x` and all `t` near zero, not only at
`t = 0` (`TauCeti.exists_eventually_forall_surjective_mfderiv_orderedFlowOf`): onto partial
derivatives form an open set (`TauCeti.isOpen_setOf_surjective_mfderiv_left`), and `M` is compact.
So the ordered flows for the times `t` near zero, as diffeomorphisms
(`TauCeti.orderedFlowDiffeomorph`), form a family of diffeomorphisms of `M` which moves every point
in all directions, the hypothesis of parametric transversality arguments.

For an open disc `σ` (a source with a boundaryless model), the family of discs
`orderedFlowOf V t ∘ σ`, `t` near `0`, is therefore a submersive family. For a closed disc only
the onto-derivative result `TauCeti.surjective_mfderiv_orderedFlowOf_comp` applies, since the
submersion results need a boundaryless source. The intended downstream use, not proved here, is
fibre integration: averaging the pairings of a closed two-form with these discs against a
density in `t` gives the pairing of the form with one fixed test form. This is how the integer
charges of discs stabilize along weakly converging sequences of curvature forms in Taubes's
reconstruction of pseudoholomorphic curves from Seiberg–Witten solutions.

## Main results

* `TauCeti.contMDiff_orderedFlowOf_comp`: a `C^n` map from a normed space moved by the flows of
  compactly supported `C^n` fields is a `C^n` family of maps.
* `TauCeti.exists_contMDiff_homotopy_orderedFlowOf_comp`: a `C^n` map followed by the ordered flow
  of complete `C^n` fields is `C^n`, and homotopic to the map through the ordered flows for the
  fractions of the times.
* `TauCeti.surjective_mfderiv_orderedFlowOf_comp`: the flow family of a map has an onto derivative
  at the times zero over the points where the fields span.
* `TauCeti.eventually_isSubmersionAt_orderedFlowOf_comp`: the flow family of a smooth map is a
  submersion near the times zero over those points.
* `TauCeti.eventually_isImmersionAt_orderedFlowOf`: the ordered flow of fields linearly
  independent at a point is an immersion near the times zero.
* `TauCeti.exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp`: compactly supported
  fields whose flow family of a smooth map is a submersion near the times zero over a compact set.
* `TauCeti.exists_eventually_forall_surjective_mfderiv_orderedFlowOf`: on a compact manifold,
  smooth fields whose ordered flows move every point in all directions for all times near zero.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (flows of compactly supported vector fields).
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 5.6 and Lemma 6.2 (stabilization of the disc
  charges).
-/

public section

noncomputable section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Flow families of maps -/

variable [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M] {k : ℕ}
  {V : Fin k → (x : M) → TangentSpace I x}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- **Maps moved by flows form a smooth family.** Let `f : X → M` be a `C^n` map, `1 ≤ n`, from a
normed space to a Hausdorff boundaryless manifold. Moving `f` along finitely many `C^n` vector
fields `V`, all vanishing outside one compact set, gives a `C^n` family of maps
`(t, x) ↦ orderedFlowOf V t (f x)`, with the normed space `ℝᵏ × X` as its source. -/
theorem contMDiff_orderedFlowOf_comp [CompleteSpace E] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M] {f : X → M}
    (hf : ContMDiff 𝓘(ℝ, X) I n f) {C : Set M} (hC : IsCompact C)
    (hV : ∀ i, ContMDiff I I.tangent n fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hVC : ∀ i, ∀ y ∉ C, V i y = 0) :
    ContMDiff 𝓘(ℝ, (Fin k → ℝ) × X) I n
      fun p : (Fin k → ℝ) × X ↦ orderedFlowOf V p.1 (f p.2) := by
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off
      ((hV i).of_le (by exact_mod_cast hn)) hC (hVC i)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact (contMDiff_orderedFlowOf_uncurry hn hV hc).comp
    (contMDiff_fst.prodMk (hf.comp contMDiff_snd))

/-- **A map followed by an ordered flow is homotopic to the map.** Let `g : N → M` be a `C^n` map,
`1 ≤ n`, into a Hausdorff boundaryless manifold, and `V` finitely many complete `C^n` vector fields
on `M`. For all times `t`, the map `φ = orderedFlowOf V t ∘ g` is `C^n`, and
`(s, x) ↦ orderedFlowOf V (s • t) (g x)` is a homotopy from `g` to `φ`. -/
theorem exists_contMDiff_homotopy_orderedFlowOf_comp [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] (hV : ∀ i, ContMDiff I I.tangent n fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {g : C(N, M)} (hg : ContMDiff J I n g)
    (t : Fin k → ℝ) :
    ∃ (φ : C(N, M)) (H : g.Homotopy φ), ContMDiff J I n φ ∧
      (φ : N → M) = (fun x ↦ orderedFlowOf V t (g x)) ∧
      ∀ s x, H (s, x) = orderedFlowOf V ((s : ℝ) • t) (g x) := by
  have hΨ := contMDiff_orderedFlowOf_uncurry hn hV hc
  have h0 (x : M) : orderedFlowOf V 0 x = x := congrFun (orderedFlowOf_zero V) x
  let φ : C(N, M) := ⟨fun x ↦ orderedFlowOf V t (g x),
    hΨ.continuous.comp (continuous_const.prodMk g.continuous)⟩
  let H : g.Homotopy φ :=
    { toFun p := orderedFlowOf V ((p.1 : ℝ) • t) (g p.2)
      continuous_toFun := hΨ.continuous.comp
        (f := fun p : unitInterval × N ↦ ((p.1 : ℝ) • t, g p.2)) (by fun_prop)
      map_zero_left x := by simp [h0]
      map_one_left x := by simp [φ] }
  exact ⟨φ, H, hΨ.comp (contMDiff_const.prodMk hg), rfl, fun _ _ ↦ rfl⟩

/-- **The flow family of a map has an onto derivative at time zero.** For complete `C¹` fields
whose values at `f z` span its tangent space, the derivative of the family
`(t, y) ↦ orderedFlowOf V t (f y)` at `(0, z)` is onto, for every map `f` differentiable at `z`. -/
theorem surjective_mfderiv_orderedFlowOf_comp [CompleteSpace E]
    (hV : ∀ i, ContMDiff I I.tangent 1 fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {f : N → M} {z : N}
    (hf : MDifferentiableAt J I f z) (hspan : Submodule.span ℝ (range fun i ↦ V i (f z)) = ⊤) :
    Surjective (mfderiv (𝓘(ℝ, Fin k → ℝ).prod J) I
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) (0, z)) := by
  have hΦ : MDifferentiableAt (𝓘(ℝ, Fin k → ℝ).prod I) I
      (fun p : (Fin k → ℝ) × M ↦ orderedFlowOf V p.1 p.2) (0, f z) :=
    (contMDiff_orderedFlowOf_uncurry le_rfl hV hc).mdifferentiableAt one_ne_zero
  have hF : MDifferentiableAt (𝓘(ℝ, Fin k → ℝ).prod J) I
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) (0, z) :=
    hΦ.comp (g := fun p : (Fin k → ℝ) × M ↦ orderedFlowOf V p.1 p.2)
      (f := fun p : (Fin k → ℝ) × N ↦ (p.1, f p.2)) (0, z)
      (mdifferentiableAt_fst.prodMk (hf.comp (f := Prod.snd) (0, z) mdifferentiableAt_snd))
  -- Restricted to the slice `t ↦ (t, z)`, the family is `t ↦ orderedFlowOf V t (f z)`.
  have hslice : mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf V t (f z)) 0 =
      (mfderiv (𝓘(ℝ, Fin k → ℝ).prod J) I
        (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) (0, z)).comp
        (mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓘(ℝ, Fin k → ℝ).prod J) (fun t ↦ (t, z)) 0) :=
    mfderiv_comp (0 : Fin k → ℝ) hF (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hs := surjective_mfderiv_orderedFlowOf_zero hV hc hspan
  rw [hslice, ContinuousLinearMap.coe_comp] at hs
  exact hs.of_comp

/-- **The flow family of a smooth map is a submersion near time zero.** Let `N` have a
boundaryless model and `f : N → M` be `C^n`, `1 ≤ n`. For complete `C^n` fields whose values at
`f z` span its tangent space, the family `(t, y) ↦ orderedFlowOf V t (f y)` is a `C^n` submersion
at every point of a neighbourhood of `(0, z)`. -/
theorem eventually_isSubmersionAt_orderedFlowOf_comp [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] [J.Boundaryless] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    [IsManifold J n N]
    (hV : ∀ i, ContMDiff I I.tangent n fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {f : N → M} (hf : ContMDiff J I n f) {z : N}
    (hspan : Submodule.span ℝ (range fun i ↦ V i (f z)) = ⊤) :
    ∀ᶠ p in 𝓝 ((0 : Fin k → ℝ), z), IsSubmersionAt (𝓘(ℝ, Fin k → ℝ).prod J) I n
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) p := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hn1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hF : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod J) I n
      (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) :=
    (contMDiff_orderedFlowOf_uncurry hn hV hc).comp (contMDiff_fst.prodMk (hf.comp contMDiff_snd))
  have hs := surjective_mfderiv_orderedFlowOf_comp (fun i ↦ (hV i).of_le hn1) hc
    (hf.mdifferentiableAt (ne_of_gt (zero_lt_one.trans_le hn1))) hspan
  exact Eventually.mono (isOpen_isSubmersionAtOfComplement.mem_nhds
    (hF.contMDiffOn.isSubmersionAtOfComplement_of_surjective_mfderiv isOpen_univ (mem_univ _)
      hn1 hs)) fun _ hp ↦ hp.isSubmersionAt

/-- **The ordered flow of independent fields is an immersion near time zero.** For complete
`C^n` fields, `1 ≤ n`, whose values at `x` are linearly independent, the map
`t ↦ orderedFlowOf V t x` is a `C^n` immersion at every time `t` near zero. -/
theorem eventually_isImmersionAt_orderedFlowOf [FiniteDimensional ℝ E] [I.Boundaryless]
    {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hV : ∀ i, ContMDiff I I.tangent n fun y ↦ (⟨y, V i y⟩ : TangentBundle I M))
    (hc : ∀ i, IsCompleteVectorField (V i)) {x : M} (hli : LinearIndependent ℝ fun i ↦ V i x) :
    ∀ᶠ t in 𝓝 (0 : Fin k → ℝ),
      IsImmersionAt 𝓘(ℝ, Fin k → ℝ) I n (fun s ↦ orderedFlowOf V s x) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hn1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hφ : ContMDiff 𝓘(ℝ, Fin k → ℝ) I n (fun s ↦ orderedFlowOf V s x) :=
    (contMDiff_orderedFlowOf_uncurry hn hV hc).comp (contMDiff_id.prodMk contMDiff_const)
  exact IsOpen.isImmersionAt.mem_nhds
    ((hφ.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ _) hn1).2
      (injective_mfderiv_orderedFlowOf_zero (fun i ↦ (hV i).of_le hn1) hc hli))

/-- **A submersive flow family along a compact set.** Let `M` be a finite-dimensional Hausdorff
boundaryless smooth manifold, `K ⊆ U ⊆ M` with `K` compact and `U` open, and `f : N → M` a smooth
map from a manifold with a finite-dimensional boundaryless model. There are finitely many smooth
vector fields `V`, all vanishing outside one compact subset of `U`, whose flow family
`(t, y) ↦ orderedFlowOf V t (f y)` is a smooth submersion near `(0, z)` for every `z` with
`f z ∈ K`. -/
theorem exists_forall_eventually_isSubmersionAt_orderedFlowOf_comp [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N] {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : N → M} (hf : ContMDiff J I ∞ f) :
    ∃ (k : ℕ) (V : Fin k → (p : M) → TangentSpace I p) (C : Set M),
      IsCompact C ∧ C ⊆ U ∧
      (∀ i, ContMDiff I I.tangent ∞ fun p ↦ (⟨p, V i p⟩ : TangentBundle I M)) ∧
      (∀ i, ∀ p ∉ C, V i p = 0) ∧
      ∀ z, f z ∈ K → ∀ᶠ p in 𝓝 ((0 : Fin k → ℝ), z), IsSubmersionAt (𝓘(ℝ, Fin k → ℝ).prod J) I ∞
        (fun p : (Fin k → ℝ) × N ↦ orderedFlowOf V p.1 (f p.2)) p := by
  obtain ⟨k, V, C, hC, hCU, hV, hVC, hspan⟩ :=
    exists_span_range_eq_top_of_isCompact (I := I) hK hU hKU
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine ⟨k, V, C, hC, hCU, hV, hVC, fun z hz ↦ ?_⟩
  exact eventually_isSubmersionAt_orderedFlowOf_comp le_top hV
    (fun i ↦ isCompleteVectorField_of_isCompact_of_eq_zero_off ((hV i).of_le (by simp)) hC (hVC i))
    hf (hspan _ hz)

/-- **Spanning flows on a compact manifold.** On a compact Hausdorff boundaryless smooth manifold
with a finite-dimensional model, there are finitely many smooth vector fields `V` such that, for all
times `t` near zero and every point `x`, the derivative of `t ↦ orderedFlowOf V t x` at `t` is onto.
The fields are complete (`TauCeti.isCompleteVectorField_of_compactSpace`), so their ordered flows
form a family of diffeomorphisms (`TauCeti.orderedFlowDiffeomorph`) that moves every point in all
directions for these times. -/
theorem exists_eventually_forall_surjective_mfderiv_orderedFlowOf [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] [CompactSpace M] :
    ∃ (k : ℕ) (V : Fin k → (p : M) → TangentSpace I p),
      (∀ i, ContMDiff I I.tangent ∞ fun p ↦ (⟨p, V i p⟩ : TangentBundle I M)) ∧
      ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x,
        Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf V t x) t) := by
  obtain ⟨k, V, -, -, -, hV, -, hspan⟩ :=
    exists_span_range_eq_top_of_isCompact (I := I) (M := M) isCompact_univ isOpen_univ subset_rfl
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hc (i : Fin k) : IsCompleteVectorField (V i) :=
    isCompleteVectorField_of_compactSpace ((hV i).of_le (by simp))
  refine ⟨k, V, hV, ?_⟩
  -- The derivative in the times is onto on an open set containing `{0} × M`, hence, as `M` is
  -- compact, on `B × M` for a neighbourhood `B` of `0`.
  have hO := isOpen_setOf_surjective_mfderiv_left (contMDiff_orderedFlowOf_uncurry le_top hV hc)
    (by exact_mod_cast le_top)
  have h : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ x ∈ (univ : Set M),
      Surjective (mfderiv 𝓘(ℝ, Fin k → ℝ) I (fun t ↦ orderedFlowOf V t x) t) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ ↦ hO.mem_nhds
      (surjective_mfderiv_orderedFlowOf_zero (fun i ↦ (hV i).of_le (by simp)) hc
        (hspan x (mem_univ x)))
  exact h.mono fun t ht x ↦ ht x (mem_univ x)

end TauCeti
