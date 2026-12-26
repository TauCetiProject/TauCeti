/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Graph
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.LinearAlgebra.Complex.LinearPart
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# Unitary frames of the tangent bundle near the graph of a map

Let `σ` be a nondegenerate two-form on `M`, `x : S → M` a map from a compact manifold and `J s`,
`s ∈ S`, almost complex structures on `M` compatible with `σ`. A symplectic frame
`Φ s : G ≃ T_(x s) M` along `x`, modelled on a complex inner product space `G`, need not be complex
linear, and it only lives over the points of `x`. This file turns it into a **unitary frame**
`Θ s y : G ≃ T_y M`, complex linear for `J s` and carrying `Im ⟪·, ·⟫` to `σ`, for all `(s, y)` in
an open neighbourhood of the graph of `x` in `S × M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_contMDiffOn_unitary_frame_graph`).

For `S` a circle, `x` is a loop and `Θ` is a time-dependent unitary frame near the loop. The second
theorem (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isOpen_contMDiffOn_unitary_frame_loop`)
states this for loops, frames and almost complex structures given as periodic functions of a real
variable, the form in which they come from a time-periodic flow. The loop may cross itself, and `Φ`
need not agree with `Θ` along it.

The frame `Φ` is first extended to linear maps `L s y` near the graph
(`TauCeti.exists_isOpen_contMDiffOn_clm_extension_graph`). Their complex-linear parts
`(L - J ∘ L ∘ i) / 2` are isomorphisms on the graph, since there `L` pulls `σ` back to `Im ⟪·, ·⟫`,
which is tamed by `i`, and `J` is tamed by `σ` (`TauCeti.bijective_complexLinearPart_of_tames`). So
they are isomorphisms near the graph, and their unitarization is the frame
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_unitary_frame_of_frame`).

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, third edition, Oxford (2017),
  Section 2.6 (symplectic vector bundles and their unitary trivializations).
-/

public section

open Bundle Filter Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothTwoForm

variable {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IS ∞ S] [T2Space S] [CompactSpace S]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] {n : ℕ∞}

/-- **A complex frame near the graph of a map.** The complex-linear part of an extension of a
symplectic frame `Φ` along `x` is a frame of `(TM, J)` near the graph of `x`, if `σ` tames `J`. -/
private theorem IsNondegenerate.exists_isOpen_contMDiffOn_complex_frame_graph
    (h : σ.IsNondegenerate) {x : S → M} {J : S → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    (hJ : ContMDiff (IS.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : S × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJσ : ∀ s y, (h.symplecticFormAt y).Tames (J s y))
    {Φ : ∀ s, G ≃L[ℝ] TangentSpace I (x s)}
    (hΦ : ContMDiff (IS.prod 𝓘(ℝ, G)) I.tangent n
      fun q : S × G ↦ (⟨x q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ s v w, σ.eval₂ (x s) (Φ s v) (Φ s w) = (inner ℂ v w).im) :
    ∃ W : Set (S × M), IsOpen W ∧ (∀ s, (s, x s) ∈ W) ∧ ∃ A : S → ∀ y, G →L[ℝ] TangentSpace I y,
      ContMDiffOn ((IS.prod I).prod 𝓘(ℝ, G)) I.tangent n
        (fun q : (S × M) × G ↦ (⟨q.1.2, A q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) (W ×ˢ univ) ∧
      ∀ s y, (s, y) ∈ W → (A s y).IsInvertible ∧
        ∀ v, A s y (Complex.I • v) = J s y (A s y v) := by
  obtain ⟨W, hW, hxW, L, hL, hLx⟩ := exists_isOpen_contMDiffOn_clm_extension_graph
    (A := fun s ↦ (Φ s : G →L[ℝ] TangentSpace I (x s))) hΦ
  -- The complex-linear part `A = ½ (L - J ∘ L ∘ i)` of the extension `L` for `i` and `J`.
  let A (s : S) (y : M) : G →L[ℝ] TangentSpace I y := (2⁻¹ : ℝ) • (L s y -
    (J s y).toLinearMap.toContinuousLinearMap ∘L L s y ∘L (Complex.smulIEquiv G : G →L[ℝ] G))
  have hAc (s : S) (y : M) : (A s y : G →ₗ[ℝ] TangentSpace I y) =
      complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap (J s y).toLinearMap
        (L s y : G →ₗ[ℝ] TangentSpace I y) := by
    ext v
    simp [A]
  have hAJ (s : S) (y : M) (v : G) : A s y (Complex.I • v) = J s y (A s y v) := by
    have := (isComplexLinear_complexLinearPart
      (J := (Complex.smulIEquiv G).toLinearEquiv.toLinearMap)
      (LinearMap.ext fun w ↦ by simp [smul_smul]) (J s y).square_neg
        (L s y : G →ₗ[ℝ] TangentSpace I y)).apply v
    rw [← hAc] at this
    simpa only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
      Complex.smulIEquiv_apply, ContinuousLinearMap.coe_coe] using this
  -- It is invertible on the graph, since there `L` pulls `σ` back to a form tamed by `i`.
  have hAx (s : S) : (A s (x s)).IsInvertible := by
    have hb : Function.Bijective (A s (x s) : G →ₗ[ℝ] TangentSpace I (x s)) := by
      rw [hAc]
      refine bijective_complexLinearPart_of_tames (β := (h.symplecticFormAt (x s)).toBilinForm)
        (fun v hv ↦ ?_) (h.symplecticFormAt (x s)).isAlt (hJσ s (x s))
        (by rw [hLx s]; exact (Φ s).surjective)
      have hσ : 0 < σ.eval₂ (x s) (Φ s v) (Φ s (Complex.I • v)) := by
        rw [hΦσ, inner_smul_right, inner_self_eq_norm_sq_to_K]
        simpa [← Complex.ofReal_pow] using pow_pos (norm_pos_iff.2 hv) 2
      simpa [hLx s] using hσ
    exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv, by ext; rfl⟩
  have hAs : ContMDiffOn ((IS.prod I).prod 𝓘(ℝ, G)) I.tangent n
      (fun q : (S × M) × G ↦ (⟨q.1.2, A q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) (W ×ˢ univ) := by
    have hLi := hL.comp (s := W ×ˢ univ) (contMDiff_fst.prodMk
      ((Complex.smulIEquiv G : G →L[ℝ] G).contMDiff.comp contMDiff_snd)).contMDiffOn
        fun q hq ↦ mk_mem_prod hq.1 (mem_univ _)
    exact contMDiffOn_const.smul_totalSpace (hL.sub_sectionAlong
      ((hJ.comp contMDiff_fst).contMDiffOn.clm_bundle_apply hLi))
  refine ⟨{p ∈ W | (A p.1 p.2).IsInvertible}, isOpen_iff_mem_nhds.2 fun p hp ↦ ?_,
    fun s ↦ ⟨hxW s, hAx s⟩, A, hAs.mono fun q hq ↦ ⟨hq.1.1, hq.2⟩, fun s y hy ↦ ⟨hy.2, hAJ s y⟩⟩
  have hWp := hW.mem_nhds hp.1
  refine inter_mem hWp (Bundle.eventually_isInvertible_of_tendsto_mk_apply (F := E) hp.2 fun v ↦ ?_)
  exact (hAs.contMDiffAt (x := (p, v)) (prod_mem_nhds hWp univ_mem)).continuousAt.tendsto.comp
    (continuous_id.prodMk continuous_const).continuousAt

/-- **A unitary frame near the graph of a map.** Let `σ` be a nondegenerate two-form on `M`,
`x : S → M` a map from a compact manifold, `J s` almost complex structures on `M` compatible with
`σ`, `Cⁿ` in `(s, y) ∈ S × M`, and `Φ s : G ≃ T_(x s) M` a `Cⁿ` frame along `x` carrying `Im ⟪·, ·⟫`
to `σ`. Then there are an open neighbourhood `W` of the graph of `x` in `S × M` and linear maps
`Θ s y : G → T_y M`, `Cⁿ` over `W`, which for `(s, y) ∈ W` are isomorphisms, complex linear for
`J s`, carrying `Im ⟪·, ·⟫` to `σ`. -/
theorem IsNondegenerate.exists_isOpen_contMDiffOn_unitary_frame_graph
    (h : σ.IsNondegenerate) {x : S → M} {J : S → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    (hJ : ContMDiff (IS.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : S × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJσ : ∀ s y, (h.symplecticFormAt y).Compatible (J s y))
    {Φ : ∀ s, G ≃L[ℝ] TangentSpace I (x s)}
    (hΦ : ContMDiff (IS.prod 𝓘(ℝ, G)) I.tangent n
      fun q : S × G ↦ (⟨x q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦσ : ∀ s v w, σ.eval₂ (x s) (Φ s v) (Φ s w) = (inner ℂ v w).im) :
    ∃ W : Set (S × M), IsOpen W ∧ (∀ s, (s, x s) ∈ W) ∧ ∃ Θ : S → ∀ y, G →L[ℝ] TangentSpace I y,
      ContMDiffOn ((IS.prod I).prod 𝓘(ℝ, G)) I.tangent n
        (fun q : (S × M) × G ↦ (⟨q.1.2, Θ q.1.1 q.1.2 q.2⟩ : TangentBundle I M)) (W ×ˢ univ) ∧
      ∀ s y, (s, y) ∈ W → (Θ s y).IsInvertible ∧
        (∀ v, Θ s y (Complex.I • v) = J s y (Θ s y v)) ∧
        ∀ v w, σ.eval₂ y (Θ s y v) (Θ s y w) = (inner ℂ v w).im := by
  obtain ⟨W, hW, hxW, A, hA, hAW⟩ :=
    h.exists_isOpen_contMDiffOn_complex_frame_graph hJ (fun s y ↦ (hJσ s y).tames) hΦ hΦσ
  -- Normalize the frame over the open submanifold `W` of `S × M`.
  let Y : TopologicalSpace.Opens (S × M) := ⟨W, hW⟩
  choose φ₀ hφ₀ using fun y : Y ↦ (hAW y.val.1 y.val.2 y.property).1
  have hφ₀A (y : Y) (v : G) : φ₀ y v = A y.val.1 y.val.2 v := DFunLike.congr_fun (hφ₀ y) v
  have hval : IsLocalDiffeomorph ((IS.prod I).prod 𝓘(ℝ, G)) ((IS.prod I).prod 𝓘(ℝ, G)) n
      (Prod.map Subtype.val id : Y × G → (S × M) × G) :=
    isLocalDiffeomorph_subtype_val.prodMap (Diffeomorph.refl 𝓘(ℝ, G) G n).isLocalDiffeomorph
  obtain ⟨φ, hφ, hφJ, -, hφσ, -⟩ := h.exists_contMDiff_unitary_frame_of_frame (n := n)
    (IY := IS.prod I) (Y := Y) (f := fun y ↦ y.val.2) (K := fun y ↦ J y.val.1 y.val.2)
    (fun y ↦ hJσ y.val.1 y.val.2) (φ₀ := φ₀)
    ((hA.comp_contMDiff hval.contMDiff fun q ↦ ⟨q.1.property, mem_univ _⟩).congr fun q ↦
      congrArg (TotalSpace.mk' E q.1.val.2) (hφ₀A q.1 q.2))
    (fun y v ↦ by rw [hφ₀A, hφ₀A, (hAW y.val.1 y.val.2 y.property).2])
  classical
  let Θ (s : S) (y : M) : G →L[ℝ] TangentSpace I y :=
    if hy : (s, y) ∈ W then (φ ⟨(s, y), hy⟩ : G →L[ℝ] TangentSpace I y) else 0
  have hΘ {s : S} {y : M} (hy : (s, y) ∈ W) : Θ s y = φ ⟨(s, y), hy⟩ := dite_eq_left hy
  refine ⟨W, hW, hxW, Θ, ?_, fun s y hy ↦ ?_⟩
  · rintro ⟨p, v⟩ ⟨hp, -⟩
    refine ((hval (⟨p, hp⟩, v)).contMDiffAt_comp_iff le_rfl).1 ?_ |>.contMDiffWithinAt
    exact hφ.contMDiffAt.congr_of_eventuallyEq (.of_forall fun q ↦
      congrArg (TotalSpace.mk' E q.1.val.2) (DFunLike.congr_fun (hΘ q.1.property) q.2))
  · rw [hΘ hy]
    exact ⟨⟨_, rfl⟩, fun v ↦ hφJ ⟨(s, y), hy⟩ v, fun v w ↦ hφσ ⟨(s, y), hy⟩ v w⟩

/-- A periodic function takes the same value at `t` and at the chosen representative of the class of
`t` in the circle. -/
private theorem _root_.Function.Periodic.apply_out_coe {α : Type*} {f : ℝ → α} {p : ℝ}
    (hf : Periodic f p) (t : ℝ) : f (Quotient.out (t : AddCircle p)) = f t := by
  rw [← hf.lift_coe (Quotient.out _), ← hf.lift_coe t]
  exact congrArg hf.lift (QuotientAddGroup.out_eq' _)

/-- A map on `AddCircle p × X` is `Cⁿ` if its composite with `ℝ × X → AddCircle p × X` is. -/
private theorem contMDiff_of_comp_prodMap_coe {p : ℝ} [Fact (0 < p)] {EX HX X EN HN N : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    [TopologicalSpace X] [ChartedSpace HX X] [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {f : AddCircle p × X → N}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod IX) IN n (f ∘ Prod.map ((↑) : ℝ → AddCircle p) id)) :
    ContMDiff (𝓘(ℝ, ℝ).prod IX) IN n f :=
  (((AddCircle.isLocalDiffeomorph_coe p n).prodMap
    (Diffeomorph.refl IX X n).isLocalDiffeomorph).contMDiff_comp_iff
      (QuotientAddGroup.mk_surjective.prodMap surjective_id) le_rfl).1 hf

/-- **A unitary frame near a loop.** Let `σ` be a nondegenerate two-form on `M`, `J t` a
`p`-periodic `Cⁿ` family of almost complex structures on `M` compatible with `σ`, and
`Φ t : G ≃ T_(x t) M` a `Cⁿ` frame along a loop `x`, `p`-periodic together with `x`, carrying
`Im ⟪·, ·⟫` to `σ`. Then there are an open neighbourhood `W` of the graph of `x` in
`AddCircle p × M` and linear maps `Θ c y : G → T_y M`, `Cⁿ` over `W`, which for `(t, y) ∈ W` are
isomorphisms, complex linear for `J t`, carrying `Im ⟪·, ·⟫` to `σ`. -/
theorem IsNondegenerate.exists_isOpen_contMDiffOn_unitary_frame_loop {p : ℝ} [Fact (0 < p)]
    (h : σ.IsNondegenerate) {x : ℝ → M} {J : ℝ → ∀ y : M, AlmostComplexStructure (TangentSpace I y)}
    (hJ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) p.2
          (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJp : Periodic J p) (hJσ : ∀ t y, (h.symplecticFormAt y).Compatible (J t y))
    {Φ : ∀ t, G ≃L[ℝ] TangentSpace I (x t)}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, G)) I.tangent n
      fun q : ℝ × G ↦ (⟨x q.1, Φ q.1 q.2⟩ : TangentBundle I M))
    (hΦp : ∀ v, Periodic (fun t ↦ (⟨x t, Φ t v⟩ : TangentBundle I M)) p)
    (hΦσ : ∀ t v w, σ.eval₂ (x t) (Φ t v) (Φ t w) = (inner ℂ v w).im) :
    ∃ W : Set (AddCircle p × M), IsOpen W ∧ (∀ t : ℝ, ((t : AddCircle p), x t) ∈ W) ∧
      ∃ Θ : AddCircle p → ∀ y, G →L[ℝ] TangentSpace I y,
        ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, G)) I.tangent n
          (fun q : (AddCircle p × M) × G ↦ (⟨q.1.2, Θ q.1.1 q.1.2 q.2⟩ : TangentBundle I M))
          (W ×ˢ univ) ∧
        ∀ (t : ℝ) y, ((t : AddCircle p), y) ∈ W → (Θ t y).IsInvertible ∧
          (∀ v, Θ t y (Complex.I • v) = J t y (Θ t y v)) ∧
          ∀ v w, σ.eval₂ y (Θ t y v) (Θ t y w) = (inner ℂ v w).im := by
  -- The loop, the frame along it and `J` descend to the circle, through representatives `r c`.
  let r : AddCircle p → ℝ := Quotient.out
  obtain ⟨W, hW, hxW, Θ, hΘ, hΘW⟩ := h.exists_isOpen_contMDiffOn_unitary_frame_graph
    (IS := 𝓘(ℝ, ℝ)) (n := n) (x := fun c ↦ x (r c)) (J := fun c ↦ J (r c)) (Φ := fun c ↦ Φ (r c))
    (contMDiff_of_comp_prodMap_coe (hJ.congr fun q ↦ by
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, r, hJp.apply_out_coe]))
    (fun _ ↦ hJσ _)
    (contMDiff_of_comp_prodMap_coe (hΦ.congr fun q ↦ (hΦp q.2).apply_out_coe q.1))
    fun _ ↦ hΦσ _
  refine ⟨W, hW, fun t ↦ ?_, Θ, hΘ, fun t y hy ↦ ?_⟩
  · simpa only [r, Periodic.apply_out_coe fun t ↦ congrArg TotalSpace.proj (hΦp 0 t)]
      using hxW t
  · simpa only [r, hJp.apply_out_coe] using hΘW t y hy

end TauCeti.SmoothTwoForm
