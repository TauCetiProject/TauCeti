/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.FlowOut
import Mathlib.Geometry.Manifold.Metrizable
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Flow.Integral
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Section

/-!
# The transport equation near a transverse hypersurface

Let `Z` be a vector field and `g` a Banach-valued function on a finite-dimensional boundaryless
Hausdorff manifold `N`, and let `ι : S → N` embed a boundaryless manifold of one dimension less.
Assume `N` is pseudometrizable and all data have class `Cⁿ`, with `1 ≤ n ≤ ∞`. When `Z` is
transverse to the embedding, i.e. `Z (ι s)` never lies in the image of its differential, the
**transport equation** `Z h = g`, that is `dh (Z) = g`, has a `Cⁿ` solution `h` on an open
neighbourhood of the image of `ι` which vanishes on that image
(`TauCeti.exists_contMDiffOn_mvfderiv_eq_of_isTransverseAlong`). Neither completeness of `Z` nor
compactness of `S` is needed. When `N` has a smooth atlas and is σ-compact and the image of `ι` is
closed, a smooth cutoff gives a `Cⁿ` function on all of `N` solving the equation near the image
(`TauCeti.exists_contMDiff_mvfderiv_eq_of_isTransverseAlong`).

The solution is given by the method of characteristics: along the trajectory `φ_t (ι s)` of `Z`,
`h (φ_t (ι s)) = ∫₀ᵗ g (φ_u (ι s)) du`. The flow-out
`F (t, s) = φ_t (ι s)` has differential `(a, w) ↦ a Z (ι s) + dι w` at `(0, s)`,
which is invertible by transversality. Since `F` restricts to the embedding `ι` on `{0} × S`,
it gives a diffeomorphism from a neighbourhood of that section onto an open neighbourhood
of the image of `ι` (`IsLocalDiffeomorphOn.exists_partialDiffeomorph_near_section`).
On this chart `TauCeti.exists_mvfderiv_apply_eq_of_flowOut` supplies the solution.

The equation is the Reeb-direction equation `R_α h = β (R_α)` of the strict contact-Moser method,
in which `Z` is a Reeb vector field.

## Main results

* `TauCeti.exists_contMDiffOn_mvfderiv_eq_of_isTransverseAlong`: a `Cⁿ` solution of `Z h = g`
  on an open neighbourhood of a transverse embedded hypersurface, vanishing on the hypersurface.
* `TauCeti.exists_contMDiff_mvfderiv_eq_of_isTransverseAlong`: for a closed hypersurface in a
  smooth σ-compact manifold, a solution which is `Cⁿ` on the whole manifold.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (flowouts, and the method of characteristics for first-order
  partial differential equations).
-/

public section

open Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [T2Space N] [BoundarylessManifold I N] {Z : (x : N) → TangentSpace I x}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → N}

variable [BoundarylessManifold J S]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {n : ℕ∞} [IsManifold J n S] {g : N → F}

/-- **The transport equation near a transverse hypersurface.** Let `Z` be a `Cⁿ` field and `g` a
Banach-valued `Cⁿ` function, `1 ≤ n ≤ ∞`, on a pseudometrizable finite-dimensional Hausdorff
manifold `N` without boundary. Let `ι : S → N` be a `Cⁿ` embedding of a boundaryless hypersurface
transverse to `Z`. Then `Z h = g` admits a `Cⁿ` solution near the image of `ι` vanishing on that
image. No completeness of `Z` or compactness of `S` is needed. -/
theorem exists_contMDiffOn_mvfderiv_eq_of_isTransverseAlong
    [TopologicalSpace.PseudoMetrizableSpace N] [IsManifold I n N] (hn : 1 ≤ n)
    (hZ : let _ : IsManifold I 1 N := IsManifold.of_le (n := n) (by exact_mod_cast hn)
      ContMDiff I I.tangent n (fun x ↦ (⟨x, Z x⟩ : TangentBundle I N)))
    (hg : ContMDiff I 𝓘(ℝ, F) n g) (hι : ContMDiff J I n ι)
    (himm : ∀ s, Injective (mfderiv J I ι s)) (hind : Topology.IsInducing ι)
    (htr : IsTransverseAlong J Z ι) (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ U : Set N, IsOpen U ∧ range ι ⊆ U ∧ ∃ h : N → F, ContMDiffOn I 𝓘(ℝ, F) n h U ∧
      (∀ s, h (ι s) = 0) ∧ ∀ x ∈ U, mvfderiv I h x (Z x) = g x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : IsManifold I 1 N := IsManifold.of_le (n := n) (by exact_mod_cast hn)
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨∅, isOpen_empty, by simp [range_eq_empty], 0, contMDiffOn_empty, isEmptyElim,
      by simp⟩
  have : TopologicalSpace.PseudoMetrizableSpace S := hind.pseudoMetrizableSpace
  have hZ₁ := hZ.of_le (m := 1) (by exact_mod_cast hn)
  set Φ := fun q : ℝ × S ↦ flowOf Z q.1 (ι q.2)
  have hF0 (y : S) : Φ (0, y) = ι y := flowOf_zero _ _
  -- Restrict the flow-out to an open chart through the embedded section.
  obtain ⟨Ψ, hsΨ, hΨD, -, hΨ⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_near_section
    (f := Φ) (O := {q | (q.1, ι q.2) ∈ flowDomain Z} ∩
      {q | IsLocalDiffeomorphAt (𝓘(ℝ).prod J) I n Φ q}) (fun q ↦ q.property.2)
    ((isOpen_setOf_mem_flowDomain hZ₁ continuous_fst (hι.continuous.comp continuous_snd)).inter
      (isOpen_iff_mem_nhds.2 fun _ hq ↦ IsLocalDiffeomorphAt.eventually hq))
    (s := fun y : S ↦ ((0 : ℝ), y))
    (by
      rintro _ ⟨y, rfl⟩
      exact ⟨mem_flowDomain_zero (hZ₁ _), isLocalDiffeomorphAt_flowOf_comp_of_notMem_range hn hZ
        (mem_flowDomain_zero (hZ₁ _))
        (Filter.Eventually.of_forall hι) BoundarylessManifold.isInteriorPoint
        (himm y) (isTransverseAlong_iff.1 htr y) hdim⟩)
    (continuous_const.prodMk continuous_id) Prod.snd continuous_snd (fun _ ↦ rfl)
    (by simpa only [Function.comp_def, hF0] using hind)
  obtain ⟨h, hh, -, hzero, hderiv⟩ := exists_mvfderiv_apply_eq_of_flowOut hn hZ hg (ι := ι) Ψ
    fun q hq ↦ ⟨(hΨD hq).1, congrFun hΨ q⟩
  refine ⟨Ψ.target, Ψ.open_target, ?_, h, hh, fun y ↦ hzero y (hsΨ ⟨y, rfl⟩), hderiv⟩
  rintro _ ⟨y, rfl⟩
  rw [← hF0 y, ← hΨ]
  exact Ψ.map_source (hsΨ ⟨y, rfl⟩)

/-- **The transport equation near a closed transverse hypersurface.** Under the hypotheses of
`exists_contMDiffOn_mvfderiv_eq_of_isTransverseAlong`, assume further that `N` has a smooth atlas
and is σ-compact (hence metrizable) and the image of `ι` is closed. There is a `Cⁿ` function `h` on
all of `N`, vanishing on the image of `ι`, such that `Z h = g` on a neighbourhood of that image. -/
theorem exists_contMDiff_mvfderiv_eq_of_isTransverseAlong
    [IsManifold I ∞ N] [SigmaCompactSpace N] (hn : 1 ≤ n)
    (hZ : ContMDiff I I.tangent n (fun x ↦ (⟨x, Z x⟩ : TangentBundle I N)))
    (hg : ContMDiff I 𝓘(ℝ, F) n g) (hι : ContMDiff J I n ι)
    (himm : ∀ s, Injective (mfderiv J I ι s)) (hind : Topology.IsInducing ι)
    (hclosed : IsClosed (range ι)) (htr : IsTransverseAlong J Z ι)
    (hdim : finrank ℝ E' + 1 = finrank ℝ E) :
    ∃ U : Set N, IsOpen U ∧ range ι ⊆ U ∧ ∃ h : N → F, ContMDiff I 𝓘(ℝ, F) n h ∧
      (∀ s, h (ι s) = 0) ∧ ∀ x ∈ U, mvfderiv I h x (Z x) = g x := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have := Manifold.metrizableSpace I N
  have : IsManifold I n N := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hιU, h, hh, h0, hZh⟩ :=
    exists_contMDiffOn_mvfderiv_eq_of_isTransverseAlong hn hZ hg hι himm hind htr hdim
  -- Cut `h` off by a smooth function `χ` supported in `U` and equal to `1` near the image of `ι`.
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric N
  obtain ⟨W, hW, hιW, hWU⟩ := normal_exists_closure_subset hclosed hU hιU
  obtain ⟨χ, hχ, -, hsupp, hone⟩ :=
    isClosed_closure.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) hU hWU
  refine ⟨W, hW, hιW, fun x ↦ χ x • h x, ?_,
    fun s ↦ by simp [h0], fun x hx ↦ ?_⟩
  · exact hh.contMDiff_smul_of_tsupport_subset hU
      (hχ.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contMDiffOn hsupp
  · have heq : (fun y ↦ χ y • h y) =ᶠ[𝓝 x] h := by
      filter_upwards [hW.mem_nhds hx] with y hy
      rw [(hone y).1 (subset_closure hy), one_smul]
    rw [heq.mvfderiv_eq]
    exact hZh x (hWU (subset_closure hx))

end TauCeti
