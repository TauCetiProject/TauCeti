/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.NormalForm.Theorem
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.LeftInverse

/-!
# Submersions from normal-form charts

Let `f : M → N` be a map between manifolds. If `f` has normal-form charts at `x`
(`TauCeti.NormalFormAt`) whose cokernel is trivial, then on boundaryless models over Banach spaces
the singular part vanishes and the normal form is its linear part `T`. Up to the continuous linear
equivalence `u ↦ (T u, pr_ker u)` from the model space of `M` onto the product of that of `N` and
`ker T`, this is the first projection, so `f` is a submersion at `x` in the sense of Mathlib, with
complement `ker T`.

With the normal form theorem this gives the submersion theorem on Banach manifolds, with the
complement identified: for a `C^n` map, `1 ≤ n`, from a Banach manifold without boundary over `ℝ`
or `ℂ`, `f` is a submersion at `x` with complement `F` exactly when the derivative `mfderiv I J f x`
has a continuous linear right inverse and `F` is isomorphic to its kernel. In these criteria in
terms of the derivative, unlike in the statement about normal-form charts, the target may have
boundary: a map with surjective derivative at an interior point takes an interior value there.

## Main results

* `TauCeti.NormalFormAt.isSubmersionAtOfComplement`: on boundaryless models over Banach spaces,
  normal-form charts with trivial cokernel exhibit the map as a submersion at `x`, with the kernel
  of the linear part as complement.
* `ContMDiffOn.exists_domChart_mem_maximalAtlas_of_hasRightInverse_mfderiv`: the chart of the source
  in which a map whose derivative has a right inverse reads, against the preferred chart of the
  target, as a projection.
* `ContMDiffOn.isSubmersionAtOfComplement_iff`: the characterization of submersions at a point with
  complement `F`, and `ContMDiff.isSubmersionOfComplement_iff`: its global form.
* `ContMDiffOn.isSubmersionAt_iff_hasRightInverse_mfderiv`: the version without a complement, and
  `ContMDiffOn.isSubmersionAt_iff_surjective_mfderiv`: its form for a finite-dimensional target
  model, where surjectivity of the derivative is enough.
* `ContDiffOn.isSubmersionAtOfComplement_iff`, `ContDiffOn.isSubmersionAt_iff_hasRightInverse` and
  `ContDiffOn.isSubmersionAt_iff_surjective_fderiv`: the same criteria for maps between normed
  spaces, in terms of the Fréchet derivative.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Proposition 3.3(1).
* J. E. Marsden, T. Ratiu and R. Abraham, *Manifolds, Tensor Analysis, and Applications*, 3rd ed.,
  Applied Mathematical Sciences, Springer (2002), §2.5.
* S. Lang, *Fundamentals of Differential Geometry*, Graduate Texts in Mathematics 191, Springer
  (1999), Chapter II.
-/

public section

noncomputable section

open Function Set Manifold
open scoped Manifold

namespace TauCeti.NormalFormAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless] [J.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {x : M}

/-- On boundaryless models over Banach spaces, a map with normal-form charts at `x` whose cokernel
is trivial is a submersion at `x`, with the kernel of the linear part of the normal form as
complement [Diez–Rudolph, Proposition 3.3(1)]. -/
theorem isSubmersionAtOfComplement [CompleteSpace E] [CompleteSpace E']
    (h : NormalFormAt I J n f x) (hcoker : h.normalForm.cokernel = ⊥) :
    IsSubmersionAtOfComplement h.normalForm.linear.ker I J n f x := by
  obtain ⟨φ, hφ, ψ, hψ, -, -, hx, hmaps, heq⟩ := h.exists_maximalAtlas_eqOn
  exact .mk_of_charts (h.normalForm.submersionEquiv hcoker) φ ψ hx (hmaps hx) hφ hψ hmaps
    (heq.trans (h.normalForm.eqOn_submersionEquiv hcoker _))

end TauCeti.NormalFormAt

section Manifold

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- The submersion theorem for a target without boundary, whose charts are normal-form charts. The
derivative is given as a map `D` between the model spaces, which the tangent spaces
`TangentSpace I x` and `TangentSpace J (f x)` are by definition. -/
private theorem isSubmersionAtOfComplement_of_boundaryless [J.Boundaryless]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) {D : E →L[𝕜] E'}
    (hD : mfderiv I J f x = D) (hT : D.HasRightInverse) (e : D.ker ≃L[𝕜] F) :
    IsSubmersionAtOfComplement F I J n f x := by
  -- `E'` is complete, as a retract of `E` through the right inverse of the derivative.
  have : CompleteSpace E' := ContinuousLinearMap.HasLeftInverse.completeSpace
    (L := hT.rightInverse) ⟨_, hT.rightInverse_rightInverse⟩
  obtain ⟨C, hC⟩ := hT.hasGeneralizedInverse.closedComplemented_ker.exists_isTopCompl
  have hrange : D.range = ⊤ := LinearMap.range_eq_top.2 hT.surjective
  -- Here `hD` replaces `D` by the derivative between the tangent spaces.
  obtain ⟨h, -, -, hlin, -, hcoker⟩ := hf.exists_normalFormAt hs hx hn
    (hD ▸ hT.hasGeneralizedInverse) (C := C) (Q := ⊥) (hD ▸ hC)
    (hD ▸ hrange ▸ Submodule.isTopCompl_bot_top)
  have hlin' : h.normalForm.linear = D := hlin.trans hD
  exact (h.isSubmersionAtOfComplement hcoker).trans_F
    ((ContinuousLinearEquiv.ofEq _ _ (by rw [hlin'])).trans e)

omit [CompleteSpace E] [I.Boundaryless] in
/-- Read in the preferred extended chart of `N` at `f x`, a map `f` has at `x` the derivative
`mfderiv I J f x`, since the chart has the identity as derivative at its centre. The two derivatives
take values in the tangent spaces of `E'` and of `N`; both of these are by definition the model
space `E'`, and the equation is one of maps `E →L[𝕜] E'`. -/
private theorem mfderiv_extChartAt_comp_self (hf : MDifferentiableAt I J f x) :
    (mfderiv I 𝓘(𝕜, E') (extChartAt J (f x) ∘ f) x : E →L[𝕜] E') =
      (mfderiv I J f x : E →L[𝕜] E') :=
  ((TauCeti.hasMFDerivAt_extChartAt_self (f x)).comp x hf.hasMFDerivAt).mfderiv.trans
    (ContinuousLinearMap.id_comp _)

/-- The submersion theorem for `f` read in the preferred extended chart of the target at `f x`,
which takes values in the model space and so has a target without boundary. -/
private theorem isSubmersionAtOfComplement_extChartAt_comp
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hT : (mfderiv I J f x).HasRightInverse) (e : (mfderiv I J f x).ker ≃L[𝕜] F) :
    IsSubmersionAtOfComplement F I 𝓘(𝕜, E') n (extChartAt J (f x) ∘ f) x := by
  have hg : ContMDiffOn I 𝓘(𝕜, E') n (extChartAt J (f x) ∘ f)
      (s ∩ f ⁻¹' (chartAt G (f x)).source) :=
    contMDiffOn_extChartAt.comp (hf.mono inter_subset_left) fun _ hy ↦ hy.2
  exact isSubmersionAtOfComplement_of_boundaryless hg
    (hf.continuousOn.isOpen_inter_preimage hs (chartAt G (f x)).open_source)
    ⟨hx, mem_chart_source G (f x)⟩ hn (mfderiv_extChartAt_comp_self
      ((hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt (zero_lt_one.trans_le hn).ne')) hT e

/-- **The submersion theorem on Banach manifolds, in charts.** Let `f : M → N` be `C^n`, `1 ≤ n`, on
an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ`, the model of `M` being boundaryless and a
Banach space. If `mfderiv I J f x` has a continuous linear right inverse and `F` is a normed space
isomorphic to its kernel, there is a chart `φ` around `x` in the maximal atlas of `M`, sending
`φ.source` into `(chartAt G (f x)).source`, in which `f` reads against the preferred target chart
`chartAt G (f x)` as the first projection `(L ·).1`, with `L : E ≃L[𝕜] E' × F`. -/
theorem ContMDiffOn.exists_domChart_mem_maximalAtlas_of_hasRightInverse_mfderiv
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hT : (mfderiv I J f x).HasRightInverse) (e : (mfderiv I J f x).ker ≃L[𝕜] F) :
    ∃ (φ : OpenPartialHomeomorph M H) (L : E ≃L[𝕜] E' × F),
      x ∈ φ.source ∧ φ ∈ IsManifold.maximalAtlas I n M ∧
      φ.source ⊆ f ⁻¹' (chartAt G (f x)).source ∧
      EqOn ((chartAt G (f x)).extend J ∘ f ∘ (φ.extend I).symm) (Prod.fst ∘ L)
        (φ.extend I).target := by
  have h := isSubmersionAtOfComplement_extChartAt_comp hf hs hx hn hT e
  obtain ⟨φ, hφ, hxφ, hsub, heq⟩ :=
    h.exists_domChart_extChartAt (hf.contMDiffAt (hs.mem_nhds hx)).continuousAt
  exact ⟨φ, h.equiv, hxφ, hφ, hsub, heq⟩

/-- **The submersion theorem on Banach manifolds, with prescribed complement.** Let `f : M → N` be
`C^n`, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ`, the model of `M` being
boundaryless and a Banach space. If `mfderiv I J f x` has a continuous linear right inverse, then
`f` is a submersion at `x` with complement `F`, for every normed space `F` isomorphic to the kernel
of `mfderiv I J f x`. -/
theorem ContMDiffOn.isSubmersionAtOfComplement_of_hasRightInverse_mfderiv
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hT : (mfderiv I J f x).HasRightInverse) (e : (mfderiv I J f x).ker ≃L[𝕜] F) :
    IsSubmersionAtOfComplement F I J n f x :=
  .of_extChartAt_comp (hf.contMDiffAt (hs.mem_nhds hx)).continuousAt
    (isSubmersionAtOfComplement_extChartAt_comp hf hs hx hn hT e)

/-- **The submersion theorem on Banach manifolds.** A `C^n` map, `1 ≤ n`, on an open set `s ∋ x`,
between manifolds over `ℝ` or `ℂ`, the model of the source being boundaryless and a Banach space, is
a submersion at `x` when its derivative at `x` has a continuous linear right inverse. -/
theorem ContMDiffOn.isSubmersionAt_of_hasRightInverse_mfderiv (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) (hT : (mfderiv I J f x).HasRightInverse) :
    IsSubmersionAt I J n f x := by
  -- Read the derivative as a map between the model spaces, so that its kernel is a normed space.
  let D : E →L[𝕜] E' := mfderiv I J f x
  exact (hf.isSubmersionAtOfComplement_of_hasRightInverse_mfderiv (F := D.ker) hs hx hn hT
    (.refl 𝕜 D.ker)).isSubmersionAt

/-- **The submersion theorem on Banach manifolds.** A `C^n` map, `1 ≤ n`, on an open set `s ∋ x`,
between manifolds over `ℝ` or `ℂ`, the model of the source being boundaryless and a Banach space, is
a submersion at `x` exactly when its derivative at `x` has a continuous linear right inverse
[Diez–Rudolph, Proposition 3.3(1)]. -/
theorem ContMDiffOn.isSubmersionAt_iff_hasRightInverse_mfderiv (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubmersionAt I J n f x ↔ (mfderiv I J f x).HasRightInverse :=
  ⟨fun h ↦ h.hasRightInverse_mfderiv (zero_lt_one.trans_le hn).ne',
    hf.isSubmersionAt_of_hasRightInverse_mfderiv hs hx hn⟩

/-- For a finite-dimensional target model, a `C^n` map, `1 ≤ n`, on an open set `s ∋ x`, between
manifolds over `ℝ` or `ℂ`, the model of the source being boundaryless and a Banach space, is a
submersion at `x` exactly when its derivative at `x` is surjective. -/
theorem ContMDiffOn.isSubmersionAt_iff_surjective_mfderiv [FiniteDimensional 𝕜 E']
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubmersionAt I J n f x ↔ Surjective (mfderiv I J f x) := by
  -- Read the derivative as a map between the model spaces, which are normed.
  let D : E →L[𝕜] E' := mfderiv I J f x
  exact (hf.isSubmersionAt_iff_hasRightInverse_mfderiv hs hx hn).trans
    ⟨fun h ↦ h.surjective, fun h ↦
      ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional (f := D) h⟩

/-- **The submersion theorem on Banach manifolds, with its complement.** A `C^n` map `f`, `1 ≤ n`,
on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ`, the model of the source being
boundaryless and a Banach space, is a submersion at `x` with complement `F` exactly when
`mfderiv I J f x` has a continuous linear right inverse and `F` is isomorphic to its kernel
[Diez–Rudolph, Proposition 3.3(1)]. -/
theorem ContMDiffOn.isSubmersionAtOfComplement_iff (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubmersionAtOfComplement F I J n f x ↔
      (mfderiv I J f x).HasRightInverse ∧ Nonempty (F ≃L[𝕜] (mfderiv I J f x).ker) := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  refine ⟨fun h ↦ ⟨h.hasRightInverse_mfderiv hn0, ?_⟩, fun ⟨hT, ⟨e⟩⟩ ↦
    hf.isSubmersionAtOfComplement_of_hasRightInverse_mfderiv hs hx hn hT e.symm⟩
  obtain ⟨L, -⟩ := h.exists_continuousLinearEquiv_ker hn0
  exact ⟨L.symm⟩

/-- **The submersion theorem on Banach manifolds, global form.** A `C^n` map `f`, `1 ≤ n`, between
manifolds over `ℝ` or `ℂ`, the model of the source being boundaryless and a Banach space, is a
submersion with complement `F` exactly when at every point `x` the derivative `mfderiv I J f x` has
a continuous linear right inverse and `F` is isomorphic to its kernel. -/
theorem ContMDiff.isSubmersionOfComplement_iff (hf : ContMDiff I J n f) (hn : 1 ≤ n) :
    IsSubmersionOfComplement F I J n f ↔
      ∀ x, (mfderiv I J f x).HasRightInverse ∧ Nonempty (F ≃L[𝕜] (mfderiv I J f x).ker) :=
  Manifold.isSubmersionOfComplement_iff.trans <| forall_congr' fun x ↦
    hf.contMDiffOn.isSubmersionAtOfComplement_iff isOpen_univ (mem_univ x) hn

end Manifold

section NormedSpace

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : WithTop ℕ∞} {f : E → E'} {s : Set E} {x : E}

/-- **The submersion theorem on Banach spaces.** A `C^n` map, `1 ≤ n`, on an open subset `s ∋ x` of
a real or complex Banach space, with values in a normed space, is a submersion at `x` exactly when
its derivative at `x` has a continuous linear right inverse. -/
theorem ContDiffOn.isSubmersionAt_iff_hasRightInverse (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E') n f x ↔ (fderiv 𝕜 f x).HasRightInverse := by
  rw [hf.contMDiffOn.isSubmersionAt_iff_hasRightInverse_mfderiv hs hx hn, mfderiv_eq_fderiv]
  -- `mfderiv_eq_fderiv` only inserts the identifications of the tangent spaces with `E` and `E'`.
  exact Iff.rfl

/-- **The submersion theorem on Banach spaces.** A `C^n` map, `1 ≤ n`, on an open subset `s ∋ x` of
a real or complex Banach space, with values in a normed space, is a submersion at `x` when its
derivative at `x` has a continuous linear right inverse. -/
theorem ContDiffOn.isSubmersionAt_of_hasRightInverse (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hn : 1 ≤ n) (hT : (fderiv 𝕜 f x).HasRightInverse) :
    IsSubmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E') n f x :=
  (hf.isSubmersionAt_iff_hasRightInverse hs hx hn).2 hT

/-- A `C^n` map, `1 ≤ n`, on an open subset `s ∋ x` of a real or complex Banach space, with values
in a finite-dimensional space, is a submersion at `x` exactly when its derivative at `x` is
surjective. -/
theorem ContDiffOn.isSubmersionAt_iff_surjective_fderiv [FiniteDimensional 𝕜 E']
    (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E') n f x ↔ Surjective (fderiv 𝕜 f x) := by
  rw [hf.contMDiffOn.isSubmersionAt_iff_surjective_mfderiv hs hx hn, mfderiv_eq_fderiv]
  -- `mfderiv_eq_fderiv` only inserts the identifications of the tangent spaces with `E` and `E'`.
  exact Iff.rfl

/-- **The submersion theorem on Banach spaces, with its complement.** A `C^n` map, `1 ≤ n`, on an
open subset `s ∋ x` of a real or complex Banach space, with values in a normed space, is a
submersion at `x` with complement `F` exactly when its derivative at `x` has a continuous linear
right inverse and `F` is isomorphic to the kernel of the derivative. -/
theorem ContDiffOn.isSubmersionAtOfComplement_iff (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n f x ↔
      (fderiv 𝕜 f x).HasRightInverse ∧ Nonempty (F ≃L[𝕜] (fderiv 𝕜 f x).ker) := by
  rw [hf.contMDiffOn.isSubmersionAtOfComplement_iff hs hx hn, mfderiv_eq_fderiv]
  -- `mfderiv_eq_fderiv` only inserts the identifications of the tangent spaces with `E` and `E'`.
  exact Iff.rfl

end NormedSpace
