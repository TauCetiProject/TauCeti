/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Along
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.ContMDiffMap.Radius
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.UnitSection

/-!
# The smooth normal collar of a two-sided compact hypersurface

Let `f : M → N` be a smooth embedding of a compact manifold into a Riemannian manifold, of
codimension one, and `ν` a smooth field of unit normal vectors along `f`. The normal collar
`c_ν (x, t) = exp_{f x} (t ν x)` (`TauCeti.SmoothEmbedding.exists_isOpenEmbedding_normalCollar`)
is, for some `ε > 0`, a smooth diffeomorphism of `M × (-ε, ε)` onto an open neighbourhood `U` of
`f M`: `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalCollar` gives it as a
`PartialDiffeomorph` with source `M × (-ε, ε)`. Its inverse is smooth on `U`, so in particular the
collar coordinate `t : U → (-ε, ε)`, the second component of the inverse, is smooth.

For a hypersurface which need not be compact,
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalCollar_abs_lt` gives the same with a
positive smooth function `r` on `M` in place of `ε`: the source is `{(x, t) | |t| < r x}`. For a
unit normal field `ν` given as a field of ambient tangent vectors,
`Manifold.IsSmoothEmbedding.exists_partialDiffeomorph_riemannianExpAlong` states it for the
exponential map `TauCeti.Manifold.riemannianExpAlong` along `ν`. On a compact base, a variable
radius can always be replaced by a constant one
(`PartialDiffeomorph.exists_source_eq_univ_prod_Ioo`).

The proof composes the smooth trivialization `(x, t) ↦ t • ν x` of the normal line bundle
(`TauCeti.VectorBundle.unitSectionDiffeomorph`) with smooth normal exponential coordinates around
`f M` (`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_normalExp_subset`), whose source
contains every normal vector shorter than a positive smooth radius; when `M` is compact, `ε` can be
taken below that radius everywhere.
-/

public section

open Bundle Manifold Set Topology Function

open scoped ContDiff Manifold

/-- **A constant radius on a compact base.** Let `c` be a partial diffeomorphism of `M × ℝ` with
source `{(x, t) | |t| < r x}` for a positive continuous function `r` on a compact nonempty `M`.
For some `ε > 0`, a restriction of `c` has source `M × (-ε, ε)`: it has the same values as `c`,
and its source and target lie in those of `c`. -/
theorem PartialDiffeomorph.exists_source_eq_univ_prod_Ioo {E H M F G N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}
    (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N n) {r : M → ℝ} (hr : Continuous r)
    (hpos : ∀ x, 0 < r x) (hsource : c.source = {p | |p.2| < r p.1}) :
    ∃ ε > 0, ∃ c' : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N n,
      c'.source = univ ×ˢ Ioo (-ε) ε ∧ c'.source ⊆ c.source ∧ c'.target ⊆ c.target ∧
      ⇑c' = ⇑c := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hr.continuousOn
  have hS : IsOpen ((univ : Set M) ×ˢ Ioo (-r x₀) (r x₀)) := isOpen_univ.prod isOpen_Ioo
  have hle : (univ : Set M) ×ˢ Ioo (-r x₀) (r x₀) ⊆ c.source := by
    rw [hsource]
    exact fun p hp ↦ (abs_lt.2 hp.2).trans_le (hx₀ (mem_univ p.1))
  have hsource' : (c.restrOpen _ hS).source = univ ×ˢ Ioo (-r x₀) (r x₀) := by
    rw [PartialDiffeomorph.restrOpen_source, inter_eq_right.2 hle]
  refine ⟨r x₀, hpos x₀, c.restrOpen _ hS, hsource', hsource'.subset.trans hle, ?_,
    PartialDiffeomorph.coe_restrOpen ..⟩
  rw [PartialDiffeomorph.restrOpen_target]
  exact inter_subset_left

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless] [T2Space N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

omit [CompactSpace M] in
/-- **The smooth normal collar with a variable radius.** Let `f : M → N` be a smooth embedding of
codimension one into a Riemannian manifold, and `ν` a smooth unit normal field along `f`. For some
positive smooth function `r` on `M`, the normal collar `(x, t) ↦ exp_{f x} (t ν x)` is a smooth
diffeomorphism of `{(x, t) | |t| < r x}` onto an open subset of `N`, inside any prescribed open
neighbourhood `O` of `f M`. Neither compactness nor connectedness of `M` nor closedness of `f M` is
needed. Nonemptiness of `M` is used only to define the inverse away from the target. -/
theorem exists_partialDiffeomorph_normalCollar_abs_lt
    [Nonempty M] (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hP : Module.finrank ℝ P = 1) {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    ∀ u : (x : M) → ν x,
      ContMDiff I (I.prod 𝓘(ℝ, P)) ∞ (fun x ↦ TotalSpace.mk' P x (u x)) → (∀ x, ‖u x‖ = 1) →
      ∃ (r : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞),
        (∀ x, 0 < r x) ∧ c.source = {p | |p.2| < r p.1} ∧ c.target ⊆ O ∧
        (∀ p ∈ c.source, TotalSpace.mk' P p.1 (p.2 • u p.1) ∈ f.normalExpDomain hn) ∧
        ∀ p, c p = f.normalExp hn (TotalSpace.mk' P p.1 (p.2 • u p.1)) := by
  intro hn ν u hu hu1
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun x => inferInstance
  let : ∀ x, InnerProductSpace ℝ (ν x) := fun x => inferInstance
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  let := f.isContMDiffRiemannianBundle_normalRiemannianMetric (m := ∞) hn (by simp) hdim
  have : T2Space M := f.isEmbedding.t2Space
  have : SecondCountableTopology M := f.isEmbedding.isInducing.secondCountableTopology
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨Φ, hzero, hdom, htarget, -, hΦ⟩ :=
    f.exists_partialDiffeomorph_normalExp_subset (m := ∞) hn (by simp) (by simp) hdim hO hfO
  let ψ := TauCeti.VectorBundle.unitSectionDiffeomorph I P ν hP hu hu1
  have hψ (p : M × ℝ) : ψ p = TotalSpace.mk' P p.1 (p.2 • u p.1) :=
    TauCeti.VectorBundle.unitSectionDiffeomorph_apply hP hu hu1 p
  -- A positive smooth radius `r` for which `t • ν x` lies in the source of `Φ` for `|t| ≤ r x`.
  obtain ⟨r, hr, -, hrΦ⟩ := exists_contMDiffMap_closedBall_subset (I := I) (v₀ := (0 : ℝ))
    (U := ψ ⁻¹' Φ.source) (fun x ↦ (Φ.open_source.preimage ψ.continuous).mem_nhds (by
      rw [mem_preimage, hψ, zero_smul]
      exact hzero x))
    (continuous_const (y := (1 : ℝ))).lowerSemicontinuous fun _ ↦ one_pos
  let S : Set (M × ℝ) := {p | |p.2| < r p.1}
  have hS : IsOpen S :=
    isOpen_lt continuous_snd.abs (r.contMDiff.continuous.comp continuous_fst)
  have hψS : ∀ p ∈ S, ψ p ∈ Φ.source := fun p hp ↦
    hrΦ p.1 p.2 (mem_closedBall_zero_iff.2 (le_of_lt hp))
  let c := (ψ.toPartialDiffeomorph.restrOpen S hS).trans Φ
  have hc : ∀ p, c p = Φ (ψ p) := fun p ↦ by
    simp only [c, PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_restrOpen,
      Diffeomorph.coe_toPartialDiffeomorph, comp_apply]
  have hsource : c.source = S := by
    simp only [c, PartialDiffeomorph.trans_source, PartialDiffeomorph.restrOpen_source,
      PartialDiffeomorph.coe_restrOpen, Diffeomorph.toPartialDiffeomorph_toPartialEquiv,
      Equiv.toPartialEquiv_source, univ_inter]
    exact inter_eq_left.mpr hψS
  refine ⟨r, c, hr, hsource, ?_, fun p hp ↦ ?_, fun p ↦ ?_⟩
  · exact inter_subset_left.trans htarget
  · rw [← hψ]
    exact hdom (hψS p (hsource.le hp))
  · rw [hc, hΦ, hψ]

omit [CompactSpace M] in
/-- **The tube of a two-sided hypersurface.** Let `f : M → N` be a smooth embedding of codimension
one into a Riemannian manifold and `ν` a smooth unit normal field along `f`. For some positive
smooth function `r` on `M`, the map `(x, t) ↦ exp_{f x} (t ν x)` is a diffeomorphism of
`{(x, t) | |t| < r x}` onto an open subset of `N`, inside any prescribed open neighbourhood `O` of
`f M`. Nonemptiness of `M` is used only to define the inverse away from the target. -/
theorem _root_.Manifold.IsSmoothEmbedding.exists_partialDiffeomorph_riemannianExpAlong [Nonempty M]
    {f : M → N} (hf : Manifold.IsSmoothEmbedding I J ∞ f)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E + 1)
    (ν : (x : M) → TangentSpace J (f x))
    (hν : ContMDiff I J.tangent ∞ (fun x ↦ (⟨f x, ν x⟩ : TangentBundle J N)))
    (hνunit : ∀ x, ‖ν x‖ = 1 ∧ ν x ∈ orthogonalNormalSpace I J f x)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (r : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞),
      (∀ x, 0 < r x) ∧ c.source = {p | |p.2| < r p.1} ∧ c.target ⊆ O ∧
      c.source ⊆ TauCeti.Manifold.riemannianExpAlongDomain J f ν ∧
      ⇑c = TauCeti.Manifold.riemannianExpAlong J f ν := by
  obtain ⟨f, rfl⟩ : ∃ g : SmoothEmbedding I J ∞ M N, ⇑g = f :=
    ⟨.ofIsSmoothEmbedding f hf, SmoothEmbedding.coe_ofIsSmoothEmbedding f hf⟩
  have hline : Module.finrank ℝ ℝ = Module.finrank ℝ V - Module.finrank ℝ E := by
    rw [hdim, Nat.add_sub_cancel_left, Module.finrank_self]
  let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let := f.normalSpaceFiberBundle hn hline
  let := f.normalSpaceVectorBundle hn hline
  obtain ⟨u, hu, hu1, huν⟩ := f.exists_intrinsicUnitSection hline ν hν hνunit
  obtain ⟨r, c, hr, hsource, htarget, hdom, hc⟩ :=
    f.exists_partialDiffeomorph_normalCollar_abs_lt hline (Module.finrank_self ℝ) hO hfO u hu hu1
  refine ⟨r, c, hr, hsource, htarget, fun p hp ↦ ?_, funext fun p ↦ ?_⟩
  · have h := hdom p hp
    rw [f.mem_normalExpDomain] at h
    rw [TauCeti.Manifold.mem_riemannianExpAlongDomain, ← huν, ← map_smul]
    exact h
  · rw [hc, f.normalExp_apply, map_smul, huν, TauCeti.Manifold.riemannianExpAlong_def]

/-- **The smooth normal collar.** Let `f : M → N` be a smooth embedding of a compact manifold, of
codimension one, into a Riemannian manifold, and `ν` a smooth unit normal field along `f`. For some
`ε > 0` the normal collar `(x, t) ↦ exp_{f x} (t ν x)` is a smooth diffeomorphism of
`M × (-ε, ε)` onto an open subset of `N`: it is a `PartialDiffeomorph` with source
`M × (-ε, ε)`, and it sends `(x, 0)` to `f x`. -/
theorem exists_partialDiffeomorph_normalCollar
    [Nonempty M] (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (hP : Module.finrank ℝ P = 1) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    let ν : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    ∀ u : (x : M) → ν x,
      ContMDiff I (I.prod 𝓘(ℝ, P)) ∞ (fun x ↦ TotalSpace.mk' P x (u x)) → (∀ x, ‖u x‖ = 1) →
      ∃ ε > 0, ∃ c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞,
        c.source = univ ×ˢ Ioo (-ε) ε ∧
        (∀ p ∈ c.source, c p = f.normalExp hn (TotalSpace.mk' P p.1 (p.2 • u p.1))) ∧
        ∀ x, c (x, 0) = f x := by
  intro hn ν u hu hu1
  obtain ⟨r, c, hr, hsource, -, -, hc⟩ :=
    f.exists_partialDiffeomorph_normalCollar_abs_lt hdim hP isOpen_univ (subset_univ _) u hu hu1
  obtain ⟨ε, hε, c', hsource', -, -, hc'⟩ :=
    c.exists_source_eq_univ_prod_Ioo r.contMDiff.continuous hr hsource
  refine ⟨ε, hε, c', hsource', fun p _ ↦ ?_, fun x ↦ ?_⟩
  · rw [hc', hc]
  · rw [hc', hc, zero_smul]
    exact f.normalExp_zeroSection hn x

end TauCeti.SmoothEmbedding
