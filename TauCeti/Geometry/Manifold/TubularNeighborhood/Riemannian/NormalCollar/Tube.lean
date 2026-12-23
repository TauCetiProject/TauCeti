/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.LevelSet
import TauCeti.Geometry.Manifold.ContMDiffMap.Radius
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet

/-!
# Normal tubes of a hypersurface

Let `i : M → N` be a map into a boundaryless Riemannian manifold, `ν` a smooth unit normal field
along `i`, and `E (x, r) = exp_{i x} (r ν x)` the normal exponential
(`TauCeti.Manifold.riemannianExpAlong`). A **normal tube** of radius `ε : M → (0, ∞)` is a
partial diffeomorphism `c` with source `{(x, r) | |r| < ε x}`, contained in the domain of `E`, on
which it is given by `E` (`TauCeti.Manifold.IsNormalTube`). Its target is an open neighbourhood of
the image of `i`.

* **Existence**: a smooth embedding of codimension one with a smooth unit normal field has a normal
  tube of smooth radius inside every neighbourhood of its image
  (`Manifold.IsSmoothEmbedding.exists_isNormalTube`). In particular a regular level set `f⁻¹(a)` has
  one for its unit normal `-grad f / |grad f|`, which points into the sublevel `{f ≤ a}`
  (`TauCeti.Manifold.exists_isNormalTube_neg_normalize_mgradient`).
* **Sides**: if the image of `i` is `f⁻¹(a)` and `df(ν) < 0`, then `a - f (E (x, r))` has the sign
  of `r` on the tube (`TauCeti.Manifold.IsNormalTube.sign_sub_of_neg`).
* **Closed tubes**: if the image of `i` is closed, there is a smooth radius `δ < ε` for which the
  closed tube `E '' {|r| ≤ δ x}` is closed in `N`
  (`TauCeti.Manifold.IsNormalTube.exists_isClosed_image`), and then the same holds for every smaller
  continuous radius (`TauCeti.Manifold.IsNormalTube.isClosed_image_of_le`). If `M` is compact, the
  closed tube of any continuous radius less than `ε` is compact
  (`TauCeti.Manifold.IsNormalTube.isCompact_image`), and there is a constant radius less than `ε`
  (`TauCeti.Manifold.IsNormalTube.exists_pos_forall_lt`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates).
* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]

/-- A **normal tube** of radius `ε` around `i : M → N` for the normal field `ν`: the field `ν` is a
smooth unit normal field along `i`, the radius `ε` is positive, and `c` is a partial
diffeomorphism with source `{(x, r) | |r| < ε x}`, contained in the domain of the normal exponential
`E (x, r) = exp_{i x} (r ν x)`, on which it is given by `E`. -/
structure IsNormalTube (i : M → N) (ν : (x : M) → TangentSpace J (i x)) (ε : M → ℝ)
    (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞) : Prop where
  /-- The normal field is smooth. -/
  contMDiff : ContMDiff I J.tangent ∞ fun x ↦ (⟨i x, ν x⟩ : TangentBundle J N)
  /-- The normal field has norm one. -/
  norm_eq_one : ∀ x, ‖ν x‖ = 1
  /-- The normal field is orthogonal to the image of the differential of `i`. -/
  mem_orthogonalNormalSpace : ∀ x, ν x ∈ orthogonalNormalSpace I J i x
  /-- The radius is positive. -/
  pos : ∀ x, 0 < ε x
  /-- The source of the tube consists of the `(x, r)` with `|r| < ε x`. -/
  source_eq : c.source = {p | |p.2| < ε p.1}
  /-- The normal exponential is defined on the source of the tube. -/
  source_subset : c.source ⊆ riemannianExpAlongDomain J i ν
  /-- The tube is given by the normal exponential on its source. -/
  eqOn : EqOn c (riemannianExpAlong J i ν) c.source

namespace IsNormalTube

variable {i : M → N} {ν : (x : M) → TangentSpace J (i x)} {ε : M → ℝ}
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞}

/-- A pair `(x, r)` lies in the source of a normal tube exactly when `|r| < ε x`. -/
theorem mem_source_iff (h : IsNormalTube i ν ε c) {p : M × ℝ} :
    p ∈ c.source ↔ |p.2| < ε p.1 := by
  rw [h.source_eq, mem_ofPred_eq]

/-- The normal exponential maps the source of a normal tube to its target. -/
theorem riemannianExpAlong_mem_target (h : IsNormalTube i ν ε c) {p : M × ℝ}
    (hp : p ∈ c.source) : riemannianExpAlong J i ν p ∈ c.target :=
  h.eqOn hp ▸ c.map_source hp

/-- Every point of the target of a normal tube is `E (x, r)` for some `(x, r)` in the source. -/
theorem exists_eq_riemannianExpAlong (h : IsNormalTube i ν ε c) {y : N} (hy : y ∈ c.target) :
    ∃ p ∈ c.source, riemannianExpAlong J i ν p = y :=
  ⟨c.invFun y, c.map_target hy, (h.eqOn (c.map_target hy)).symm.trans (c.right_inv hy)⟩

/-- The normal exponential is injective on the source of a normal tube. -/
theorem injOn (h : IsNormalTube i ν ε c) : InjOn (riemannianExpAlong J i ν) c.source :=
  c.injOn.congr h.eqOn

/-- The points `(x, 0)` lie in the source of a normal tube. -/
theorem mk_zero_mem_source (h : IsNormalTube i ν ε c) (x : M) : (x, (0 : ℝ)) ∈ c.source := by
  simpa [h.mem_source_iff] using h.pos x

/-- The image under the normal exponential of an open part of the source is open. -/
theorem isOpen_image (h : IsNormalTube i ν ε c) {S : Set (M × ℝ)} (hS : IsOpen S)
    (hSc : S ⊆ c.source) : IsOpen (riemannianExpAlong J i ν '' S) := by
  rw [← (h.eqOn.mono hSc).image_eq]
  exact c.toOpenPartialHomeomorph.isOpen_image_of_subset_source hS hSc

/-- If the closure of the closed tube of a continuous radius `δ < ε` lies in the target of the
normal tube, then the closed tube is closed. -/
theorem isClosed_image_of_closure_subset (h : IsNormalTube i ν ε c) {δ : M → ℝ}
    (hδ : Continuous δ) (hδε : ∀ x, δ x < ε x)
    (hcl : closure (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ p.1}) ⊆ c.target) :
    IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ p.1}) := by
  have hA : IsClosed {p : M × ℝ | |p.2| ≤ δ p.1} :=
    isClosed_le continuous_snd.abs (hδ.comp continuous_fst)
  have hAc : {p : M × ℝ | |p.2| ≤ δ p.1} ⊆ c.source := fun p hp ↦
    h.mem_source_iff.2 (lt_of_le_of_lt hp (hδε p.1))
  rw [← (h.eqOn.mono hAc).image_eq] at hcl ⊢
  refine isClosed_of_closure_subset fun y hy ↦ ⟨c.invFun y, ?_, c.right_inv (hcl hy)⟩
  -- The inverse of the tube is continuous at `y`, so it maps `y` into the closed set `{|r| ≤ δ}`.
  have hcont : ContinuousAt c.invFun y :=
    c.contMDiffOn_invFun.continuousOn.continuousAt (c.open_target.mem_nhds (hcl hy))
  refine hA.closure_subset_iff.2 ?_ (hcont.continuousWithinAt.mem_closure_image hy)
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hpp : c.invFun (c p) = p := c.left_inv (hAc hp)
  exact hpp.symm ▸ hp

/-- A continuous radius below one with closed closed tube has a closed closed tube too. -/
theorem isClosed_image_of_le (h : IsNormalTube i ν ε c) {δ δ' : M → ℝ} (hδε : ∀ x, δ x < ε x)
    (hcl : IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ p.1}))
    (hδ' : Continuous δ') (hle : ∀ x, δ' x ≤ δ x) :
    IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ' p.1}) := by
  refine h.isClosed_image_of_closure_subset hδ' (fun x ↦ (hle x).trans_lt (hδε x)) ?_
  have hsub : {p : M × ℝ | |p.2| ≤ δ' p.1} ⊆ {p | |p.2| ≤ δ p.1} := fun p hp ↦
    le_trans (mem_ofPred.1 hp) (hle p.1)
  refine (closure_minimal (image_mono hsub) hcl).trans ?_
  rintro _ ⟨p, hp, rfl⟩
  exact h.riemannianExpAlong_mem_target (h.mem_source_iff.2 (lt_of_le_of_lt hp (hδε p.1)))

/-- The closed tube of a continuous radius less than `ε` around a compact hypersurface is
compact. -/
theorem isCompact_image [CompactSpace M] (h : IsNormalTube i ν ε c) {δ : M → ℝ}
    (hδ : Continuous δ) (hδε : ∀ x, δ x < ε x) :
    IsCompact (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ p.1}) := by
  have hAc : {p : M × ℝ | |p.2| ≤ δ p.1} ⊆ c.source := fun p hp ↦
    h.mem_source_iff.2 (lt_of_le_of_lt hp (hδε p.1))
  obtain ⟨b, hb⟩ := (isCompact_range hδ).bddAbove
  refine IsCompact.image_of_continuousOn ?_
    ((c.contMDiffOn_toFun.continuousOn.congr h.eqOn.symm).mono hAc)
  exact (isCompact_univ.prod (isCompact_Icc (a := -b) (b := b))).of_isClosed_subset
    (isClosed_le continuous_snd.abs (hδ.comp continuous_fst))
    fun p hp ↦ ⟨mem_univ _, abs_le.1 (le_trans hp (hb (mem_range_self p.1)))⟩

/-- Around a compact hypersurface there is a constant radius less than the radius of a given normal
tube. -/
theorem exists_pos_forall_lt [CompactSpace M] (h : IsNormalTube i ν ε c) :
    ∃ δ > 0, ∀ x, δ < ε x := by
  -- The tube `{|r| < ε x}` is an open set containing the compact set `M × {0}`.
  have hsub : (univ : Set M) ×ˢ ({0} : Set ℝ) ⊆ c.source := by
    rintro ⟨x, r⟩ ⟨-, rfl⟩
    exact h.mk_zero_mem_source x
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton c.open_source hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (singleton_subset_iff.1 h0)
  refine ⟨δ / 2, half_pos hδ, fun x ↦ ?_⟩
  have hmem : (x, δ / 2) ∈ c.source := huv ⟨hu (mem_univ x), hball (by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ)⟩
  exact (le_abs_self _).trans_lt (h.mem_source_iff.1 hmem)

variable [J.Boundaryless] [T2Space N]

/-- The image of `i` lies in the target of a normal tube. -/
theorem mem_target (h : IsNormalTube i ν ε c) (x : M) : i x ∈ c.target := by
  simpa using h.riemannianExpAlong_mem_target (h.mk_zero_mem_source x)

/-- **The sides of a normal tube.** Let the image of `i` be the level set `f⁻¹(a)` and let `f`
increase along `ν`. Then `f (E (x, r)) - a` has the sign of `r` on the tube. -/
theorem sign_sub (h : IsNormalTube i ν ε c) {f : N → ℝ} {a : ℝ} (hf : MDifferentiable J 𝓘(ℝ) f)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, 0 < mvfderiv J f (i x) (ν x)) {p : M × ℝ}
    (hp : p ∈ c.source) :
    SignType.sign (f (riemannianExpAlong J i ν p) - a) = SignType.sign p.2 :=
  sign_sub_riemannianExpAlong hf hi hν h.pos (h.source_eq ▸ h.source_subset)
    (h.source_eq ▸ h.injOn) (h.mem_source_iff.1 hp)

/-- **The sides of a normal tube.** Let the image of `i` be the level set `f⁻¹(a)` and let `f`
decrease along `ν`. Then `a - f (E (x, r))` has the sign of `r` on the tube. -/
theorem sign_sub_of_neg (h : IsNormalTube i ν ε c) {f : N → ℝ} {a : ℝ}
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {p : M × ℝ} (hp : p ∈ c.source) :
    SignType.sign (a - f (riemannianExpAlong J i ν p)) = SignType.sign p.2 := by
  have h' := h.sign_sub (f := -f) (a := -a) hf.neg (by rw [hi]; ext; simp)
    (fun x ↦ by rw [mvfderiv_neg]; simpa using hν x) hp
  rwa [Pi.neg_apply, neg_sub_neg] at h'

end IsNormalTube

variable [J.Boundaryless] [T2Space N]

/-- **Closed tubes.** Let `i` have closed image, for example a properly embedded hypersurface. For a
normal tube of radius `ε` there is a positive smooth radius `δ < ε` for which the closed tube
`E '' {(x, r) | |r| ≤ δ x}` is closed in `N`. -/
theorem IsNormalTube.exists_isClosed_image [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [SigmaCompactSpace N] {i : M → N} {ν : (x : M) → TangentSpace J (i x)}
    {ε : M → ℝ} {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞}
    (h : IsNormalTube i ν ε c) (hi : IsClosed (range i)) :
    ∃ δ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, (∀ x, 0 < δ x) ∧ (∀ x, δ x < ε x) ∧
      IsClosed (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ p.1}) := by
  -- A smooth function `g` which is `1` on the hypersurface and `0` off the target of the tube.
  obtain ⟨g, hg, -, hg0, hg1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) J
    c.open_target.isClosed_compl hi (disjoint_left.2 fun y hy hy' ↦ by
      obtain ⟨x, rfl⟩ := hy'
      exact hy (h.mem_target x))
  -- The closed tube is taken inside `{1/2 < g}`, whose closure lies in the target.
  have hE (x : M) : ContinuousAt (riemannianExpAlong J i ν) (x, 0) :=
    (c.contMDiffOn_toFun.continuousOn.congr h.eqOn.symm).continuousAt
      (c.open_source.mem_nhds (h.mk_zero_mem_source x))
  obtain ⟨δ, hδ, -, hδU⟩ := exists_contMDiffMap_closedBall_subset (I := I) (v₀ := (0 : ℝ))
    (U := c.source ∩ {p | 1 / 2 < g (riemannianExpAlong J i ν p)})
    (fun x ↦ Filter.inter_mem (c.open_source.mem_nhds (h.mk_zero_mem_source x)) <|
      (hg.continuous.continuousAt.comp (hE x)).eventually_const_lt <| by
        rw [Function.comp_apply, riemannianExpAlong_mk_zero, (hg1 (i x)).1 (mem_range_self x)]
        norm_num)
    (continuous_const (y := (1 : ℝ))).lowerSemicontinuous fun _ ↦ one_pos
  have hδε (x : M) : δ x < ε x := by
    simpa [abs_of_pos (hδ x)] using h.mem_source_iff.1 (hδU x (δ x) (by simp [abs_of_pos (hδ x)])).1
  refine ⟨δ, hδ, hδε, h.isClosed_image_of_closure_subset δ.contMDiff.continuous hδε ?_⟩
  have hcl : closure (riemannianExpAlong J i ν '' {p | |p.2| ≤ δ p.1}) ⊆ {y | 1 / 2 ≤ g y} := by
    refine closure_minimal ?_ (isClosed_le continuous_const hg.continuous)
    rintro _ ⟨p, hp, rfl⟩
    have hgp : 1 / 2 < g (riemannianExpAlong J i ν p) :=
      (hδU p.1 p.2 (mem_closedBall_zero_iff.2 hp)).2
    exact hgp.le
  refine fun y hy ↦ by_contra fun hyc ↦ ?_
  have := hcl hy
  rw [mem_ofPred_eq, (hg0 y).1 hyc] at this
  norm_num at this

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [SecondCountableTopology N]

/-- **Existence of normal tubes.** A smooth embedding of codimension one with a smooth unit normal
field has a normal tube of smooth radius whose target lies in a prescribed open neighbourhood of its
image. -/
theorem _root_.Manifold.IsSmoothEmbedding.exists_isNormalTube [Nonempty M] {i : M → N}
    (hi : Manifold.IsSmoothEmbedding I J ∞ i) (hdim : finrank ℝ V = finrank ℝ E + 1)
    {ν : (x : M) → TangentSpace J (i x)}
    (hν : ContMDiff I J.tangent ∞ fun x ↦ (⟨i x, ν x⟩ : TangentBundle J N))
    (hν1 : ∀ x, ‖ν x‖ = 1) (hperp : ∀ x, ν x ∈ orthogonalNormalSpace I J i x)
    {O : Set N} (hO : IsOpen O) (hiO : range i ⊆ O) :
    ∃ (ε : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞),
      IsNormalTube i ν ε c ∧ c.target ⊆ O := by
  obtain ⟨ε, c, hε, hsource, -, htarget, hdom, hc⟩ :=
    hi.exists_partialDiffeomorph_riemannianExpAlong hdim ν hν (fun x ↦ ⟨hν1 x, hperp x⟩) hO hiO
  exact ⟨ε, c, ⟨hν, hν1, hperp, hε, hsource, hdom, fun p _ ↦ congrFun hc p⟩, htarget⟩

section RegularLevel

variable {f : N → ℝ} {a : ℝ} [Nonempty {x : N // f x = a}]

/-- **Normal tubes of a regular level set, towards increasing values.** The level set `f⁻¹(a)` at a
regular value has a normal tube for its unit normal field `grad f / |grad f|`, of smooth radius and
inside any prescribed open neighbourhood of the level set. -/
theorem exists_isNormalTube_normalize_mgradient {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n) {O : Set N}
    (hO : IsOpen O) (hfO : f ⁻¹' {a} ⊆ O) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ∃ (ε : C^∞⟮𝓘(ℝ, Fin n → ℝ), {x : N // f x = a}; 𝓘(ℝ), ℝ⟯)
      (c : PartialDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) J ({x : N // f x = a} × ℝ) N ∞),
      IsNormalTube (Subtype.val : {x : N // f x = a} → N)
        (fun q ↦ NormedSpace.normalize (mgradient J f q)) ε c ∧ c.target ⊆ O := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨ε, c, hε, hsource, -, htarget, hdom, hc, -⟩ :=
    exists_partialDiffeomorph_riemannianExpAlong_coe_regularLevel hf hreg hn hO hfO
  exact ⟨ε, c, ⟨contMDiff_normalize_mgradient_regularLevel hf hreg hn,
    norm_normalize_mgradient_regularLevel hreg,
    normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn, hε, hsource, hdom,
    fun p _ ↦ congrFun hc p⟩, htarget⟩

/-- **Normal tubes of a regular level set, towards decreasing values.** The level set `f⁻¹(a)` at a
regular value has a normal tube for its unit normal field `-grad f / |grad f|`, which points into
the sublevel `{f ≤ a}`, of smooth radius and inside any prescribed open neighbourhood of the level
set. -/
theorem exists_isNormalTube_neg_normalize_mgradient {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V - finrank ℝ ℝ = n) {O : Set N}
    (hO : IsOpen O) (hfO : f ⁻¹' {a} ⊆ O) :
    letI := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
    ∃ (ε : C^∞⟮𝓘(ℝ, Fin n → ℝ), {x : N // f x = a}; 𝓘(ℝ), ℝ⟯)
      (c : PartialDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) J ({x : N // f x = a} × ℝ) N ∞),
      IsNormalTube (Subtype.val : {x : N // f x = a} → N)
        (fun q ↦ -NormedSpace.normalize (mgradient J f q)) ε c ∧ c.target ⊆ O := by
  let := regularLevelChartedSpace (fun x _ ↦ (hf x).of_le (by simp)) hreg hn
  have := isManifold_regularLevel (by simp) (fun x _ ↦ hf x) hreg hn
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hdim : finrank ℝ V = finrank ℝ (Fin n → ℝ) + 1 := by
    obtain ⟨q⟩ := ‹Nonempty {x : N // f x = a}›
    have h := (hreg.isRegularPoint q.property).finrank_ker_mfderiv_add_finrank
    rw [finrank_self] at h hn
    rw [finrank_fin_fun]
    omega
  refine (isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hf x) hreg
    hn).exists_isNormalTube hdim ?_ (fun q ↦ ?_) (fun q ↦ ?_) hO
      (Subtype.range_val.trans_subset hfO)
  · simpa only [neg_one_smul] using (contMDiff_const (c := (-1 : ℝ))).smul_totalSpace
      (contMDiff_normalize_mgradient_regularLevel hf hreg hn)
  · rw [norm_neg, norm_normalize_mgradient_regularLevel hreg q]
  · exact neg_mem (normalize_mgradient_regularLevel_mem_orthogonalNormalSpace hf hreg hn q)

end RegularLevel

end TauCeti.Manifold

end
