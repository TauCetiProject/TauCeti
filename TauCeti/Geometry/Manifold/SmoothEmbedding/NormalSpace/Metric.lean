/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# The induced metric on an intrinsic normal bundle

The intrinsic normal space is a quotient of the ambient tangent space. Its Riemannian metric
pairs the unique orthogonal representatives of two normal classes. This metric induces the
existing quotient topology and varies smoothly over the embedded submanifold. Consequently its
fibre lengths can be used for smooth radial compression and for normal disc and sphere bundles,
without choosing a global normal frame.

Every nonzero normal space contains a class of length one
(`SmoothEmbedding.exists_norm_normalRepresentative_eq_one`).

Without an ambient metric, the normal bundle of a smooth embedding of a σ-compact manifold into a
Hausdorff manifold still carries a smooth fibre metric
(`SmoothEmbedding.nonempty_contMDiffRiemannianMetric_normalSpace`), by the existence of
Riemannian metrics on smooth vector bundles.

Normal metrics pull back along ambient maps. Let `f : M → N` and `g : M → N'` be smooth
embeddings of the same manifold and `v : N → N'` a `C^(r + 1)` map with `v ∘ f = g` whose
differential is invertible along `f`, such as a diffeomorphism carrying `f` to `g`. The normal maps
induced by `dv` form a `C^r` diffeomorphism of the normal bundles
(`SmoothEmbedding.normalBundleDiffeomorphOfComp`), so a `C^r` fibre metric `μ` on the normal
bundle of `g` pulls back to a `C^r` fibre metric on the normal bundle of `f`
(`SmoothEmbedding.comapNormalContMDiffRiemannianMetric`) for which these normal maps are isometries
(`SmoothEmbedding.comapNormalContMDiffRiemannianMetric_inner`). Constructions on the normal bundle
that depend on a fibre metric, such as the negative normal bundle of a Morse–Bott critical
submanifold and its disc bundles, can then be compared along `v` for metrics that correspond.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.

The construction uses `SmoothEmbedding.normalSpaceOrthogonalComplementEquiv` and the total-space
regularity theorem `SmoothEmbedding.contMDiff_normalRepresentative`.
-/

public noncomputable section

open Bundle Manifold Set
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω}
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- The metric on intrinsic normal classes obtained by pairing their orthogonal representatives.
It induces the existing quotient topology on each fibre. -/
def normalRiemannianMetric (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) :
    RiemannianMetric (fun x => f.isImmersion.NormalSpace x hn) where
  inner x := (ContinuousLinearMap.precomp ℝ (f.normalRepresentative x hn)).comp
    ((innerSL ℝ).comp (f.normalRepresentative x hn))
  symm x v w := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      innerSL_apply_apply] using real_inner_comm
        (f.normalRepresentative x hn w) (f.normalRepresentative x hn v)
  pos x v hv := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      innerSL_apply_apply]
    apply real_inner_self_pos.mpr
    intro h
    apply hv
    simpa only [map_zero, normalClass_normalRepresentative] using
      congrArg (f.isImmersion.normalClass x hn) h
  isVonNBounded x := by
    let e := f.normalSpaceOrthogonalComplementEquiv x hn
    refine ((NormedSpace.isVonNBounded_ball ℝ ((f.isImmersion.tangentRange x hn)ᗮ) 1).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    rw [mem_ball_zero_iff]
    have hnorm : ‖e v‖ ^ 2 < 1 := by
      simpa only [← real_inner_self_eq_norm_sq, Submodule.coe_inner,
        e, ← normalRepresentative_apply, Set.mem_ofPred_eq,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
        innerSL_apply_apply] using hv
    nlinarith [norm_nonneg (e v)]
  continuousAt x := by
    exact ((f.normalRepresentative x hn).continuous.inner
      (f.normalRepresentative x hn).continuous).continuousAt

/-- The normal metric is the ambient inner product on orthogonal representatives. -/
@[simp]
theorem normalRiemannianMetric_inner (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (x : M) (v w : f.isImmersion.NormalSpace x hn) :
    (f.normalRiemannianMetric hn).inner x v w =
      inner ℝ (f.normalRepresentative x hn v) (f.normalRepresentative x hn w) :=
  by simp [normalRiemannianMetric]

/-- The norm of the normal metric is the length of the orthogonal representative. -/
theorem norm_eq_norm_normalRepresentative (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (x : M) (v : f.isImmersion.NormalSpace x hn) :
    let N : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
    ‖(show N x from v)‖ = ‖f.normalRepresentative x hn v‖ := by
  let N : M → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  -- the inner product of this `RiemannianBundle` is the normal metric by definition
  exact f.normalRiemannianMetric_inner hn x v v

/-- Every nonzero normal space contains a class whose orthogonal representative has length one. -/
theorem exists_norm_normalRepresentative_eq_one (f : SmoothEmbedding I J n M N) (hn : n ≠ 0)
    (x : M) [Nontrivial (f.isImmersion.NormalSpace x hn)] :
    ∃ v : f.isImmersion.NormalSpace x hn, ‖f.normalRepresentative x hn v‖ = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : f.isImmersion.NormalSpace x hn)
  have hr : f.normalRepresentative x hn w ≠ 0 := fun h ↦
    hw (by simpa only [map_zero, normalClass_normalRepresentative] using
      congrArg (f.isImmersion.normalClass x hn) h)
  refine ⟨‖f.normalRepresentative x hn w‖⁻¹ • w, ?_⟩
  rw [map_smul]
  exact norm_smul_inv_norm (𝕜 := ℝ) hr

variable [FiniteDimensional ℝ E] [IsManifold J 1 N] {m : ℕ∞ω}
  [IsManifold I (m + 1) M] [IsManifold J (m + 1) N]
  [IsContMDiffRiemannianBundle J m V (fun y : N ↦ TangentSpace J y)]

private theorem contMDiffOn_normalMetric_localFrame (f : SmoothEmbedding I J n M N)
    (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (x : M) (i j : Module.Basis.ofVectorSpaceIndex ℝ P) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let e := trivializationAt P (fun y => f.isImmersion.NormalSpace y hn) x
    let b := Module.Basis.ofVectorSpace ℝ P
    ContMDiffOn I 𝓘(ℝ) m
      (fun y ↦ (f.normalRiemannianMetric hn).inner y
        (e.localFrame b i y) (e.localFrame b j y)) e.baseSet := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  let e := trivializationAt P (fun y => f.isImmersion.NormalSpace y hn) x
  let b := Module.Basis.ofVectorSpace ℝ P
  have hi := (f.contMDiff_normalRepresentative hn hm hdim).comp_contMDiffOn
    (e.contMDiffOn_localFrame_baseSet m b i)
  have hj := (f.contMDiff_normalRepresentative hn hm hdim).comp_contMDiffOn
    (e.contMDiffOn_localFrame_baseSet m b j)
  have hpair : ContMDiffOn I 𝓘(ℝ) m
      (fun y => inner ℝ (f.normalRepresentative y hn (e.localFrame b i y))
        (f.normalRepresentative y hn (e.localFrame b j y))) e.baseSet :=
    ContMDiffOn.inner_bundle (IB := J) (E := fun y : N => TangentSpace J y)
      (F := V) (b := fun y => f y)
      (v := fun y => f.normalRepresentative y hn (e.localFrame b i y))
      (w := fun y => f.normalRepresentative y hn (e.localFrame b j y)) hi hj
  simpa only [normalRiemannianMetric_inner] using hpair

/-- The induced normal metric is `C^m` for a `C^n` embedding with `m + 1 ≤ n` into a manifold
with a `C^m` Riemannian metric. No compactness, boundarylessness or normal framing is required. -/
def normalContMDiffRiemannianMetric (f : SmoothEmbedding I J n M N)
    (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ContMDiffRiemannianMetric I m P (fun x => f.isImmersion.NormalSpace x hn) := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  have : IsManifold J 1 N := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle hn hm hdim
  refine { f.normalRiemannianMetric hn with contMDiff := ?_ }
  intro x
  let e := trivializationAt P (fun x => f.isImmersion.NormalSpace x hn) x
  let b := Module.Basis.ofVectorSpace ℝ P
  let A : ∀ y : M, f.isImmersion.NormalSpace y hn →L[ℝ]
      f.isImmersion.NormalSpace y hn →L[ℝ] ℝ := (f.normalRiemannianMetric hn).inner
  -- Test the bilinear field on two copies of a local normal frame.
  have hform := TauCeti.Manifold.contMDiffOn_bilinear_of_localFrame
    (I := I) (J := I) (n := m) (F := P)
    (V := fun y : M ↦ f.isImmersion.NormalSpace y hn) b (f := _root_.id)
    (e := e) (u := e.baseSet) (A := A) contMDiffOn_id (fun _ hy ↦ hy)
    (fun i j ↦ contMDiffOn_normalMetric_localFrame f hn hm hdim x i j)
  exact hform.contMDiffAt (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x))

/-- The smooth normal metric has the same inner products as the fibrewise normal metric. -/
@[simp]
theorem normalContMDiffRiemannianMetric_inner (f : SmoothEmbedding I J n M N)
    (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    (x : M) (v w : f.isImmersion.NormalSpace x hn) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (f.normalContMDiffRiemannianMetric hn hm hdim).inner x v w =
      inner ℝ (f.normalRepresentative x hn v) (f.normalRepresentative x hn w) :=
  by simp [normalContMDiffRiemannianMetric]

/-- Forgetting the normal metric's smoothness recovers the original fibrewise metric. -/
@[simp]
theorem toRiemannianMetric_normalContMDiffRiemannianMetric
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    (f.normalContMDiffRiemannianMetric hn hm hdim).toRiemannianMetric =
      f.normalRiemannianMetric hn :=
  (rfl)

/-- The fibrewise normal metric varies `C^m` in the intrinsic normal bundle atlas. -/
theorem isContMDiffRiemannianBundle_normalRiemannianMetric
    (f : SmoothEmbedding I J n M N) (hn : n ≠ 0) (hm : m + 1 ≤ n)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    haveI : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    let ν : M → Type _ := fun x => f.isImmersion.NormalSpace x hn
    letI : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
    letI : ∀ x, NormedAddCommGroup (ν x) := fun _ => inferInstance
    letI : ∀ x, InnerProductSpace ℝ (ν x) := fun _ => inferInstance
    IsContMDiffRiemannianBundle I m P ν := by
  have : IsManifold I 1 M := .of_le (n := m + 1) le_add_self
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let ν : M → Type _ := fun x => f.isImmersion.NormalSpace x hn
  let : RiemannianBundle ν := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (ν x) := fun _ => inferInstance
  let : ∀ x, InnerProductSpace ℝ (ν x) := fun _ => inferInstance
  rw [← f.toRiemannianMetric_normalContMDiffRiemannianMetric hn hm hdim]
  exact Bundle.instIsContMDiffRiemannianBundle (f.normalContMDiffRiemannianMetric hn hm hdim)

end TauCeti.SmoothEmbedding

/-! ### Existence of smooth normal metrics -/

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **Existence of smooth normal metrics.** The intrinsic normal bundle of a smooth embedding of a
σ-compact manifold into a Hausdorff manifold carries a smooth fibre metric. No ambient metric is
needed: this is the existence of Riemannian metrics on smooth vector bundles
(`TauCeti.nonempty_contMDiffRiemannianMetric`). -/
theorem nonempty_contMDiffRiemannianMetric_normalSpace [T2Space N] [SigmaCompactSpace M]
    (f : SmoothEmbedding I J ∞ M N) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    Nonempty (ContMDiffRiemannianMetric I ∞ P fun x ↦ f.isImmersion.NormalSpace x hn) := by
  have : T2Space M := f.isEmbedding.t2Space
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := f.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  exact nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := P)
    (E := fun x ↦ f.isImmersion.NormalSpace x hn)

end TauCeti.SmoothEmbedding

/-! ### Pulling back normal metrics along an ambient map -/

namespace TauCeti.SmoothEmbedding

variable {E V V' P P' H G G' M N N' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G} {J' : ModelWithCorners ℝ V' G'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace N'] [ChartedSpace G' N'] {n n' r : ℕ∞ω}
  [IsManifold I (r + 1) M] [IsManifold J (r + 1) N] [IsManifold J' (r + 1) N']
  (f : SmoothEmbedding I J n M N) (g : SmoothEmbedding I J' n' M N') (hn : n ≠ 0)
  (hn' : n' ≠ 0) {v : N → N'} (hvi : ∀ x, (mfderiv J J' v (f x)).IsInvertible) (h : v ∘ f = g)
  (hfn : r + 1 ≤ n) (hgn : r + 1 ≤ n')
  (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
  (hdim' : Module.finrank ℝ P' = Module.finrank ℝ V' - Module.finrank ℝ E)
  (hv : ContMDiff J J' (r + 1) v)

/-- **The pullback of a normal metric along an ambient map.** Let `f : M → N` and `g : M → N'` be
smooth embeddings of the same manifold and `v : N → N'` a `C^(r + 1)` map with `v ∘ f = g` whose
differential is invertible at every point of `f`. A `C^r` fibre metric `μ` on the normal bundle of
`g` pulls back along the normal maps induced by `dv` (`normalSpaceEquivOfComp`) to a `C^r` fibre
metric on the normal bundle of `f`, for which these normal maps are isometries
(`comapNormalContMDiffRiemannianMetric_inner`). -/
def comapNormalContMDiffRiemannianMetric
    (μ : haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
      haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
      letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      ContMDiffRiemannianMetric I r P' (fun x ↦ g.isImmersion.NormalSpace x hn')) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ContMDiffRiemannianMetric I r P (fun x ↦ f.isImmersion.NormalSpace x hn) :=
  haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
  haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
  haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  letI := g.normalSpaceFiberBundle hn' hdim'
  letI := g.normalSpaceVectorBundle hn' hdim'
  μ.pullbackBundleEquiv (fun x ↦ f.normalSpaceEquivOfComp g hn hn' h x (hvi x)) <|
    (TauCeti.contMDiff_hom_bundle_iff _).2 <|
      (f.normalBundleDiffeomorphOfComp g hn hn' hvi h hfn hgn hdim hdim' hv).contMDiff.congr
        fun p ↦ by simp

/-- The pulled-back normal metric pairs two normal vectors of `f` by pairing their images under the
normal map induced by `dv`: the normal maps are isometries from the pulled-back metric to `μ`. -/
@[simp]
theorem comapNormalContMDiffRiemannianMetric_inner
    (μ : haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
      haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
      letI := g.normalSpaceFiberBundle hn' hdim'
      letI := g.normalSpaceVectorBundle hn' hdim'
      ContMDiffRiemannianMetric I r P' (fun x ↦ g.isImmersion.NormalSpace x hn'))
    (x : M) (w w' : f.isImmersion.NormalSpace x hn) :
    haveI : IsManifold I 1 M := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J 1 N := .of_le (n := r + 1) le_add_self
    haveI : IsManifold J' 1 N' := .of_le (n := r + 1) le_add_self
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := g.normalSpaceFiberBundle hn' hdim'
    letI := g.normalSpaceVectorBundle hn' hdim'
    (f.comapNormalContMDiffRiemannianMetric g hn hn' hvi h hfn hgn hdim hdim' hv μ).inner x w w' =
      μ.inner x (f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) w)
        (f.normalMap g (u := fun x ↦ x) hn hn' (.of_eq h) w') := by
  simp [comapNormalContMDiffRiemannianMetric]

end TauCeti.SmoothEmbedding
