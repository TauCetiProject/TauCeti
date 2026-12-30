/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.DeformationRetract
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.Coordinates
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Topology.VectorBundle.Smul

/-!
# Tubular neighbourhoods without a prescribed metric

The intrinsic normal bundle of a smooth embedding between finite-dimensional, boundaryless
real manifolds is diffeomorphic to an open neighbourhood of its image. The neighbourhood
can be chosen inside any prescribed open neighbourhood, and the zero section is sent to
the original embedding. The ambient manifold is Hausdorff and second countable; neither
compactness nor closedness of the image is required.

An auxiliary smooth Riemannian metric is chosen on the ambient tangent bundle using
`TauCeti.nonempty_contMDiffRiemannianMetric`. The Riemannian tubular theorem
`SmoothEmbedding.exists_diffeomorph_normalBundle_riemannian_subset` then supplies the
coordinates. The conclusion uses the intrinsic quotient normal bundle and its existing
complementary-coordinate atlas, both independent of that metric.

Projecting the tubular neighbourhood to the base gives a smooth retraction of an open
neighbourhood of the image onto the embedded manifold
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction`). If the image is closed, any smooth map
`Φ` of the ambient manifold into a normed space can therefore be changed away from the image to a
smooth map sending a whole neighbourhood of the image into the values of `Φ` on it
(`TauCeti.SmoothEmbedding.exists_contMDiffMap_eqOn_range_forall_mem_image`). Applied to a Euclidean
embedding of a neighbourhood of a nonempty compact set, the retraction gives a smooth map `Φ` of the
manifold into a Euclidean space and a smooth retraction back near the compact set
(`IsCompact.exists_euclidean_retraction`).

The tubular neighbourhood also supplies `TauCeti.IsTubularNeighborhood` data on the whole normal
bundle (`TauCeti.SmoothEmbedding.exists_isTubularNeighborhood_subset`). Its straight-line
contraction in the fibres shows that the image of `f` is a strong deformation retract of an open
neighbourhood inside any prescribed one
(`TauCeti.SmoothEmbedding.exists_deformation_subset`), and that `f` is a homotopy equivalence
onto such a neighbourhood (`TauCeti.SmoothEmbedding.exists_homotopyEquiv_subset`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 6.24.
* M. Hirsch, *Differential Topology*, Chapter 4, Theorem 6.3.
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold ContinuousMap

namespace TauCeti.SmoothEmbedding

variable {E V P H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ V G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]

/-- **Smooth tubular neighbourhood theorem.** The entire intrinsic normal bundle of a
smooth embedding is diffeomorphic to an arbitrarily small open neighbourhood of its image,
with the zero section sent to the embedding. Along the zero section the differential of the
diffeomorphism sends a vertical vector `v` over `x` to a tangent vector of normal class `c x • v`,
for a positive function `c`, so it preserves every orientation of the normal bundle. No Riemannian
metric is part of the input or output, and the image need not be closed or compact. -/
theorem exists_diffeomorph_normalBundle_subset
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ W : TopologicalSpace.Opens N, (W : Set N) ⊆ O ∧
      ∃ Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W,
        (∀ x, (Φ (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x) : N) = f x) ∧
        ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (v : f.isImmersion.NormalSpace x hn),
          f.isImmersion.normalClass x hn
            (mfderiv (I.prod 𝓘(ℝ, P)) J (fun p ↦ (Φ p : N))
              (zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x)
              ((Bundle.zeroSectionTangentEquiv (I := I) x).symm (0, v))) = c x • v := by
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := V)
    (E := fun y : N ↦ TangentSpace J y)
  let : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact f.exists_diffeomorph_normalBundle_riemannian_subset hdim hO hfO

/-- **Smooth retractions onto embedded submanifolds.** A smooth embedding `f : M → N` of a
nonempty boundaryless manifold into a second countable Hausdorff boundaryless manifold has a
smooth retraction `r : N → M` on an open neighbourhood `W` of its image, inside any prescribed
open neighbourhood `O` of the image: `r` is smooth on `W` and `r ∘ f = id`. Outside `W` the
values of `r` are arbitrary. -/
theorem exists_contMDiffOn_retraction [Nonempty M] (f : SmoothEmbedding I J ∞ M N) {O : Set N}
    (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ range f ⊆ W ∧ W ⊆ O ∧
      ∃ r : N → M, ContMDiffOn J I ∞ r W ∧ ∀ x, r (f x) = x := by
  classical
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E :=
    finrank_euclideanSpace_fin
  let := f.normalSpaceFiberBundle hn hdim
  -- A tubular neighbourhood `Φ` of `f`; the retraction is its base projection.
  obtain ⟨W, hWO, Φ, hΦ, -⟩ := f.exists_diffeomorph_normalBundle_subset (P := P) hdim hO hfO
  let r : N → M := fun y ↦ if h : y ∈ W then (Φ.symm ⟨y, h⟩).proj else Classical.arbitrary M
  have hrW (w : W) : r w = (Φ.symm w).proj := by simp [r, w.property]
  have hfW (x : M) : f x ∈ W := by
    rw [← hΦ x]
    exact (Φ _).property
  refine ⟨W, W.isOpen, range_subset_iff.2 hfW, hWO, r, fun y hy ↦ ?_, fun x ↦ ?_⟩
  · have hsmooth : ContMDiff J I ∞ fun w : W ↦ r w := by
      simp only [hrW]
      exact (contMDiff_proj (fun x ↦ f.isImmersion.NormalSpace x hn)).comp Φ.symm.contMDiff
    exact (contMDiffAt_subtype_iff (x := ⟨y, hy⟩).1 (hsmooth _)).contMDiffWithinAt
  · have h : Φ.symm ⟨f x, hfW x⟩ = zeroSection P (fun x ↦ f.isImmersion.NormalSpace x hn) x :=
      Φ.symm_apply_eq.2 (Subtype.ext (hΦ x).symm)
    rw [hrW ⟨f x, hfW x⟩, h, zeroSection_proj]

/-- **Collapsing a neighbourhood of a closed embedded submanifold.** Let `f : M → N` be a smooth
embedding with closed image and let `Φ` be a `C^n` map from `N` to a normed space. Then there is a
`C^n` map `ρ` on `N` which agrees with `Φ` on the image of `f` and sends an open neighbourhood of
the image into `Φ (range f)`. -/
theorem exists_contMDiffMap_eqOn_range_forall_mem_image {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ∞} (f : SmoothEmbedding I J ∞ M N) (hf : IsClosed (range f))
    {Φ : N → F} (hΦ : ContMDiff J 𝓘(ℝ, F) n Φ) :
    ∃ (ρ : C^n⟮J, N; 𝓘(ℝ, F), F⟯) (U : Set N), IsOpen U ∧ range f ⊆ U ∧ EqOn ρ Φ (range f) ∧
      ∀ x ∈ U, ρ x ∈ Φ '' range f := by
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨⟨Φ, hΦ⟩, ∅, isOpen_empty, by simp only [range_eq_empty, subset_rfl], fun _ _ ↦ rfl,
      fun _ hx ↦ hx.elim⟩
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨W, hW, hfW, -, r, hr, hrf⟩ := f.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  -- Extend `Φ ∘ f ∘ r` from the closure of a neighbourhood `U` of the image, inside `W`.
  obtain ⟨U, hU, hfU, hUW⟩ := normal_exists_closure_subset hf hW hfW
  obtain ⟨ρ, hρ, -⟩ := isClosed_closure.exists_contMDiffMap_eqOn (I := J) (n := n)
    (g := Φ ∘ f ∘ r) isOpen_univ (subset_univ (closure U)) fun x hx ↦
      ⟨W, hW.mem_nhds (hUW hx), Φ ∘ f ∘ r, hΦ.comp_contMDiffOn
        ((f.contMDiff.comp_contMDiffOn hr).of_le (mod_cast le_top)), fun _ _ ↦ rfl⟩
  refine ⟨ρ, U, hU, hfU, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    rw [hρ (subset_closure (hfU (mem_range_self y)))]
    simp only [Function.comp_apply, hrf]
  · rw [hρ (subset_closure hx)]
    exact mem_image_of_mem Φ (mem_range_self (r x))

/-- **Smooth tubular neighbourhoods as tubular-neighbourhood data.** The entire intrinsic normal
bundle of a smooth embedding parametrizes, as `TauCeti.IsTubularNeighborhood` data, an open
neighbourhood of its image inside any prescribed open neighbourhood. -/
theorem exists_isTubularNeighborhood_subset
    (f : SmoothEmbedding I J ∞ M N)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ V - Module.finrank ℝ E)
    {O : Set N} (hO : IsOpen O) (hfO : range f ⊆ O) :
    let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    ∃ Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) → N,
      IsTubularNeighborhood f univ (univ.domRestrict Φ) ∧ range Φ ⊆ O := by
  intro hn
  let := f.normalSpaceFiberBundle hn hdim
  have := f.normalSpaceVectorBundle hn hdim
  obtain ⟨W, hWO, Φ, hΦ, -⟩ := f.exists_diffeomorph_normalBundle_subset (P := P) hdim hO hfO
  refine ⟨fun v ↦ Φ v, ⟨isOpen_univ, fun _ ↦ mem_univ _, fun x ↦ ?_, ?_, f.isEmbedding,
    fun x ↦ hΦ x, ?_⟩, ?_⟩
  · simpa using starConvex_univ (𝕜 := ℝ) (0 : f.isImmersion.NormalSpace x hn)
  · exact W.isOpen.isOpenEmbedding_subtypeVal.comp
      (Φ.toHomeomorph.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal)
  · exact (continuous_subtypeVal.comp continuous_fst).smul_totalSpace
      (continuous_subtypeVal.comp continuous_snd)
  · rintro _ ⟨v, rfl⟩
    exact hWO (Φ v).property

/-- **The image of a smooth embedding is a strong deformation retract of a tubular
neighbourhood.** Every open neighbourhood `O` of the image of a smooth embedding `f : M → N`
contains an open neighbourhood `W` of that image which deformation retracts onto it, fixing the
image throughout; the deformation is the straight-line contraction of the normal fibres. -/
theorem exists_deformation_subset (f : SmoothEmbedding I J ∞ M N) {O : Set N} (hO : IsOpen O)
    (hfO : range f ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ W ⊆ O ∧ ∃ hfW : range f ⊆ W,
      ∃ r : C(W, range f), (∀ b, r (ContinuousMap.inclusion hfW b) = b) ∧
        Nonempty (((ContinuousMap.inclusion hfW).comp r).HomotopyRel (ContinuousMap.id W)
          {w | (w : N) ∈ range f}) := by
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  obtain ⟨Φ, T, hΦO⟩ := f.exists_isTubularNeighborhood_subset (P := P)
    finrank_euclideanSpace_fin hO hfO
  refine ⟨_, T.isOpenEmbedding.isOpen_range, ?_, T.range_f_subset, T.exists_deformation_range⟩
  rintro _ ⟨v, rfl⟩
  exact hΦO (mem_range_self _)

/-- **A smooth embedding is a homotopy equivalence onto a tubular neighbourhood.** Every open
neighbourhood `O` of the image of a smooth embedding `f : M → N` contains an open neighbourhood
`W` of that image such that `f`, corestricted to `W`, is a homotopy equivalence. -/
theorem exists_homotopyEquiv_subset (f : SmoothEmbedding I J ∞ M N) {O : Set N} (hO : IsOpen O)
    (hfO : range f ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ W ⊆ O ∧ ∃ e : M ≃ₕ W, ∀ x, (e x : N) = f x := by
  let P := EuclideanSpace ℝ (Fin (Module.finrank ℝ V - Module.finrank ℝ E))
  obtain ⟨Φ, T, hΦO⟩ := f.exists_isTubularNeighborhood_subset (P := P)
    finrank_euclideanSpace_fin hO hfO
  refine ⟨_, T.isOpenEmbedding.isOpen_range, ?_, T.homotopyEquiv, fun x ↦ by simp⟩
  rintro _ ⟨v, rfl⟩
  exact hΦO (mem_range_self _)

end TauCeti.SmoothEmbedding

section Euclidean

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **A Euclidean retraction near a compact set.** A nonempty compact subset `K` of a Hausdorff
boundaryless manifold modelled on a finite-dimensional space has an open neighbourhood `W` and a
smooth map `Φ` into some Euclidean space, with a map `R` back into `W`, smooth on an open
neighbourhood `V` of `Φ(W)`, such that `R ∘ Φ` is the identity on `W`. -/
theorem IsCompact.exists_euclidean_retraction {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∃ (n : ℕ) (Φ : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ ∧ ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ Φ '' W ⊆ V ∧ ∃ R : EuclideanSpace ℝ (Fin n) → M,
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ R V ∧ (∀ y, R y ∈ W) ∧
            ∀ y ∈ W, R (Φ y) = y := by
  obtain ⟨W, hKW, -, n, Φ, hΦ, e, he⟩ := hK.exists_opens_smoothEmbedding_euclidean_eq (I := I)
  have : Nonempty W := ⟨⟨_, hKW hKne.some_mem⟩⟩
  obtain ⟨V, hVo, heV, -, r, hr, hre⟩ := e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  refine ⟨W, W.isOpen, hKW, n, Φ, hΦ, V, hVo, ?_, fun y ↦ r y,
    contMDiff_subtypeVal.comp_contMDiffOn hr, fun y ↦ (r y).property,
    fun y hy ↦ by simp only [← he ⟨y, hy⟩, hre]⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← he ⟨y, hy⟩]
  exact heV (mem_range_self _)

end Euclidean
