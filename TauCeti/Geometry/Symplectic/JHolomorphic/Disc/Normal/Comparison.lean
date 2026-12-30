/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Normal.Embedding
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection.FirstJet

/-!
# Distances to a submanifold in two orthogonal tubes

Let `f : S → X` be an embedding of a compact manifold without boundary into an almost complex
manifold `(X, J)`, with `J`-invariant tangent spaces and real codimension two, and with a Riemannian
metric on `X` for which `J` is orthogonal along `f`; for instance an embedded pseudoholomorphic
curve in an almost complex four-manifold. An orthogonal tube
(`TauCeti.SmoothEmbedding.IsOrthogonalTube`) is a `C¹` tube around `f`, parametrized by a disc
bundle in the normal bundle, whose differential along `f` is the orthogonal splitting of `TX`. The
tubes of pseudoholomorphic normal discs (`TauCeti.SmoothEmbedding.IsNormalDiscTube`) are orthogonal
tubes.

A point near `f(S)` has a normal coordinate in each of two orthogonal tubes, whose length measures
its distance to `f(S)` in that tube. This file shows that the two lengths have ratio tending to one,
uniformly as the point approaches `f(S)`. Hence the largest distances `a i` and `b i` to `f(S)` of
sets shrinking to `f(S)`, such as the zero sets of a sequence of Seiberg–Witten sections, satisfy
`a i / b i → 1`: the scale `a i` does not depend on the tube to leading order. The tubes are only
`C¹`, which is the regularity provided by `TauCeti.SmoothEmbedding.exists_isNormalDiscTube`.

## Main results

* `TauCeti.SmoothEmbedding.IsOrthogonalTube.exists_pos_forall_exists_apply_eq`: every point at small
  distance from `f(S)` in one tube lies in the other, at nearly the same distance.
* `TauCeti.SmoothEmbedding.IsOrthogonalTube.tendsto_sSup_div_sSup`: the largest distances to `f(S)`
  in the two tubes, of sets shrinking to `f(S)`, have ratio tending to one.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
-/

public section

open Bundle Filter Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti.SmoothEmbedding.IsOrthogonalTube

variable {E V P H G S X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ V G}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold I' ∞ X]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ V (fun y : X ↦ TangentSpace I' y)]
  {f : SmoothEmbedding I I' ∞ S X} {J : SmoothAlmostComplexStructure I' X}
  {hn : (∞ : ℕ∞ω) ≠ 0} {hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E}
  {hJ : ∀ x, MapsTo (J (f x)) (f.isImmersion.tangentRange x hn) (f.isImmersion.tangentRange x hn)}

/-- The complex structure `J_N` induced by `J` on the normal bundle of `f`. -/
local notation "JN" => (f.normalComplexStructure hn J hdim hJ)

/-- If `J` is orthogonal along `f`, the lengths of the orthogonal representatives of normal classes
are a continuous fibre norm on the complex normal bundle. -/
private theorem exists_isContinuousFiberNorm
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
    ∃ ν : ∀ x, Seminorm ℝ ((JN).Fiber x), IsContinuousFiberNorm ℂ (JN).Fiber ν ∧
      ∀ x v, ν x v = ‖f.normalRepresentative x hn ((JN).fiberEquiv x v)‖ := by
  let N : S → Type _ := fun x ↦ f.isImmersion.NormalSpace x hn
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let : RiemannianBundle N := ⟨f.normalRiemannianMetric hn⟩
  let : ∀ x, NormedAddCommGroup (N x) := fun _ ↦ inferInstance
  let : ∀ x, InnerProductSpace ℝ (N x) := fun _ ↦ inferInstance
  have : IsContMDiffRiemannianBundle I ∞ P N :=
    f.isContMDiffRiemannianBundle_normalRiemannianMetric hn (by simp) hdim
  have : IsContinuousRiemannianBundle P N :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  have := (JN).isContinuousRiemannianBundle_fiber ℂ
  exact ⟨_, isContinuousFiberNorm_norm ℂ (JN).Fiber, fun x v ↦
    norm_eq_norm_normalRepresentative_fiberEquiv (hdim := hdim) (hJ := hJ) (hJg x) v⟩

variable [I.Boundaryless] [CompactSpace S]

/-- **Distances to the submanifold in two orthogonal tubes.** Let `Φ` and `Ψ` be orthogonal tubes
around `f`, of radii `R` and `R'`. For every `ε > 0` there is `δ > 0` such that for each normal
class `v` of length less than `δ` the point `Φ v` is `Ψ w` for some `w` of length less than `R'`,
and the lengths of `v` and `w` differ by at most `ε` times that of `v`. -/
theorem exists_pos_forall_exists_apply_eq
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    {Φ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    {R R' : ℝ} (hΦ : IsOrthogonalTube f J hn hdim hJ Φ R)
    (hΨ : IsOrthogonalTube f J hn hdim hJ Ψ R') {ε : ℝ} (hε : 0 < ε) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    ∃ δ > 0, ∀ v ∈ f.normalDiscBundle J hn hdim hJ δ, ∃ w ∈ f.normalDiscBundle J hn hdim hJ R',
      Ψ w = Φ v ∧
        |‖f.normalRepresentative w.proj hn ((JN).fiberEquiv w.proj w.snd)‖ -
            ‖f.normalRepresentative v.proj hn ((JN).fiberEquiv v.proj v.snd)‖| ≤
          ε * ‖f.normalRepresentative v.proj hn ((JN).fiberEquiv v.proj v.snd)‖ := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  obtain ⟨ν, hν, hνl⟩ := exists_isContinuousFiberNorm (hn := hn) (hdim := hdim) (hJ := hJ) hJg
  have : IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  obtain ⟨δ, hδ, hw⟩ := hν.exists_pos_forall_exists_apply_eq_of_firstJet_eq (I := I) (IX := I')
    isCompact_univ
    (fun x _ ↦ (hΦ.isLocalDiffeomorphAt_zeroSection x).contMDiffAt)
    (fun x _ ↦ hΨ.isLocalDiffeomorphAt_zeroSection x)
    (fun x _ ↦ .of_forall fun y ↦ (hΦ.apply_zero y).trans (hΨ.apply_zero y).symm)
    (fun x _ v ↦ (hΦ.mfderiv_zeroSection x 0 v).trans (hΨ.mfderiv_zeroSection x 0 v).symm)
    (fun x _ ↦ (isOpen_normalDiscBundle R').mem_nhds (mk_zero_mem_normalDiscBundle hΨ.pos x)) hε
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  obtain ⟨w, hw', hwv, hle⟩ := hw v (mem_univ _) (by
    rw [hνl]
    exact (mem_normalDiscBundle.1 hv).le)
  rw [hνl, hνl] at hle
  exact ⟨w, hw', hwv, hle⟩

/-- **The largest distances to the submanifold in two orthogonal tubes are asymptotic.** Let `Φ` and
`Ψ` be orthogonal tubes around `f`, of radii `R` and `R'`, and let `Z i` be sets eventually
contained in the tube `Φ`. Let `a i` and `b i` be the largest lengths of the normal coordinates of
the points of `Z i` in the tubes `Φ` and `Ψ`. If `a i` is eventually positive and tends to zero,
then `a i / b i` tends to one. -/
theorem tendsto_sSup_div_sSup
    (hJg : ∀ x (u v : TangentSpace I' (f x)), inner ℝ (J (f x) u) (J (f x) v) = inner ℝ u v)
    {Φ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    {Ψ : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      TotalSpace ℂ (JN).Fiber → X}
    {R R' : ℝ} (hΦ : IsOrthogonalTube f J hn hdim hJ Φ R)
    (hΨ : IsOrthogonalTube f J hn hdim hJ Ψ R') {ι : Type*} {l : Filter ι} {Z : ι → Set X} :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    letI ℓ : TotalSpace ℂ (JN).Fiber → ℝ := fun v ↦
      ‖f.normalRepresentative v.proj hn ((JN).fiberEquiv v.proj v.snd)‖
    letI a : ι → ℝ := fun i ↦ sSup (ℓ '' (f.normalDiscBundle J hn hdim hJ R ∩ Φ ⁻¹' Z i))
    letI b : ι → ℝ := fun i ↦ sSup (ℓ '' (f.normalDiscBundle J hn hdim hJ R' ∩ Ψ ⁻¹' Z i))
    (∀ᶠ i in l, Z i ⊆ Φ '' f.normalDiscBundle J hn hdim hJ R) → Tendsto a l (𝓝 0) →
      (∀ᶠ i in l, 0 < a i) → Tendsto (fun i ↦ a i / b i) l (𝓝 1) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  let := VectorBundle.restrictScalars ℝ ℂ ℂ (JN).Fiber
  intro hZ ha hpos
  obtain ⟨ν, hν, hνl⟩ := exists_isContinuousFiberNorm (hn := hn) (hdim := hdim) (hJ := hJ) hJg
  have : IsContMDiffRiemannianBundle I' 0 V (fun y : X ↦ TangentSpace I' y) :=
    .of_le (n := ∞) (by simp)
  simp only [← hνl] at ha hpos ⊢
  have key := hν.tendsto_sSup_div_sSup_of_firstJet_eq (I := I) (IX := I') isCompact_univ
    (fun x _ ↦ (hΦ.isLocalDiffeomorphAt_zeroSection x).contMDiffAt)
    (fun x _ ↦ hΨ.isLocalDiffeomorphAt_zeroSection x)
    (fun x _ ↦ .of_forall fun y ↦ (hΦ.apply_zero y).trans (hΨ.apply_zero y).symm)
    (fun x _ v ↦ (hΦ.mfderiv_zeroSection x 0 v).trans (hΨ.mfderiv_zeroSection x 0 v).symm)
    (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ (isOpen_normalDiscBundle R').mem_nhds (mk_zero_mem_normalDiscBundle hΨ.pos x))
    hΨ.injOn hZ ha hpos
  simpa only [inv_div, inv_one] using key.inv₀ one_ne_zero

end TauCeti.SmoothEmbedding.IsOrthogonalTube
