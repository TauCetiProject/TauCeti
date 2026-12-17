/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Count
public import TauCeti.LinearAlgebra.LinearPMap.PointSpectralSubspace
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax

/-!
# The low-lying eigenvalues of the Witten Laplacian on a closed manifold

Let `f` be a smooth function on a compact oriented Riemannian manifold `M` without boundary,
modelled on `ℝⁿ`, and let `Δ_t` be the self-adjoint Witten Laplacian on the space `L²Ωᵏ(M)` of
square-integrable `k`-forms (`TauCeti.L2Form.wittenLaplacian`). Witten's analytic proof of the
Morse inequalities shows that for large `t` the operator `Δ_t` has, counted with multiplicity,
exactly as many eigenvalues in `[0, ε]` as `f` has critical points of Morse index `k`, and no
eigenvalue in `(ε, t]`. This file proves this for the operator `Δ_t`, when the metric is Euclidean
near the critical points: the point-spectral subspace of `Δ_t` selected by `Set.Iic ε`, spanned by
the eigenforms with eigenvalue at most `ε`, has dimension the number of critical points of index
`k`, and the point-spectral subspace selected by `Set.Ioc ε t` is zero. The former is the space of
the *small complex* in degree `k`, which the Witten differential preserves
(`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.SpectralSubcomplex`).

The count for the quadratic form of `Δ_t` on smooth forms is
`TauCeti.eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian`: there is an
`N`-dimensional space of smooth `k`-forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`, and every
space on which `∫_M ⟨Δ_t α, α⟩ vol ≤ t ∫_M |α|² vol` has dimension at most `N`. The min-max
principle of `TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax` turns it into the
spectral statement, through a Hilbert basis of smooth eigenforms of `Δ_t` with finitely many
eigenvalues below every bound (`TauCeti.L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul`), on
whose smooth members the quadratic form of `Δ_t` is `∫_M ⟨Δ_t α, α⟩ vol`
(`TauCeti.L2Form.integralTopForm_inner_wittenLaplacian_eq_inner_toL2Form`):

* a space of smooth forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol` gives as many eigenvalues
  at most `ε`
  (`TauCeti.L2Form.finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic`);
* conversely the eigenforms with eigenvalue at most `Λ` are smooth, and span the classes of a space
  of smooth forms on which `∫_M ⟨Δ_t α, α⟩ vol ≤ Λ ∫_M |α|² vol`
  (`TauCeti.L2Form.exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic`);
* so the two halves of the count for the quadratic form give exactly `N` eigenvalues at most `ε`
  and none in `(ε, Λ]`
  (`TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`).

## Main results

* `TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`: the
  spectral count from the count for the quadratic form, for a fixed `t`.
* `TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`
  for large `t`, `Δ_t` has as many eigenvalues at most `ε` as `f` has critical points of Morse
  index `k`, and none in `(ε, t]`.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenCount :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

namespace L2Form

open compactlySupportedForms

section Transfer

variable {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ)

/-- On a closed manifold, the quadratic form `∫_M ⟨Δ_t α, α⟩ vol` of the Witten Laplacian at a
smooth form `α` is the quadratic form of the Witten Laplacian on `L²` forms at the class of `α`. -/
private theorem integralTopForm_inner_wittenLaplacian_eq [CompactSpace M] (hkl : k + l = m)
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
        ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) =
      ⟪wittenLaplacian o f t hkl
          ⟨toL2Form _ M k (ofCompactSpace _ M k α),
            toL2Form_mem_domain_wittenLaplacian o f t hkl _⟩,
        toL2Form _ M k (ofCompactSpace _ M k α)⟫_ℝ := by
  have h :=
    integralTopForm_inner_wittenLaplacian_eq_inner_toL2Form o f t hkl (ofCompactSpace _ M k α)
  simp only [coe_ofCompactSpace] at h
  exact h

omit [T2Space M] in
/-- On a closed manifold, `∫_M |α|² vol` is the squared `L²` norm of the class of a smooth form
`α`. -/
private theorem integralTopForm_inner_self_eq [CompactSpace M]
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
        (α.val x) (α.val x) • riemannianVolumeForm o x) =
      ‖toL2Form _ M k (ofCompactSpace _ M k α)‖ ^ 2 := by
  have h := integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o
    (ofCompactSpace _ M k α) (ofCompactSpace _ M k α)
  simp only [coe_ofCompactSpace, real_inner_self_eq_norm_sq] at h
  exact h

/-- **Test forms give low eigenvalues.** Let `Δ_t` be the Witten Laplacian on `L²Ωᵏ(M)` of a
compact oriented Riemannian manifold without boundary. If `W` is a space of smooth `k`-forms on
which `∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`, then the eigenforms of `Δ_t` with eigenvalue at most
`ε` span a space of dimension at least that of `W`. -/
theorem finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic [CompactSpace M]
    (hkl : k + l = m) {ε : ℝ} {W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k)}
    (hW : ∀ α ∈ W, integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
          ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
      ε * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x)) :
    finrank ℝ W ≤ finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) := by
  set A := wittenLaplacian o f t hkl
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hb' (i : s) : ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = ((lam i : ℝ) : ℝ) • b i := by
    simpa using hb i
  have hA : A.IsFormalAdjoint A := (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
  -- Map `W` injectively into the domain of `Δ_t` by taking `L²` classes.
  set g := toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ (ofCompactSpace _ M k).toLinearMap
  have hg : Function.Injective g :=
    toL2Form_injective.comp (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k).injective
  have hWA : W.map g ≤ A.domain := Submodule.map_le_iff_le_comap.2 fun α _ ↦
    toL2Form_mem_domain_wittenLaplacian o f t hkl _
  rw [hA.finrank_pointSpectralSubspace_of_hilbertBasis b hb']
  refine finrank_le_of_rank_le ?_
  rw [← rank_map_eq hg W]
  refine hA.rank_le_ncard_of_hilbertBasis b hb' (hfin ε) hWA ?_
  rintro _ ⟨α, hα, rfl⟩
  have h := hW α hα
  rw [integralTopForm_inner_wittenLaplacian_eq, integralTopForm_inner_self_eq] at h
  exact h

/-- **Low eigenforms are test forms.** Let `Δ_t` be the Witten Laplacian on `L²Ωᵏ(M)` of a compact
oriented Riemannian manifold without boundary. The eigenforms of `Δ_t` with eigenvalue at most `Λ`
are classes of smooth forms, and they span the classes of a space `W` of smooth `k`-forms on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ Λ ∫_M |α|² vol`. -/
theorem exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic [CompactSpace M]
    (hkl : k + l = m) (Λ : ℝ) :
    ∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      finrank ℝ W = finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic Λ)) ∧
      ∀ α ∈ W, integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
            ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        Λ * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x) := by
  set A := wittenLaplacian o f t hkl
  obtain ⟨s, b, lam, -, hb, -, -, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hb' (i : s) : ∃ hi : b i ∈ A.domain, A ⟨b i, hi⟩ = ((lam i : ℝ) : ℝ) • b i := by
    simpa using hb i
  have hA : A.IsFormalAdjoint A := (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
  set g := toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ (ofCompactSpace _ M k).toLinearMap
  have hg : Function.Injective g :=
    toL2Form_injective.comp (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k).injective
  -- Every eigenform is the class of a smooth form.
  have hle : A.pointSpectralSubspace (Iic Λ) ≤ LinearMap.range g :=
    LinearPMap.pointSpectralSubspace_le_iff.2 fun μ _ u hu ↦ by
      have hud := LinearPMap.mem_domain_of_mem_graph hu
      obtain ⟨β, hβ⟩ := mem_range_toL2Form_of_wittenLaplacian_eq_smul o f t hkl (u := ⟨u, hud⟩)
        (by simpa using ((LinearPMap.image_iff hud).2 hu).symm)
      exact ⟨β, by simpa [g] using hβ⟩
  refine ⟨(A.pointSpectralSubspace (Iic Λ)).comap g, ?_, fun α hα ↦ ?_⟩
  · rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective g hg _),
      Submodule.map_comap_eq_of_le hle]
  rw [integralTopForm_inner_wittenLaplacian_eq, integralTopForm_inner_self_eq]
  exact hA.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis b hb' ⟨_, _⟩ hα

/-- **The spectral count from the count for the quadratic form.** Let `Δ_t` be the Witten
Laplacian on `L²Ωᵏ(M)` of a compact oriented Riemannian manifold without boundary, and let
`ε ≤ Λ`. Suppose that there is a space of smooth `k`-forms of dimension `N` on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ ε ∫_M |α|² vol`, and that every space of smooth `k`-forms on which
`∫_M ⟨Δ_t α, α⟩ vol ≤ Λ ∫_M |α|² vol` has dimension at most `N`. Then the eigenforms of `Δ_t`
with eigenvalue at most `ε` span a space of dimension `N`, and `Δ_t` has no eigenvalue in
`(ε, Λ]`. -/
theorem finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot [CompactSpace M]
    (hkl : k + l = m) {N : ℕ} {ε Λ : ℝ} (hεΛ : ε ≤ Λ)
    (hlow : ∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k), finrank ℝ W = N ∧
      ∀ α ∈ W, integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
            ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        ε * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x))
    (hup : ∀ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      (∀ α ∈ W, integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
            ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
        Λ * integralTopForm o (fun x ↦
          alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
            riemannianVolumeForm o x)) →
      Module.rank ℝ W ≤ N) :
    finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) = N ∧
      (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥ := by
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  obtain ⟨W, rfl, hW⟩ := hlow
  obtain ⟨V, hV, hVΛ⟩ := exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic o f t
    hkl Λ
  exact (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.finrank_pointSpectralSubspace_Iic_eq_and_Ioc_eq_bot_of_hilbertBasis b
      (fun i ↦ by simpa using hb i) hεΛ (hfin Λ)
      (finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic o f t hkl hW)
      (hV ▸ finrank_le_of_rank_le (hup V hVΛ))

end Transfer

/-- **Witten's count of the low-lying eigenvalues of the Witten Laplacian.** Let `f` be a smooth
function with finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold
`M` of positive dimension `n`, modelled on `ℝⁿ`. Suppose that the metric is Euclidean near the
critical points: each critical point `x` has a Morse chart `φₓ` (`TauCeti.MorseChart`), in which
`f = f x + ∑ᵢ wᵢ yᵢ² / 2` with `wᵢ = ±1`, whose Euclidean chart
(`TauCeti.MorseBottChart.euclideanChart`) is a local Riemannian isometry, and the images of these
charts are pairwise disjoint. Let `N` be the number of critical points of `f` of Morse index `k`
(`TauCeti.manifoldMorseIndex`). Then for every `ε > 0` and all large `t`, the Witten Laplacian
`Δ_t` on `L²Ωᵏ(M)` has exactly `N` eigenvalues at most `ε`, counted with multiplicity, and no
eigenvalue in `(ε, t]`: the eigenforms with eigenvalue at most `ε` span a space of dimension `N`,
and none has eigenvalue in `(ε, t]`. -/
theorem eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot
    [CompactSpace M] [NeZero n] {l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      (φ x).euclideanChart)
    (hdisj : Pairwise fun x y ↦ Disjoint (range (φ x).euclideanChart) (range (φ y).euclideanChart))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε t) = ⊥ := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  filter_upwards [eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian o f
    hkl hfin φ hφ hdisj hε, eventually_ge_atTop ε] with t ⟨hlow, hup⟩ hεt
  exact finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f t hkl hεt hlow hup

end L2Form

end TauCeti
