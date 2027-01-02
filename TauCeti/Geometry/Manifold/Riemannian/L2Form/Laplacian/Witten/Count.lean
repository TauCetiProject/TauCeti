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
* conversely there is a space of smooth forms, of the same dimension as the span of the
  eigenforms with eigenvalue at most `Λ`, on which `∫_M ⟨Δ_t α, α⟩ vol ≤ Λ ∫_M |α|² vol`
  (`TauCeti.L2Form.exists_finrank_eq_finrank_pointSpectralSubspace_wittenLaplacian_Iic`);
* so the two halves of the count for the quadratic form give exactly `N` eigenvalues at most `ε`
  and none in `(ε, Λ]`
  (`TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`).

**Quasimodes and the low-lying eigenforms.** The same gap locates the low-lying eigenforms. The
eigenforms with eigenvalue at most `ε` span a finite-dimensional space `E`
(`TauCeti.L2Form.finiteDimensional_pointSpectralSubspace_wittenLaplacian_Iic`); let `Π` be the
orthogonal projection onto it. If `Δ_t` has no eigenvalue in `(ε, Λ]`, then
`Λ ‖u - Π u‖² ≤ ⟪Δ_t u, u⟫` on the domain of `Δ_t`
(`TauCeti.L2Form.mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian`), so a smooth form `α`
with `∫_M ⟨Δ_t α, α⟩ vol ≤ η ∫_M |α|² vol` has `Λ ‖α - Π α‖² ≤ η ‖α‖²`
(`TauCeti.L2Form.mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian`). For `η < Λ` the
projection is therefore injective on a space of such forms, and when that space has the dimension
of `E` it maps onto `E`
(`TauCeti.L2Form.bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian`). With `Λ = t` and
the space of test forms of the count, this gives for large `t` a space of smooth forms, of
dimension the number of critical points of index `k`, which `Π` maps onto the small complex in
degree `k`, each form `α` lying at `L²` distance at most `(ε / t) ^ (1 / 2) ‖α‖` from `Π α`
(`TauCeti.L2Form.eventually_exists_bijective_orthogonalProjectionOnto_wittenLaplacian`).

## Main results

* `TauCeti.L2Form.inner_toL2Form_wittenLaplacian_le_of_mem_pointSpectralSubspace_Iic`: the
  quadratic form of `Δ_t` is at most `c` on the sums of smooth eigenforms with eigenvalue at most
  `c`.
* `TauCeti.L2Form.finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`: the
  spectral count from the count for the quadratic form, for a fixed `t`.
* `TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`
  for large `t`, `Δ_t` has as many eigenvalues at most `ε` as `f` has critical points of Morse
  index `k`, and none in `(ε, t]`.
* `TauCeti.L2Form.mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian`,
  `TauCeti.L2Form.mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian`: below a spectral
  gap `(ε, Λ]` with `Λ > 0`, a form is within `(⟪Δ_t u, u⟫ / Λ) ^ (1 / 2)` of the low-lying
  eigenforms.
* `TauCeti.L2Form.bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian`: projecting a space
  of quasimodes of the right dimension onto the low-lying eigenforms is bijective.
* `TauCeti.L2Form.eventually_exists_bijective_orthogonalProjectionOnto_wittenLaplacian`:
  for large `t`, the low-lying eigenforms are the projections of a space of smooth forms of
  dimension the number of critical points of index `k`, each `α` within
  `(ε / t) ^ (1 / 2) ‖α‖` of its projection.
* `eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot_of_normalized`:
  the same count when the metric is Euclidean in the normalized coordinates
  `f = f x - |v⁻|² + |v⁺|²` of Morse charts, with no eigenvalue in `(ε, 2 t]`.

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

/-- On a closed manifold, the `L²` class of a smooth form, as a linear map. -/
private abbrev smoothFormToL2Form [CompactSpace M] :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k →ₗ[ℝ] L2Form 𝓘(ℝ, CoordinateSpace n) M k :=
  toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ (ofCompactSpace _ M k).toLinearMap

omit [T2Space M] in
private theorem smoothFormToL2Form_apply [CompactSpace M]
    (α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k) :
    smoothFormToL2Form α = toL2Form _ M k (ofCompactSpace _ M k α) :=
  rfl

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
  have hA : A.IsFormalAdjoint A := (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
  -- Map `W` injectively into the domain of `Δ_t` by taking `L²` classes.
  have hWA : W.map smoothFormToL2Form ≤ A.domain := Submodule.map_le_iff_le_comap.2 fun α _ ↦
    toL2Form_mem_domain_wittenLaplacian o f t hkl _
  rw [hA.finrank_pointSpectralSubspace_of_hilbertBasis b hb]
  refine finrank_le_of_rank_le ?_
  rw [← rank_map_eq toL2Form_comp_ofCompactSpace_injective W]
  refine hA.rank_le_ncard_of_hilbertBasis b hb (hfin ε) hWA ?_
  rintro _ ⟨α, hα, rfl⟩
  have h := hW α hα
  rw [integralTopForm_inner_wittenLaplacian_eq,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq] at h
  exact h

/-- **The quadratic form on the low-lying eigenforms.** Let `Δ_t` be the Witten Laplacian on the
smooth `k`-forms of a compact oriented Riemannian manifold without boundary. If `α` is a sum of
smooth eigenforms of `Δ_t` with eigenvalue at most `c`, then `⟪Δ_t α, α⟫ ≤ c ‖α‖²` in `L²`. -/
theorem inner_toL2Form_wittenLaplacian_le_of_mem_pointSpectralSubspace_Iic [CompactSpace M]
    (hkl : k + l = m) {c : ℝ} {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : α ∈ Module.End.pointSpectralSubspace (TauCeti.wittenLaplacian o f t hkl) (Iic c)) :
    ⟪toL2Form _ M k (ofCompactSpace _ M k (TauCeti.wittenLaplacian o f t hkl α)),
        toL2Form _ M k (ofCompactSpace _ M k α)⟫_ℝ ≤
      c * ‖toL2Form _ M k (ofCompactSpace _ M k α)‖ ^ 2 := by
  obtain ⟨s, b, lam, -, hb, -, -, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hmem : toL2Form _ M k (ofCompactSpace _ M k α) ∈
      (wittenLaplacian o f t hkl).pointSpectralSubspace (Iic c) := by
    rw [pointSpectralSubspace_wittenLaplacian_eq_map]
    exact Submodule.mem_map_of_mem hα
  have h := (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.re_inner_le_of_mem_pointSpectralSubspace_Iic_of_hilbertBasis b hb
      ⟨_, toL2Form_mem_domain_wittenLaplacian o f t hkl _⟩ hmem
  rw [wittenLaplacian_toL2Form] at h
  have hΔ : ofCompactSpace _ M k (TauCeti.wittenLaplacian o f t hkl α) =
      compactlySupportedForms.wittenLaplacian o f t hkl (ofCompactSpace _ M k α) :=
    Subtype.ext (by simp)
  rw [hΔ]
  exact h

/-- **Low eigenforms are test forms.** Let `Δ_t` be the Witten Laplacian on `L²Ωᵏ(M)` of a compact
oriented Riemannian manifold without boundary. There is a space `W` of smooth `k`-forms, of the
same dimension as the span of the eigenforms of `Δ_t` with eigenvalue at most `Λ`, on which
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
  refine ⟨Module.End.pointSpectralSubspace (TauCeti.wittenLaplacian o f t hkl) (Iic Λ),
    (finrank_pointSpectralSubspace_wittenLaplacian o f t hkl _).symm, fun α hα ↦ ?_⟩
  have h := inner_toL2Form_wittenLaplacian_le_of_mem_pointSpectralSubspace_Iic o f t hkl hα
  rw [← integralTopForm_inner_smul_riemannianVolumeForm_eq_inner_toL2Form o,
    ← integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq o] at h
  simpa only [coe_ofCompactSpace] using h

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
      hb hεΛ (hfin Λ)
      (finrank_le_finrank_pointSpectralSubspace_wittenLaplacian_Iic o f t hkl hW)
      (hV ▸ finrank_le_of_rank_le (hup V hVΛ))

/-- **Distance to the low-lying eigenforms.** Let `Δ_t` be the Witten Laplacian on `L²Ωᵏ(M)` of a
compact oriented Riemannian manifold without boundary, and suppose that it has no eigenvalue in
`(ε, Λ]`. Let `Π` be the orthogonal projection onto the span of the eigenforms with eigenvalue at
most `ε`. Then every `u` in the domain of `Δ_t` satisfies `Λ ‖u - Π u‖² ≤ ⟪Δ_t u, u⟫`. -/
theorem mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian [CompactSpace M] (hkl : k + l = m)
    {ε Λ : ℝ} (hgap : (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥)
    (u : (wittenLaplacian o f t hkl).domain) :
    Λ * ‖(u : L2Form 𝓘(ℝ, CoordinateSpace n) M k) -
        ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).starProjection u‖ ^ 2 ≤
      ⟪wittenLaplacian o f t hkl u, (u : L2Form 𝓘(ℝ, CoordinateSpace n) M k)⟫_ℝ := by
  obtain ⟨s, b, lam, -, hb, hlam, -, -⟩ := exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  exact (isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
    |>.mul_norm_sub_starProjection_sq_le_re_inner_of_hilbertBasis b hb hlam hgap u

/-- **Quasimodes are close to the low-lying eigenforms.** Let `Δ_t` be the Witten Laplacian on
`L²Ωᵏ(M)` of a compact oriented Riemannian manifold without boundary, with no eigenvalue in
`(ε, Λ]`, and let `Π` be the orthogonal projection onto the span of the eigenforms with eigenvalue
at most `ε`. If a smooth `k`-form `α` has `∫_M ⟨Δ_t α, α⟩ vol ≤ η ∫_M |α|² vol`, then its `L²` class
satisfies `Λ ‖α - Π α‖² ≤ η ‖α‖²`. -/
theorem mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian [CompactSpace M]
    (hkl : k + l = m) {ε Λ η : ℝ}
    (hgap : (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥)
    {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
          ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
      η * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x)) :
    Λ * ‖toL2Form _ M k (ofCompactSpace _ M k α) -
        ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).starProjection
          (toL2Form _ M k (ofCompactSpace _ M k α))‖ ^ 2 ≤
      η * ‖toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)‖ ^ 2 := by
  rw [integralTopForm_inner_wittenLaplacian_eq,
    integralTopForm_inner_self_smul_riemannianVolumeForm_eq_norm_toL2Form_sq] at hα
  exact (mul_norm_sub_starProjection_sq_le_inner_wittenLaplacian o f t hkl hgap
    ⟨_, toL2Form_mem_domain_wittenLaplacian o f t hkl _⟩).trans hα

/-- **The low-lying eigenforms from quasimodes.** Let `Δ_t` be the Witten Laplacian on `L²Ωᵏ(M)`
of a compact oriented Riemannian manifold without boundary, with no eigenvalue in `(ε, Λ]`, and
let `E` be the span of the eigenforms with eigenvalue at most `ε`. Let `W` be a space of smooth
`k`-forms with `∫_M ⟨Δ_t α, α⟩ vol ≤ η ∫_M |α|² vol` on `W` for some `η < Λ`, of the same
dimension as `E`. Then the orthogonal projection onto `E` maps the `L²` classes of the forms of
`W` bijectively onto `E`. -/
theorem bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian [CompactSpace M]
    (hkl : k + l = m) {ε Λ η : ℝ} (hηΛ : η < Λ)
    (hgap : (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε Λ) = ⊥)
    {W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k)}
    (hW : ∀ α ∈ W, integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k
          ((TauCeti.wittenLaplacian o f t hkl α).val x) (α.val x) • riemannianVolumeForm o x) ≤
      η * integralTopForm o (fun x ↦
        alternatingFormInner (TangentSpace 𝓘(ℝ, CoordinateSpace n) x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x))
    (hdim : finrank ℝ W = finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε))) :
    Function.Bijective fun α : W ↦
      ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).orthogonalProjectionOnto
        (toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)) := by
  set E := (wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)
  -- Work with the `L²` classes `W'` of the forms of `W`, a subspace of `L²Ωᵏ(M)`.
  set W' := W.map smoothFormToL2Form
  let e : W ≃ₗ[ℝ] W' := Submodule.equivMapOfInjective _ toL2Form_comp_ofCompactSpace_injective W
  let φ : W' →ₗ[ℝ] E := E.orthogonalProjectionOnto.toLinearMap ∘ₗ W'.subtype
  -- A class in `W'` with zero projection has `Λ ‖β‖² ≤ η ‖β‖²`, so it vanishes as `η < Λ`.
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun β hβ ↦ ?_
    obtain ⟨α, hα, hαβ⟩ := Submodule.mem_map.1 β.property
    have h := mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian o f t hkl hgap (hW α hα)
    have hβ' : E.orthogonalProjectionOnto (β : L2Form 𝓘(ℝ, CoordinateSpace n) M k) = 0 := by
      simpa [φ] using hβ
    rw [smoothFormToL2Form_apply] at hαβ
    rw [hαβ, E.starProjection_apply, hβ', Submodule.coe_zero, sub_zero] at h
    have h0 : ‖(β : L2Form 𝓘(ℝ, CoordinateSpace n) M k)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(β : L2Form 𝓘(ℝ, CoordinateSpace n) M k)‖]
    exact Subtype.ext (by simpa using h0)
  have hdim' : finrank ℝ W' = finrank ℝ E := e.finrank_eq.symm.trans hdim
  have : FiniteDimensional ℝ W' := Module.Finite.of_injective φ hφ
  have hbij : Function.Bijective φ :=
    ⟨hφ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').1 hφ⟩
  -- The map of the statement is `φ ∘ e` by definition.
  exact hbij.comp e.bijective

end Transfer

/-- **Witten's count of the low-lying eigenvalues of the Witten Laplacian.** Let `f` be a smooth
function with finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold
`M` of positive dimension `n`, modelled on `ℝⁿ`. Suppose that the metric is Euclidean near the
critical points: each critical point `x` has a Morse chart `φₓ` (`TauCeti.MorseChart`), in which
`f = f x + ∑ᵢ wᵢ yᵢ² / 2` with `wᵢ = ±1`, whose Euclidean chart
(`TauCeti.MorseBottChart.euclideanChart`) in the coordinates
`TauCeti.MorseBottChart.euclideanCoord` is a local Riemannian isometry, and the images of these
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
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord)))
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

/-- **Witten's low-lying eigenforms are spanned by projected quasimodes.** Let `f` be a smooth
function with finitely many critical points on a compact, oriented, Hausdorff Riemannian manifold
`M` of positive dimension `n`, modelled on `ℝⁿ`, with a metric that is Euclidean near the critical
points, as in
`TauCeti.L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot`.
Let `N` be the number of critical points of `f` of Morse index `k`, and let `Π` be the orthogonal
projection onto the span `E` of the eigenforms of `Δ_t` on `L²Ωᵏ(M)` with eigenvalue at most `ε`.
Then for every `ε > 0` and all large `t` there is an `N`-dimensional space `W` of smooth
`k`-forms such that every `α ∈ W` satisfies `t ‖α - Π α‖² ≤ ε ‖α‖²` in `L²`, and `Π` maps the
`L²` classes of the forms of `W` bijectively onto `E`. -/
theorem eventually_exists_bijective_orthogonalProjectionOnto_wittenLaplacian
    [CompactSpace M] [NeZero n] {l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, IsLocalRiemannianIsometry
      𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
      ((φ x).euclideanChart (φ x).euclideanCoord))
    (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
      (range ((φ y).euclideanChart (φ y).euclideanCoord)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∃ W : Submodule ℝ (SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k),
      finrank ℝ W =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (∀ α ∈ W, t * ‖toL2Form _ M k (ofCompactSpace _ M k α) -
            ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).starProjection
              (toL2Form _ M k (ofCompactSpace _ M k α))‖ ^ 2 ≤
          ε * ‖toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)‖ ^ 2) ∧
        Function.Bijective fun α : W ↦
          ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)).orthogonalProjectionOnto
            (toL2Form _ M k (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k α)) := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  filter_upwards [eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian o f
    hkl hfin φ hφ hdisj hε,
    eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f hkl hfin φ
      hφ hdisj hε, eventually_gt_atTop ε] with t hlow hspec hεt
  obtain ⟨⟨W, hWdim, hW⟩, -⟩ := hlow
  obtain ⟨hE, hgap⟩ := hspec
  -- The quasimode space of the count has the dimension of the low-lying eigenspace.
  exact ⟨W, hWdim, fun α hα ↦
    mul_norm_toL2Form_sub_starProjection_sq_le_wittenLaplacian o f t hkl hgap (hW α hα),
    bijective_orthogonalProjectionOnto_toL2Form_wittenLaplacian o f t hkl hεt hgap hW
      (hWdim.trans hE.symm)⟩

/-- **Witten's count of the low-lying eigenvalues for metrics Euclidean in normalized Morse
coordinates.** Let `f` be a smooth function with finitely many critical points on a compact,
oriented, Hausdorff Riemannian manifold `M` of positive dimension `n`, modelled on `ℝⁿ`. Suppose
that the metric is Euclidean in the normalized coordinates near the critical points: each critical
point `x` has a Morse chart `φₓ` (`TauCeti.MorseChart`) in whose normalized coordinates
`f = f x - |v⁻|² + |v⁺|²` and the metric is Euclidean
(`TauCeti.MorseChart.IsNormalizedEuclidean`), and the sources of these charts are pairwise
disjoint. Let `N` be the number of critical points of `f` of Morse index `k`
(`TauCeti.manifoldMorseIndex`). Then for every `ε > 0` and all large `t`, the Witten Laplacian
`Δ_t` on `L²Ωᵏ(M)` has exactly `N` eigenvalues at most `ε`, counted with multiplicity, and no
eigenvalue in `(ε, 2 t]`. The gap `2 t` reflects the Hessian eigenvalues `±2` of `f` in the
normalized coordinates. -/
theorem eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot_of_normalized
    [CompactSpace M] [NeZero n] {l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hkl : k + l = finrank ℝ (CoordinateSpace n))
    (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
    (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
    (hφ : ∀ x, (φ x).IsNormalizedEuclidean)
    (hdisj : Pairwise fun x y ↦ Disjoint (φ x).toChart.source (φ y).toChart.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      finrank ℝ ((wittenLaplacian o f t hkl).pointSpectralSubspace (Iic ε)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard ∧
        (wittenLaplacian o f t hkl).pointSpectralSubspace (Ioc ε (2 * t)) = ⊥ := by
  have : NeZero (finrank ℝ (CoordinateSpace n)) := ⟨by simpa using NeZero.ne n⟩
  filter_upwards [
    eventually_exists_finrank_eq_ncard_and_forall_rank_le_ncard_wittenLaplacian_of_normalized o f
      hkl hfin φ hφ hdisj hε, eventually_ge_atTop ε] with t ⟨hlow, hup⟩ hεt
  exact finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot o f t hkl
    (by linarith) hlow hup

end L2Form

end TauCeti
