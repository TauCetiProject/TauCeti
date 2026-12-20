/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Count
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Hodge
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.MinMax

/-!
# Witten's small complex and the strong Morse inequalities

Let `M` be a compact oriented Riemannian manifold without boundary, `f` a smooth function on `M`,
`t` a real parameter and `Δ_t = d_t^* d_t + d_t d_t^*` the Witten Laplacian
(`TauCeti.wittenLaplacian`). For a set `Ω` of reals, the smooth eigenforms of `Δ_t` with
eigenvalues in `Ω` span its point-spectral subspace selected by `Ω`
(`Module.End.pointSpectralSubspace`). Since `Δ_t` commutes with `d_t` and with `d_t^*`
(`TauCeti.wittenLaplacian_wittenExtDerivₗ`, `TauCeti.wittenLaplacian_wittenCodifferential`), the
Witten differential maps these subspaces into each other
(`TauCeti.wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian`): they form a subcomplex of the
Witten complex, the *spectral subcomplex* selected by `Ω`. For `Ω = (-∞, ε]` and large `t` it is
Witten's *small complex*, the complex that Helffer and Sjöstrand compare with the Morse cochain
complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`. That comparison is not part
of this file.

**Cohomology.** For `0 ∈ Ω` the spectral subcomplex computes de Rham cohomology, for every `t`.
Its cocycles (`TauCeti.wittenSpectralCocycles`) map to de Rham cohomology by `α ↦ [e^{t f} α]`
(`TauCeti.wittenSpectralCocycles.toDeRhamCohomology`). This map is onto, since the Witten-harmonic
forms, which represent every class (`TauCeti.wittenHarmonicForms.toDeRhamCohomology_bijective`), are
the eigenforms with eigenvalue `0`
(`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_surjective`). In positive degree its kernel
consists of the `d_t` of the spectral subspace in one degree less
(`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff`), and in degree `0` it is injective
(`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_injective_zero`). The point is that the part of
the subcomplex away from the eigenvalue `0` is acyclic
(`TauCeti.exists_mem_pointSpectralSubspace_wittenExtDerivₗ_eq_of_notMem`): an eigenform `v` with
eigenvalue `μ ≠ 0` is `v = d_t (μ⁻¹ d_t^* v) + d_t^* (μ⁻¹ d_t v)`, both terms again in the
subcomplex, and a `d_t`-closed form in the image of `d_t^*` vanishes. So a cocycle is a
Witten-harmonic form plus a coboundary
(`TauCeti.exists_mem_wittenHarmonicForms_add_wittenExtDerivₗ_eq`).

**Dimension.** The smooth spectral subspaces are the spectral subspaces of the self-adjoint Witten
Laplacian on `L²` forms, read through the `L²` classes of smooth forms
(`TauCeti.L2Form.pointSpectralSubspace_wittenLaplacian_eq_map`), since `L²` eigenforms are smooth.
Hence they are finite-dimensional when `Ω` is bounded above
(`TauCeti.finiteDimensional_pointSpectralSubspace_wittenLaplacian`), and when the metric is
Euclidean near the critical points, the small complex in degree `k` has, for large `t`, dimension
the number `c_k` of critical points of `f` of Morse index `k`
(`TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`), by Witten's count of
the low-lying eigenvalues on `L²` forms.

**Strong Morse inequalities.** Writing `b_k` for the dimension of the `k`-th de Rham cohomology and
`q_k` for the rank of `d_t` on the small complex in degree `k`, rank–nullity and the description of
the cohomology give `c_k = b_k + q_k + q_{k-1}`. The alternating sums
`c_N - c_{N-1} + ⋯ ± c₀` and `b_N - b_{N-1} + ⋯ ± b₀` therefore differ by `q_N ≥ 0`, which are
Witten's strong Morse inequalities
(`TauCeti.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`). The weak inequalities `b_k ≤ c_k`
are `TauCeti.finrank_deRhamCohomology_le_ncard_criticalPoints`. The strong inequalities for
singular homology, proved by attaching handles along the sublevel sets of a Morse function, are
`TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_le`; here they come out of the
spectral analysis of `Δ_t`, through the same small complex that `I_t` compares with the Morse
complex.

The same subcomplex for a Hilbert complex on `L²` forms is
`TauCeti.Analysis.InnerProductSpace.LinearPMap.HilbertComplex.SpectralSubcomplex`; working with
smooth eigenforms avoids comparing the weak and strong closed extensions of `d_t`.

## Main definitions

* `TauCeti.wittenSpectralCocycles`: the `d_t`-closed forms of the spectral subcomplex selected by
  `Ω`.
* `TauCeti.wittenSpectralCocycles.toDeRhamCohomology`: the map `α ↦ [e^{t f} α]` from them to de
  Rham cohomology.

## Main results

* `TauCeti.wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian`,
  `TauCeti.wittenCodifferential_mem_pointSpectralSubspace_wittenLaplacian`: `d_t` and `d_t^*`
  preserve the spectral subspaces of `Δ_t`.
* `TauCeti.exists_mem_pointSpectralSubspace_wittenExtDerivₗ_eq_of_notMem`: away from the eigenvalue
  `0` the spectral subcomplex is acyclic.
* `TauCeti.wittenSpectralCocycles.toDeRhamCohomology_surjective`,
  `TauCeti.wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff`,
  `TauCeti.wittenSpectralCocycles.toDeRhamCohomology_injective_zero`: for `0 ∈ Ω`, the spectral
  subcomplex computes de Rham cohomology.
* `TauCeti.L2Form.pointSpectralSubspace_wittenLaplacian_eq_map`: the `L²` spectral subspaces are the
  classes of the smooth ones.
* `TauCeti.finiteDimensional_pointSpectralSubspace_wittenLaplacian`: spectral subspaces below a
  level are finite-dimensional.
* `TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`: for large `t` the small
  complex has dimension `c_k` in degree `k`.
* `TauCeti.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`: Witten's strong Morse
  inequalities.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2
  (the small complex and the strong Morse inequalities).
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV : étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the spectral subcomplex
  and its comparison with the Morse complex).
* H. L. Cycon, R. G. Froese, W. Kirsch and B. Simon, *Schrödinger Operators*, Springer, 1987,
  Chapter 11 (Witten's proof of the Morse inequalities).
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The spectral subcomplexes of the Witten Laplacian -/

section Smooth

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ} (o : Manifold.Orientation I M (Fin m)) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) {Ω : Set ℝ}

/-- **The Witten differential preserves the spectral subspaces of the Witten Laplacian**: if `α` is
a sum of eigenforms of `Δ_t` with eigenvalues in `Ω`, so is `d_t α`. -/
theorem wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω) :
    wittenExtDerivₗ f t k α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω :=
  Module.End.map_pointSpectralSubspace_le_of_comp_eq (wittenExtDerivₗ f t k)
    (LinearMap.ext (wittenLaplacian_wittenExtDerivₗ o f t hkl hkl')) Ω ⟨α, hα, rfl⟩

/-- **The Witten codifferential preserves the spectral subspaces of the Witten Laplacian**: if `β`
is a sum of eigenforms of `Δ_t` with eigenvalues in `Ω`, so is `d_t^* β`. -/
theorem wittenCodifferential_mem_pointSpectralSubspace_wittenLaplacian (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) {β : SmoothForm I M ℝ (k + 1)}
    (hβ : β ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω) :
    wittenCodifferential o f t hkl β ∈
      Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω :=
  Module.End.map_pointSpectralSubspace_le_of_comp_eq (wittenCodifferential o f t hkl)
    (LinearMap.ext (wittenLaplacian_wittenCodifferential o f t hkl hkl')) Ω ⟨β, hβ, rfl⟩

/-- The Witten-harmonic forms, the eigenforms of `Δ_t` with eigenvalue `0`, lie in every spectral
subspace of `Δ_t` selected by a set containing `0`. -/
theorem wittenHarmonicForms_le_pointSpectralSubspace_wittenLaplacian (hkl : k + l = m)
    (hΩ : 0 ∈ Ω) :
    wittenHarmonicForms o f t hkl ≤
      Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω := by
  intro α hα
  refine Module.End.eigenspace_le_pointSpectralSubspace hΩ ?_
  simpa [Module.End.eigenspace_zero] using hα

/-- The **cocycles of the spectral subcomplex** of the Witten Laplacian selected by `Ω`: the
`d_t`-closed forms that are sums of eigenforms of `Δ_t` with eigenvalues in `Ω`. -/
def wittenSpectralCocycles (hkl : k + l = m) (Ω : Set ℝ) : Submodule ℝ (SmoothForm I M ℝ k) :=
  Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω ⊓
    LinearMap.ker (wittenExtDerivₗ f t k)

/-- A form is a cocycle of the spectral subcomplex selected by `Ω` exactly when it lies in the
spectral subspace selected by `Ω` and is annihilated by `d_t`. -/
@[simp]
theorem mem_wittenSpectralCocycles (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    α ∈ wittenSpectralCocycles o f t hkl Ω ↔
      α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω ∧
        wittenExtDerivₗ f t k α = 0 :=
  Iff.rfl

/-- The cocycles of the spectral subcomplex lie in its spectral subspace. -/
theorem wittenSpectralCocycles_le_pointSpectralSubspace (hkl : k + l = m) :
    wittenSpectralCocycles o f t hkl Ω ≤
      Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω :=
  fun α hα ↦ ((mem_wittenSpectralCocycles o f t hkl α).1 hα).1

/-- The de Rham class of `e^{t f} α` for a cocycle `α` of the spectral subcomplex of the Witten
Laplacian. For `0 ∈ Ω` on a closed manifold it is onto
(`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_surjective`), and its kernel consists of the
`d_t` of the spectral subspace in one degree less
(`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff`). -/
def wittenSpectralCocycles.toDeRhamCohomology (hkl : k + l = m) (Ω : Set ℝ) :
    wittenSpectralCocycles o f t hkl Ω →ₗ[ℝ] deRhamCohomology I M k :=
  deRhamCohomology.mk I k ∘ₗ (expSMulEquiv k f t).toLinearMap.restrict
    fun α hα ↦ (expSMulEquiv_mem_closedForms_iff f t α).2
      ((mem_wittenSpectralCocycles o f t hkl α).1 hα).2

/-- A cocycle `α` of the spectral subcomplex is sent to the de Rham class of `e^{t f} α`. -/
@[simp]
theorem wittenSpectralCocycles.toDeRhamCohomology_apply (hkl : k + l = m)
    (α : wittenSpectralCocycles o f t hkl Ω) :
    wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω α =
      deRhamCohomology.mk I k ⟨expSMulEquiv k f t α,
        (expSMulEquiv_mem_closedForms_iff f t _).2
          ((mem_wittenSpectralCocycles o f t hkl α.val).1 α.property).2⟩ :=
  (rfl)

/-- The Witten Laplacian in degree `k` does not depend on the proof that `k + l = m`, nor on how
`l` is written. -/
private theorem wittenLaplacian_congr {l₁ l₂ : ℕ} (h₁ : k + l₁ = m) (h₂ : k + l₂ = m) :
    wittenLaplacian o f t h₁ = wittenLaplacian o f t h₂ := by
  obtain rfl : l₁ = l₂ := by omega
  rfl

/-- **Rank–nullity for the spectral subcomplex.** The dimension of a finite-dimensional spectral
subspace of `Δ_t` is that of its `d_t`-closed part plus that of its image under `d_t`. -/
private theorem finrank_pointSpectralSubspace_eq_add (hkl : k + l = m)
    [FiniteDimensional ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)] :
    finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω) =
      finrank ℝ (wittenSpectralCocycles o f t hkl Ω) +
        finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω).map
          (wittenExtDerivₗ f t k)) := by
  set S := Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω
  -- Typeclass search for the additive group of a submodule of smooth forms is slow.
  let : AddCommGroup S := Submodule.addCommGroup S
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ)
    ((wittenExtDerivₗ f t k).domRestrict S)
  have hker : LinearMap.ker ((wittenExtDerivₗ f t k).domRestrict S) =
      (wittenSpectralCocycles o f t hkl Ω).comap S.subtype := by
    ext x
    rw [LinearMap.ker_domRestrict, Submodule.mem_comap, Submodule.mem_comap,
      mem_wittenSpectralCocycles, LinearMap.mem_ker]
    exact ⟨fun h ↦ ⟨x.property, h⟩, And.right⟩
  rw [LinearMap.range_domRestrict, hker, (Submodule.comapSubtypeEquivOfLe
    (wittenSpectralCocycles_le_pointSpectralSubspace o f t hkl)).finrank_eq] at h
  omega

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **The spectral subcomplex is acyclic away from `0`.** On a closed manifold, let `0 ∉ Ω`. A
`d_t`-closed `(k + 1)`-form `α` that is a sum of eigenforms of `Δ_t` with eigenvalues in `Ω` is
`d_t β` for a `k`-form `β` that is a sum of such eigenforms: for an eigenform `v` with eigenvalue
`μ ≠ 0`, `v = d_t (μ⁻¹ d_t^* v) + d_t^* (μ⁻¹ d_t v)`, and a `d_t`-closed form in the image of
`d_t^*` vanishes. -/
theorem exists_mem_pointSpectralSubspace_wittenExtDerivₗ_eq_of_notMem (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (hΩ : 0 ∉ Ω) {α : SmoothForm I M ℝ (k + 1)}
    (hα : α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)
    (hdα : wittenExtDerivₗ f t (k + 1) α = 0) :
    ∃ β ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω,
      wittenExtDerivₗ f t k β = α := by
  rcases l with _ | l
  · -- In the top degree `Δ_t v = d_t d_t^* v`, so each eigenform is `d_t` of `μ⁻¹ d_t^* v`.
    have hle : Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω ≤
        (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω).map
          (wittenExtDerivₗ f t k) := by
      refine Module.End.pointSpectralSubspace_le_iff.2 fun μ hμ v hv ↦ ?_
      have hμ0 : μ ≠ 0 := ne_of_mem_of_not_mem hμ hΩ
      have hv' : wittenLaplacian o f t hkl v = μ • v := by
        simpa using Module.End.mem_eigenspace_iff.1 hv
      refine ⟨μ⁻¹ • wittenCodifferential o f t hkl v, Submodule.smul_mem _ _
        (wittenCodifferential_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl'
          (Module.End.eigenspace_le_pointSpectralSubspace hμ hv)), ?_⟩
      rw [map_smul, ← wittenLaplacian_add_one_zero o f t hkl, hv', smul_smul,
        inv_mul_cancel₀ hμ0, one_smul]
    obtain ⟨β, hβ, rfl⟩ := hle hα
    exact ⟨β, hβ, rfl⟩
  -- In between, `v = d_t (μ⁻¹ d_t^* v) + d_t^* (μ⁻¹ d_t v)`.
  have hkl'' : k + 1 + 1 + l = m := by omega
  have hle : Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω ≤
      (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω).map
          (wittenExtDerivₗ f t k) ⊔
        (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl'') Ω).map
          (wittenCodifferential o f t hkl'') := by
    refine Module.End.pointSpectralSubspace_le_iff.2 fun μ hμ v hv ↦ ?_
    have hμ0 : μ ≠ 0 := ne_of_mem_of_not_mem hμ hΩ
    have hv' : wittenLaplacian o f t hkl v = μ • v := by
      simpa using Module.End.mem_eigenspace_iff.1 hv
    have hvS := Module.End.eigenspace_le_pointSpectralSubspace hμ hv
    have hsum := wittenLaplacian_add_one_add_one o f t hkl hkl'' v
    rw [hv'] at hsum
    have hdecomp : v = wittenExtDerivₗ f t k (μ⁻¹ • wittenCodifferential o f t hkl v) +
        wittenCodifferential o f t hkl'' (μ⁻¹ • wittenExtDerivₗ f t (k + 1) v) := by
      rw [map_smul, map_smul, ← smul_add, add_comm (wittenExtDerivₗ f t k _), ← hsum, smul_smul,
        inv_mul_cancel₀ hμ0, one_smul]
    rw [hdecomp]
    exact Submodule.add_mem_sup ⟨_, Submodule.smul_mem _ _
        (wittenCodifferential_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl' hvS), rfl⟩
      ⟨_, Submodule.smul_mem _ _
        (wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian o f t hkl'' hkl hvS), rfl⟩
  obtain ⟨_, ⟨β, hβ, rfl⟩, _, ⟨γ, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hle hα)
  -- `d_t (d_t^* γ) = d_t α = 0`, so `d_t^* γ = 0`.
  have hdd := LinearMap.congr_fun (wittenExtDerivₗ_comp_wittenExtDerivₗ f t k) β
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hdd
  have hγ : wittenExtDerivₗ f t (k + 1) (wittenCodifferential o f t hkl'' γ) = 0 := by
    rwa [map_add, hdd, zero_add] at hdα
  rw [wittenCodifferential_eq_zero_of_wittenExtDerivₗ_wittenCodifferential_eq_zero o f t hkl'' hγ,
    add_zero]
  exact ⟨β, hβ, rfl⟩

/-- **Cocycles of the spectral subcomplex.** On a closed manifold, let `0 ∈ Ω`. A `d_t`-closed
`(k + 1)`-form `α` that is a sum of eigenforms of `Δ_t` with eigenvalues in `Ω` is `h + d_t β` for
a Witten-harmonic form `h` and a `k`-form `β` that is a sum of such eigenforms. -/
theorem exists_mem_wittenHarmonicForms_add_wittenExtDerivₗ_eq (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (hΩ : 0 ∈ Ω) {α : SmoothForm I M ℝ (k + 1)}
    (hα : α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)
    (hdα : wittenExtDerivₗ f t (k + 1) α = 0) :
    ∃ h ∈ wittenHarmonicForms o f t hkl,
      ∃ β ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω,
        h + wittenExtDerivₗ f t k β = α := by
  -- Split off the eigenvalue `0`, whose eigenforms are the Witten-harmonic forms.
  rw [← insert_sdiff_self_of_mem hΩ, insert_eq, Module.End.pointSpectralSubspace_union,
    Module.End.pointSpectralSubspace_singleton] at hα
  obtain ⟨h, hh, α', hα', rfl⟩ := Submodule.mem_sup.1 hα
  have hh' : h ∈ wittenHarmonicForms o f t hkl := by
    simpa [Module.End.eigenspace_zero] using hh
  rw [map_add, wittenExtDerivₗ_eq_zero_of_mem_wittenHarmonicForms o f t hkl hh', zero_add] at hdα
  obtain ⟨β, hβ, rfl⟩ :=
    exists_mem_pointSpectralSubspace_wittenExtDerivₗ_eq_of_notMem o f t hkl hkl' (by simp) hα' hdα
  exact ⟨h, hh', β, Module.End.pointSpectralSubspace_mono sdiff_subset hβ, rfl⟩

/-- **The kernel of the map to de Rham cohomology.** On a closed manifold, let `0 ∈ Ω`. A cocycle
`α` of degree `k + 1` of the spectral subcomplex selected by `Ω` has `e^{t f} α` exact exactly when
`α = d_t β` for a `k`-form `β` of the spectral subcomplex. -/
theorem wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (hΩ : 0 ∈ Ω) (α : wittenSpectralCocycles o f t hkl Ω) :
    wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω α = 0 ↔
      ∃ β ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω,
        wittenExtDerivₗ f t k β = α := by
  rw [wittenSpectralCocycles.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_zero_iff]
  refine ⟨fun hex ↦ ?_, fun ⟨β, _, hβ⟩ ↦
    (exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f t _).1 ⟨β, hβ⟩⟩
  obtain ⟨h, hh, β, hβ, hα⟩ :=
    exists_mem_wittenHarmonicForms_add_wittenExtDerivₗ_eq o f t hkl hkl' hΩ
      ((mem_wittenSpectralCocycles o f t hkl α.val).1 α.property).1
      ((mem_wittenSpectralCocycles o f t hkl α.val).1 α.property).2
  refine ⟨β, hβ, ?_⟩
  -- `e^{t f} h = e^{t f} α - e^{t f} d_t β` is exact, so the Witten-harmonic form `h` vanishes.
  have hsub : expSMulEquiv (k + 1) f t h =
      expSMulEquiv (k + 1) f t α - expSMulEquiv (k + 1) f t (wittenExtDerivₗ f t k β) := by
    rw [← hα, map_add, add_sub_cancel_right]
  have hexh : expSMulEquiv (k + 1) f t h ∈ exactForms I M (k + 1) := hsub ▸ sub_mem hex
    ((exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f t _).1 ⟨β, rfl⟩)
  have hhex : wittenHarmonicForms.toDeRhamCohomology o f t hkl ⟨h, hh⟩ = 0 := by
    rw [wittenHarmonicForms.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_zero_iff]
    exact hexh
  have h0 := (map_eq_zero_iff _ (wittenHarmonicForms.toDeRhamCohomology_injective o f t hkl)).1 hhex
  rw [← hα, show h = 0 from congrArg Subtype.val h0, zero_add]

/-- **The map to de Rham cohomology is injective in degree `0`.** On a closed manifold, a function
`g` with `d_t g = 0` is Witten-harmonic, so the de Rham class of `e^{t f} g` determines `g`. -/
theorem wittenSpectralCocycles.toDeRhamCohomology_injective_zero (hl : 0 + l = m) :
    Function.Injective (wittenSpectralCocycles.toDeRhamCohomology o f t hl Ω) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ ?_
  have hgh : g.val ∈ wittenHarmonicForms o f t hl :=
    (mem_wittenHarmonicForms_zero_iff o f t hl g.val).2 g.property.2
  have hg' : wittenHarmonicForms.toDeRhamCohomology o f t hl ⟨g.val, hgh⟩ = 0 := by
    rw [wittenHarmonicForms.toDeRhamCohomology_apply]
    rwa [wittenSpectralCocycles.toDeRhamCohomology_apply] at hg
  have h := (map_eq_zero_iff _ (wittenHarmonicForms.toDeRhamCohomology_injective o f t hl)).1 hg'
  ext1
  simpa using congrArg Subtype.val h

end Smooth

/-! ### The spectral subcomplex on a closed manifold -/

section Closed

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] {m k l : ℕ}
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (t : ℝ) {Ω : Set ℝ}

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceWittenSmallComplex :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

omit [T2Space M] in
/-- Taking `L²` classes of smooth forms on a closed manifold is injective. -/
private theorem injective_toL2Form_comp_ofCompactSpace [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] :
    Function.Injective (compactlySupportedForms.toL2Form 𝓘(ℝ, CoordinateSpace n) M k ∘ₗ
      (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k).toLinearMap) :=
  compactlySupportedForms.toL2Form_injective.comp
    (compactlySupportedForms.ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M k).injective

open compactlySupportedForms in
/-- **The spectral subspaces of the Witten Laplacian on `L²` forms are smooth.** On a compact
oriented Riemannian manifold without boundary, the span of the eigenforms of the self-adjoint
Witten Laplacian on `L²Ωᵏ(M)` with eigenvalues in `Ω` consists of the `L²` classes of the sums of
smooth eigenforms of `Δ_t` with eigenvalues in `Ω`. -/
theorem L2Form.pointSpectralSubspace_wittenLaplacian_eq_map [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hkl : k + l = m) (Ω : Set ℝ) :
    (L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace Ω =
      (Module.End.pointSpectralSubspace (TauCeti.wittenLaplacian o f t hkl) Ω).map
        (toL2Form _ M k ∘ₗ (ofCompactSpace _ M k).toLinearMap) := by
  refine le_antisymm (LinearPMap.pointSpectralSubspace_le_iff.2 fun μ hμ u hu ↦ ?_) ?_
  · -- An `L²` eigenform is the class of a smooth eigenform.
    have hud := LinearPMap.mem_domain_of_mem_graph hu
    obtain ⟨α, hα, hΔα⟩ := L2Form.exists_toL2Form_eq_of_wittenLaplacian_eq_smul o f t hkl
      (u := ⟨u, hud⟩) (μ := μ) (by simpa using ((LinearPMap.image_iff hud).2 hu).symm)
    exact ⟨α, Module.End.eigenspace_le_pointSpectralSubspace hμ (by simpa using hΔα), hα⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Module.End.pointSpectralSubspace_le_iff.2 fun μ hμ α hα ↦ ?_
  -- The class of a smooth eigenform is an `L²` eigenform.
  have hΔα : TauCeti.wittenLaplacian o f t hkl α = μ • α := by
    simpa using Module.End.mem_eigenspace_iff.1 hα
  have heq : compactlySupportedForms.wittenLaplacian o f t hkl (ofCompactSpace _ M k α) =
      μ • ofCompactSpace _ M k α :=
    Subtype.ext (by simp [hΔα])
  have h := L2Form.toL2Form_mem_graph_wittenLaplacian o f t hkl (ofCompactSpace _ M k α)
  rw [heq, map_smul] at h
  exact LinearPMap.mem_pointSpectralSubspace_of_mem_graph hμ (by simpa using h)

/-- On a compact oriented Riemannian manifold without boundary, the span of the eigenforms of the
Witten Laplacian on `L²Ωᵏ(M)` with eigenvalues in `Ω` has the dimension of the span of the smooth
eigenforms of `Δ_t` with eigenvalues in `Ω`. -/
theorem L2Form.finrank_pointSpectralSubspace_wittenLaplacian [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (hkl : k + l = m) (Ω : Set ℝ) :
    finrank ℝ ((L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace Ω) =
      finrank ℝ (Module.End.pointSpectralSubspace (TauCeti.wittenLaplacian o f t hkl) Ω) := by
  rw [L2Form.pointSpectralSubspace_wittenLaplacian_eq_map]
  exact (LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ injective_toL2Form_comp_ofCompactSpace _)).symm

/-- **The spectral subspaces of the Witten Laplacian below a level are finite-dimensional.** On a
compact oriented Riemannian manifold without boundary, the smooth eigenforms of `Δ_t` with
eigenvalues in a set `Ω` bounded above span a finite-dimensional space. -/
theorem finiteDimensional_pointSpectralSubspace_wittenLaplacian (hkl : k + l = m)
    (hΩ : BddAbove Ω) :
    FiniteDimensional ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω) := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  obtain ⟨C, hC⟩ := hΩ
  obtain ⟨s, b, lam, -, hb, -, hfin, -⟩ :=
    L2Form.exists_hilbertBasis_wittenLaplacian_eq_smul o f t hkl
  have hfinΩ : {i | lam i ∈ Ω}.Finite := (hfin C).subset fun i hi ↦ hC hi
  have hL2 : FiniteDimensional ℝ ((L2Form.wittenLaplacian o f t hkl).pointSpectralSubspace Ω) := by
    rw [(L2Form.isSelfAdjoint_wittenLaplacian o f t hkl).isFormalAdjoint
      |>.pointSpectralSubspace_eq_span_image_of_hilbertBasis b hb hfinΩ]
    exact FiniteDimensional.span_of_finite ℝ (hfinΩ.image b)
  rw [L2Form.pointSpectralSubspace_wittenLaplacian_eq_map] at hL2
  exact Module.Finite.equiv
    (Submodule.equivMapOfInjective _ injective_toL2Form_comp_ofCompactSpace _).symm

/-- **The cohomology of the spectral subcomplex is onto de Rham cohomology.** On a compact oriented
Riemannian manifold without boundary, let `0 ∈ Ω`. Every de Rham class is the class of `e^{t f} α`
for a `d_t`-closed form `α` that is a sum of eigenforms of `Δ_t` with eigenvalues in `Ω`: a
Witten-harmonic representative will do. -/
theorem wittenSpectralCocycles.toDeRhamCohomology_surjective (hkl : k + l = m) (hΩ : 0 ∈ Ω) :
    Function.Surjective (wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω) := by
  intro c
  obtain ⟨⟨h, hh⟩, rfl⟩ := (wittenHarmonicForms.toDeRhamCohomology_bijective o f t hkl).2 c
  refine ⟨⟨h, (mem_wittenSpectralCocycles o f t hkl h).2
    ⟨wittenHarmonicForms_le_pointSpectralSubspace_wittenLaplacian o f t hkl hΩ hh,
      wittenExtDerivₗ_eq_zero_of_mem_wittenHarmonicForms o f t hkl hh⟩⟩, ?_⟩
  rw [wittenSpectralCocycles.toDeRhamCohomology_apply,
    wittenHarmonicForms.toDeRhamCohomology_apply]

/-- The `d_t`-closed part of a finite-dimensional spectral subspace of `Δ_t` selected by a set
containing `0` has the dimension of de Rham cohomology plus that of its `d_t`-exact part. -/
private theorem finrank_wittenSpectralCocycles_eq_add (hkl : k + l = m) (hΩ : 0 ∈ Ω)
    [FiniteDimensional ℝ (wittenSpectralCocycles o f t hkl Ω)] :
    finrank ℝ (wittenSpectralCocycles o f t hkl Ω) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M k) +
        finrank ℝ (LinearMap.ker (wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω)) := by
  -- Typeclass search for the additive group of a submodule of smooth forms is slow.
  let : AddCommGroup (wittenSpectralCocycles o f t hkl Ω) := Submodule.addCommGroup _
  rw [← LinearMap.finrank_range_add_finrank_ker (K := ℝ)
      (wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω),
    LinearMap.range_eq_top.2 (wittenSpectralCocycles.toDeRhamCohomology_surjective o f t hkl hΩ),
    finrank_top]

/-- **The Euler data of the spectral subcomplex in degree `0`.** If the spectral subspace of
`Δ_t` on functions selected by a set containing `0` is finite-dimensional, its dimension is
`b₀ + q₀`, with `b₀` the dimension of de Rham cohomology and `q₀` that of its image under `d_t`. -/
private theorem finrank_pointSpectralSubspace_zero_eq (hl : 0 + l = m) (hΩ : 0 ∈ Ω)
    [FiniteDimensional ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hl) Ω)] :
    finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hl) Ω) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M 0) +
        finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t hl) Ω).map
          (wittenExtDerivₗ f t 0)) := by
  have : FiniteDimensional ℝ (wittenSpectralCocycles o f t hl Ω) :=
    Submodule.finiteDimensional_of_le (wittenSpectralCocycles_le_pointSpectralSubspace o f t hl)
  rw [finrank_pointSpectralSubspace_eq_add o f t hl,
    finrank_wittenSpectralCocycles_eq_add o f t hl hΩ, LinearMap.ker_eq_bot_of_injective
      (wittenSpectralCocycles.toDeRhamCohomology_injective_zero o f t hl), finrank_bot, add_zero]

/-- **The Euler data of the spectral subcomplex in positive degree.** If the spectral subspace of
`Δ_t` on `(k + 1)`-forms selected by a set containing `0` is finite-dimensional, its dimension is
`b_{k+1} + q_k + q_{k+1}`, with `b_{k+1}` the dimension of de Rham cohomology and `q_j` that of the
image under `d_t` of the spectral subspace in degree `j`. -/
private theorem finrank_pointSpectralSubspace_succ_eq (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (hΩ : 0 ∈ Ω)
    [FiniteDimensional ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)] :
    finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω) =
      finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M (k + 1)) +
        finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω).map
          (wittenExtDerivₗ f t k)) +
        finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω).map
          (wittenExtDerivₗ f t (k + 1))) := by
  have : FiniteDimensional ℝ (wittenSpectralCocycles o f t hkl Ω) :=
    Submodule.finiteDimensional_of_le (wittenSpectralCocycles_le_pointSpectralSubspace o f t hkl)
  set B := (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω).map
    (wittenExtDerivₗ f t k)
  -- The kernel of the map to de Rham cohomology is the `d_t`-exact part `B`.
  have hB : B ≤ wittenSpectralCocycles o f t hkl Ω := by
    rintro _ ⟨β, hβ, rfl⟩
    exact (mem_wittenSpectralCocycles o f t hkl _).2
      ⟨wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl' hβ, by
        have h := LinearMap.congr_fun (wittenExtDerivₗ_comp_wittenExtDerivₗ f t k) β
        rwa [LinearMap.comp_apply, LinearMap.zero_apply] at h⟩
  have hker : LinearMap.ker (wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω) =
      B.comap (wittenSpectralCocycles o f t hkl Ω).subtype := by
    ext α
    rw [LinearMap.mem_ker,
      wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff o f t hkl hkl' hΩ]
    rfl
  rw [finrank_pointSpectralSubspace_eq_add o f t hkl,
    finrank_wittenSpectralCocycles_eq_add o f t hkl hΩ, hker,
    (Submodule.comapSubtypeEquivOfLe hB).finrank_eq]

end Closed

/-! ### Witten's strong Morse inequalities -/

section MorseInequalities

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [T2Space M] [CompactSpace M] [NeZero n]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (finrank ℝ (CoordinateSpace n))))
  (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hfin : (criticalPoints 𝓘(ℝ, CoordinateSpace n) f).Finite)
  (φ : ∀ x : criticalPoints 𝓘(ℝ, CoordinateSpace n) f, MorseChart (CoordinateSpace n) f x)
  (hφ : ∀ x, IsLocalRiemannianIsometry
    𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ (CoordinateSpace n)))) 𝓘(ℝ, CoordinateSpace n)
    (φ x).euclideanChart)
  (hdisj : Pairwise fun x y ↦ Disjoint (range (φ x).euclideanChart) (range (φ y).euclideanChart))

include hfin hφ hdisj

/-- **Witten's count of the small complex.** Let `f` be a smooth function with finitely many
critical points on a compact, oriented, Hausdorff Riemannian manifold `M` of positive dimension,
modelled on `ℝⁿ`, and suppose that the metric is Euclidean near the critical points, in Morse
charts with disjoint images. Then for every `ε > 0` and all large `t`, the smooth eigenforms of the
Witten Laplacian `Δ_t` on `k`-forms with eigenvalue at most `ε` span a space whose dimension is the
number of critical points of `f` of Morse index `k`. -/
theorem eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq {k l : ℕ}
    (hkl : k + l = finrank ℝ (CoordinateSpace n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) (Iic ε)) =
        {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = k}.ncard := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  filter_upwards
    [L2Form.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq_and_Ioc_eq_bot
      o f hkl hfin φ hφ hdisj hε] with t ht
  rw [← L2Form.finrank_pointSpectralSubspace_wittenLaplacian, ht.1]

include o in
/-- **Witten's strong Morse inequalities.** Let `f` be a smooth function with finitely many
critical points on a compact, oriented, Hausdorff Riemannian manifold `M` of positive dimension
`n`, modelled on `ℝⁿ`, and suppose that the metric is Euclidean near the critical points, in Morse
charts with disjoint images. Write `bᵢ` for the dimension of the `i`-th de Rham cohomology of `M`
and `cᵢ` for the number of critical points of `f` of Morse index `i`. Then for every `N ≤ n`,
`b_N - b_{N-1} + ⋯ ± b₀ ≤ c_N - c_{N-1} + ⋯ ± c₀`.

For large `t` the small complex of the Witten Laplacian, its eigenforms with eigenvalue at most
`1` with the differential `d_t`, has dimension `cᵢ` in degree `i`
(`TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`) and cohomology of
dimension `bᵢ` (`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_surjective`,
`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff`), so `cᵢ = bᵢ + qᵢ + qᵢ₋₁` with
`qᵢ` the rank of `d_t` in degree `i`, and the alternating sums differ by `q_N ≥ 0`. -/
theorem sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le {N : ℕ}
    (hN : N ≤ finrank ℝ (CoordinateSpace n)) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) *
        finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M i) ≤
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - i) *
        {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
          manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard := by
  -- Choose `t` so large that the small complex has dimension `cᵢ` in every degree `i ≤ N`.
  have hev : ∀ i ∈ Finset.range (N + 1), ∀ᶠ t in atTop,
      ∀ h : i + (finrank ℝ (CoordinateSpace n) - i) = finrank ℝ (CoordinateSpace n),
        finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t h) (Iic 1)) =
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard := fun i hi ↦
    (eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq o f hfin φ hφ hdisj
      (show i + (finrank ℝ (CoordinateSpace n) - i) = finrank ℝ (CoordinateSpace n) by
        rw [Finset.mem_range] at hi; omega) one_pos).mono fun _ ht _ ↦ ht
  obtain ⟨t, ht⟩ := ((Filter.eventually_all_finset (Finset.range (N + 1))).2 hev).exists
  have h0 : (0 : ℝ) ∈ Iic 1 := by simp
  -- The alternating sums through degree `j` differ by the rank `q_j` of `d_t` in degree `j`.
  have key : ∀ j (hj : j ≤ N),
      ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) *
          {x ∈ criticalPoints 𝓘(ℝ, CoordinateSpace n) f |
            manifoldMorseIndex 𝓘(ℝ, CoordinateSpace n) f x = i}.ncard =
        ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - i) *
            finrank ℝ (deRhamCohomology 𝓘(ℝ, CoordinateSpace n) M i) +
          finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t
            (show j + (finrank ℝ (CoordinateSpace n) - j) = finrank ℝ (CoordinateSpace n) by
              omega)) (Iic 1)).map (wittenExtDerivₗ f t j)) := by
    intro j hj
    induction j with
    | zero =>
      have := finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t
        (show 0 + (finrank ℝ (CoordinateSpace n) - 0) = finrank ℝ (CoordinateSpace n) by omega)
        bddAbove_Iic (Ω := Iic 1)
      rw [Finset.sum_range_one, Finset.sum_range_one, Nat.sub_self, pow_zero, one_mul, one_mul,
        ← ht 0 (by simp) (by omega), finrank_pointSpectralSubspace_zero_eq o f t _ h0]
      -- The two sides differ only in the proofs of `0 + (n - 0) = n` indexing `Δ_t`.
      push_cast
      rfl
    | succ j ih =>
      have hkl : j + 1 + (finrank ℝ (CoordinateSpace n) - (j + 1)) =
          finrank ℝ (CoordinateSpace n) := by omega
      have hkl' : j + (finrank ℝ (CoordinateSpace n) - (j + 1) + 1) =
          finrank ℝ (CoordinateSpace n) := by omega
      have := finiteDimensional_pointSpectralSubspace_wittenLaplacian o f t hkl bddAbove_Iic
        (Ω := Iic 1)
      have hrank := finrank_pointSpectralSubspace_succ_eq o f t hkl hkl' h0
      rw [wittenLaplacian_congr o f t hkl'
        (show j + (finrank ℝ (CoordinateSpace n) - j) = finrank ℝ (CoordinateSpace n) by omega),
        ht (j + 1) (by simp; omega) hkl] at hrank
      rw [sum_range_succ_neg_one_pow_sub_mul, sum_range_succ_neg_one_pow_sub_mul, ih (by omega),
        hrank]
      push_cast
      ring
  have := key N le_rfl
  omega

end MorseInequalities

end TauCeti
