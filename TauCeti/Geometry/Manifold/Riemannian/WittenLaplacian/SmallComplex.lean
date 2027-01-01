/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Witten.Count
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.Hodge
import TauCeti.LinearAlgebra.Dimension.RankNullity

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
the cohomology give `c_k = b_k + q_k + q_{k-1}`
(`TauCeti.finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add`). The alternating sums
`c_N - c_{N-1} + ⋯ ± c₀` and `b_N - b_{N-1} + ⋯ ± b₀` therefore differ by `q_N ≥ 0`, which are
Witten's strong Morse inequalities
(`TauCeti.sum_range_neg_one_pow_mul_finrank_deRhamCohomology_le`, in
`TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian.MorseInequalities`). The weak inequalities
`b_k ≤ c_k` are `TauCeti.finrank_deRhamCohomology_le_ncard_criticalPoints`. The strong
inequalities for singular homology, proved by attaching handles along the sublevel sets of a Morse
function, are `TauCeti.IsMorse.sum_range_neg_one_pow_mul_finrank_singularHomology_le`; here they
come out of the spectral analysis of `Δ_t`, through the same small complex that `I_t` compares
with the Morse complex.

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
* `TauCeti.exists_mem_wittenSpectralCocycles_expSMulEquiv_sub_mem_exactForms`: for `0 ∈ Ω`, every
  `d_t`-closed form differs from a cocycle of the spectral subcomplex by a `d_t`-exact form.
* `TauCeti.finrank_pointSpectralSubspace_wittenLaplacian_zero_eq_add`,
  `TauCeti.finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add`: for `0 ∈ Ω`, a
  finite-dimensional spectral subspace in degree `k` has dimension `b_k + q_{k-1} + q_k`.
* `TauCeti.eventually_finrank_pointSpectralSubspace_wittenLaplacian_Iic_eq`: for large `t` the small
  complex has dimension `c_k` in degree `k`.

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

/-- **Rank–nullity for the spectral subcomplex.** The dimension of a finite-dimensional spectral
subspace of `Δ_t` is that of its `d_t`-closed part plus that of its image under `d_t`. -/
private theorem finrank_pointSpectralSubspace_eq_add (hkl : k + l = m)
    [FiniteDimensional ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)] :
    finrank ℝ (Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω) =
      finrank ℝ (wittenSpectralCocycles o f t hkl Ω) +
        finrank ℝ ((Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω).map
          (wittenExtDerivₗ f t k)) := by
  rw [add_comm]
  exact ((wittenExtDerivₗ f t k).finrank_map_add_finrank_inf_ker _).symm

/-- **The map to de Rham cohomology is injective in degree `0`.** There are no exact `0`-forms,
so the de Rham class of `e^{t f} g` vanishes only when `e^{t f} g`, hence `g`, does. -/
theorem wittenSpectralCocycles.toDeRhamCohomology_injective_zero (hl : 0 + l = m) :
    Function.Injective (wittenSpectralCocycles.toDeRhamCohomology o f t hl Ω) := by
  intro g g' h
  exact Subtype.ext <| (expSMulEquiv 0 f t).injective <|
    congrArg Subtype.val (deRhamCohomology.mk_zero_injective I h)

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
  have hγ : wittenExtDerivₗ f t (k + 1) (wittenCodifferential o f t hkl'' γ) = 0 := by
    rwa [map_add, wittenExtDerivₗ_wittenExtDerivₗ, zero_add] at hdα
  rw [wittenCodifferential_eq_zero_of_wittenExtDerivₗ_wittenCodifferential_eq_zero o f t hkl'' hγ,
    add_zero]
  exact ⟨β, hβ, rfl⟩

/-- **Cocycles of the spectral subcomplex.** On a closed manifold, a `d_t`-closed `(k + 1)`-form
`α` that is a sum of eigenforms of `Δ_t` with eigenvalues in `Ω` is `h + d_t β` for a
Witten-harmonic form `h` and a `k`-form `β` that is a sum of such eigenforms. If `0 ∉ Ω`, then
`h = 0` will do. -/
theorem exists_mem_wittenHarmonicForms_add_wittenExtDerivₗ_eq (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) {α : SmoothForm I M ℝ (k + 1)}
    (hα : α ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl) Ω)
    (hdα : wittenExtDerivₗ f t (k + 1) α = 0) :
    ∃ h ∈ wittenHarmonicForms o f t hkl,
      ∃ β ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω,
        h + wittenExtDerivₗ f t k β = α := by
  by_cases hΩ : 0 ∉ Ω
  · obtain ⟨β, hβ, rfl⟩ :=
      exists_mem_pointSpectralSubspace_wittenExtDerivₗ_eq_of_notMem o f t hkl hkl' hΩ hα hdα
    exact ⟨0, zero_mem _, β, hβ, zero_add _⟩
  rw [not_not] at hΩ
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

/-- **The kernel of the map to de Rham cohomology.** On a closed manifold, a cocycle `α` of degree
`k + 1` of the spectral subcomplex selected by `Ω` has `e^{t f} α` exact exactly when `α = d_t β`
for a `k`-form `β` of the spectral subcomplex. -/
theorem wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff (hkl : k + 1 + l = m)
    (hkl' : k + (l + 1) = m) (α : wittenSpectralCocycles o f t hkl Ω) :
    wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω α = 0 ↔
      ∃ β ∈ Module.End.pointSpectralSubspace (wittenLaplacian o f t hkl') Ω,
        wittenExtDerivₗ f t k β = α := by
  rw [wittenSpectralCocycles.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_zero_iff]
  refine ⟨fun hex ↦ ?_, fun ⟨β, _, hβ⟩ ↦
    (exists_wittenExtDerivₗ_eq_iff_expSMulEquiv_mem_exactForms f t _).1 ⟨β, hβ⟩⟩
  obtain ⟨h, hh, β, hβ, hα⟩ :=
    exists_mem_wittenHarmonicForms_add_wittenExtDerivₗ_eq o f t hkl hkl'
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

/-- **Closed forms are spectral cocycles up to exact forms.** On a compact oriented Riemannian
manifold without boundary, let `0 ∈ Ω`. Every `d_t`-closed form `α` differs from a cocycle `s` of
the spectral subcomplex selected by `Ω` by a `d_t`-exact form: `e^{t f} (α - s)` is exact. This is
`TauCeti.wittenSpectralCocycles.toDeRhamCohomology_surjective` on forms. -/
theorem exists_mem_wittenSpectralCocycles_expSMulEquiv_sub_mem_exactForms (hkl : k + l = m)
    (hΩ : 0 ∈ Ω) {α : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ k}
    (hα : wittenExtDerivₗ f t k α = 0) :
    ∃ s ∈ wittenSpectralCocycles o f t hkl Ω,
      expSMulEquiv k f t (α - s) ∈ exactForms 𝓘(ℝ, CoordinateSpace n) M k := by
  obtain ⟨s, hs⟩ := wittenSpectralCocycles.toDeRhamCohomology_surjective o f t hkl hΩ
    (deRhamCohomology.mk _ k ⟨_, (expSMulEquiv_mem_closedForms_iff f t α).2 hα⟩)
  rw [eq_comm, wittenSpectralCocycles.toDeRhamCohomology_apply, deRhamCohomology.mk_eq_mk_iff,
    ← map_sub] at hs
  exact ⟨s, s.property, hs⟩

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
theorem finrank_pointSpectralSubspace_wittenLaplacian_zero_eq_add (hl : 0 + l = m) (hΩ : 0 ∈ Ω)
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
theorem finrank_pointSpectralSubspace_wittenLaplacian_succ_eq_add (hkl : k + 1 + l = m)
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
      ⟨wittenExtDerivₗ_mem_pointSpectralSubspace_wittenLaplacian o f t hkl hkl' hβ,
        wittenExtDerivₗ_wittenExtDerivₗ f t k β⟩
  have hker : LinearMap.ker (wittenSpectralCocycles.toDeRhamCohomology o f t hkl Ω) =
      B.comap (wittenSpectralCocycles o f t hkl Ω).subtype := by
    ext α
    rw [LinearMap.mem_ker,
      wittenSpectralCocycles.toDeRhamCohomology_eq_zero_iff o f t hkl hkl',
      Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
  rw [finrank_pointSpectralSubspace_eq_add o f t hkl,
    finrank_wittenSpectralCocycles_eq_add o f t hkl hΩ, hker,
    (Submodule.comapSubtypeEquivOfLe hB).finrank_eq]

end Closed

/-! ### The dimension of the small complex -/

section Count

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
    ((φ x).euclideanChart (φ x).euclideanCoord))
  (hdisj : Pairwise fun x y ↦ Disjoint (range ((φ x).euclideanChart (φ x).euclideanCoord))
    (range ((φ y).euclideanChart (φ y).euclideanCoord)))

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

end Count

end TauCeti
