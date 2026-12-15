/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.Fourier
public import TauCeti.Topology.LocallyConstant.CompactSupport.Prod

/-!
# The partial Fourier transform of Schwartz–Bruhat functions over a nonarchimedean local field

Let `K` be a nonarchimedean local field, `V` a finite-dimensional `K`-vector space with its module
topology, `B` a nondegenerate bilinear form on `V`, `ψ` a nontrivial continuous additive character
of `K` with values in the unit circle and `μ` a translation invariant measure on `V`, finite on
compact sets. For a topological space `X`, the partial Fourier transform of a locally constant
compactly supported function `f` on `V × X` transforms it in the first variable:

`𝓕₁ f (w, x) = ∫ ψ (-B v w) • f (v, x) dμ(v)`.

It is again locally constant with compact support. The slices `v ↦ f (v, x)` are locally constant
in the parameter `x` and vanish for `x` outside a compact set
(`LocallyConstant.compactlySupported.isLocallyConstant_sliceLeft`,
`LocallyConstant.compactlySupported.hasCompactSupport_sliceLeft`), so the transformed slices are
glued by `LocallyConstant.compactlySupported.ofSliceLeft`. Fourier inversion on the slices gives
inversion for `𝓕₁` when `μ(L) μ(L^∨) = 1` for every lattice `L`, that is, for the self-dual
measure of `ψ` and `B`.

## Main definitions

* `LocallyConstant.compactlySupportedPartialFourier`: the partial Fourier transform in the first
  variable, as a `ℂ`-linear endomorphism of `C_c^∞(V × X, E)`.

## Main results

* `LocallyConstant.sliceLeft_compactlySupportedPartialFourier`: the slice of `𝓕₁ f` at `x` is the
  Fourier transform of the slice of `f` at `x`.
* `LocallyConstant.compactlySupportedPartialFourier_compactlySupportedPartialFourier`,
  `LocallyConstant.compactlySupportedPartialFourier_flip_compactlySupportedPartialFourier`:
  inversion `(w, x) ↦ f (-w, x)` in both orders, for the self-dual measure.
* `LocallyConstant.compactlySupportedPartialFourier_bijective`: for the self-dual measure the
  partial transform is a bijection of `C_c^∞(V × X, E)`.

## References

* A. Weil, *Basic Number Theory*, Chapter VII, §2.
-/

public section

open MeasureTheory Function ValuativeRel VectorFourier

namespace LocallyConstant

variable {K V X : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [AddCommGroup V] [Module K V] [Module 𝒪[K] V] [IsScalarTower 𝒪[K] K V]
  [FiniteDimensional K V] [TopologicalSpace V] [IsModuleTopology K V]
  [MeasurableSpace V] [BorelSpace V] [TopologicalSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ψ : AddChar K Circle}
  {B : LinearMap.BilinForm K V}

/-- **The partial Fourier transform on `S(V × X)`.** For a continuous nontrivial `ψ`, a
nondegenerate `B` and a translation invariant measure `μ` finite on compact sets, the transform
`f ↦ ((w, x) ↦ ∫ ψ (-B v w) • f (v, x) ∂μ)` in the first variable, as a `ℂ`-linear endomorphism
of the locally constant compactly supported functions on `V × X`. -/
noncomputable def compactlySupportedPartialFourier (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ] :
    compactlySupported ℂ (V × X) E →ₗ[ℂ] compactlySupported ℂ (V × X) E where
  toFun f := compactlySupported.ofSliceLeft
    (fun x ↦ compactlySupportedFourier hψ h1 hB μ (compactlySupported.sliceLeft ℂ E x f))
    ((compactlySupported.isLocallyConstant_sliceLeft f).comp _)
    ((compactlySupported.hasCompactSupport_sliceLeft f).comp_left (map_zero _))
  map_add' f g := compactlySupported.ext fun p ↦ by simp
  map_smul' c f := compactlySupported.ext fun p ↦ by simp

@[simp]
theorem compactlySupportedPartialFourier_apply (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (f : compactlySupported ℂ (V × X) E) (p : V × X) :
    (compactlySupportedPartialFourier hψ h1 hB μ f : LocallyConstant (V × X) E) p =
      fourierIntegral ψ μ B (fun v ↦ (f : LocallyConstant (V × X) E) (v, p.2)) p.1 := by
  simp only [compactlySupportedPartialFourier, LinearMap.coe_mk, AddHom.coe_mk,
    compactlySupported.ofSliceLeft_apply, coe_compactlySupportedFourier_apply]
  exact congrArg (fourierIntegral ψ μ B · p.1)
    (funext fun v ↦ compactlySupported.sliceLeft_apply p.2 f v)

/-- The slice of the partial Fourier transform at `x` is the Fourier transform of the slice. -/
@[simp]
theorem sliceLeft_compactlySupportedPartialFourier (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (f : compactlySupported ℂ (V × X) E) (x : X) :
    compactlySupported.sliceLeft ℂ E x (compactlySupportedPartialFourier hψ h1 hB μ f) =
      compactlySupportedFourier hψ h1 hB μ (compactlySupported.sliceLeft ℂ E x f) :=
  compactlySupported.sliceLeft_ofSliceLeft _ _ _ x

variable [CompleteSpace E]

/-- **Partial Fourier inversion.** If `μ(L) ν(L^∨) = 1` for every lattice `L` of `V`, then
transforming a locally constant compactly supported `f` on `V × X` in the first variable for
`(μ, B)` and then for `(ν, B.flip)` gives `(w, x) ↦ f (-w, x)`. -/
theorem compactlySupportedPartialFourier_compactlySupportedPartialFourier
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hB : B.Nondegenerate) (μ ν : Measure V)
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν]
    (hvol : ∀ L : Submodule 𝒪[K] V, L.IsFullLattice K →
      μ.real L * ν.real (L.characterAnnihilator ψ B) = 1)
    (f : compactlySupported ℂ (V × X) E) (w : V) (x : X) :
    (compactlySupportedPartialFourier hψ h1 hB.flip ν
        (compactlySupportedPartialFourier hψ h1 hB μ f) : LocallyConstant (V × X) E) (w, x) =
      (f : LocallyConstant (V × X) E) (-w, x) := by
  -- Both sides are values of slices at `x`, and slicing commutes with the partial transform.
  rw [← compactlySupported.sliceLeft_apply x (compactlySupportedPartialFourier hψ h1 hB.flip ν
      (compactlySupportedPartialFourier hψ h1 hB μ f)),
    ← compactlySupported.sliceLeft_apply x f, sliceLeft_compactlySupportedPartialFourier,
    sliceLeft_compactlySupportedPartialFourier, coe_compactlySupportedFourier_apply,
    coe_compactlySupportedFourier_apply]
  exact congrFun (fourierIntegral_fourierIntegral_of_isLocallyConstant hψ h1 hB μ ν hvol
    (compactlySupported.sliceLeft ℂ E x f : LocallyConstant V E).isLocallyConstant
    (mem_compactlySupported.1 (compactlySupported.sliceLeft ℂ E x f).property)) w

/-- **Partial Fourier inversion in the other order.** If `μ(L) ν(L^∨) = 1` for every lattice `L`
of `V`, then transforming a locally constant compactly supported `f` on `V × X` in the first
variable for `(ν, B.flip)` and then for `(μ, B)` gives `(w, x) ↦ f (-w, x)`. -/
theorem compactlySupportedPartialFourier_flip_compactlySupportedPartialFourier
    (hψ : Continuous ψ) (h1 : ψ ≠ 1) (hB : B.Nondegenerate) (μ ν : Measure V)
    [μ.IsAddRightInvariant] [ν.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν]
    (hvol : ∀ L : Submodule 𝒪[K] V, L.IsFullLattice K →
      μ.real L * ν.real (L.characterAnnihilator ψ B) = 1)
    (f : compactlySupported ℂ (V × X) E) (w : V) (x : X) :
    (compactlySupportedPartialFourier hψ h1 hB μ
        (compactlySupportedPartialFourier hψ h1 hB.flip ν f) : LocallyConstant (V × X) E) (w, x) =
      (f : LocallyConstant (V × X) E) (-w, x) := by
  -- Both sides are values of slices at `x`, and slicing commutes with the partial transform.
  rw [← compactlySupported.sliceLeft_apply x (compactlySupportedPartialFourier hψ h1 hB μ
      (compactlySupportedPartialFourier hψ h1 hB.flip ν f)),
    ← compactlySupported.sliceLeft_apply x f, sliceLeft_compactlySupportedPartialFourier,
    sliceLeft_compactlySupportedPartialFourier, coe_compactlySupportedFourier_apply,
    coe_compactlySupportedFourier_apply]
  exact congrFun (fourierIntegral_flip_fourierIntegral_of_isLocallyConstant hψ h1 hB μ ν hvol
    (compactlySupported.sliceLeft ℂ E x f : LocallyConstant V E).isLocallyConstant
    (mem_compactlySupported.1 (compactlySupported.sliceLeft ℂ E x f).property)) w

/-- **The partial Fourier transform is a bijection of `S(V × X)`** for a measure `μ` with
`μ(L) μ(L^∨) = 1` for every lattice `L`, that is, for the self-dual measure of `ψ` and `B`. -/
theorem compactlySupportedPartialFourier_bijective (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hB : B.Nondegenerate) (μ : Measure V) [μ.IsAddRightInvariant] [IsFiniteMeasureOnCompacts μ]
    (hvol : ∀ L : Submodule 𝒪[K] V, L.IsFullLattice K →
      μ.real L * μ.real (L.characterAnnihilator ψ B) = 1) :
    Bijective (compactlySupportedPartialFourier (X := X) (E := E) hψ h1 hB μ) := by
  have h₁ (f : compactlySupported ℂ (V × X) E) :=
    compactlySupportedPartialFourier_compactlySupportedPartialFourier hψ h1 hB μ μ hvol f
  have h₂ (f : compactlySupported ℂ (V × X) E) :=
    compactlySupportedPartialFourier_flip_compactlySupportedPartialFourier hψ h1 hB μ μ hvol f
  refine ⟨fun f g hfg ↦ compactlySupported.ext fun ⟨w, x⟩ ↦ ?_,
    fun g ↦ ⟨compactlySupportedPartialFourier hψ h1 hB.flip μ
      (compactlySupportedPartialFourier hψ h1 hB μ
        (compactlySupportedPartialFourier hψ h1 hB.flip μ g)), ?_⟩⟩
  · -- Transforming back for `B.flip` reflects, and the reflection is injective.
    have h := h₁ f (-w) x
    rwa [hfg, h₁, neg_neg, eq_comm] at h
  · -- Transforming for `B.flip` and then for `B` reflects, so doing it twice is the identity.
    exact compactlySupported.ext fun ⟨w, x⟩ ↦ by rw [h₂, h₂, neg_neg]

end LocallyConstant
