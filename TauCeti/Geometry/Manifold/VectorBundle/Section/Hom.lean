/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# Sections, dual sections and the trivial line

Smooth sections of a vector bundle `V` and of its dual `Hom(V, ℝ)` give smooth sections of hom
bundles to and from the trivial line `Bundle.Trivial M ℝ`:

* a section `e` of `V` is the bundle homomorphism `ℝ → V`, `r ↦ r e`
  (`ContMDiffSection.toSpanSingleton`);
* a section `σ` of the dual of `V` pulls back along a smooth map `g` to the section `x ↦ σ (g x)`
  of the dual of the pullback bundle `g*V` (`ContMDiffSection.pullbackDual`);
* a section `σ` of the dual of `V` and a section `e` of `V` pair to the smooth function
  `x ↦ σ x (e x)` (`ContMDiffSection.dualPairing`).

The fibre of `g*V` at `x` is the fibre of `V` at `g x` only after unfolding `Bundle.Pullback`, so
the evaluations of pulled back sections and dual sections are stated here once
(`ContMDiffSection.pullbackDual_apply_apply`, `ContMDiffSection.pullbackDual_apply_pullback`), and
a reproducing identity `∑ᵢ σᵢ(y)(v) eᵢ(y) = χ(y) v` pulls back along `g`
(`ContMDiffSection.sum_pullbackDual_apply_smul_pullback`). Likewise a continuous linear map out of
a fibre of the trivial line is determined by its value on `1`
(`Bundle.Trivial.clm_apply_eq_smul_apply_one`).
-/

public noncomputable section

open Bundle
open scoped ContDiff Manifold

/-- A continuous linear map out of a fibre of the trivial line bundle is determined by its value
on `1`. -/
theorem Bundle.Trivial.clm_apply_eq_smul_apply_one {R B W : Type*} [Semiring R] [TopologicalSpace R]
    [AddCommMonoid W] [Module R W] [TopologicalSpace W] {b : B} (φ : Trivial B R b →L[R] W)
    (c : Trivial B R b) : φ c = (c : R) • φ (1 : R) := by
  rw [← map_smul]
  exact congrArg φ (mul_one c).symm

namespace ContMDiffSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The pairing `x ↦ σ x (e x)` of a smooth section `σ` of the dual of `V` with a smooth section
`e` of `V`, a smooth function. -/
def dualPairing (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯) (e : Cₛ^∞⟮I; F, V⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ σ x (e x), (Bundle.Trivial.contMDiff_mk_iff.1 (σ.contMDiff.clm_bundle_apply
    e.contMDiff)).2⟩

@[simp]
theorem dualPairing_apply (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (e : Cₛ^∞⟮I; F, V⟯) (x : M) : σ.dualPairing e x = σ x (e x) :=
  (rfl)

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

/-- A smooth section `e` of a vector bundle `V`, read as the smooth bundle homomorphism
`ℝ → V`, `r ↦ r e`, from the trivial line bundle. -/
def toSpanSingleton [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] (e : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; ℝ →L[ℝ] F, fun x ↦ Trivial M ℝ x →L[ℝ] V x⟯ where
  toFun x := ContinuousLinearMap.toSpanSingleton ℝ (e x)
  contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff _).2 fun _ hg ↦
    (Bundle.Trivial.contMDiff_mk_iff.1 hg).2.smul_section e.contMDiff

@[simp]
theorem toSpanSingleton_apply [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [ContMDiffVectorBundle ∞ F V I] (e : Cₛ^∞⟮I; F, V⟯) (x : M) :
    e.toSpanSingleton x = ContinuousLinearMap.toSpanSingleton ℝ (e x) :=
  (rfl)

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [IsManifold I' ∞ N] [FiniteDimensional ℝ F] [IsManifold I ∞ M]
  [ContMDiffVectorBundle ∞ F V I]

/-- The pullback `x ↦ σ (g x)` of a smooth section `σ` of the dual bundle `Hom(V, ℝ)` along a smooth
map `g`, a smooth section of the dual `Hom(g*V, ℝ)` of the pullback bundle. -/
def pullbackDual (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) :
    Cₛ^∞⟮I'; F →L[ℝ] ℝ, fun x ↦ ((g : C(N, M)) *ᵖ V) x →L[ℝ] Trivial N ℝ x⟯ where
  toFun x := σ (g x)
  contMDiff_toFun := (TauCeti.Manifold.contMDiff_hom_iff (V := (g : C(N, M)) *ᵖ V)
    (W := Trivial N ℝ) _).2 fun _ hs ↦ Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id,
      (Bundle.Trivial.contMDiff_mk_iff.1 ((σ.contMDiff.comp g.contMDiff).clm_bundle_apply
        ((Bundle.Pullback.contMDiff_iff (g : C(N, M)) g.contMDiff).1 hs).2)).2⟩

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
@[simp]
theorem pullbackDual_apply (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) (x : N) :
    σ.pullbackDual g x = σ (g x) :=
  (rfl)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
/-- The pulled back dual section `g^* σ` evaluates a vector `w` of the fibre of `g*V` at `x`, which
is the fibre of `V` at `g x`, by `σ (g x)`. -/
theorem pullbackDual_apply_apply (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (g : C^∞⟮I', N; I, M⟯) (x : N) (w : ((g : C(N, M)) *ᵖ V) x) :
    σ.pullbackDual g x w = σ (g x) w :=
  (rfl)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
/-- The pulled back dual section `g^* σ` pairs with the pulled back section `g^* e` to the pairing
of `σ` and `e` at `g x`. -/
theorem pullbackDual_apply_pullback (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯)
    (e : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮I', N; I, M⟯) (x : N) :
    σ.pullbackDual g x (e.pullback g x) = σ.dualPairing e (g x) := by
  rw [pullbackDual_apply_apply, dualPairing_apply]
  exact congrArg (σ (g x)) (e.pullback_apply g x)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [IsManifold I ∞ M] in
/-- A reproducing identity `∑ᵢ σᵢ(y)(v) eᵢ(y) = χ(y) v` for dual sections `σᵢ` and sections `eᵢ`
pulls back along `g` to the same identity for `g^* σᵢ` and `g^* eᵢ` in the fibres of `g*V`. -/
theorem sum_pullbackDual_apply_smul_pullback {ι : Type*} [Fintype ι] {χ : M → ℝ}
    {σ : ι → Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] Trivial M ℝ x⟯} {e : ι → Cₛ^∞⟮I; F, V⟯}
    (he : ∀ y (v : V y), ∑ i, σ i y v • e i y = χ y • v) (g : C^∞⟮I', N; I, M⟯) (x : N)
    (w : ((g : C(N, M)) *ᵖ V) x) :
    ∑ i, (σ i).pullbackDual g x w • (e i).pullback g x = χ (g x) • w := by
  simp only [pullbackDual_apply_apply]
  -- The fibre of `g*V` at `x` is the fibre of `V` at `g x`, with the same module structure.
  exact (Finset.sum_congr rfl fun i _ ↦ congrArg _ ((e i).pullback_apply g x)).trans (he (g x) w)

end ContMDiffSection
