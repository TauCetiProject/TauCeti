/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.AffinenessCriterion
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion

/-!
# A nilpotent thickening of an affine scheme is affine

Let `𝒥` be a nilpotent quasi-coherent ideal sheaf on a scheme `X`. Then `X` is affine if and only
if the closed subscheme `V(𝒥)` is affine.

For the nontrivial direction, the first cohomology of every quasi-coherent `𝒪_X`-module vanishes,
by induction on the power of `𝒥` that annihilates it: the unit `M ⟶ i_* i^* M` is an epimorphism,
its target has the cohomology of a quasi-coherent module on `V(𝒥)`, and its kernel `𝒥 • M` is
annihilated by a smaller power of `𝒥`. Serre's criterion then applies.

## Main statements

* `TauCeti.FormalScheme.isAffine_iff_nilpotent_thickening`: if `𝒥 ^ n = ⊥`, then `X` is affine
  if and only if `V(𝒥)` is affine.

## References

* EGA I, Ch. I, 5.1.9.
* [Stacks, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD).
-/

public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.FormalScheme

variable {X : Scheme.{u}} (𝒥 : X.IdealSheafData)

/-- A quasi-coherent module annihilated by a power of `𝒥` has no first cohomology when `V(𝒥)` is
affine. -/
private theorem subsingleton_cohomology_one_of_pow_le_annihilator [IsAffine 𝒥.subscheme]
    (n : ℕ) (M : X.Modules) [M.IsQuasicoherent]
    (h : ∀ U : X.affineOpens, 𝒥.ideal U ^ n ≤ Module.annihilator Γ(X, U) Γ(M, U)) :
    Subsingleton (Cohomology M 1) := by
  -- `i_* i^* M` has no first cohomology, since `i^* M` is quasi-coherent on the affine `V(𝒥)`.
  have hpush (M : X.Modules) [M.IsQuasicoherent] : Subsingleton (Cohomology
      ((pushforward 𝒥.subschemeι).obj ((Scheme.Modules.pullback 𝒥.subschemeι).obj M)) 1) :=
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback 𝒥.subschemeι).obj M) 1) :=
      inferInstance
    (cohomologyPushforwardIso 𝒥.subschemeι _ 1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton
  induction n generalizing M with
  | zero =>
    have := isIso_unit_app_of_ker_ideal_le_annihilator 𝒥.subschemeι M fun U ↦
      le_trans (by rw [pow_zero, Ideal.one_eq_top]; exact le_top) (h U)
    exact (subsingleton_cohomology_congr
      (asIso ((pullbackPushforwardAdjunction 𝒥.subschemeι).unit.app M)) 1).mpr (hpush M)
  | succ n ih =>
    let η : M ⟶ (pushforward 𝒥.subschemeι).obj ((Scheme.Modules.pullback 𝒥.subschemeι).obj M) :=
      (pullbackPushforwardAdjunction 𝒥.subschemeι).unit.app M
    have : (kernel (C := X.Modules) η).IsQuasicoherent := isQuasicoherent_kernel η
    have hK : Subsingleton (Cohomology (kernel (C := X.Modules) η) 1) := by
      refine ih _ fun U a ha ↦ Module.mem_annihilator.mpr fun x ↦ ?_
      have : Mono (kernel.ι (C := X.Modules) η) := equalizer.ι_mono
      apply Hom.app_injective_of_mono (kernel.ι (C := X.Modules) η) U
      rw [Hom.app_smul, map_zero]
      have hx : (kernel.ι (C := X.Modules) η).app U x ∈
          LinearMap.ker (𝒥.subschemeι.pullbackSections M U) :=
        LinearMap.mem_ker.mpr ((𝒥.subschemeι.pullbackSections_apply M U _).trans
          (congrArg (fun f ↦ f.app U x) (kernel.condition (C := X.Modules) η)))
      rw [𝒥.subschemeι.ker_pullbackSections_of_isClosedImmersion M U, 𝒥.ker_subschemeι] at hx
      have hbot := Submodule.le_annihilator_iff.mp ((h U).trans_eq Submodule.annihilator_top.symm)
      rw [← Submodule.mem_bot Γ(X, U), ← hbot, pow_succ, Submodule.mul_smul]
      exact Submodule.smul_mem_smul ha hx
    exact subsingleton_cohomology_X₂
      (TauCeti.kernelSequence_shortExact (C := X.Modules) η) 1 hK (hpush M)

/-- **A nilpotent thickening of an affine scheme is affine** (EGA I, Ch. I, 5.1.9): if the ideal
sheaf `𝒥` is nilpotent, then `X` is affine if and only if the closed subscheme `V(𝒥)` is. -/
theorem isAffine_iff_nilpotent_thickening (X : Scheme.{u}) (𝒥 : X.IdealSheafData) (n : ℕ)
    (h𝒥 : 𝒥 ^ n = ⊥) : IsAffine X ↔ IsAffine 𝒥.subscheme := by
  refine ⟨fun _ ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine 𝒥.subschemeι).1, fun _ ↦ ?_⟩
  have h1 : 𝒥 ^ (n + 1) = ⊥ := by rw [pow_succ, h𝒥, IdealSheafData.bot_mul]
  have hpow (U : X.affineOpens) : 𝒥.ideal U ^ (n + 1) = ⊥ := by
    rw [← Pi.pow_apply, ← IdealSheafData.ideal_pow, h1, IdealSheafData.ideal_bot, Pi.bot_apply]
  have hsupp : (𝒥.support : Set X) = Set.univ := by
    rw [← IdealSheafData.support_pow_succ 𝒥 n, h1, IdealSheafData.support_bot]
    rfl
  have : CompactSpace X := ⟨by
    rw [← hsupp, ← IdealSheafData.range_subschemeι]
    exact isCompact_range 𝒥.subschemeι.continuous⟩
  refine isAffine_of_subsingleton_cohomology_one_idealSheaf X fun I ↦ ?_
  exact subsingleton_cohomology_one_of_pow_le_annihilator 𝒥 (n + 1) I.sheaf fun U ↦
    (hpow U).trans_le bot_le

end TauCeti.FormalScheme
