/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.Instances.UniversalCover
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-!
# Transgression of two-forms to two-cocycles of the fundamental group

Let `p : X → M` be the universal cover of a manifold, with `π = π₁(M, b₀)` acting on `X` by deck
transformations, and let `ζ` be a two-form on `M` whose pullback to `X` is exact, `p^* ζ = dθ`.
Then `γ^* θ - θ` is closed for every `γ ∈ π`, hence exact because `X` is simply connected, say
`γ^* θ - θ = dh_γ`. Such a pair `(θ, h)` is a **transgression** of `ζ`
(`TauCeti.UniversalCover.Transgression`). At every point `x` of `X` it gives the two-cochain

`z(γ, δ) = h_γ(δ x) + h_δ(x) - h_{γδ}(x)`

of `π` (`TauCeti.UniversalCover.Transgression.cochain`). It is a two-cocycle and does not depend on
`x`, because `δ^* h_γ + h_δ - h_{γδ}` is a closed function on `X`. When `ζ` is exact it is a
coboundary.

**Local systems.** The main example is the product of two closed one-forms with values in a flat
bundle. Let `π` act on a normed space `V` by operators `L_γ` preserving a bilinear form `κ`, and
let `f`, `f' : X → V` be functions with `f(γ x) = L_γ f(x) + c(γ)` and
`f'(γ x) = L_γ f'(x) + c'(γ)`. If `p^* ζ = κ(df ∧ df')`, then `θ = κ(f, df')` and
`h_γ = κ(c(γ), L_γ f')` form a transgression of `ζ`, and its cochain is the cup product
`κ(c(γ), L_γ c'(δ))` of the cocycles `c` and `c'`
(`TauCeti.UniversalCover.Transgression.ofEquivariant`,
`TauCeti.UniversalCover.Transgression.cochain_ofEquivariant`).

## Main definitions

* `TauCeti.UniversalCover.Transgression`: transgressions of a two-form along the universal cover.
* `TauCeti.UniversalCover.Transgression.cochain`: the two-cochain of a transgression.
* `TauCeti.UniversalCover.Transgression.ofEquivariant`: the transgression of a product of closed
  one-forms in a local system.

## Main results

* `TauCeti.UniversalCover.Transgression.cochain_eq_cochain`: independence of the point.
* `TauCeti.UniversalCover.Transgression.cochain_add_cochain_mul`: the cocycle identity.
* `TauCeti.UniversalCover.Transgression.cochain_ofEquivariant`: the cochain of a product is the cup
  product of the cocycles of its factors.
* `TauCeti.UniversalCover.Transgression.exists_cochain_eq_of_mem_exactForms`: the cochain of a
  transgression of an exact form is a coboundary.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §§13–15.
* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti.UniversalCover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] {b₀ : M}

/-- A **transgression** of a two-form `ζ` on `M` along the universal cover `p : X → M`: a one-form
`θ` on `X` with `dθ = p^* ζ`, and for every `γ` in the fundamental group a function `h_γ` on `X`
with `dh_γ = γ^* θ - θ`. -/
structure Transgression (b₀ : M) (ζ : SmoothForm I M ℝ 2) where
  /-- The primitive `θ` of the pullback of `ζ`. -/
  primitive : SmoothForm I (UniversalCover b₀) ℝ 1
  /-- The primitive `h_γ` of `γ^* θ - θ`. -/
  shift : FundamentalGroup M b₀ → SmoothForm I (UniversalCover b₀) ℝ 0
  mextDerivₗ_primitive : mextDerivₗ I 1 primitive = SmoothForm.mpullback proj (contMDiff_proj b₀) ζ
  mextDerivₗ_shift (γ : FundamentalGroup M b₀) : mextDerivₗ I 0 (shift γ) =
    SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) primitive -
      primitive

namespace Transgression

variable {ζ ζ' : SmoothForm I M ℝ 2}

/-- The two-cochain `z(γ, δ) = h_γ(δ x) + h_δ(x) - h_{γδ}(x)` of the fundamental group given by a
transgression and a point `x` of the universal cover. -/
def cochain (T : Transgression b₀ ζ) (x : UniversalCover b₀) (γ δ : FundamentalGroup M b₀) : ℝ :=
  (T.shift γ).val (δ • x) 0 + (T.shift δ).val x 0 - (T.shift (γ * δ)).val x 0

theorem cochain_def (T : Transgression b₀ ζ) (x : UniversalCover b₀)
    (γ δ : FundamentalGroup M b₀) :
    T.cochain x γ δ =
      (T.shift γ).val (δ • x) 0 + (T.shift δ).val x 0 - (T.shift (γ * δ)).val x 0 :=
  (rfl)

/-- The multiple `(r θ, r h)` of a transgression `(θ, h)`, a transgression of `r ζ`. -/
def smul (r : ℝ) (T : Transgression b₀ ζ) : Transgression b₀ (r • ζ) where
  primitive := r • T.primitive
  shift γ := r • T.shift γ
  mextDerivₗ_primitive := by
    simp only [map_smul, mextDerivₗ_primitive]
  mextDerivₗ_shift γ := by
    simp only [map_smul, mextDerivₗ_shift, smul_sub]

/-- The difference `(θ - θ', h - h')` of two transgressions, a transgression of `ζ - ζ'`. -/
def sub (T : Transgression b₀ ζ) (T' : Transgression b₀ ζ') : Transgression b₀ (ζ - ζ') where
  primitive := T.primitive - T'.primitive
  shift γ := T.shift γ - T'.shift γ
  mextDerivₗ_primitive := by
    simp only [map_sub, mextDerivₗ_primitive]
  mextDerivₗ_shift γ := by
    simp only [map_sub, mextDerivₗ_shift]
    abel

@[simp]
theorem cochain_smul (r : ℝ) (T : Transgression b₀ ζ) (x : UniversalCover b₀)
    (γ δ : FundamentalGroup M b₀) : (T.smul r).cochain x γ δ = r * T.cochain x γ δ := by
  simp only [cochain, smul, Submodule.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul]
  ring

@[simp]
theorem cochain_sub (T : Transgression b₀ ζ) (T' : Transgression b₀ ζ') (x : UniversalCover b₀)
    (γ δ : FundamentalGroup M b₀) :
    (T.sub T').cochain x γ δ = T.cochain x γ δ - T'.cochain x γ δ := by
  simp only [cochain, sub, Submodule.coe_sub, Pi.sub_apply, sub_apply]
  ring

/-- **The cochain of a transgression does not depend on the point** of the universal cover, because
`δ^* h_γ + h_δ - h_{γδ}` is a closed function. -/
theorem cochain_eq_cochain (T : Transgression b₀ ζ) (x y : UniversalCover b₀) :
    T.cochain x = T.cochain y := by
  funext γ δ
  have hp : SmoothForm.mpullback (δ • · : UniversalCover b₀ → _) (contMDiff_const_smul δ)
      (SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) T.primitive) =
        SmoothForm.mpullback ((γ * δ) • · : UniversalCover b₀ → _) (contMDiff_const_smul (γ * δ))
          T.primitive := by
    rw [SmoothForm.mpullback_mpullback]
    simp only [comp_def, mul_smul]
  have hd : mextDerivₗ I 0 (SmoothForm.mpullback (δ • · : UniversalCover b₀ → _)
      (contMDiff_const_smul δ) (T.shift γ) + T.shift δ) = mextDerivₗ I 0 (T.shift (γ * δ)) := by
    rw [map_add, SmoothForm.mextDerivₗ_mpullback, T.mextDerivₗ_shift, T.mextDerivₗ_shift,
      T.mextDerivₗ_shift, map_sub, hp]
    abel
  have h := SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq hd x y
  simpa only [cochain_def, Submodule.coe_add, Pi.add_apply, add_apply,
    SmoothForm.mpullback_apply_zero] using h

/-- **The cochain of a transgression is a two-cocycle** of the fundamental group, with trivial
coefficients `ℝ`. -/
theorem cochain_add_cochain_mul (T : Transgression b₀ ζ) (x : UniversalCover b₀)
    (γ δ ε : FundamentalGroup M b₀) :
    T.cochain x δ ε + T.cochain x γ (δ * ε) = T.cochain x (γ * δ) ε + T.cochain x γ δ := by
  -- The identity is the equality of the values of the cochain at `ε x` and at `x`.
  have h := congrFun₂ (T.cochain_eq_cochain (ε • x) x) γ δ
  simp only [cochain_def, mul_assoc] at h ⊢
  linear_combination h + congrArg (fun y ↦ (T.shift γ).val y 0) (mul_smul δ ε x)

/-! ### Products of closed one-forms in a local system -/

section Equivariant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : V →L[ℝ] V →L[ℝ] ℝ}
  {L : FundamentalGroup M b₀ → V →L[ℝ] V} {f f' : SmoothForm I (UniversalCover b₀) V 0}
  {c c' : FundamentalGroup M b₀ → V}

/-- The pullback of `df` along a deck transformation, for an equivariant function `f`. -/
private theorem mpullback_mextDerivₗ_of_equivariant
    (hf : ∀ γ x, f.val (γ • x) 0 = L γ (f.val x 0) + c γ) (γ : FundamentalGroup M b₀) :
    SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ)
      (mextDerivₗ I 0 f) = SmoothForm.mapCoeff (L γ) (mextDerivₗ I 0 f) := by
  have h : SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) f =
      SmoothForm.mapCoeff (L γ) f + SmoothForm.ofFunction (ContMDiffMap.const (c γ)) := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [Subsingleton.elim v 0, SmoothForm.mpullback_apply_zero, hf, Submodule.coe_add, Pi.add_apply,
      add_apply, SmoothForm.ofFunction_const_apply_zero, SmoothForm.coe_mapCoeff,
      RoughForm.mapCoeff_apply]
  rw [← SmoothForm.mextDerivₗ_mpullback, h, map_add, mextDerivₗ_ofFunction_const, add_zero,
    SmoothForm.mextDerivₗ_mapCoeff]

/-- **The transgression of a product in a local system.** If `f` and `f'` are functions on the
universal cover with `f(γ x) = L_γ f(x) + c(γ)` and `f'(γ x) = L_γ f'(x) + c'(γ)`, for operators
`L_γ` preserving the bilinear form `κ`, and `p^* ζ = κ(df ∧ df')`, then `θ = κ(f, df')` and
`h_γ = κ(c(γ), L_γ f')` form a transgression of `ζ`. -/
def ofEquivariant (hL : ∀ γ v w, κ (L γ v) (L γ w) = κ v w)
    (hf : ∀ γ x, f.val (γ • x) 0 = L γ (f.val x 0) + c γ)
    (hf' : ∀ γ x, f'.val (γ • x) 0 = L γ (f'.val x 0) + c' γ)
    (hζ : SmoothForm.mpullback proj (contMDiff_proj b₀) ζ =
      SmoothForm.wedgeWith κ (mextDerivₗ I 0 f) (mextDerivₗ I 0 f')) : Transgression b₀ ζ where
  -- The one-form `κ(f, df')`, written with the one-form first to have degree `1 + 0 = 1`.
  primitive := SmoothForm.wedgeWith (l := 0) κ.flip (mextDerivₗ I 0 f') f
  shift γ := SmoothForm.mapCoeff ((κ (c γ)).comp (L γ)) f'
  mextDerivₗ_primitive := by
    have h0 : mextDerivₗ I 1 (mextDerivₗ I 0 f') = 0 :=
      LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) f'
    refine (SmoothForm.mextDerivₗ_wedgeWith (k := 1) (l := 0) κ.flip (mextDerivₗ I 0 f') f).trans ?_
    rw [h0, map_zero, LinearMap.zero_apply, map_zero, zero_add, hζ]
    refine SmoothBundleForm.ext fun x v ↦ ?_
    -- The degrees `1 + (0 + 1)` and `1 + 0 + 1` are definitionally equal.
    refine Eq.trans ?_ (SmoothForm.wedgeWith_flip (k := 1) (l := 1) κ _ _ x v).symm
    simp
  mextDerivₗ_shift γ := by
    rw [SmoothForm.mextDerivₗ_mapCoeff]
    refine Eq.trans ?_ (congrArg (· - _)
      (SmoothForm.mpullback_wedgeWith (k := 1) (l := 0) κ.flip _ _ _ f).symm)
    rw [mpullback_mextDerivₗ_of_equivariant hf']
    refine SmoothBundleForm.ext fun x v ↦ ?_
    simp only [Submodule.coe_sub, Pi.sub_apply, sub_apply, SmoothForm.wedgeWith_apply_zero_right,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.mpullback_apply_zero, hf,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, map_add, hL]
    ring

/-- **The cochain of a product in a local system is the cup product** `κ(c(γ), L_γ c'(δ))` of the
cocycles of its factors. -/
theorem cochain_ofEquivariant (hL : ∀ γ v w, κ (L γ v) (L γ w) = κ v w)
    (hLm : ∀ γ δ v, L (γ * δ) v = L γ (L δ v))
    (hf : ∀ γ x, f.val (γ • x) 0 = L γ (f.val x 0) + c γ)
    (hf' : ∀ γ x, f'.val (γ • x) 0 = L γ (f'.val x 0) + c' γ)
    (hζ : SmoothForm.mpullback proj (contMDiff_proj b₀) ζ =
      SmoothForm.wedgeWith κ (mextDerivₗ I 0 f) (mextDerivₗ I 0 f'))
    (x : UniversalCover b₀) (γ δ : FundamentalGroup M b₀) :
    (ofEquivariant hL hf hf' hζ).cochain x γ δ = κ (c γ) (L γ (c' δ)) := by
  -- Comparing `f(γ δ x)` computed in one step and in two gives the cocycle identity for `c`.
  have hc : c (γ * δ) = L γ (c δ) + c γ := by
    have h := hf (γ * δ) x
    rw [mul_smul, hf, hf, hLm, map_add, add_assoc] at h
    exact (add_left_cancel h).symm
  simp only [cochain, ofEquivariant, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    ContinuousLinearMap.comp_apply, hf', hc, hLm, map_add, add_apply, hL]
  ring

end Equivariant

/-! ### Transgressions of exact forms -/

/-- The cochain of a transgression of an exact form is a coboundary. -/
theorem exists_cochain_eq_of_mem_exactForms [FiniteDimensional ℝ E] [T2Space M]
    (T : Transgression b₀ ζ) (hζ : ζ ∈ exactForms I M 2) (x : UniversalCover b₀) :
    ∃ c : FundamentalGroup M b₀ → ℝ, ∀ γ δ, T.cochain x γ δ = c δ - c (γ * δ) + c γ := by
  rw [exactForms_succ] at hζ
  obtain ⟨η, rfl⟩ := hζ
  -- `θ - p^* η` is closed on the simply connected universal cover, so it has a primitive `Θ`.
  have hcl : mextDerivₗ I 1
      (T.primitive - SmoothForm.mpullback proj (contMDiff_proj b₀) η) = 0 := by
    rw [map_sub, T.mextDerivₗ_primitive, SmoothForm.mextDerivₗ_mpullback, sub_self]
  obtain ⟨ψ, hψ, hdψ⟩ := exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top
    (T.primitive - SmoothForm.mpullback proj (contMDiff_proj b₀) η).isSmoothForm
    ((mextDerivₗ_apply I 1 _).symm.trans (congrArg Subtype.val hcl))
  set Θ : SmoothForm I (UniversalCover b₀) ℝ 0 := ⟨ψ, hψ.mem_smoothBundleForms⟩
  have hΘ : mextDerivₗ I 0 Θ =
      T.primitive - SmoothForm.mpullback proj (contMDiff_proj b₀) η :=
    Subtype.ext ((mextDerivₗ_apply I 0 Θ).trans hdψ)
  -- So `h_γ` is `γ^* Θ - Θ` up to a constant `c γ`, because `p^* η` is invariant.
  have hd (γ : FundamentalGroup M b₀) : mextDerivₗ I 0 (T.shift γ) = mextDerivₗ I 0
      (SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ) Θ - Θ) := by
    have hp : SmoothForm.mpullback (γ • · : UniversalCover b₀ → _) (contMDiff_const_smul γ)
        (SmoothForm.mpullback proj (contMDiff_proj b₀) η) =
          SmoothForm.mpullback proj (contMDiff_proj b₀) η := by
      rw [SmoothForm.mpullback_mpullback]
      simp only [comp_def, proj_smul]
    rw [map_sub, SmoothForm.mextDerivₗ_mpullback, hΘ, T.mextDerivₗ_shift, map_sub, hp]
    abel
  refine ⟨fun γ ↦ (T.shift γ).val x 0 - (Θ.val (γ • x) 0 - Θ.val x 0), fun γ δ ↦ ?_⟩
  have h := SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq (hd γ) (δ • x) x
  simp only [Submodule.coe_sub, Pi.sub_apply, sub_apply, SmoothForm.mpullback_apply_zero] at h
  rw [cochain_def]
  linear_combination h - congrArg (fun y ↦ Θ.val y 0) (mul_smul γ δ x)

end Transgression

end TauCeti.UniversalCover
