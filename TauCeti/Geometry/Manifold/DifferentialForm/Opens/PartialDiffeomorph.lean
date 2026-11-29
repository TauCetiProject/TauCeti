/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Pullback along a partial diffeomorphism between its source and target

A partial diffeomorphism `Φ` from `M` to `M'` is a diffeomorphism between its source and its
target, as open subsets of `M` and `M'` (`PartialDiffeomorph.toDiffeomorphSourceTarget`).
Pulling the restriction of a form on `M'` to the target back along it gives, at each point of the
source, the pullback of the form along `Φ` (`TauCeti.mpullback_toDiffeomorphSourceTarget_apply`,
in `TauCeti.Geometry.Manifold.DifferentialForm.Opens`). Hence a partial diffeomorphism pulling one
form back to another on its source restricts to a diffeomorphism of open subsets pulling the
restricted forms back to each other
(`TauCeti.SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff`), the form in which local
normal-form theorems for differential forms state their conclusion.

Because `Naturality` sits downstream of `Pullback.Smooth` and `Opens`, the corresponding exterior
derivative laws (`PartialDiffeomorph.mextDeriv_mpullback_toDiffeomorphSourceTarget_apply` and
`PartialDiffeomorph.mextDeriv_mpullback_toDiffeomorphSourceTarget_eq_neg_subtype_val`) live here
rather than in `Opens`, together with the pullback cancellation law
`TauCeti.SmoothForm.mpullback_inclusion_mpullback_toDiffeomorphSourceTarget` for maps factoring
back through `Φ.toDiffeomorphSourceTarget`.
-/

public section

open TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']

variable [IsManifold I ∞ M] [IsManifold I' ∞ M']

/-- **A partial diffeomorphism pulling `τ` back to `σ` is a diffeomorphism of open subsets doing
so.** The restriction `Φ.toDiffeomorphSourceTarget` of a smooth partial diffeomorphism `Φ` pulls
the restriction of `τ` to the target of `Φ` back to the restriction of `σ` to its source exactly
when `Φ` pulls `τ` back to `σ` at every point of its source. -/
theorem SmoothForm.mpullback_toDiffeomorphSourceTarget_eq_iff
    (Φ : PartialDiffeomorph I I' M M' ∞) {σ : SmoothForm I M F k} {τ : SmoothForm I' M' F k} :
    SmoothForm.mpullback Φ.toDiffeomorphSourceTarget Φ.toDiffeomorphSourceTarget.contMDiff
        (SmoothForm.mpullback (Subtype.val : (⟨Φ.target, Φ.open_target⟩ : Opens M') → M')
          contMDiff_subtypeVal τ) =
      SmoothForm.mpullback (Subtype.val : (⟨Φ.source, Φ.open_source⟩ : Opens M) → M)
        contMDiff_subtypeVal σ ↔
      ∀ x ∈ Φ.source, TauCeti.mpullback I I' Φ τ.val x = σ.val x := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ Subtype.ext (funext fun x ↦ ?_)⟩
  · have hx' := congrArg (fun β : SmoothForm I _ F k ↦ β.val ⟨x, hx⟩) h
    simp only [SmoothForm.coe_mpullback, mpullback_toDiffeomorphSourceTarget_apply Φ (by simp),
      mpullback_subtype_val_apply] at hx'
    -- The two sides live in the fibres at `⟨x, hx⟩` of the source and at `x` of `M`, which are
    -- both the model fibre.
    exact hx'
  · simp only [SmoothForm.coe_mpullback, mpullback_toDiffeomorphSourceTarget_apply Φ (by simp),
      mpullback_subtype_val_apply]
    exact h x x.property

/-- **Pullback cancellation through `Φ.toDiffeomorphSourceTarget`.** If `e : W → B` maps an open
subset `W` of `M'` into an open subset `B` of the source of `Φ` so that `Φ (e x) = x`, then pulling
the restriction of a smooth form along `Φ.toDiffeomorphSourceTarget`, `Opens.inclusion`, and `e`
recovers its restriction to `W`. -/
theorem SmoothForm.mpullback_inclusion_mpullback_toDiffeomorphSourceTarget
    {Φ : PartialDiffeomorph I I' M M' ∞} {B : Opens M} (hB : B ≤ ⟨Φ.source, Φ.open_source⟩)
    {W : Opens M'} {e : W → B} (he : ContMDiff I' I ∞ e)
    (hcomp : ∀ x : W, Φ (e x).val = x.val) (β : SmoothForm I' M' F k) :
    SmoothForm.mpullback e he
      (SmoothForm.mpullback (Opens.inclusion hB) (contMDiff_inclusion hB)
        (SmoothForm.mpullback Φ.toDiffeomorphSourceTarget
          Φ.toDiffeomorphSourceTarget.contMDiff
          (SmoothForm.mpullback (Subtype.val : (⟨Φ.target, Φ.open_target⟩ : Opens M') → M')
            contMDiff_subtypeVal β))) =
      SmoothForm.mpullback (Subtype.val : W → M') contMDiff_subtypeVal β := by
  have he_inv : (Subtype.val : (⟨Φ.target, Φ.open_target⟩ : Opens M') → M') ∘
      Φ.toDiffeomorphSourceTarget ∘ Opens.inclusion hB ∘ e = (Subtype.val : W → M') :=
    funext fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
        Φ.toDiffeomorphSourceTarget_apply_coe, Set.coe_inclusion (SetLike.coe_subset_coe.2 hB),
        hcomp x]
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have he' := he.mdifferentiable hne
  have hinc := (contMDiff_inclusion (I := I) hB).mdifferentiable hne
  have hdt := Φ.toDiffeomorphSourceTarget.contMDiff.mdifferentiable hne
  apply Subtype.ext
  simp only [SmoothForm.coe_mpullback]
  rw [← TauCeti.mpullback_comp he' hinc, ← TauCeti.mpullback_comp (hinc.comp he') hdt,
    ← TauCeti.mpullback_comp (hdt.comp (hinc.comp he'))
      ((contMDiff_subtypeVal (I := I') (n := ∞)).mdifferentiable hne), he_inv]

/-- **Exterior derivative of a pullback along `Φ.toDiffeomorphSourceTarget`.** Pulling the
restriction of a smooth form on `M'` back along `Φ.toDiffeomorphSourceTarget` and differentiating
gives the exterior derivative of the form evaluated along the differential of `Φ`. -/
theorem _root_.PartialDiffeomorph.mextDeriv_mpullback_toDiffeomorphSourceTarget_apply
    (Φ : PartialDiffeomorph I I' M M' ∞) (β : SmoothForm I' M' F k)
    (x : (⟨Φ.source, Φ.open_source⟩ : Opens M)) (v : Fin (k + 1) → TangentSpace I x) :
    mextDeriv (SmoothForm.mpullback Φ.toDiffeomorphSourceTarget
        Φ.toDiffeomorphSourceTarget.contMDiff
        (SmoothForm.mpullback (Subtype.val : (⟨Φ.target, Φ.open_target⟩ : Opens M') → M')
          contMDiff_subtypeVal β)).val x v =
      mextDeriv β.val (Φ x.val) (fun i ↦ mfderiv I I' Φ x.val
        (Manifold.tangentSpaceOpenEquiv (I := I) x (v i))) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 2 M' := IsManifold.of_le (n := ∞) (by simp)
  rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  refine (DFunLike.congr_fun
    (mpullback_toDiffeomorphSourceTarget_apply Φ (by simp) (mextDerivₗ I' k β).val x) v).trans ?_
  have hv : (fun i ↦ Manifold.tangentSpaceOpenEquiv (I := I) x (v i)) = v :=
    funext fun i ↦ Manifold.tangentSpaceOpenEquiv_apply x (v i)
  refine (DFunLike.congr_arg (mpullback (F := F) (k := k + 1) I I' Φ (mextDerivₗ I' k β).val x.val)
    hv.symm).trans ?_
  rw [TauCeti.mpullback_apply, mextDerivₗ_apply]

/-- **Opposite exterior derivatives on the source of a partial diffeomorphism.** If `β` on `M'`
and `θ` on `M` are smooth `1`-forms whose exterior derivatives satisfy `dβ(dΦ u, dΦ w) = -dθ(u, w)`
at every point of `Φ.source`, then pulling `β` back along `Φ.toDiffeomorphSourceTarget` gives a
`1`-form on `Φ.source` whose exterior derivative is opposite to that of `θ` restricted to
`Φ.source`. -/
theorem _root_.PartialDiffeomorph.mextDeriv_mpullback_toDiffeomorphSourceTarget_eq_neg_subtype_val
    (Φ : PartialDiffeomorph I I' M M' ∞) {β : SmoothForm I' M' F 1} {θ : SmoothForm I M F 1}
    (h : ∀ x ∈ Φ.source, ∀ u w : TangentSpace I x,
      mextDeriv β.val (Φ x) ![mfderiv I I' Φ x u, mfderiv I I' Φ x w] =
        -mextDeriv θ.val x ![u, w]) :
    mextDeriv (SmoothForm.mpullback Φ.toDiffeomorphSourceTarget
        Φ.toDiffeomorphSourceTarget.contMDiff
        (SmoothForm.mpullback (Subtype.val : (⟨Φ.target, Φ.open_target⟩ : Opens M') → M')
          contMDiff_subtypeVal β)).val =
      -mextDeriv (SmoothForm.mpullback
        (Subtype.val : (⟨Φ.source, Φ.open_source⟩ : Opens M) → M)
        contMDiff_subtypeVal θ).val := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  funext x
  refine ContinuousAlternatingMap.ext_fin_two fun u w ↦ ?_
  rw [Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    Φ.mextDeriv_mpullback_toDiffeomorphSourceTarget_apply β x ![u, w],
    SmoothForm.coe_mpullback, mextDeriv_mpullback_subtype_val_apply θ.val x ![u, w]]
  have hv₁ : (fun i ↦ mfderiv I I' Φ x.val
      (Manifold.tangentSpaceOpenEquiv (I := I) x (![u, w] i))) =
      ![mfderiv I I' Φ x.val (Manifold.tangentSpaceOpenEquiv (I := I) x u),
        mfderiv I I' Φ x.val (Manifold.tangentSpaceOpenEquiv (I := I) x w)] := by
    ext i; fin_cases i <;> rfl
  have hv₂ : (fun i ↦ Manifold.tangentSpaceOpenEquiv (I := I) x (![u, w] i)) =
      ![Manifold.tangentSpaceOpenEquiv (I := I) x u,
        Manifold.tangentSpaceOpenEquiv (I := I) x w] := by
    ext i; fin_cases i <;> rfl
  rw [hv₁, hv₂]
  exact h x.val x.property (Manifold.tangentSpaceOpenEquiv (I := I) x u)
    (Manifold.tangentSpaceOpenEquiv (I := I) x w)

end TauCeti
