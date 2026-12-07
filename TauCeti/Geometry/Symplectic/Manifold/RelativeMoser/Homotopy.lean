/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.RelativeMoser
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

import TauCeti.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator.FirstJet
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm

/-!
# Moser's argument along a homotopy to the identity

Let `σ₀`, `σ₁` be closed two-forms on a boundaryless Hausdorff manifold `M`, modelled on a
finite-dimensional space, and let `S : M × [0, 1] → M` be a smooth homotopy from a map
`r = S(·, 0)` to the identity `S(·, 1) = id` such that `σ₀` and `σ₁` agree, as bilinear forms on
the full tangent spaces of `M`, at every point of the image of `r`. **Moser's theorem along `S`**
(`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_homotopy`) gives a smooth
partial diffeomorphism `Φ` of `M` such that

* `Φ` fixes every point `x` over which `S` is stationary, `S(x, t) = x` for all `t`, and at which
  `σ₀` is nondegenerate, with identity differential there, and such points lie in its source and
  its target;
* `Φ` pulls `σ₁` back to `σ₀` at every point of its source;
* `Φ` is natural: for every diffeomorphism `g` of `M` preserving `σ₀` and `σ₁` and commuting with
  `S`, `S(g x, t) = g (S(x, t))`, the source of `Φ` is invariant under `g` and `Φ ∘ g = g ∘ Φ`
  there.

The proof is Moser's argument with the primitive of the homotopy formula. Applying the homotopy
operator of the cylinder to `S^* (σ₁ - σ₀)` gives a smooth one-form `β` on all of `M` with

`d β = S(·, 1)^* (σ₁ - σ₀) - S(·, 0)^* (σ₁ - σ₀) = σ₁ - σ₀`

(`TauCeti.mextDeriv_homotopyOperator_mpullback`), the second pullback vanishing because
`σ₁ - σ₀` vanishes along the image of `r`. The form `β` vanishes over every point at which `S` is
stationary (`TauCeti.homotopyOperator_mpullback_apply_eq_zero`), and so does its first jet, since
`σ₁ - σ₀` vanishes at such a point
(`TauCeti.hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq`); so the Moser flow
fixes the point with identity differential. The path `σ₀ + s (σ₁ - σ₀)`,
`s ∈ [0, 1]`, is nondegenerate on an open set `W`
(`TauCeti.SmoothTwoForm.isOpen_setOf_forall_nondegenerate`), which contains the stationary points
at which `σ₀` is nondegenerate, since the path is constant there. Moser's theorem on the domain of
the flow, run on `W` (`TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_opens`),
concludes.

Naturality needs no averaging. A diffeomorphism `g` preserving `σ₀` and `σ₁` preserves the
nondegeneracy set `W` of the path; if it also commutes with `S`, it preserves the primitive `β`
(`TauCeti.mpullback_homotopyOperator_mpullback_of_comp_eq`), so it commutes with the Moser flow.
Nothing is compact: neither `M`, nor the set fixed by `S`, nor any group acting by such
diffeomorphisms. For a group `G` acting by diffeomorphisms preserving `σ₀` and `σ₁`, with `S`
equivariant, `Φ` is `G`-equivariant
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_homotopy`); and
an equivariant smooth map `Ψ : M → N`, a partial diffeomorphism symplectic along the image of `r`,
is corrected by Moser's argument for `σ₀` and `Ψ^* σ` to an equivariant partial diffeomorphism
symplectic on its whole source, which agrees with `Ψ` to first order at every stationary point `x`
in the source of `Ψ` such that `σ` is nondegenerate at `Ψ x`
(`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_homotopy`).

This is the form of Moser's argument along a noncompact orbit of a proper group action. In the
Marle–Guillemin–Sternberg local model `G ×_K Z` near an orbit, fibre scaling
`([g, z], t) ↦ [g, t • z]` (`TauCeti.BalancedProduct.fiberScaling`) is a `G`-equivariant
deformation retraction onto the zero orbit, a homotopy of this kind, so the resulting `Φ` is
`G`-equivariant for any Lie group `G`, whereas the equivariant relative Moser theorem of
`TauCeti.Geometry.Symplectic.Manifold.RelativeMoser.Equivariant` averages its primitive over a
compact group.

## Main results

* `TauCeti.SmoothTwoForm.exists_partialDiffeomorph_fix_mpullback_eq_of_homotopy`: Moser's theorem
  along a homotopy to the identity, natural with respect to the diffeomorphisms commuting with it.
* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_homotopy`: its
  equivariant form, for any group acting by diffeomorphisms.
* `TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_homotopy`: the
  equivariant Moser correction of a smooth equivariant map symplectic along the image of `S(·, 0)`,
  which agrees with the map to first order at the stationary points.

## References

* J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §6.2 (the relative Poincaré lemma) and Theorem 7.4 (the relative Moser theorem).
* L. Bates, E. Lerman, *Proper group actions and symplectic stratified spaces*, Pacific J. Math.
  181 (1997), 201–229, §2.
-/

public section

noncomputable section

open Function Set
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The homotopy formula for a homotopy `S` from a map `r = S(·, 0)` to the identity: if a closed
form `η` vanishes at every point of the image of `r`, then the homotopy operator of `S^* η` is a
primitive of `η`. -/
private theorem mextDeriv_homotopyOperator_mpullback_eq_self {η : SmoothTwoForm I M}
    (hη : η.IsClosed) {S : M × Icc (0 : ℝ) 1 → M} (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S)
    (hS₁ : ∀ x, S (x, 1) = x) (hS₀ : ∀ x, η.val (S (x, 0)) = 0) :
    mextDeriv (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I S η.val)) = η.val := by
  rw [mextDeriv_homotopyOperator_mpullback (hS.of_le (by simp)) (η.isSmoothForm.of_le (by simp))
    ((SmoothForm.isClosed_def η).1 hη)]
  have h₁ : (fun x ↦ S (x, 1)) = id := funext hS₁
  have h₀ : mpullback I I (fun x ↦ S (x, 0)) η.val = 0 :=
    funext fun x ↦ mpullback_apply_eq_zero (hS₀ x)
  rw [h₁, mpullback_id, h₀, sub_zero]

omit [FiniteDimensional ℝ E] in
/-- A diffeomorphism preserving two-forms `σ₀` and `σ₁` preserves the set of points at which the
whole path `σ₀ + s (σ₁ - σ₀)`, `s ∈ [0, 1]`, is nondegenerate. -/
private theorem forall_nondegenerate_apply_iff {σ₀ σ₁ : SmoothTwoForm I M} (g : M ≃ₘ⟮I, I⟯ M)
    (hg₀ : mpullback I I g σ₀.val = σ₀.val) (hg₁ : mpullback I I g σ₁.val = σ₁.val) (x : M) :
    (∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt (g x)).Nondegenerate) ↔
      ∀ s ∈ Icc (0 : ℝ) 1, ((σ₀ + s • (σ₁ - σ₀)).bilinFormAt x).Nondegenerate := by
  have hinv := g.isInvertible_mfderiv (x := x) (by simp)
  refine forall₂_congr fun s _ ↦ ?_
  have hpath : SmoothForm.mpullback g g.contMDiff (σ₀ + s • (σ₁ - σ₀)) = σ₀ + s • (σ₁ - σ₀) := by
    have h (σ : SmoothTwoForm I M) (hσ : mpullback I I g σ.val = σ.val) :
        SmoothForm.mpullback g g.contMDiff σ = σ :=
      Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans hσ)
    rw [map_add, map_smul, map_sub, h σ₀ hg₀, h σ₁ hg₁]
  rw [← nondegenerate_bilinFormAt_mpullback_iff g.contMDiff _ ⟨hinv.injective, hinv.surjective⟩,
    hpath]

variable [I.Boundaryless] [T2Space M]

/-- **Moser's theorem along a homotopy to the identity.** Let `σ₀`, `σ₁` be closed two-forms on a
boundaryless Hausdorff manifold `M`, and let `S : M × [0, 1] → M` be a smooth homotopy from
`S(·, 0)` to the identity, `S(x, 1) = x`, such that `σ₁` and `σ₀` agree at every point
`S(x, 0)`. Then there is a smooth partial diffeomorphism `Φ` of `M` such that

* every point `x` over which `S` is stationary and at which `σ₀` is nondegenerate lies in the
  source and the target of `Φ`, `Φ x = x`, and the differential of `Φ` at `x` is the identity;
* `Φ` pulls `σ₁` back to `σ₀` at every point of its source;
* `Φ` is natural: for every diffeomorphism `g` of `M` preserving `σ₀` and `σ₁` with
  `S(g x, t) = g (S(x, t))`, the source of `Φ` is invariant under `g` and `Φ ∘ g = g ∘ Φ` there.

The primitive of `σ₁ - σ₀` in Moser's argument is the homotopy operator of `S^* (σ₁ - σ₀)`,
which every such `g` preserves, and which has zero first jet at each stationary point `x`, where
`σ₁ - σ₀` vanishes. No compactness is assumed. -/
theorem exists_partialDiffeomorph_fix_mpullback_eq_of_homotopy {σ₀ σ₁ : SmoothTwoForm I M}
    (h₀ : σ₀.IsClosed) (h₁ : σ₁.IsClosed) {S : M × Icc (0 : ℝ) 1 → M}
    (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S) (hS₁ : ∀ x, S (x, 1) = x)
    (hS₀ : ∀ x, σ₁.val (S (x, 0)) = σ₀.val (S (x, 0))) :
    ∃ Φ : PartialDiffeomorph I I M M ∞,
      (∀ x, (∀ t, S (x, t) = x) → (σ₀.bilinFormAt x).Nondegenerate →
        x ∈ Φ.source ∧ x ∈ Φ.target ∧ Φ x = x ∧
          mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      (∀ x ∈ Φ.source, mpullback I I Φ σ₁.val x = σ₀.val x) ∧
      ∀ g : M ≃ₘ⟮I, I⟯ M, mpullback I I g σ₀.val = σ₀.val → mpullback I I g σ₁.val = σ₁.val →
        (∀ x t, S (g x, t) = g (S (x, t))) →
          ∀ x ∈ Φ.source, g x ∈ Φ.source ∧ Φ (g x) = g (Φ x) := by
  -- The primitive `β = h (S^* (σ₁ - σ₀))` of `σ₁ - σ₀`, on all of `M`.
  obtain ⟨β, hβ⟩ : ∃ β : SmoothForm I M ℝ 1,
      β.val = homotopyOperator (mpullback (I.prod (𝓡∂ 1)) I S (σ₁ - σ₀).val) :=
    ⟨homotopyOperatorₗ (SmoothForm.mpullback S hS (σ₁ - σ₀)), by
      rw [homotopyOperatorₗ_apply, SmoothForm.coe_mpullback]⟩
  have hdβ : mextDeriv β.val = (σ₁ - σ₀).val :=
    hβ ▸ mextDeriv_homotopyOperator_mpullback_eq_self (h₁.sub h₀) hS hS₁ fun x ↦ by
      rw [AddSubgroupClass.coe_sub, Pi.sub_apply, hS₀, sub_self]
  -- Moser's argument on the open set `W` where the path is nondegenerate.
  let W : TopologicalSpace.Opens M := ⟨_, isOpen_setOf_forall_nondegenerate σ₀ σ₁⟩
  have hdβW : mextDeriv (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal β).val =
      mpullback I I (Subtype.val : W → M) (σ₁ - σ₀).val := by
    rw [SmoothForm.coe_mpullback, ← mpullback_mextDeriv contMDiff_subtypeVal
      ((isSmoothBundleForm_def 1 β.val).mpr (β.isSmoothForm.of_le (by simp)).contMDiff), hdβ]
  obtain ⟨Φ, -, -, hfix, hΦσ, hid, hnat⟩ :=
    exists_partialDiffeomorph_fix_mpullback_eq_of_opens W h₀ hdβW fun _ hx ↦ hx
  refine ⟨Φ, fun x hx hnd ↦ ?_, hΦσ, fun g hg₀ hg₁ hgS ↦ ?_⟩
  · -- At a stationary point the forms agree, so the path is constant there and `β` vanishes.
    have h := hS₀ x
    rw [hx] at h
    have hxW : x ∈ W := fun s _ ↦ by rwa [bilinFormAt_add_smul_sub_of_eq h]
    have hβ₀ : β.val x = 0 := hβ ▸ homotopyOperator_mpullback_apply_eq_zero hx _
    have hβx : (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal β).val ⟨x, hxW⟩ = 0 := by
      rwa [SmoothForm.coe_mpullback, mpullback_subtype_val_apply]
    obtain ⟨hxs, hxt, hΦx⟩ := hfix ⟨x, hxW⟩ hβx
    refine ⟨hxs, hxt, hΦx, hid ⟨x, hxW⟩ hβx ?_⟩
    -- Even the first jet of `β` vanishes at `x`, since `σ₁ - σ₀` vanishes at `x = S (x, t)`.
    have hjet := hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq
      (hS.of_le (by simp)) hx
      ((σ₁ - σ₀).isSmoothForm.contDiffWithinAt_inChartAt_self x).continuousWithinAt
      (by rw [AddSubgroupClass.coe_sub, Pi.sub_apply, h, sub_self])
    rw [← hβ] at hjet
    rw [SmoothForm.coe_mpullback]
    refine (hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero
      contMDiff_subtypeVal.contMDiffAt hβ₀ hjet).hasFDerivAt ?_
    rw [ModelWithCorners.Boundaryless.range_eq_univ]
    exact Filter.univ_mem
  · -- `g` preserves `W`, and the primitive since it commutes with `S`.
    have hgW (x : M) : x ∈ W ↔ g x ∈ W := (forall_nondegenerate_apply_iff g hg₀ hg₁ x).symm
    have hgΔ : mpullback I I g (σ₁ - σ₀).val = (σ₁ - σ₀).val := by
      rw [AddSubgroupClass.coe_sub, map_sub, hg₀, hg₁]
    have hSΔ : IsSmoothForm (I.prod (𝓡∂ 1)) 0 (mpullback (I.prod (𝓡∂ 1)) I S (σ₁ - σ₀).val) := by
      rw [← SmoothForm.coe_mpullback S hS]
      exact (SmoothForm.mpullback S hS (σ₁ - σ₀)).isSmoothForm.of_le (by simp)
    have hgβ : mpullback I I g β.val = β.val := by
      rw [hβ]
      exact mpullback_homotopyOperator_mpullback_of_comp_eq (hS.mdifferentiable (by simp)) hSΔ
        (g.mdifferentiable (by simp)) (g.mdifferentiable (by simp)) hgΔ hgS
    refine hnat g hgW hg₀ hg₁ ?_
    rw [SmoothForm.coe_mpullback, mpullback_subtype_mpullback_subtype_val g (by simp) hgW, hgβ]

/-- **Equivariant Moser's theorem along an equivariant homotopy to the identity.** Let a group `G`
act on a boundaryless Hausdorff manifold `M` by diffeomorphisms preserving closed two-forms `σ₀`
and `σ₁`, and let `S : M × [0, 1] → M` be a `G`-equivariant smooth homotopy from `S(·, 0)` to the
identity such that `σ₁` and `σ₀` agree at every point `S(x, 0)`. Then there is a `G`-equivariant
smooth partial diffeomorphism `Φ` of `M`, with `G`-invariant source, which pulls `σ₁` back to `σ₀`
on its whole source, and which fixes every point `x` over which `S` is stationary and at which
`σ₀` is nondegenerate, with identity differential there; such points lie in its source. The group
`G` need not be compact, nor even topological. -/
theorem exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_homotopy {G : Type*} [Group G]
    [MulAction G M] [ContMDiffConstSMul I ∞ G M] {σ₀ σ₁ : SmoothTwoForm I M} (h₀ : σ₀.IsClosed)
    (h₁ : σ₁.IsClosed)
    (hσ₀ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g) σ₀ = σ₀)
    (hσ₁ : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g) σ₁ = σ₁)
    {S : M × Icc (0 : ℝ) 1 → M} (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S) (hS₁ : ∀ x, S (x, 1) = x)
    (hS₀ : ∀ x, σ₁.val (S (x, 0)) = σ₀.val (S (x, 0)))
    (hSG : ∀ (g : G) x t, S (g • x, t) = g • S (x, t)) :
    ∃ Φ : PartialDiffeomorph I I M M ∞,
      (∀ x, (∀ t, S (x, t) = x) → (σ₀.bilinFormAt x).Nondegenerate →
        x ∈ Φ.source ∧ Φ x = x ∧ mfderiv I I Φ x = ContinuousLinearMap.id ℝ (TangentSpace I x)) ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      σ₀.IsSymplecticMapOn σ₁ Φ Φ.source := by
  obtain ⟨Φ, hfix, hΦσ, hnat⟩ :=
    exists_partialDiffeomorph_fix_mpullback_eq_of_homotopy h₀ h₁ hS hS₁ hS₀
  refine ⟨Φ, fun x hx hnd ↦ (hfix x hx hnd).imp_right And.right, fun g ↦ ?_,
    isSymplecticMapOn_iff.2 fun x hx v w ↦ ?_⟩
  · -- Each `g` acts by a diffeomorphism preserving both forms and commuting with `S`.
    have h := hnat (Diffeomorph.constSmul I ∞ g)
    have hg : ⇑(Diffeomorph.constSmul I ∞ g : M ≃ₘ⟮I, I⟯ M) = fun x ↦ g • x :=
      funext fun x ↦ Diffeomorph.constSmul_apply g x
    rw [hg] at h
    exact h ((SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hσ₀ g)))
      ((SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hσ₁ g))) (hSG g)
  · rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, ← hΦσ x hx,
      mpullback_apply_pair]

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- **Equivariant Moser correction of a partial diffeomorphism along a homotopy to the identity.**
Let a group `G` act by diffeomorphisms on a boundaryless Hausdorff manifold `M` and on a manifold
`N`, preserving closed two-forms `θ` on `M` and `σ` on `N`, and let `Ψ : M → N` be a smooth
`G`-equivariant map which is a partial diffeomorphism on a `G`-invariant source. Let
`S : M × [0, 1] → M` be a `G`-equivariant smooth homotopy from `S(·, 0)` to the identity such that
`Ψ` is symplectic from `θ` to `σ` at every point `S(x, 0)`. Then there is a `G`-equivariant
partial diffeomorphism `Φ` from `M` into `N`, with `G`-invariant source, which pulls `σ` back to
`θ` on its whole source, and which agrees with `Ψ` to first order at every point `x` of the source
of `Ψ` over which `S` is stationary and at whose image `σ` is nondegenerate: such `x` lie in the
source of `Φ`, `Φ x = Ψ x`, and `Φ` and `Ψ` have the same differential at `x`.

This is Moser's argument along `S` for `θ` and `Ψ^* σ` on `M`, followed by `Ψ`. No compactness is
assumed: this is the form of Moser's argument along a noncompact orbit, as in
`TauCeti.SmoothTwoForm.exists_equivariant_partialDiffeomorph_mfderiv_eq_of_eval₂_eq` for compact
groups. -/
theorem exists_equivariant_partialDiffeomorph_mfderiv_eq_of_homotopy {G : Type*} [Group G]
    [MulAction G M] [ContMDiffConstSMul I ∞ G M] [MulAction G N] [ContMDiffConstSMul I' ∞ G N]
    {θ : SmoothTwoForm I M} {σ : SmoothTwoForm I' N} (hθ : θ.IsClosed) (hσ : σ.IsClosed)
    (hθG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g) θ = θ)
    (hσG : ∀ g : G, SmoothForm.mpullback (fun y : N ↦ g • y) (contMDiff_const_smul g) σ = σ)
    (Ψ : PartialDiffeomorph I I' M N ∞) (hΨ : ContMDiff I I' ∞ Ψ)
    (hΨG : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (hΨs : ∀ g : G, ∀ x ∈ Ψ.source, g • x ∈ Ψ.source)
    {S : M × Icc (0 : ℝ) 1 → M} (hS : ContMDiff (I.prod (𝓡∂ 1)) I ∞ S) (hS₁ : ∀ x, S (x, 1) = x)
    (hS₀ : θ.IsSymplecticMapOn σ Ψ (range fun x ↦ S (x, 0)))
    (hSG : ∀ (g : G) x t, S (g • x, t) = g • S (x, t)) :
    ∃ Φ : PartialDiffeomorph I I' M N ∞,
      (∀ x, (∀ t, S (x, t) = x) → x ∈ Ψ.source → (σ.bilinFormAt (Ψ x)).Nondegenerate →
        x ∈ Φ.source ∧ Φ x = Ψ x ∧ mfderiv I I' Φ x = mfderiv I I' Ψ x) ∧
      (∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source ∧ Φ (g • x) = g • Φ x) ∧
      θ.IsSymplecticMapOn σ Φ Φ.source := by
  -- `Ψ^* σ` is a closed invariant form, agreeing with `θ` at the points `S(x, 0)`.
  have hd := hΨ.mdifferentiable (by simp)
  have hσ₁G (g : G) : SmoothForm.mpullback (fun x : M ↦ g • x) (contMDiff_const_smul g)
      (SmoothForm.mpullback Ψ hΨ σ) = SmoothForm.mpullback Ψ hΨ σ :=
    Subtype.ext ((SmoothForm.coe_mpullback _ _ _).trans
      (SmoothForm.mpullback_smul_mpullback_of_map_smul hΨ (hΨG g)
        ((SmoothForm.coe_mpullback _ _ _).symm.trans (congrArg Subtype.val (hσG g)))))
  have hS₀' (x : M) : (SmoothForm.mpullback Ψ hΨ σ).val (S (x, 0)) = θ.val (S (x, 0)) :=
    SmoothBundleForm.apply_eq_of_eval₂_eq fun v w ↦
      (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans (hS₀.apply ⟨x, rfl⟩ v w)
  -- Moser's argument for `θ` and `Ψ^* σ`, followed by `Ψ`.
  obtain ⟨Φ, hfix, hΦG, hΦσ⟩ := exists_equivariant_partialDiffeomorph_fix_mpullback_eq_of_homotopy
    hθ (hσ.mpullback Ψ hΨ) hθG hσ₁G hS hS₁ hS₀' hSG
  have hsrc : (Φ.trans Ψ).source = Φ.source ∩ Φ ⁻¹' Ψ.source := Φ.trans_source Ψ
  refine ⟨Φ.trans Ψ, fun x hx hxΨ hnd ↦ ?_, fun g x hx ↦ ?_, ?_⟩
  · -- `θ` is nondegenerate at `x`, where `dΨ` is invertible and carries `σ` to `θ`.
    have hinv := Ψ.isInvertible_mfderiv (by simp) hxΨ
    obtain ⟨hxΦ, hΦx, hdΦ⟩ := hfix x hx ((nondegenerate_bilinFormAt_iff_of_eval₂_mfderiv_eq
      ⟨hinv.injective, hinv.surjective⟩ (hS₀.apply ⟨x, hx 0⟩)).2 hnd)
    refine ⟨hsrc ▸ ⟨hxΦ, by rwa [mem_preimage, hΦx]⟩,
      by rw [PartialDiffeomorph.coe_trans, comp_apply, hΦx], ?_⟩
    rw [PartialDiffeomorph.coe_trans, mfderiv_comp x (hd _) (Φ.mdifferentiableAt (by simp) hxΦ),
      hΦx, hdΦ, ContinuousLinearMap.comp_id]
  · rw [hsrc] at hx ⊢
    rw [PartialDiffeomorph.coe_trans, comp_apply, comp_apply]
    obtain ⟨h₁, h₂⟩ := hΦG g x hx.1
    exact ⟨⟨h₁, by rw [mem_preimage, h₂]; exact hΨs g _ hx.2⟩, by rw [h₂, hΨG]⟩
  · rw [PartialDiffeomorph.coe_trans]
    exact ((isSymplecticMap_mpullback σ hΨ).isSymplecticMapOn univ).comp
      (hΦσ.mono (hsrc ▸ inter_subset_left)) (mapsTo_univ _ _) (fun _ _ ↦ hd _)
      fun _ hx ↦ Φ.mdifferentiableAt (by simp) (hsrc ▸ hx).1

end TauCeti.SmoothTwoForm
