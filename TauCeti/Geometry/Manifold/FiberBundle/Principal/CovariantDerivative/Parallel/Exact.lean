/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.CovariantDerivative.Parallel.Frame
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Manifold.DifferentialForm.Poincare

/-!
# Local exactness of the covariant derivative on one-forms

Let `A` be a connection form on a smooth principal `G`-bundle `P → B` whose curvature takes values
fixed by the adjoint action, for instance a flat connection, and let `κ` be a symmetric
nondegenerate bilinear form on the Lie algebra `𝔤` invariant under the adjoint action. The twisted
de Rham complex `d_A` of tensorial forms of type `Ad` is then locally exact in degree one: a
tensorial one-form `a` with `d_A a = 0` is, over a neighbourhood of any point of the base, `d_A η`
for a section `η` of the adjoint bundle `ad P`
(`TauCeti.PrincipalBundle.exists_eventually_adCovariantDeriv_val_eq`).

In a local parallel frame `v ↦ ζ_v` of `ad P`
(`TauCeti.PrincipalBundle.IsConnectionForm.exists_parallelFrame_of_forall_adjoint`), `a` is
`Σ_j (π^* α_j) ζ_{e_j}` for the real one-forms `α_j = κ(a, ζ_{e'_j})`, where `e'` is the `κ`-dual
basis of a basis `e`. These are closed, since the frame is parallel, so they have local primitives
`h_j` by the Poincaré lemma, and `η = Σ_j (π^* h_j) ζ_{e_j}`
(`TauCeti.PrincipalBundle.gaugeCovariantDeriv_baseFormSMul_apply`).

## Main results

* `TauCeti.PrincipalBundle.exists_eventually_adCovariantDeriv_val_eq`: a tensorial one-form `a`
  with `d_A a = 0` is locally `d_A η` for a section `η` of `ad P`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §7 (cohomology with
  values in a flat bundle).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  [IB.Boundaryless] [IG.Boundaryless] [FiniteDimensional ℝ EB] [T2Space B]
  [FiniteDimensional ℝ EG]
  {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)
  {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

include hκ in
/-- **Local primitives for the covariant derivative.** Let the curvature of `A` take values fixed
by the adjoint action. A tensorial one-form `a` with `d_A a = 0` is `d_A η` over a neighbourhood of
any point of the base, for a section `η` of `ad P`. In a parallel frame `ζ_v` near the point,
`a = Σ_j (π^* α_j) ζ_{e_j}` for the real one-forms `α_j = κ(a, ζ_{e'_j})`, where `e'` is the
`κ`-dual basis of `e`. They are closed near the point, and `η = Σ_j (π^* h_j) ζ_{e_j}` for local
primitives `h_j`. -/
theorem exists_eventually_adCovariantDeriv_val_eq (hκs : ∀ u v, κ u v = κ v u)
    (hκ' : ∀ u, (∀ z, κ u z = 0) → u = 0) (hA : IsConnectionForm A)
    (hF : ∀ (g : G) x v, Lie.adjointContinuousLinearMap (I := IG) g
      ((gaugeCurvature β A).val x v) = (gaugeCurvature β A).val x v)
    {a : adTensorialForms G P IB IG 1} (ha : a ∈ LinearMap.ker (adCovariantExtDeriv hβ hA))
    (b₀ : B) :
    ∃ η : adTensorialForms G P IB IG 0, ∀ᶠ b in 𝓝 b₀, ∀ x, proj G P x = b →
      (adCovariantDeriv hβ hA η : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x =
        (a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x := by
  obtain ⟨U, hU, hbU, -, Z, hframe, hpar⟩ :=
    hA.exists_parallelFrame_of_forall_adjoint hβ hF (b₀ := b₀) univ_mem
  have hN : κ.toBilinForm.Nondegenerate := .ofSeparatingLeft hκ'
  set e := Module.finBasis ℝ EG
  set e' := κ.toBilinForm.dualBasis hN e with he'
  -- The coefficients `α_j` are closed over `U`, since the frame is parallel there.
  let α (j) : SmoothForm IB B ℝ 1 := adPairing κ hκ a (Z (e' j))
  have hα (j) (b : B) (hb : b ∈ U) : mextDeriv (α j).val b = 0 := by
    have h := adPairing_adCovariantExtDeriv hβ hκ hκs hA a (Z (e' j))
    rw [LinearMap.mem_ker.1 ha, map_zero, LinearMap.zero_apply] at h
    have h0 : (adPairing κ hκ (-adCovariantDeriv hβ hA (Z (e' j))) a).val b = 0 :=
      adPairing_val_eq_zero fun x hx ↦ .inl (by
        rw [Submodule.coe_neg, Submodule.coe_neg, Pi.neg_apply, coe_adCovariantDeriv,
          hpar (e' j) x (hx ▸ hb), neg_zero])
    have h1 := congrFun (congrArg Subtype.val h) b
    simp only [Submodule.coe_add, Pi.add_apply, h0, add_zero, mextDerivₗ_apply, Submodule.coe_zero,
      Pi.zero_apply] at h1
    exact h1.symm
  -- Local primitives `h_j` of the `α_j`.
  choose V hV ψ hψ hdψ using fun j ↦ exists_mextDeriv_eq_nhds (I := IB) (r := ⊤) le_top
    (α j).isSmoothForm (x := b₀) (Filter.mem_of_superset (hU.mem_nhds hbU) (hα j))
  let h (j) : SmoothForm IB B ℝ 0 := ⟨ψ j, (hψ j).mem_smoothBundleForms⟩
  refine ⟨∑ j, baseFormSMul (h j) (Z (e j)), ?_⟩
  filter_upwards [hU.mem_nhds hbU, Filter.iInter_mem.2 hV] with b hb hbV x hx
  subst hx
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  -- The value of a sum of forms is the sum of the values.
  rw [map_sum, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply, _root_.sum_apply]
  obtain ⟨g, hg⟩ := hframe x hb
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Lie.sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq hκ hκs hN e g
      ((a : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1).val x v))
  -- `d_A ((π^* h_j) ζ_{e_j}) = (π^* α_j) ζ_{e_j}` at `x`.
  refine ((congrArg (fun θ ↦ θ.val x v) (coe_adCovariantDeriv hβ hA _)).trans
    (gaugeCovariantDeriv_baseFormSMul_apply (h j) (Z (e j)) (hpar (e j) x hb) v)).trans ?_
  rw [baseFormSMul_apply, mextDerivₗ_apply, hdψ j _ (mem_iInter.1 hbV j), hg]
  refine congrArg (· • _) ?_
  refine ((adPairing_apply_mfderiv (k := 1) (l := 0) (hκ := hκ) (η := a) (η' := Z (e' j)) x
    v).trans (SmoothForm.wedgeWith_apply_zero_right _ _ _ x v)).trans ?_
  rw [hg, he']
  -- The two sides differ only in the types read through `adPairing_apply_mfderiv`: its tangent
  -- vectors are indexed by `Fin (1 + 0)` and its value lies in the fibre
  -- `Bundle.Trivial B ℝ (π x)`, which are `Fin 1` and `ℝ` by definition.
  rfl

end TauCeti.PrincipalBundle
