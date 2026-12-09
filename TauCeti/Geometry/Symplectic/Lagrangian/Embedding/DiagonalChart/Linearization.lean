/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.DiagonalChart
public import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# The Weinstein chart of the diagonal to first order at the identity

Let `σ` be a two-form on a manifold `M` and let `φ : U ≃ V` be a chart from an open set `U` of
`M × M` to an open set `V` of `T*M` which sends each diagonal point `(x, x)` to the zero covector
at `x`, with normal identification `(u, v) ↦ σ(·, v - u)` at `(x, x)`: the vertical part of
`dφ(u, v)` in the splitting `T_(0_x)(T*M) ≅ T_x M × T*_x M` is the covector `σ(·, v - u)`. The
Weinstein chart of the diagonal of a compact symplectic manifold is such a chart
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_diagonal`). In it, a map
`k` of `M` close to the identity is read as the one-form `θ` whose graph `φ` carries onto the graph
of `k` (`Diffeomorph.exists_contMDiff_symm_section_eq_graph`).

This file computes that reading to first order at the identity. Let `k_p` be a family of maps of
`M`, differentiable in `(p, x)`, with `k_{p₀} = id`, and let `θ_p` be covectors at `x`, with
`θ_{p₀} = 0`, whose images `φ⁻¹(θ_p)` lie on the graphs of the `k_p`. Then the curve `θ` in `T*M`
has vertical velocity at `p₀`, and

`dθ/dp (p₀) = -σ♭(dk/dp (p₀) x) = σ(·, dk/dp (p₀) x)`

(`Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_eq_graph`): the chart linearizes
at the identity to its normal identification, applied to the infinitesimal motion of `x`. Indeed
the point `φ⁻¹(θ_p) = (a_p, k_p a_p)` of the graph of `k_p` moves at `p₀` with velocity
`(da, dk x + da)`, since `k_{p₀}` is the identity, and the normal identification reads the
difference `dk x` of its two components.

For the time-`ε` maps `ψ_ε` of a smooth vector field `X`, the infinitesimal motion is `X`, so the
covectors `θ_ε` at `x` reading the graphs of the `ψ_ε` satisfy

`θ_ε = -ε (ι_X σ)_x + O(ε²)`

(`Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_degreeOneEquiv_interiorₗ`), and the chart
coordinate `η_ε = -θ_ε` is `ε ι_X σ + O(ε²)`. For a closed one-form `θ_ε` whose multiples
`t θ_ε`, `t ∈ [0, 1]`, have graphs carried by `φ⁻¹` onto the graphs of a diffeotopy, that
diffeotopy has flux `-[θ_ε] = [η_ε]` (`Diffeomorph.flux_eq_neg_of_symm_section_smul_eq_graph`),
while for a complete symplectic vector field `X` the path `t ↦ ψ_(t ε)` has flux `ε [ι_X σ]`
(`TauCeti.Diffeotopy.flux_globalFlowDiffeotopy`): the first-order term `ε ι_X σ` of the chart
coordinate represents the flux of the flow. The sign is fixed by the order
`v - u` of the normal identification. A chart whose normal identification is `σ(·, u - v)` has
normal identification `(-σ)(·, v - u)`, so the results apply to it with `-σ` in place of `σ`, and
the first-order term changes sign.

## Main results

* `Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_eq_graph`: the covectors
  reading a family of maps through the identity have velocity `-σ♭` of the infinitesimal motion.
* `Diffeomorph.zeroSectionTangentEquiv_mfderiv_eq_neg_degreeOneEquiv_interiorₗ`: the covectors
  reading the time-`ε` maps of a vector field `X` have velocity `-ι_X σ` at `ε = 0`.

## References

* A. Banyaga, *Sur la structure du groupe des difféomorphismes qui préservent une forme
  symplectique*, Commentarii Mathematici Helvetici 53 (1978), 174–227, Section II.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the Weinstein chart of the diagonal and the flux homomorphism).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {U : Opens (M × M)} {V : Opens (CotangentBundle I M)}
  (φ : U ≃ₘ⟮I.prod I, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ V)
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]

omit [IsManifold I ∞ M] in
/-- A differentiable curve `G p = (a_p, k_p a_p)` on the graphs of a family of maps `k_p` with
`k_{p₀} = id` has velocity at `p₀` whose two components differ by the infinitesimal motion
`dk(ξ) a_{p₀}`. -/
private theorem snd_sub_fst_mfderiv_of_snd_eq {G : P → M × M} {p₀ : P}
    (hG : MDifferentiableAt IP (I.prod I) G p₀) {a : M} (ha : (G p₀).1 = a) {k : P → M → M}
    (hk : MDifferentiableAt (IP.prod I) I (fun q : P × M ↦ k q.1 q.2) (p₀, a))
    (hk₀ : ∀ y, k p₀ y = y) (hGk : ∀ p, (G p).2 = k p (G p).1) {ξ : TangentSpace IP p₀}
    {w : TangentSpace (I.prod I) (G p₀)} (hw : mfderiv IP (I.prod I) G p₀ ξ = w) :
    w.2 - w.1 = mfderiv IP I (fun p ↦ k p a) p₀ ξ := by
  subst ha hw
  set D := mfderiv IP (I.prod I) G p₀
  have hD : HasMFDerivAt IP (I.prod I) G p₀ D := hG.hasMFDerivAt
  -- The second component of `G` is `K ∘ F`, for `K (p, y) = k p y` and `F p = (p, a_p)`.
  have hF := (hasMFDerivAt_id p₀).prodMk ((hasMFDerivAt_fst (G p₀)).comp p₀ hD)
  have hKF := hk.hasMFDerivAt.comp p₀ hF
  have hsnd := (hasMFDerivAt_snd (G p₀)).comp p₀ hD
  have hfun : Prod.snd ∘ G = (fun q : P × M ↦ k q.1 q.2) ∘ fun p ↦ (id p, (Prod.fst ∘ G) p) :=
    funext hGk
  rw [hfun] at hsnd
  have h := DFunLike.congr_fun (hsnd.mfderiv.symm.trans hKF.mfderiv) ξ
  -- Split the derivative of `K` at `(p₀, a_{p₀})` into its two partial derivatives; the second
  -- is the identity, since `k_{p₀} = id`.
  have hsplit : mfderiv (IP.prod I) I (fun q : P × M ↦ k q.1 q.2) (p₀, (G p₀).1)
      ((ξ, (D ξ).1) : EP × E) =
      mfderiv IP I (fun z ↦ k z (G p₀).1) p₀ ξ + mfderiv I I (fun y ↦ k p₀ y) (G p₀).1 (D ξ).1 :=
    mfderiv_prod_eq_add_apply hk
  have hpart : mfderiv I I (fun y ↦ k p₀ y) (G p₀).1 (D ξ).1 = (D ξ).1 := by
    rw [show (fun y ↦ k p₀ y) = id from funext hk₀, mfderiv_id]
    rfl
  exact sub_eq_of_eq_add (h.trans (hsplit.trans (congrArg (_ + ·) hpart)))

/-- At a diagonal point where `φ` has normal identification `(u, v) ↦ σ(·, v - u)`, the vertical
part of `dφ(w)` is `-σ♭(w₂ - w₁)`. -/
private theorem snd_zeroSectionTangentEquiv_mfderiv_eq_neg_flat {x : M} (hU : (x, x) ∈ U)
    (hφd : ∀ u v w : TangentSpace I x,
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), hU⟩
          ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
        SmoothBundleForm.eval₂ σ x w (v - u))
    {y : U} (hy : y = ⟨(x, x), hU⟩) (w : TangentSpace (I.prod I) (y : M × M))
    {v : TangentSpace I x} (hv : w.2 - w.1 = v) :
    (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
      (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
      (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ y w)).2 = -σ.flat x v := by
  subst hy hv
  refine ContinuousLinearMap.ext fun w' ↦ ?_
  have h := hφd w.1 w.2 w'
  rw [Manifold.tangentSpaceProdEquiv_symm_apply] at h
  exact h.trans ((SmoothBundleForm.eval₂_swap σ x w' _).trans
    (congrArg Neg.neg (SmoothTwoForm.flat_apply σ x _ w').symm))

/-- **The Weinstein chart of the diagonal linearizes at the identity to its normal
identification.** Let `φ : U ≃ V` be a chart from an open set of `M × M` to an open set of `T*M`
sending `(x, x)` to the zero covector at `x`, whose differential at `(x, x)` has vertical part
`(u, v) ↦ σ(·, v - u)`. Let `k_p` be a family of maps of `M`, differentiable in `(p, x)` at
`(p₀, x)`, with `k_{p₀} = id`, and let `θ_p` be covectors at `x`, a curve in `T*M` differentiable
at `p₀` with `θ_{p₀} = 0`, such that `φ⁻¹(θ_p)` lies on the graph of `k_p` for every `p`. Then the
velocity of `θ` at `p₀` is the vertical vector `-σ♭` of the infinitesimal motion of `x`: in the
splitting `T_(0_x)(T*M) ≅ T_x M × T*_x M` it is `(0, -σ♭(dk(ξ) x)) = (0, σ(·, dk(ξ) x))`. -/
theorem zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_eq_graph {x : M} (hU : (x, x) ∈ U)
    (hφx : (φ ⟨(x, x), hU⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφd : ∀ u v w : TangentSpace I x,
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), hU⟩
          ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
        SmoothBundleForm.eval₂ σ x w (v - u))
    {θ : P → TangentSpace I x →L[ℝ] ℝ} {p₀ : P}
    (hθ : MDifferentiableAt IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ p)) p₀)
    (hθ₀ : θ p₀ = 0)
    (hθV : ∀ p, TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ p) ∈ V)
    {k : P → M → M} (hk : MDifferentiableAt (IP.prod I) I (fun q : P × M ↦ k q.1 q.2) (p₀, x))
    (hk₀ : ∀ y, k p₀ y = y)
    (hθk : ∀ p, (φ.symm ⟨_, hθV p⟩ : M × M).2 = k p (φ.symm ⟨_, hθV p⟩ : M × M).1)
    (ξ : TangentSpace IP p₀) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (θ p)) p₀ ξ) =
      (0, -σ.flat x (mfderiv IP I (fun p ↦ k p x) p₀ ξ)) := by
  set c := fun p ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
    (θ p)
  -- The curve stays in the fibre over `x`, so its velocity has no base component.
  have hbase : (mfderiv IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) c p₀ ξ).1 = 0 := by
    have h := (TauCeti.Manifold.hasMFDerivAt_totalSpace_iff.1 hθ.hasMFDerivAt).1
    exact DFunLike.congr_fun (h.mfderiv.symm.trans (hasMFDerivAt_const x p₀).mfderiv) ξ
  -- The point `g p = φ⁻¹(θ_p)` of the graph of `k_p`, as a point of `U`.
  set g : P → U := fun p ↦ φ.symm ⟨_, hθV p⟩
  have hgd : MDifferentiableAt IP (I.prod I) g p₀ :=
    MDifferentiableAt.comp p₀ ((φ.symm.contMDiff _).mdifferentiableAt (by simp))
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.1 hθ)
  have hg₀ : g p₀ = ⟨(x, x), hU⟩ := by
    have hV₀ : (⟨_, hθV p₀⟩ : V) = φ ⟨(x, x), hU⟩ :=
      Subtype.ext <| (congrArg (TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x) hθ₀).trans hφx.symm
    exact (congrArg φ.symm hV₀).trans (φ.symm_apply_apply _)
  -- The curve of covectors is `φ ∘ g`, so its velocity is `dφ` of the velocity of `g`.
  have hcg : c = (Subtype.val : V → CotangentBundle I M) ∘ (φ ∘ g) :=
    funext fun p ↦ by simp [c, g]
  have hdc : mfderiv IP (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) c p₀ ξ =
      mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ (g p₀)
        (mfderiv IP (I.prod I) g p₀ ξ) := by
    rw [hcg]
    exact (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := φ ∘ g) ξ).trans
      (mfderiv_comp_apply p₀ (φ.contMDiff.mdifferentiableAt (by simp)) hgd ξ)
  -- The two components of the velocity of `g` differ by the infinitesimal motion of `x`.
  set w := mfderiv IP (I.prod I) g p₀ ξ
  have hdiff : w.2 - w.1 = mfderiv IP I (fun p ↦ k p x) p₀ ξ :=
    snd_sub_fst_mfderiv_of_snd_eq (G := Subtype.val ∘ g)
      (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff.2 hgd)
      (by simp only [Function.comp_apply, hg₀]) hk hk₀ hθk
      (TauCeti.Manifold.mfderiv_subtype_val_comp_apply ξ)
  refine Prod.ext ((congrArg Prod.fst
    (TauCeti.Bundle.zeroSectionTangentEquiv_apply (I := I) x _)).trans hbase) ?_
  rw [hdc]
  exact snd_zeroSectionTangentEquiv_mfderiv_eq_neg_flat φ hU hφd hg₀ w hdiff

/-- **The Weinstein chart of the diagonal to first order along a flow.** Let `φ : U ≃ V` be a
chart from an open set of `M × M` to an open set of `T*M` sending `(x, x)` to the zero covector at
`x`, with normal identification `(u, v) ↦ σ(·, v - u)` at `(x, x)`, as the Weinstein chart of the
diagonal is. Let `X` be a smooth vector field with time-`ε` maps `ψ_ε`, and let `θ_ε`, for `ε` in
an open neighbourhood `W` of `0`, be covectors at `x`, a curve in `T*M` differentiable at `0` with
`θ_0 = 0`, such that `φ⁻¹(θ_ε)` lies on the graph of `ψ_ε` for every `ε`. Then
`θ_ε = -ε (ι_X σ)_x + O(ε²)`: at `ε = 0` the curve `θ` has velocity the vertical vector
`-(ι_X σ)_x`. The one-forms reading the graphs of the `ψ_ε` in the chart
(`Diffeomorph.exists_contMDiff_symm_section_eq_graph`) give such curves at every `x`. -/
theorem zeroSectionTangentEquiv_mfderiv_eq_neg_degreeOneEquiv_interiorₗ [CompleteSpace E]
    [T2Space M] [BoundarylessManifold I M] {x : M} (hU : (x, x) ∈ U)
    (hφx : (φ ⟨(x, x), hU⟩ : CotangentBundle I M) =
      zeroSection (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
    (hφd : ∀ u v w : TangentSpace I x,
      (TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv (I.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) φ ⟨(x, x), hU⟩
          ((Manifold.tangentSpaceProdEquiv (x, x)).symm (u, v)))).2 w =
        SmoothBundleForm.eval₂ σ x w (v - u))
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) {W : Opens ℝ} (h0 : (0 : ℝ) ∈ W)
    {θ : W → TangentSpace I x →L[ℝ] ℝ}
    (hθ : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun ε ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ ε))
      ⟨0, h0⟩)
    (hθ₀ : θ ⟨0, h0⟩ = 0)
    (hθV : ∀ ε, TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ ε) ∈ V)
    (hθψ : ∀ ε, (φ.symm ⟨_, hθV ε⟩ : M × M).2 = flowOf X ε (φ.symm ⟨_, hθV ε⟩ : M × M).1) :
    TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E →L[ℝ] ℝ)
        (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        (mfderiv 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
          (fun ε ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
            (θ ε)) ⟨0, h0⟩ (1 : ℝ)) =
      (0, -SmoothForm.degreeOneEquiv (σ.interiorₗ X) x) := by
  have hv : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 fun y ↦ (⟨y, X y⟩ : TangentBundle I M) :=
    X.contMDiff.of_le (by simp)
  -- The time-`ε` maps form a family through the identity, differentiable at `(0, x)`.
  have hk : MDifferentiableAt (𝓘(ℝ).prod I) I (fun q : W × M ↦ flowOf X (q.1 : ℝ) q.2)
      (⟨0, h0⟩, x) :=
    (mdifferentiableAt_flowOf_prod hv (mem_flowDomain_zero (hv x))).comp (⟨0, h0⟩, x)
      (((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiableAt
        one_ne_zero)
  -- The infinitesimal motion of `x` is `X x`.
  have hX : mfderiv 𝓘(ℝ) I (fun ε : W ↦ flowOf X (ε : ℝ) x) ⟨0, h0⟩ (1 : ℝ) = X x :=
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (f := fun t : ℝ ↦ flowOf X t x)
      (x := ⟨0, h0⟩) (1 : ℝ)).trans ((mfderiv_flowOf_trajectory_zero_apply hv x 1).trans
        (one_smul ℝ _))
  refine (zeroSectionTangentEquiv_mfderiv_eq_neg_flat_of_symm_eq_graph φ hU hφx hφd hθ hθ₀ hθV
    hk (flowOf_zero X) hθψ (1 : ℝ)).trans ?_
  rw [SmoothTwoForm.degreeOneEquiv_interiorₗ]
  exact congrArg (fun v : TangentSpace I x ↦ ((0 : TangentSpace I x), -σ.flat x v)) hX

end Diffeomorph
