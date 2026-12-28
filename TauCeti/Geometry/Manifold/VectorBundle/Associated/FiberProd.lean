/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# Smoothness of products of sections induced from a fibre product

Let `P`, `Q` and `R` be principal bundles over `B` with structure groups `G`, `H` and `K`, and let
`f : P ×_B Q → R` be a `C^n` fibrewise map. A continuous bilinear map `β : F₁ × F₂ → F₃` of
representations of `G`, `H` and `K` can induce fibrewise products
`Ψ([p, v], [q, w]) = [f(p, q), β(v, w)]` of the associated bundles `P ×_G F₁` and `Q ×_H F₂` with
values in `R ×_K F₃`. For instance the tensor product of a vector bundle with a line bundle has this
form. This file shows that such a product of `C^n` sections is `C^n`, and that a product of sections
differentiable at a point is differentiable there.

If `s` and `t` are local sections of `P` and `Q` with `σ = [s, v]` and `τ = [t, w]`, then
`Ψ(σ, τ) = [f(s, t), β(v, w)]`, and the coordinate of this class is that of `f(s, t)` acting on
`β(v, w)`. The analogue for bundles associated with a single principal bundle is
`ContMDiff.associatedBundleBilinearMap`.

## Main results

* `TauCeti.AssociatedBundle.mdifferentiableAt_of_apply_mk_mk_eq_mk`: products of sections
  differentiable at `x` are differentiable at `x`.
* `TauCeti.AssociatedBundle.contMDiffAt_of_apply_mk_mk_eq_mk`: products of sections `C^n` at `x` are
  `C^n` at `x`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §10.
-/

public section

open Bundle Filter Manifold MulOpposite TauCeti.PrincipalBundle
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold Topology

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω} {𝕜 B G H K F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners 𝕜 EH HH}
  [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  {EK : Type*} [NormedAddCommGroup EK] [NormedSpace 𝕜 EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners 𝕜 EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  {R : B → Type*} [TopologicalSpace (TotalSpace K R)] [∀ b, TopologicalSpace (R b)]
  [FiberBundle K R] [∀ b, MulAction Kᵐᵒᵖ (R b)] [PrincipalBundle K R]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [DistribMulAction G F₁] [ContinuousSMul G F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [DistribMulAction H F₂] [ContinuousSMul H F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] [DistribMulAction K F₃] [ContinuousSMul K F₃]
  {f : ∀ b, FiberProd P Q b → R b} (β : F₁ →L[𝕜] F₂ →L[𝕜] F₃)
  (Ψ : ∀ b, AssociatedBundle G P F₁ b → AssociatedBundle H Q F₂ b → AssociatedBundle K R F₃ b)

/-- The coordinate of the product `Ψ(σ, τ)` near `x` is `h • β(v, w)`, for the coordinates `v` of
`σ` and `w` of `τ` and a `C^n` function `h` with values in the structure group. -/
private theorem exists_eventually_trivializationAt_snd_eq_smul
    (hf : ContMDiff (IB.prod (IG.prod IH)) (IB.prod IK) n
      (fiberwiseMap (F := G × H) (F' := K) f))
    (hΨ : ∀ b (p : P b) (q : Q b) (v : F₁) (w : F₂),
      Ψ b (mk G p v) (mk H q w) = mk K (f b (FiberProd.mk p q)) (β v w))
    (σ : ∀ y, AssociatedBundle G P F₁ y) (τ : ∀ y, AssociatedBundle H Q F₂ y) (x : B) :
    ∃ h : B → K, ContMDiffAt IB IK n h x ∧ ∀ᶠ y in 𝓝 x,
      (trivializationAt F₃ (AssociatedBundle K R F₃) x ⟨y, Ψ y (σ y) (τ y)⟩).2 =
        h y • β (trivializationAt F₁ (AssociatedBundle G P F₁) x ⟨y, σ y⟩).2
          (trivializationAt F₂ (AssociatedBundle H Q F₂) x ⟨y, τ y⟩).2 := by
  have := fun b ↦ nonempty_fiber_of_nonempty G P b
  have := fun b ↦ nonempty_fiber_of_nonempty H Q b
  set s : ∀ y, P y := fun y ↦ (trivializationAt G P x).symm y 1
  set t : ∀ y, Q y := fun y ↦ (trivializationAt H Q x).symm y 1
  refine ⟨fun y ↦ (trivializationAt K R x ⟨y, f y (FiberProd.mk (s y) (t y))⟩).2, ?_, ?_⟩
  · -- The pair `(s, t)` is a section of the fibre product, `C^n` at `x`.
    have hst : ContMDiffAt IB (IB.prod (IG.prod IH)) n (fun y ↦
        ManifoldTotalSpace.homeomorph (G × H) (FiberProd P Q) ⟨y, FiberProd.mk (s y) (t y)⟩) x :=
      let : ∀ b, Zero (P b) := FiberProd.zeroFromOne (G := G)
      let : ∀ b, Zero (Q b) := FiberProd.zeroFromOne (G := H)
      ContMDiffAt.totalSpaceMk_prodMk (P := P) (Q := Q)
        (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm x (1 : G))
        (ManifoldTotalSpace.contMDiffAt_totalSpaceMk_trivializationAt_symm x (1 : H))
    have h := hf.contMDiffAt.comp x hst
    simp only [Function.comp_def, ManifoldTotalSpace.fiberwiseMap_homeomorph] at h
    exact (ManifoldTotalSpace.contMDiffAt_iff.1 h).2
  · filter_upwards [eventually_eq_mk_symm_one_trivializationAt_snd
      (mem_baseSet_trivializationAt G P x) σ, eventually_eq_mk_symm_one_trivializationAt_snd
      (mem_baseSet_trivializationAt H Q x) τ, (trivializationAt K R x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt K R x)] with y hσ hτ hy
    conv_lhs => rw [hσ, hτ, hΨ, trivializationAt_mk_snd hy]

include β in
/-- **Products of differentiable sections are differentiable.** Let `f : P ×_B Q → R` be a `C^1`
fibrewise map and `Ψ` a fibrewise product given in frames by
`Ψ([p, v], [q, w]) = [f(p, q), β(v, w)]`, for a continuous bilinear map `β`. If the sections `σ` of
`P ×_G F₁` and `τ` of `Q ×_H F₂` are differentiable at `x`, so is `Ψ(σ, τ)`. -/
theorem mdifferentiableAt_of_apply_mk_mk_eq_mk [ContMDiffSMul IK 𝓘(𝕜, F₃) 1 K F₃]
    (hf : ContMDiff (IB.prod (IG.prod IH)) (IB.prod IK) 1
      (fiberwiseMap (F := G × H) (F' := K) f))
    (hΨ : ∀ b (p : P b) (q : Q b) (v : F₁) (w : F₂),
      Ψ b (mk G p v) (mk H q w) = mk K (f b (FiberProd.mk p q)) (β v w))
    {σ : ∀ y, AssociatedBundle G P F₁ y} {τ : ∀ y, AssociatedBundle H Q F₂ y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F₁)) (fun y ↦ TotalSpace.mk' F₁ y (σ y)) x)
    (hτ : MDifferentiableAt IB (IB.prod 𝓘(𝕜, F₂)) (fun y ↦ TotalSpace.mk' F₂ y (τ y)) x) :
    MDifferentiableAt IB (IB.prod 𝓘(𝕜, F₃))
      (fun y ↦ TotalSpace.mk' F₃ y (Ψ y (σ y) (τ y))) x := by
  obtain ⟨h, hh, hcoord⟩ := exists_eventually_trivializationAt_snd_eq_smul β Ψ hf hΨ σ τ x
  rw [mdifferentiableAt_section_iff IB] at hσ hτ ⊢
  have hβ := (β.mdifferentiableAt.comp x hσ).clm_apply hτ
  exact (((ContMDiffSMul.contMDiff_smul (I := IK) (I' := 𝓘(𝕜, F₃)) (n := 1)).mdifferentiableAt
    one_ne_zero).comp x ((hh.mdifferentiableAt one_ne_zero).prodMk hβ)).congr_of_eventuallyEq hcoord

include β in
/-- **Products of `C^n` sections are `C^n`.** Let `f : P ×_B Q → R` be a `C^n` fibrewise map and `Ψ`
a fibrewise product given in frames by `Ψ([p, v], [q, w]) = [f(p, q), β(v, w)]`, for a continuous
bilinear map `β`. If the sections `σ` of `P ×_G F₁` and `τ` of `Q ×_H F₂` are `C^n` at `x`, so is
`Ψ(σ, τ)`. -/
theorem contMDiffAt_of_apply_mk_mk_eq_mk [ContMDiffSMul IK 𝓘(𝕜, F₃) n K F₃]
    (hf : ContMDiff (IB.prod (IG.prod IH)) (IB.prod IK) n
      (fiberwiseMap (F := G × H) (F' := K) f))
    (hΨ : ∀ b (p : P b) (q : Q b) (v : F₁) (w : F₂),
      Ψ b (mk G p v) (mk H q w) = mk K (f b (FiberProd.mk p q)) (β v w))
    {σ : ∀ y, AssociatedBundle G P F₁ y} {τ : ∀ y, AssociatedBundle H Q F₂ y} {x : B}
    (hσ : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₁)) n (fun y ↦ TotalSpace.mk' F₁ y (σ y)) x)
    (hτ : ContMDiffAt IB (IB.prod 𝓘(𝕜, F₂)) n (fun y ↦ TotalSpace.mk' F₂ y (τ y)) x) :
    ContMDiffAt IB (IB.prod 𝓘(𝕜, F₃)) n (fun y ↦ TotalSpace.mk' F₃ y (Ψ y (σ y) (τ y))) x := by
  obtain ⟨h, hh, hcoord⟩ := exists_eventually_trivializationAt_snd_eq_smul β Ψ hf hΨ σ τ x
  rw [contMDiffAt_section_iff] at hσ hτ ⊢
  exact (hh.smul ((β.contMDiff.contMDiffAt.comp x hσ).clm_apply hτ)).congr_of_eventuallyEq hcoord

end TauCeti.AssociatedBundle
