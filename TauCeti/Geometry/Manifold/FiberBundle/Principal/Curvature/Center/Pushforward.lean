/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pushforward
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Center.Projection

/-!
# Fixing the central part of a connection

Let `P → B` be a smooth principal `K`-bundle whose structure group `K` is a compact Lie group with
Lie algebra `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]`, and let `φ` be a homomorphism of Lie groups whose differential has
kernel `[𝔨, 𝔨]`, such as the determinant of `U(n)`. This file shows that fixing the pushforward of a
connection along `φ` fixes its central part: two connection forms on `P` have the same pushforward
exactly when their difference has values in the derived algebra `[𝔨, 𝔨]`.

## Main results

* `TauCeti.PrincipalBundle.pushforwardForm_eq_iff_adCenterProjection_sub_eq_zero`: two connection
  forms `A` and `A'` have the same pushforward along `φ` exactly when `p_𝔷 (A - A') = 0`.
* `TauCeti.PrincipalBundle.pushforwardForm_add_eq_iff_adCenterProjection_eq`: for a one-form `c`
  with central values, `A + η` has the pushforward of `A + c` exactly when `p_𝔷 η = c`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §6 and §9 (the splitting `𝔨 = 𝔷 ⊕ [𝔨, 𝔨]` and fixed
  determinants).
-/

public section

noncomputable section

open Bundle Manifold
open MulOpposite (op)
open TauCeti.ManifoldTotalSpace (fiberwiseMap)
open scoped ContDiff Manifold

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*} {P : B → Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [CompactSpace G]
  [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG] [PrincipalBundle G P]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH}
  {H : Type*} [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  [ContMDiffFiberBundle ∞ H Q IB IH]
  [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B] {f : ∀ b, P b → Q b}
  {hf : ContMDiff (IB.prod IG) (IB.prod IH) ∞ (fiberwiseMap (F := G) (F' := H) f)}
  {φ : G →* H}
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)

/-- **Fixing the pushforward of a connection along a homomorphism which only sees the centre.** Let
`φ : G → H` be a smooth homomorphism whose differential has kernel the derived algebra, such as the
determinant of `U(n)`, and `f : P → Q` a smooth map of principal bundles which is equivariant along
`φ`. Two connection forms `A` and `A'` on `P` have the same pushforward to `Q` exactly when the
tensorial one-form `A - A'` has values in the derived algebra. -/
theorem pushforwardForm_eq_iff_adCenterProjection_sub_eq_zero (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hker : ∀ ξ : GroupLieAlgebra IG G,
      φ.groupLieAlgebraMap IG IH ξ = 0 ↔ Lie.centerProjection IG G ξ = 0)
    {A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA' : IsConnectionForm A') :
    pushforwardForm IG IH f hf φ A = pushforwardForm IG IH f hf φ A' ↔
      adCenterProjection G P IB IG 1
        ⟨A - A', mem_adTensorialForms.2 (hA.isAdTensorialForm_sub hA')⟩ = 0 := by
  rw [hA.pushforwardForm_eq_pushforwardForm_iff hφ hfφ hA', ← sub_eq_zero, ← map_sub]
  -- The values of `dφ ∘ (A - A')`, read in the model spaces of the two groups.
  have hval (x : ManifoldTotalSpace G P) (v : Fin 1 → TangentSpace (IB.prod IG) x) :
      (SmoothForm.mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH) (A - A')).val x v =
        φ.groupLieAlgebraMap IG IH ((A - A').val x v) := by
    rw [SmoothForm.coe_mapCoeff (F := EG) (G := EH) (φ.groupLieAlgebraMap IG IH)]
    exact RoughForm.mapCoeff_apply (F := EG) (G := EH) _ _ x v
  simp only [Subtype.ext_iff, funext_iff, ContinuousAlternatingMap.ext_iff,
    adCenterProjection_val_apply]
  refine forall₂_congr fun x v ↦ ?_
  rw [hval]
  exact hker _

include hA in
/-- For a tensorial one-form `c` with central values, `A + η` has the same pushforward as `A + c`
along a homomorphism `φ` whose differential has kernel the derived algebra exactly when the central
part of `η` is `c`. -/
theorem pushforwardForm_add_eq_iff_adCenterProjection_eq (hφ : ContMDiff IG IH ∞ φ)
    (hfφ : ∀ b (p : P b) (g : G), f b (op g • p) = op (φ g) • f b p)
    (hker : ∀ ξ : GroupLieAlgebra IG G,
      φ.groupLieAlgebraMap IG IH ξ = 0 ↔ Lie.centerProjection IG G ξ = 0)
    {c : adTensorialForms G P IB IG 1} (hc : adCenterProjection G P IB IG 1 c = c)
    (η : adTensorialForms G P IB IG 1) :
    pushforwardForm IG IH f hf φ (A + (η : SmoothForm _ _ EG 1)) =
        pushforwardForm IG IH f hf φ (A + (c : SmoothForm _ _ EG 1)) ↔
      adCenterProjection G P IB IG 1 η = c := by
  rw [pushforwardForm_eq_iff_adCenterProjection_sub_eq_zero
    (hA.add_isAdTensorialForm (mem_adTensorialForms.1 η.property)) hφ hfφ hker
    (hA.add_isAdTensorialForm (mem_adTensorialForms.1 c.property)),
    show (⟨_, _⟩ : adTensorialForms G P IB IG 1) = η - c from
      Subtype.ext (by rw [Submodule.coe_sub, Submodule.coe_mk, add_sub_add_left_eq_sub]),
    map_sub, hc, sub_eq_zero]

end TauCeti.PrincipalBundle
