/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Curvature.Central

/-!
# Naturality of the central curvature form

Let `P → B` be a smooth principal `G`-bundle and `Q → B'` a smooth principal `H`-bundle, and let
`Φ` be a smooth map between their total spaces covering a smooth map `f : B → B'`. For connection
forms `A` on `P` and `A'` on `Q`, and continuous linear maps `L : 𝔤 → F` and `L' : 𝔥 → F` invariant
under the adjoint actions, the central curvature forms
(`TauCeti.PrincipalBundle.IsConnectionForm.curvaturePairing`) satisfy

`f^* c_{L'}(A') = c_L(A)`  whenever  `Φ^* (L' ∘ A') = L ∘ A`,

since both forms pull back to `d(L ∘ A)` on the total space of `P`. For a map `Φ` of principal
`G`-bundles and `A = Φ^* A'` this is `f^* c_L(A') = c_L(Φ^* A')`. For a map `Φ` over the identity of
the base, equivariant along a homomorphism `φ : G → H`, and a connection form `A'` with
`Φ^* A' = dφ ∘ A`, such as the pushforward of `A`, it is `c_{L'}(A') = c_{L' ∘ dφ}(A)`.

In degree one this needs less than the naturality of Chern–Weil forms
(`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_chernWeilForm_of_eq_mapCoeff`): only the
images of the connection forms under `L` and `L'` are compared, because these linear maps vanish on
brackets.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_curvaturePairing_of_mapCoeff_eq`:
  `f^* c_{L'}(A') = c_L(A)` if `Φ^* (L' ∘ A') = L ∘ A`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mpullback_curvaturePairing`:
  `f^* c_L(A') = c_L(Φ^* A')` for a map of principal `G`-bundles.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter XII, §1 (naturality of the Weil homomorphism).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle.IsConnectionForm

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B B' G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
  {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'} [IB'.Boundaryless]
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : B → B'}
  {β : EG →L[ℝ] EG →L[ℝ] EG} {L : EG →L[ℝ] F} {hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆}
  {hL : ∀ (g : G) (X : EG), L (Lie.adjointContinuousLinearMap (I := IG) g X) = L X}

/-- **Naturality of the central curvature form.** Let `Φ` be a smooth map from the total space of a
principal `G`-bundle `P` to that of a principal `H`-bundle `Q`, covering `f : B → B'`. If connection
forms `A` on `P` and `A'` on `Q` satisfy `Φ^* (L' ∘ A') = L ∘ A`, then `f^* c_{L'}(A') = c_L(A)`. -/
theorem mpullback_curvaturePairing_of_mapCoeff_eq {H : Type*}
    {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
    [Group H] [TopologicalSpace H] [ChartedSpace HH H] [LieGroup IH ∞ H]
    {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
    [ContMDiffFiberBundle ∞ H Q IB' IH]
    {β' : EH →L[ℝ] EH →L[ℝ] EH} {L' : EH →L[ℝ] F}
    {hβ' : ∀ a b : GroupLieAlgebra IH H, β' a b = ⁅a, b⁆}
    {hL' : ∀ (h : H) (X : EH), L' (Lie.adjointContinuousLinearMap (I := IH) h X) = L' X}
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}
    {A' : SmoothForm (IB'.prod IH) (ManifoldTotalSpace H Q) EH 1}
    (hA : IsConnectionForm A) (hA' : IsConnectionForm A')
    {Φ : ManifoldTotalSpace G P → ManifoldTotalSpace H Q}
    (hΦ : ContMDiff (IB.prod IG) (IB'.prod IH) ∞ Φ) (hf : ContMDiff IB IB' ∞ f)
    (hΦf : ∀ x, proj H Q (Φ x) = f (proj G P x))
    (hLA : SmoothForm.mpullback Φ hΦ (SmoothForm.mapCoeff L' A') = SmoothForm.mapCoeff L A) :
    SmoothForm.mpullback f hf (hA'.curvaturePairing hβ' hL') = hA.curvaturePairing hβ hL := by
  rw [eq_curvaturePairing_iff, ← mpullback_proj_curvaturePairing (hβ := hβ) (hL := hL) hA,
    mpullback_proj_curvaturePairing_eq_mextDerivₗ, ← hLA, SmoothForm.mextDerivₗ_mpullback,
    ← mpullback_proj_curvaturePairing_eq_mextDerivₗ (hβ := hβ') (hL := hL') hA']
  exact SmoothForm.mpullback_mpullback_of_comp_eq (ManifoldTotalSpace.contMDiff_proj ∞ G P IB IG)
    hf hΦ (ManifoldTotalSpace.contMDiff_proj ∞ H Q IB' IH) (funext fun x ↦ (hΦf x).symm) _

/-- **The central curvature form is natural for maps of principal bundles.** For a smooth map `Φ` of
principal `G`-bundles over `f : B → B'` such that `Φ^* A'` is a connection form (for example, `Φ`
equivariant), the central curvature forms satisfy `f^* c_L(A') = c_L(Φ^* A')`. -/
theorem mpullback_curvaturePairing {Q : B' → Type*} [TopologicalSpace (TotalSpace G Q)]
    [∀ b, TopologicalSpace (Q b)] [FiberBundle G Q] [∀ b, MulAction Gᵐᵒᵖ (Q b)]
    [PrincipalBundle G Q] [ContMDiffFiberBundle ∞ G Q IB' IG]
    {A' : SmoothForm (IB'.prod IG) (ManifoldTotalSpace G Q) EG 1} (hA' : IsConnectionForm A')
    {Φ : ManifoldTotalSpace G P → ManifoldTotalSpace G Q}
    (hΦ : ContMDiff (IB.prod IG) (IB'.prod IG) ∞ Φ) (hf : ContMDiff IB IB' ∞ f)
    (hΦf : ∀ x, proj G Q (Φ x) = f (proj G P x))
    (hA : IsConnectionForm (SmoothForm.mpullback Φ hΦ A')) :
    SmoothForm.mpullback f hf (hA'.curvaturePairing hβ hL) = hA.curvaturePairing hβ hL :=
  mpullback_curvaturePairing_of_mapCoeff_eq hA hA' hΦ hf hΦf
    (SmoothForm.mpullback_mapCoeff L Φ hΦ A')

end TauCeti.PrincipalBundle.IsConnectionForm
