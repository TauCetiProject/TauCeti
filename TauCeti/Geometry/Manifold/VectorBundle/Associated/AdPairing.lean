/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.AdPairing
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.BilinMap
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Exterior
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Metric

/-!
# The invariant pairing of one-forms with values in the adjoint bundle

Let `P → B` be a principal `G`-bundle and `κ` a bilinear form on the Lie algebra `𝔤` which is
invariant under the adjoint action. It induces a smooth fibre pairing on the adjoint bundle
(`TauCeti.AssociatedBundle.adPairingSection`), with `κ ([p, u], [p, v]) = κ (u, v)`. The invariant
pairing `κ(a ∧ b)` of two tensorial one-forms on the total space
(`TauCeti.PrincipalBundle.adPairing`), a real two-form on `B`, is the wedge of the corresponding
`ad(P)`-valued one-forms for this fibre pairing.

## Main definitions

* `TauCeti.AssociatedBundle.adPairingSection`: the fibre pairing on `ad(P)` induced by `κ`.

## Main results

* `TauCeti.AssociatedBundle.adPairingSection_innerSL`: for an `Ad`-invariant inner product on `𝔤`,
  the induced fibre pairing is the fibre inner product.
* `TauCeti.PrincipalBundle.adPairing_apply_one_one`: the value
  `κ(a ∧ b) (u, v) = κ (α u, β v) - κ (α v, β u)`, where `α` and `β` are the `ad(P)`-valued forms of
  `a` and `b`.

## References

* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615, §3 (the invariant pairing of `ad P`-valued forms).
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold
open TauCeti.Lie (AdjointModule)

namespace TauCeti.AssociatedBundle

open PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [LieGroup IG ∞ G] {κ : EG →L[ℝ] EG →L[ℝ] ℝ}
  (hκ : ∀ (g : G) (u v : EG), κ (Lie.adjointContinuousLinearMap (I := IG) g u)
    (Lie.adjointContinuousLinearMap (I := IG) g v) = κ u v)

variable (IG G κ) in
/-- The bilinear form `κ` on the Lie algebra, read on the adjoint module. -/
private def adjointModuleForm : AdjointModule IG G →L[ℝ] AdjointModule IG G →L[ℝ] ℝ :=
  κ.bilinearComp (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap
    (AdjointModule.of (I := IG) (G := G)).symm.toContinuousLinearMap

private theorem adjointModuleForm_of_of (u v : EG) :
    adjointModuleForm G IG κ (AdjointModule.of (I := IG) (G := G) u)
      (AdjointModule.of (I := IG) (G := G) v) = κ u v :=
  -- `AdjointModule.of.symm` lands in the type synonym `GroupLieAlgebra IG G` of `EG`, so
  -- `bilinearComp_apply` does not rewrite in the goal; it is used as the first link instead.
  (ContinuousLinearMap.bilinearComp_apply ..).trans <| congrArg₂ (κ · ·)
    (AdjointModule.of.symm_apply_apply u) (AdjointModule.of.symm_apply_apply v)

include hκ in
/-- On the adjoint module `κ` is invariant under the action of `G`. -/
private theorem adjointModuleForm_smul_smul (g : G) (u v : AdjointModule IG G) :
    adjointModuleForm G IG κ (g • u) (g • v) = adjointModuleForm G IG κ u v := by
  obtain ⟨u, rfl⟩ := AdjointModule.of.surjective u
  obtain ⟨v, rfl⟩ := AdjointModule.of.surjective v
  rw [AdjointModule.smul_of, AdjointModule.smul_of]
  exact (adjointModuleForm_of_of (EG := EG) (κ := κ) _ _).trans
    ((hκ g u v).trans (adjointModuleForm_of_of (EG := EG) (κ := κ) u v).symm)

variable (IB P κ) in
/-- The **fibre pairing on the adjoint bundle** induced by a bilinear form `κ` on the Lie algebra
which is invariant under the adjoint action, as a smooth section. -/
def adPairingSection :
    Cₛ^∞⟮IB; AdjointModule IG G →L[ℝ] AdjointModule IG G →L[ℝ] ℝ,
      fun b ↦ AdjointBundle IG G P b →L[ℝ] AdjointBundle IG G P b →L[ℝ] Trivial B ℝ b⟯ :=
  bilinMapSection ∞ IB P (adjointModuleForm G IG κ) (adjointModuleForm_smul_smul hκ)

/-- The fibre pairing on `ad(P)` in a principal frame: `κ ([p, u], [p, v]) = κ (u, v)`. -/
@[simp]
theorem adPairingSection_mk_mk {b : B} (p : P b) (u v : EG) :
    adPairingSection IB P κ hκ b (mk G p (AdjointModule.of (I := IG) (G := G) u))
      (mk G p (AdjointModule.of (I := IG) (G := G) v)) = κ u v := by
  rw [adPairingSection, bilinMapSection_apply_apply,
    bilinMap_mk (adjointModuleForm_smul_smul hκ), adjointModuleForm_of_of]

/-- The fibre pairing on `ad(P)` induced by an `Ad`-invariant inner product on the Lie algebra is
the fibre inner product. -/
theorem adPairingSection_innerSL {EG : Type*} [NormedAddCommGroup EG] [InnerProductSpace ℝ EG]
    [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG} [LieGroup IG ∞ G]
    [IsIsometricSMul G (AdjointModule IG G)] {b : B} (v w : AdjointBundle IG G P b) :
    adPairingSection IB P (innerSL ℝ)
        (AdjointModule.innerSL_adjointContinuousLinearMap_adjointContinuousLinearMap G IG) b v w =
      inner ℝ v w := by
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk (P := P) (F := AdjointModule IG G) v
  obtain ⟨w, rfl⟩ := (mk_bijective (G := G) (F := AdjointModule IG G) p).2 w
  obtain ⟨v, rfl⟩ := AdjointModule.of.surjective v
  obtain ⟨w, rfl⟩ := AdjointModule.of.surjective w
  rw [inner_mk]
  -- The pairing of `innerSL ℝ` is stated on `EG` while the inner product lives on the type synonym
  -- `AdjointModule IG G`, so the steps are chained by `.trans` rather than rewritten.
  exact (adPairingSection_mk_mk (IB := IB) (IG := IG)
    (AdjointModule.innerSL_adjointContinuousLinearMap_adjointContinuousLinearMap G IG) p v w).trans
      ((innerSL_apply_apply ℝ (E := EG) v w).trans (AdjointModule.inner_of (E := EG) v w).symm)

variable [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] [IB.Boundaryless] [IG.Boundaryless]
  (a b : adTensorialForms G P IB IG 1)

/-- **The invariant pairing of tensorial one-forms on the base**:
`κ(a ∧ b) (u, v) = κ (α u, β v) - κ (α v, β u)`, where `α` and `β` are the `ad(P)`-valued one-forms
of `a` and `b`. -/
theorem _root_.TauCeti.PrincipalBundle.adPairing_apply_one_one (x : B) (u v : TangentSpace IB x) :
    (adPairing κ hκ a b).val x ![u, v] =
      adPairingSection IB P κ hκ x (adTensorialOneFormsEquivSection a x u)
          (adTensorialOneFormsEquivSection b x v) -
        adPairingSection IB P κ hκ x (adTensorialOneFormsEquivSection a x v)
          (adTensorialOneFormsEquivSection b x u) := by
  obtain ⟨y, rfl⟩ := ManifoldTotalSpace.proj_surjective G P x
  obtain ⟨u, rfl⟩ := (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) y u
  obtain ⟨v, rfl⟩ := (ManifoldTotalSpace.isSubmersion_proj ∞ G P IB IG).surjective_mfderiv
    (by simp) y v
  have h := adPairing_apply_mfderiv (hκ := hκ) (η := a) (η' := b) y ![u, v]
  rw [SmoothForm.wedgeWith_apply_one_one] at h
  simp only [adTensorialOneFormsEquivSection_proj_apply_mfderiv, adPairingSection_mk_mk]
  refine Eq.trans (congrArg _ (funext fun i ↦ ?_)) h
  fin_cases i <;> rfl

end TauCeti.AssociatedBundle
