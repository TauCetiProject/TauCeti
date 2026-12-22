/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Affine.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Pullback
public import TauCeti.Geometry.Manifold.FiberBundle.Pullback.Prod

/-!
# The affine path between two connections as one connection

Let `P → B` be a smooth principal `G`-bundle with connection forms `A` and `A'`. The affine path
`A_t = (1 - t) A + t A' = A + t (A' - A)` of connections on `P` is encoded by the single one-form
`A + t (A' - A)` on the pullback of `P` to `B × ℝ`, where `t` is the coordinate of `ℝ`
(`TauCeti.PrincipalBundle.affinePathForm`). It is a connection form
(`TauCeti.PrincipalBundle.IsConnectionForm.affinePathForm`), and it restricts to `A_t` on the slice
over `B × {t}` (`TauCeti.PrincipalBundle.mpullback_pullbackFstSlice_affinePathForm`). Comparing its
Chern–Weil forms at `t = 0` and `t = 1` shows that the Chern–Weil classes of `P` do not depend on
the connection.

## Main definitions

* `TauCeti.PrincipalBundle.affinePathForm`: the one-form `A + t (A' - A)`, written out on all of
  the pullback bundle by `TauCeti.PrincipalBundle.affinePathForm_def`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9, Theorem 9.5.
-/

public section

noncomputable section

open Bundle Function MulOpposite
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj pullbackFstLift pullbackFstSlice contMDiff_pullbackFstLift
  contMDiff_pullbackFstSlice proj_pullbackFstSlice pullbackFstLift_pullbackFstSlice)

namespace TauCeti.PrincipalBundle

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]

/-- The time coordinate on the total space of the pullback of `P` to `B × ℝ`. -/
private def time : C^∞⟮(IB.prod 𝓘(ℝ)).prod IG,
    ManifoldTotalSpace G ((ContMDiffMap.fst : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯) *ᵖ P); ℝ⟯ :=
  ContMDiffMap.snd.comp
    ⟨proj G _, ManifoldTotalSpace.contMDiff_proj ∞ G _ (IB.prod 𝓘(ℝ)) IG⟩

/-- The one-form `A + t (A' - A)` on the pullback of `P` to `B × ℝ`, where `t` is the coordinate
of `ℝ`. When `A` and `A'` are connection forms, it is the connection form that joins them
(`TauCeti.PrincipalBundle.IsConnectionForm.affinePathForm`). -/
def affinePathForm (A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    SmoothForm ((IB.prod 𝓘(ℝ)).prod IG)
      (ManifoldTotalSpace G ((ContMDiffMap.fst : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯) *ᵖ P)) EG 1 :=
  SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A +
    SmoothForm.funSMulₗ time (SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A' -
      SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A)

/-- The affine path from `A` to `A'` is `A + t (A' - A)` at every point of the pullback of `P` to
`B × ℝ`, where `t` is the `ℝ`-coordinate of the projection of the point to `B × ℝ`. -/
theorem affinePathForm_def (A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
    affinePathForm A A' =
      SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A +
        SmoothForm.funSMulₗ (ContMDiffMap.snd.comp
            ⟨proj G _, ManifoldTotalSpace.contMDiff_proj ∞ G _ (IB.prod 𝓘(ℝ)) IG⟩)
          (SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A' -
            SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift A) :=
  (rfl)

/-- The affine path joining two connection forms is a connection form on the pullback of the
bundle to `B × ℝ`. -/
theorem IsConnectionForm.affinePathForm [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    {A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1} (hA : IsConnectionForm A)
    (hA' : IsConnectionForm A') : IsConnectionForm (affinePathForm A A') := by
  have h := hA.mpullback_pullbackLift (ContMDiffMap.fst : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯)
  have h' := hA'.mpullback_pullbackLift (ContMDiffMap.fst : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯)
  simp only [← ManifoldTotalSpace.pullbackFstLift_def] at h h'
  refine h.add_isAdTensorialForm ((h'.isAdTensorialForm_sub h).funSMulₗ time fun g x ↦ ?_)
  exact congrArg Prod.snd (ManifoldTotalSpace.proj_smul (op g) x)

/-- On the slice over `B × {t}`, the affine path from `A` to `A'` is `(1 - t) A + t A'`. -/
@[simp]
theorem mpullback_pullbackFstSlice_affinePathForm
    (A A' : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) (t : ℝ) :
    SmoothForm.mpullback (pullbackFstSlice ∞ IB 𝓘(ℝ) t) (contMDiff_pullbackFstSlice t)
      (affinePathForm A A') = (1 - t) • A + t • A' := by
  have hlift (C : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1) :
      SmoothForm.mpullback (pullbackFstSlice ∞ IB 𝓘(ℝ) t) (contMDiff_pullbackFstSlice t)
        (SmoothForm.mpullback pullbackFstLift contMDiff_pullbackFstLift C) = C := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr (g := id) _ contMDiff_id
      (f := pullbackFstLift ∘ pullbackFstSlice ∞ IB 𝓘(ℝ) t)
      (funext (pullbackFstLift_pullbackFstSlice t)), SmoothForm.mpullback_id, LinearMap.id_apply]
  have hmul (C : SmoothForm ((IB.prod 𝓘(ℝ)).prod IG) (ManifoldTotalSpace G
      ((ContMDiffMap.fst : C^∞⟮IB.prod 𝓘(ℝ), B × ℝ; IB, B⟯) *ᵖ P)) EG 1) :
      SmoothForm.mpullback (pullbackFstSlice ∞ IB 𝓘(ℝ) t) (contMDiff_pullbackFstSlice t)
          (SmoothForm.funSMulₗ time C) =
        t • SmoothForm.mpullback (pullbackFstSlice ∞ IB 𝓘(ℝ) t) (contMDiff_pullbackFstSlice t)
          C := by
    refine SmoothBundleForm.ext fun x v ↦ ?_
    rw [SmoothForm.mpullback_apply, SmoothForm.coe_funSMulₗ, Submodule.coe_smul, Pi.smul_apply,
      _root_.smul_apply, _root_.smul_apply, SmoothForm.mpullback_apply]
    exact congrArg (· • _) (congrArg Prod.snd (proj_pullbackFstSlice t x))
  rw [affinePathForm, map_add, hmul, map_sub, hlift, hlift]
  module

end TauCeti.PrincipalBundle
