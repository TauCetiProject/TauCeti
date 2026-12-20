/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.Prod

/-!
# Composition and smooth ambient isotopy

A surjective change of source preserves and reflects smooth ambient isotopy. A diffeomorphism of
the target transports the isotopy by conjugation.

## Main results

* `TauCeti.SmoothAmbientIsotopic.precomp_iff_of_surjective`: cancel a common surjective
  precomposition.
* `TauCeti.SmoothAmbientIsotopic.postcomp`: transport an ambient isotopy under a diffeomorphism.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothAmbientIsotopic

universe uE uF uH uK uM uN uE' uH' uK' uP uF'

variable {E : Type uE} {F : Type uF} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type uH} {K : Type uK} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type uM} {N : Type uN} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N] {n : ℕ∞ω} {f g : C^n⟮I, M; J, N⟯}

/-- A common surjective precomposition preserves and reflects smooth ambient isotopy. -/
theorem precomp_iff_of_surjective {E' : Type uE'} {H' : Type uH'} {P : Type uP}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
    (k : C^n⟮I', P; I, M⟯) (hk : Function.Surjective k) :
    SmoothAmbientIsotopic (f.comp k) (g.comp k) ↔ SmoothAmbientIsotopic f g := by
  refine ⟨?_, fun h ↦ h.precomp k⟩
  intro h
  obtain ⟨Φ, hΦ⟩ := smoothAmbientIsotopic_def.mp h
  refine of_diffeotopy Φ (ContMDiffMap.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := hk x
  exact DFunLike.congr_fun hΦ y

/-- A common postcomposition by a diffeomorphism transports the witnessing diffeotopy by
conjugation. The two targets may have different real model vector spaces. -/
theorem postcomp {F' : Type uF'} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {K' : Type uK'} {P : Type uP} [TopologicalSpace K']
    {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace P] [ChartedSpace K' P]
    (h : SmoothAmbientIsotopic f g) (e : N ≃ₘ^n⟮J, J'⟯ P) :
    SmoothAmbientIsotopic (e.toContMDiffMap.comp f) (e.toContMDiffMap.comp g) := by
  obtain ⟨Φ, hΦ⟩ := smoothAmbientIsotopic_def.mp h
  let Ψ : Diffeotopy J' n P :=
    { toDiffeomorph :=
        ((Diffeomorph.refl (𝓡∂ 1) unitInterval n).prodCongrOfModels e.symm).trans
          (Φ.toDiffeomorph.trans
            ((Diffeomorph.refl (𝓡∂ 1) unitInterval n).prodCongrOfModels e))
      fst_apply := fun p ↦ by
        simpa only [Diffeomorph.coe_trans, Diffeomorph.coe_prodCongrOfModels,
          Function.comp_apply, Prod.map_apply', Prod.map_fst, Prod.map_snd,
          Diffeomorph.coe_refl, id_eq] using
          Φ.fst_apply (p.1, e.symm p.2)
      snd_apply_zero' := fun x ↦ by
        simpa only [Diffeomorph.coe_trans, Diffeomorph.coe_prodCongrOfModels,
          Function.comp_apply, Prod.map_apply', Prod.map_fst, Prod.map_snd,
          Diffeomorph.coe_refl, id_eq] using
          (congrArg e (Φ.snd_apply_zero' (e.symm x))).trans (e.apply_symm_apply x) }
  refine SmoothAmbientIsotopic.of_diffeotopy Ψ (ContMDiffMap.ext fun x ↦ ?_)
  simpa only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeotopy.final_apply,
    Diffeotopy.coe_apply, Ψ, Diffeomorph.coe_trans, Diffeomorph.coe_prodCongrOfModels,
    Function.comp_apply, Prod.map_apply', Prod.map_fst, Prod.map_snd, Diffeomorph.coe_refl, id_eq,
    e.symm_apply_apply] using congrArg e (DFunLike.congr_fun hΦ x)

end TauCeti.SmoothAmbientIsotopic
