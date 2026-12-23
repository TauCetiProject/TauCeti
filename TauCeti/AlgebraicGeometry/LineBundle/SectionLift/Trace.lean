/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift

/-!
# The trace argument for lifts, and spanning families of lifted sections

Let `Φ` be a lift of `f : X' ⟶ X` from a sheaf of modules `M` to a sheaf of modules `M'` (in the
sense of `AlgebraicGeometry.Scheme.Hom.IsSectionLift`). Two facts about lifts are used to pass the
spanning of sections by coordinates from a valuation ring to the pull-backs of a geometric fibre:

* if `M` is invertible, `f` is quasi-compact and scheme-theoretically dominant, and `Φ w` is the
  sum of finitely many maps fixing every section `Φ s`, applied to `Φ σ`, then `w` is their number
  times `σ` (the trace argument). Every `g : X' ⟶ X'` with `g ≫ f = f`, such as a translation by a
  torsion section that `f` kills, has a lift fixing every section `Φ s`, by
  `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_comp_eq`;
* over a base ring `B`, whether the images of a family of sections under a lift of `f` span does
  not depend on the lift, nor on its target.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.eq_card_smul_of_apply_eq_sum`: the trace argument.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.span_range_eq_top_iff`: the images of a family of
  sections under one lift span exactly when its images under another lift do.

## Provenance

After `New.ThetaObject.eq_card_smul_of_pullSections_eq_sum_translation` and
`New.ThetaObject.apply_mem_of_forall_apply_sectionLift_mem` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the lifts are pull-backs of sections
along translations by torsion sections and along multiplication by an integer.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsSectionLift

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {M : X.Modules} {M' : X'.Modules}
  {Φ : Γ(M, ⊤) → Γ(M', ⊤)}

/-- **The trace argument.** Let `Φ` lift a quasi-compact scheme-theoretically dominant `f` from an
invertible sheaf, and let `Ψ i` be maps fixing every section `Φ s`. If `Φ w` is the sum of the
`Ψ i (Φ σ)`, then `w` is the number of indices times `σ`. -/
theorem eq_card_smul_of_apply_eq_sum [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    (hΦ : f.IsSectionLift M M' Φ) {ι : Type*} [Fintype ι]
    {Ψ : ι → Γ(M', ⊤) → Γ(M', ⊤)} (hΨ : ∀ i s, Ψ i (Φ s) = Φ s) {w σ : Γ(M, ⊤)}
    (hw : Φ w = ∑ i, Ψ i (Φ σ)) : w = Fintype.card ι • σ := by
  have h := map_nsmul (AddMonoidHom.mk' Φ hΦ.map_add) (Fintype.card ι) σ
  simp only [AddMonoidHom.mk'_apply] at h
  apply hΦ.injective
  simp only [hw, hΨ, Finset.sum_const, Finset.card_univ, h]

/-- **Spanning by lifted sections does not depend on the lift.** Let `X'` be a scheme over `Spec B`,
`Φ` and `Ψ` lifts of `f : X' ⟶ X` from a sheaf `M` to sheaves `M'` and `M''` on `X'`, and `s` a
family of sections of `M`. The images of `s` under `Φ` span the sections of `M'` over `B` exactly
when its images under `Ψ` span the sections of `M''`. -/
theorem span_range_eq_top_iff {B : Type u} [CommRing B] [X'.Over (Spec (.of B))]
    {M'' : X'.Modules} {Ψ : Γ(M, ⊤) → Γ(M'', ⊤)} (hΦ : f.IsSectionLift M M' Φ)
    (hΨ : f.IsSectionLift M M'' Ψ) {ι : Type*} {s : ι → Γ(M, ⊤)} :
    Submodule.span B (Set.range fun i ↦ Φ (s i)) = ⊤ ↔
      Submodule.span B (Set.range fun i ↦ Ψ (s i)) = ⊤ := by
  -- By symmetry it is enough to carry a spanning family from the first lift to the second.
  suffices h : ∀ {N N' : X'.Modules} {Θ : Γ(M, ⊤) → Γ(N, ⊤)} {Ξ : Γ(M, ⊤) → Γ(N', ⊤)},
      f.IsSectionLift M N Θ → f.IsSectionLift M N' Ξ →
        Submodule.span B (Set.range fun i ↦ Θ (s i)) = ⊤ →
          Submodule.span B (Set.range fun i ↦ Ξ (s i)) = ⊤ from ⟨h hΦ hΨ, h hΨ hΦ⟩
  intro N N' Θ Ξ hΘ hΞ hs
  obtain ⟨a, ha⟩ := isSectionLift_iff.1 hΘ
  obtain ⟨b, hb⟩ := isSectionLift_iff.1 hΞ
  -- The isomorphism `N ≅ f^* M ≅ N'` carries `Θ` to `Ξ`, and is `B`-linear on global sections.
  let e : N ≅ N' := a.symm ≪≫ b
  have he (t : Γ(M, ⊤)) : e.hom.app ⊤ (Θ t) = Ξ t := by
    rw [ha, hb]
    simp [e, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
  let l : Γ(N, ⊤) →ₗ[B] Γ(N', ⊤) := ((isSectionLift_id N).comp_iso e).linearMap B
  have hl (t : Γ(N, ⊤)) : l t = e.hom.app ⊤ t := by simp only [l, coe_linearMap, id_eq]
  have hsurj : Function.Surjective l := fun t ↦
    ⟨e.inv.app ⊤ t, by
      rw [hl]
      simp [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]⟩
  have hrange : (Set.range fun i ↦ Ξ (s i)) = l '' Set.range fun i ↦ Θ (s i) := by
    rw [← Set.range_comp]
    simp only [Function.comp_def, hl, he]
  rw [hrange, Submodule.span_image, hs, Submodule.map_top, LinearMap.range_eq_top.2 hsurj]

end AlgebraicGeometry.Scheme.Hom.IsSectionLift
