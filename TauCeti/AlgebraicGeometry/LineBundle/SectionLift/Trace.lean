/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift

/-!
# Lifts fixing pulled-back sections, and the trace argument

Let `Λ` be a lift of `f : X' ⟶ X` from a line bundle `L` to a line bundle `L'` (in the sense of
`AlgebraicGeometry.Scheme.Hom.IsSectionLift`). Three facts about lifts are used to pass the
spanning of sections by coordinates from a valuation ring to the pull-backs of a geometric fibre:

* every `g : X' ⟶ X'` with `g ≫ f = f`, such as a translation by a torsion section that `f`
  kills, has a lift to `L'` fixing every section `Λ s`;
* if `f` is quasi-compact and scheme-theoretically dominant and `Λ w` is the sum of finitely many
  such lifts applied to `Λ σ`, then `w` is their number times `σ` (the trace argument);
* over a base `B` all of whose global functions come from `B`, a `B`-linear endomorphism `T` of the
  sections of `M` is tested on the images under a lift of `f` of a family of sections whose images
  in a line bundle `N` of the same class as `M` span.

## Main results

* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_isSectionLift_apply_eq`: lifts fixing
  pulled-back sections.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.eq_card_smul_of_apply_eq_sum`: the trace argument.
* `AlgebraicGeometry.Scheme.Hom.IsSectionLift.apply_mem_of_forall_apply_mem`: testing a linear map
  on lifted sections.

## Provenance

Written for AbelianSchemesWithThetaStructures 6.4 in the ShortGRH roadmap, after
`New.ThetaObject.eq_card_smul_of_pullSections_eq_sum_translation` and
`New.ThetaObject.apply_mem_of_forall_apply_sectionLift_mem` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where the lifts are pull-backs of sections
along translations by torsion sections and along multiplication by an integer.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsSectionLift

variable {X X' : Scheme.{u}} {f : X' ⟶ X} {L : InvertibleSheaf X} {L' : InvertibleSheaf X'}
  {Λ : Γ(L.obj, ⊤) → Γ(L'.obj, ⊤)}

/-- **Lifts fixing pulled-back sections.** If `Λ` lifts `f : X' ⟶ X` from `L` to `L'`, every
`g : X' ⟶ X'` with `g ≫ f = f` has a lift from `L'` to itself that fixes every section `Λ s`. -/
theorem exists_isSectionLift_apply_eq (hΛ : f.IsSectionLift L.obj L'.obj Λ) {g : X' ⟶ X'}
    (hg : g ≫ f = f) :
    ∃ Ψ : Γ(L'.obj, ⊤) → Γ(L'.obj, ⊤), g.IsSectionLift L'.obj L'.obj Ψ ∧ ∀ s, Ψ (Λ s) = Λ s := by
  obtain ⟨Ψ, hΨ⟩ := (exists_isSectionLift_iff (L := L') (L' := L') (f := g)).2 (by
    rw [hΛ.mk_eq_pullback_mk, LineBundleClass.pullback_comp, hg])
  have h := hΛ.comp hΨ
  rw [hg] at h
  obtain ⟨u, hu⟩ := hΛ.exists_units_eq_smul h
  refine ⟨fun t ↦ (↑u⁻¹ : Γ(X', ⊤)) • Ψ t, hΨ.units_smul u⁻¹, fun s ↦ ?_⟩
  change (↑u⁻¹ : Γ(X', ⊤)) • Ψ (Λ s) = Λ s
  rw [show Ψ (Λ s) = _ from hu s, smul_smul, Units.inv_mul, one_smul]

/-- **The trace argument.** Let `Λ` lift a quasi-compact scheme-theoretically dominant `f`, and
`Ψ i` maps fixing every section `Λ s`. If `Λ w` is the sum of the `Ψ i (Λ σ)`, then `w` is the
number of indices times `σ`. -/
theorem eq_card_smul_of_apply_eq_sum [QuasiCompact f] [IsSchemeTheoreticallyDominant f]
    (hΛ : f.IsSectionLift L.obj L'.obj Λ) {ι : Type*} [Fintype ι]
    {Ψ : ι → Γ(L'.obj, ⊤) → Γ(L'.obj, ⊤)} (hΨ : ∀ i s, Ψ i (Λ s) = Λ s) {w σ : Γ(L.obj, ⊤)}
    (hw : Λ w = ∑ i, Ψ i (Λ σ)) : w = Fintype.card ι • σ := by
  refine hΛ.injective (hw.trans ?_)
  simp only [hΨ, Finset.sum_const, Finset.card_univ]
  exact (map_nsmul (AddMonoidHom.mk' Λ hΛ.map_add) _ σ).symm

section Base

variable {B : Type u} [CommRing B] [X'.Over (Spec (.of B))] {K : X.Modules}

/-- **Testing a linear map on lifted sections.** Let `X'` be a scheme over `Spec B` all of whose
global functions come from `B`, `Ψ` and `Ξ` lifts of `f : X' ⟶ X` from a sheaf `K` to invertible
sheaves `M` and `N` on `X'` of the same class, and `s` a family of sections of `K` whose images
under `Ξ` span the sections of `N` over `B`. A `B`-linear endomorphism `T` of the sections of `M`
that sends every `Ψ (s i)` into a submodule `S` sends every section into `S`. -/
theorem apply_mem_of_forall_apply_mem
    (hR : Function.Surjective (Scheme.Modules.baseRingToGlobalSections B X'))
    {M N : InvertibleSheaf X'} (hMN : LineBundleClass.mk M = LineBundleClass.mk N)
    {Ψ : Γ(K, ⊤) → Γ(M.obj, ⊤)} (hΨ : f.IsSectionLift K M.obj Ψ)
    {Ξ : Γ(K, ⊤) → Γ(N.obj, ⊤)} (hΞ : f.IsSectionLift K N.obj Ξ) {ι : Type*}
    {s : ι → Γ(K, ⊤)} (hs : Submodule.span B (Set.range fun i ↦ Ξ (s i)) = ⊤)
    (T : Γ(M.obj, ⊤) →ₗ[B] Γ(M.obj, ⊤)) {S : Submodule B Γ(M.obj, ⊤)}
    (hT : ∀ i, T (Ψ (s i)) ∈ S) (σ : Γ(M.obj, ⊤)) : T σ ∈ S := by
  -- A lift `Θ` of `𝟙 X'` from `M` to `N` is injective and `B`-linear, and `Θ ∘ Ψ` is a multiple
  -- of `Ξ` by some `c : B`, so the sections `Ξ (s i)`, which span, lie in `Θ (T⁻¹ S)`.
  obtain ⟨Θ, hΘ⟩ := (exists_isSectionLift_iff (L := M) (L' := N) (f := 𝟙 X')).2
    (by rw [LineBundleClass.pullback_id, hMN])
  have h := hΨ.comp hΘ
  rw [Category.id_comp] at h
  obtain ⟨c, hc⟩ := h.exists_eq_base_smul hR hΞ
  have hle : Submodule.span B (Set.range fun i ↦ Ξ (s i)) ≤
      (Submodule.comap T S).map (hΘ.linearMap B) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ⟨c • Ψ (s i), ?_, ?_⟩)
    · rw [SetLike.mem_coe, Submodule.mem_comap, _root_.map_smul]
      exact S.smul_mem c (hT i)
    · rw [hΘ.coe_linearMap, hΘ.map_base_smul (R := B) c (Ψ (s i)), hc]
      rfl
  obtain ⟨t, ht, he⟩ := (hs ▸ hle) (Submodule.mem_top (x := Θ σ))
  rw [hΘ.coe_linearMap] at he
  rwa [hΘ.injective he] at ht

end Base

end AlgebraicGeometry.Scheme.Hom.IsSectionLift
