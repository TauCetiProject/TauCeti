/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Lift
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.LineBundle.SectionLift.Inverse

/-!
# Sections through theta coordinates of the same type

Let `π : A' ⟶ X` be a morphism over a valuation ring `O` with fraction field `ℂ`, with `X` reduced
and separated over `O`, and let complex points `φ' z` of `A'`, analytic in `z`, lie over the points
`φ z` of `X`, with the `φ z` dense in `X`. Let `N` on `X` and `M` on `A'` be line bundles with theta
coordinates of the same positive type `D`, for a full lattice, along `φ` and `φ'`, for sections
without common zero, with `M` a projective embedding over `O`; so `A'` is proper over `O`, `π` is
universally closed, and `φ'` is periodic under the lattice, as theta coordinates at `z + l` are a
multiple of those at `z`. Suppose that the translations by the dual lattice act on `X` and `A'`,
compatibly with `π` and `φ'`, and that each of them lifts to `N`; as `X` is reduced and separated,
lifts that are inverse to each other can be chosen, as the cover lemma
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`
needs. Suppose further that `ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m`, `0 < m`, for a morphism
`ν` of `A'` acting as multiplication by `n` on the points, where `n` is a unit in `O` that maps the
dual lattice into the lattice. Then `π` has a section `σ` through the points `φ' z` along which
`M` pulls back to `N`.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_section_of_hasThetaCoordinates`.

## References

* Adapted from `New.Variety.exists_section_of_hasThetaCoords` in
  `src/Lib/Shimura/ArcExtension.lean` of https://github.com/leanprover-community/riemann-hypothesis
  at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

/-- **Inverse lifts of translations.** Let `X` be reduced and separated over `O`, and let the
morphisms `g a`, for `a ∈ S`, act as translation by `a` on complex points `φ z` that are dense in
`X`. Then the `g a` lie over `O`, `g 0 = 𝟙` and `g a ≫ g (-a) = 𝟙`; so if each `g a` lifts to `N`,
there are lifts `Λ a` with `Λ a ∘ Λ (-a) = id`. -/
private theorem exists_forall_isSectionLift_apply_neg_of_dense {O : Type} [CommRing O]
    [Algebra O ℂ] {X : Scheme.{0}} [X.Over (Spec (.of O))] [IsReduced X]
    [IsSeparated (X ↘ Spec (.of O))] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))} {N : InvertibleSheaf X}
    (hd : Dense (⋃ z, Set.range (φ z).val)) {S : Submodule ℤ V} {g : V → (X ⟶ X)}
    (hg : ∀ a ∈ S, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hΛ : ∀ a ∈ S, ∃ Λ, (g a).IsSectionLift N.obj N.obj Λ) :
    ∃ Λ : V → Γ(N.obj, ⊤) → Γ(N.obj, ⊤), ∀ a ∈ S,
      (g a).IsSectionLift N.obj N.obj (Λ a) ∧ ∀ t, Λ a (Λ (-a) t) = t := by
  have hgO (a : V) (ha : a ∈ S) : g a ≫ X ↘ Spec (.of O) = X ↘ Spec (.of O) :=
    ext_of_dense_iUnion_range_of_isSeparated (Spec.map (CommRingCat.ofHom (Int.castRingHom O)))
      (specZIsTerminal.hom_ext _ _) (fun z ↦ (φ z).val) hd fun z ↦ by
        rw [← Category.assoc, hg a ha, (φ z).property, (φ (z + a)).property]
  have hid {f : X ⟶ X} (hf : f ≫ X ↘ Spec (.of O) = X ↘ Spec (.of O))
      (hfz : ∀ z, (φ z).val ≫ f = (φ z).val) : f = 𝟙 X :=
    ext_of_dense_iUnion_range_of_isSeparated (X ↘ Spec (.of O)) (by rw [hf, Category.id_comp])
      (fun z ↦ (φ z).val) hd fun z ↦ by rw [hfz, Category.comp_id]
  exact Scheme.Hom.IsSectionLift.exists_forall_isSectionLift_apply_neg
    (S := S) (fun a ha ↦ S.neg_mem ha)
    (fun a _ h2 ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℂ] at h2
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num))
    (hid (hgO 0 S.zero_mem) fun z ↦ by rw [hg 0 S.zero_mem, add_zero])
    (fun a ha ↦ hid (by rw [Category.assoc, hgO _ (S.neg_mem ha), hgO a ha])
      fun z ↦ by rw [← Category.assoc, hg a ha, hg _ (S.neg_mem ha), add_neg_cancel_right]) hΛ

variable {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra O ℂ]
  [IsFractionRing O ℂ] {X A' : Scheme.{0}} [X.Over (Spec (.of O))] [A'.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))} {φ' : V → Points (R := ℂ) (A' ↘ Spec (.of O))}
  {N : InvertibleSheaf X} {M : InvertibleSheaf A'} {ι κ : Type} [Finite ι] [Finite κ]
  {s : ι → Γ(N.obj, ⊤)} {s' : κ → Γ(M.obj, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}
  {θ' : V → κ → ℂ}

/-- **A section through theta coordinates of the same type.** Let `N` on `X` have theta
coordinates `θ` of positive type `D`, for sections `s i` without common zero, along complex points
`φ z` dense in the reduced scheme `X`. Let `n` be a unit of `O` with `n • a ∈ L` for all `a` in the
dual lattice. Let `π : A' ⟶ X` be a morphism over `O`, let `φ' z` be an analytic family of complex
points of `A'` over the `φ z`, and let `M` on `A'` have theta coordinates `θ'` of the same type `D`
along `φ'`, for sections `s'` without common zero whose projective map is a closed immersion, so
that `φ'` is periodic under `L`. Let `ν` act as multiplication by `n` on the points `φ' z`, and, for
every `a` in the dual lattice, let `T a` act on them as translation by `a`, over a morphism `g a` of
`X` that lifts to `N`. Let `w : ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m` with `0 < m`. If `X` is
separated over `O`, then `π` has a section `σ` with `φ z ≫ σ = φ' z` along which `M` pulls back to
`N`. -/
theorem exists_section_of_hasThetaCoordinates [IsReduced X] [IsSeparated (X ↘ Spec (.of O))]
    (h : HasThetaCoordinates N.obj s (fun z ↦ (φ z).val) D θ)
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {n : ℕ} (hn : IsUnit (n : O))
    (hnL : ∀ a ∈ D.riemannForm.dualSubmodule L, n • a ∈ L)
    {g : V → (X ⟶ X)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ Λ, (g a).IsSectionLift N.obj N.obj Λ)
    (π : A' ⟶ X) [π.IsOver (Spec (.of O))] (hπ : ∀ z, (φ' z).val ≫ π = (φ z).val)
    (hφ' : ∀ z, IsAnalyticFamilyAt φ' z) (hs' : ⨆ b, M.obj.nonvanishingLocus (s' b) = ⊤)
    [IsClosedImmersion (M.projectiveMap s'
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (A' ↘ Spec (.of O)).appTop).hom hs')]
    (h' : HasThetaCoordinates M.obj s' (fun z ↦ (φ' z).val) D θ')
    (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val) {T : V → (A' ⟶ A')}
    (hT : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ' z).val ≫ T a = (φ' (z + a)).val)
    (hTπ : ∀ a ∈ D.riemannForm.dualSubmodule L, T a ≫ π = π ≫ g a)
    {N' Nν Mν : A'.Modules}
    {Φπ : Γ(N.obj, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift N.obj N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(M.obj, ⊤) → Γ(Mν, ⊤)} (hΦ₂ : ν.IsSectionLift M.obj Mν Φ₂)
    {m : ℕ} (hm : 0 < m)
    (w : Nν ⊗ TauCeti.tensorPow M.obj m ≅ Mν ⊗ TauCeti.tensorPow N' m) :
    ∃ σ : X ⟶ A', (∀ z, (φ z).val ≫ σ = (φ' z).val) ∧
      LineBundleClass.pullback σ (.mk M) = .mk N ∧ σ ≫ π = 𝟙 X := by
  -- `A'` is a closed subscheme of a projective space over `O`, so `π` is universally closed
  have : UniversallyClosed (π ≫ X ↘ Spec (.of O)) := by
    rw [comp_over π, ← M.projectiveMap_appTop_toSpecCoeff s' hs' (A' ↘ Spec (.of O)),
      ← Proj.over_polynomial]
    infer_instance
  have : UniversallyClosed π := .of_comp_of_isSeparated π (X ↘ Spec (.of O))
  have hd' : Dense (⋃ z, Set.range (φ z).val) :=
    hd.mono (by rintro _ ⟨z, rfl⟩; exact Set.mem_iUnion.2 ⟨z, _, rfl⟩)
  -- the `g a` act on the points `φ z` as translations, so they have lifts `Λ a` with
  -- `Λ a ∘ Λ (-a) = id`
  have hg (a : V) (ha : a ∈ D.riemannForm.dualSubmodule L) (z : V) :
      (φ z).val ≫ g a = (φ (z + a)).val := by
    rw [← hπ, Category.assoc, ← hTπ a ha, ← Category.assoc, hT a ha, hπ]
  obtain ⟨Λ, hΛ'⟩ := exists_forall_isSectionLift_apply_neg_of_dense hd' hg hΛ
  -- `φ'` is periodic under `L`: `θ' (z + l)` is a multiple of `θ' z`, and the `s'` embed `A'`
  have hL' (l : L) (z : V) : φ' (z + l) = φ' z :=
    Subtype.ext <| M.eq_of_isHomogeneousCoordinates_of_comp_eq hs' (A' ↘ Spec (.of O))
      ((φ' (z + l)).property.trans (φ' z).property.symm) (h'.isHomogeneousCoordinates (z + l)) <| by
        simpa only [h'.apply_add] using
          h'.isHomogeneousCoordinates_mul z (D.factor_ne_zero l z)
  -- sections `t b` of `N` with theta evaluation `γ * θ'_b` and without common zero
  obtain ⟨γ, t, hγ, ht, htop⟩ := exists_thetaEval_eq_mul_iSup_eq_top h hs hd hD hn hnL
    (fun a ha ↦ (hΛ' a ha).1) (fun a ha ↦ ⟨1, fun t ↦ by rw [one_smul, (hΛ' a ha).2]⟩)
    π π.isClosedMap hπ hφ' hL' h' hs' ν hν hT hTπ hΦπ hΦ₁ hΦ₂ hm w
  -- a common vector `γ * θ'_b` of homogeneous coordinates of `φ z` for the `t b` and of `φ' z`
  -- for the `s' b` gives `σ` with `σ ≫ (projective map of s') = (projective map of t)`
  obtain ⟨σ, hσ, hσφ⟩ := N.exists_comp_projectiveMap_eq_of_dense M
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (X ↘ Spec (.of O)).appTop).hom
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (A' ↘ Spec (.of O)).appTop).hom htop hs'
    (x := fun z ↦ (φ z).val) (y := fun z ↦ (φ' z).val)
    (v := fun z b ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (γ * θ' z b))
    hd' (fun z ↦ by rw [← Scheme.Hom.specHomRingHom_def, ← Scheme.Hom.specHomRingHom_def,
      ← Scheme.Hom.comp_specHomRingHom, ← Scheme.Hom.comp_specHomRingHom, (φ z).property,
      (φ' z).property])
    (fun z ↦ by simpa [ht] using h.isHomogeneousCoordinates_thetaEval z t)
    fun z ↦ h'.isHomogeneousCoordinates_mul z hγ
  obtain ⟨_, hΦ, -⟩ := N.exists_isSectionLift_of_comp_projectiveMap_eq M _ _ htop hs' σ hσ
  refine ⟨σ, hσφ, hΦ.mk_eq_pullback_mk.symm, ?_⟩
  -- `σ` lies over `O`, and `σ ≫ π` fixes the dense points `φ z`
  have hσO : σ ≫ A' ↘ Spec (.of O) = X ↘ Spec (.of O) := by
    rw [← M.projectiveMap_appTop_toSpecCoeff s' hs' (A' ↘ Spec (.of O)), ← Category.assoc, hσ,
      N.projectiveMap_appTop_toSpecCoeff]
  refine ext_of_dense_iUnion_range_of_isSeparated (X ↘ Spec (.of O))
    (by rw [Category.assoc, comp_over π, hσO, Category.id_comp]) (fun z ↦ (φ z).val) hd'
    fun z ↦ ?_
  rw [← Category.assoc, hσφ z, hπ z, Category.comp_id]

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
