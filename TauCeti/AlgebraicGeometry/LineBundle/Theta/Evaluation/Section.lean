/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.ZeroLocus
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.PullbackClass
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Cover
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Lift
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Sections through theta coordinates of the same type

Let `π : A' ⟶ X` be a morphism over a valuation ring `O` with fraction field `ℂ`, and let complex
points `φ' z` of `A'` lie over the points `φ z` of `X`. Let `N` on `X` and `M` on `A'` be line
bundles with theta coordinates of the same positive type `D` along `φ` and `φ'`, with `M` a
projective embedding, and let `ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m` for a morphism `ν` of `A'`
acting as multiplication by `n` on the points. Then `π` has a section `σ` through the points
`φ' z` along which `M` pulls back to `N`.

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

variable {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra O ℂ]
  [IsFractionRing O ℂ] {X A' : Scheme.{0}} [X.Over (Spec (.of O))] [A'.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))} {φ' : V → Points (R := ℂ) (A' ↘ Spec (.of O))}
  {N : InvertibleSheaf X} {M : InvertibleSheaf A'} {ι κ : Type} [Finite ι] [Finite κ]
  {s : ι → Γ(N.obj, ⊤)} {s' : κ → Γ(M.obj, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}
  {θ' : V → κ → ℂ}

/-- **A section through theta coordinates of the same type.** Let `N` on `X` have theta
coordinates `θ` of positive type `D` along an analytic family of complex points `φ z`, periodic
under `L` and dense in the reduced scheme `X`, with the translation lifts `Λ a` of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`.
Let `π : A' ⟶ X` be universally closed over `O`, let `φ' z` be an analytic family of complex
points of `A'` over the `φ z`, and let `M` on `A'` have theta coordinates `θ'` of the same type
`D` along `φ'`, for sections `s'` whose projective map is a closed immersion. Let `ν` act as
multiplication by `n` and `T a` as translation by `a` on the points `φ' z`, with `T a` over the
translation `g a` of `X`, and let `w : ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m`. If `X` is separated
over `O`, then `π` has a section `σ` with `φ z ≫ σ = φ' z` along which `M` pulls back to `N`. -/
theorem exists_section_of_hasThetaCoordinates [IsReduced X] [IsSeparated (X ↘ Spec (.of O))]
    (hφ : ∀ z, IsAnalyticFamilyAt φ z) (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates N.obj s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {n : ℕ} (hn : IsUnit (n : O))
    (hnL : ∀ a ∈ D.riemannForm.dualSubmodule L, n • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(N.obj, ⊤) → Γ(N.obj, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift N.obj N.obj (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (π : A' ⟶ X) [UniversallyClosed π] [π.IsOver (Spec (.of O))]
    (hπ : ∀ z, (φ' z).val ≫ π = (φ z).val)
    (hφ' : ∀ z, IsAnalyticFamilyAt φ' z) (hL' : ∀ (l : L) (z : V), φ' (z + l) = φ' z)
    (hs' : ⨆ b, M.obj.nonvanishingLocus (s' b) = ⊤)
    [IsClosedImmersion (M.projectiveMap s'
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (A' ↘ Spec (.of O)).appTop).hom hs')]
    (h' : HasThetaCoordinates M.obj s' (fun z ↦ (φ' z).val) D θ') (hθ' : ∀ z, ∃ b, θ' z b ≠ 0)
    (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val) {T : V → (A' ⟶ A')}
    (hT : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ' z).val ≫ T a = (φ' (z + a)).val)
    (hTπ : ∀ a ∈ D.riemannForm.dualSubmodule L, T a ≫ π = π ≫ g a)
    {N' Nν Mν : A'.Modules} [SheafOfModules.isInvertible A' N']
    [SheafOfModules.isInvertible A' Nν] [SheafOfModules.isInvertible A' Mν]
    {Φπ : Γ(N.obj, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift N.obj N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(M.obj, ⊤) → Γ(Mν, ⊤)} (hΦ₂ : ν.IsSectionLift M.obj Mν Φ₂)
    {m : ℕ} (hm : 0 < m)
    (w : Nν ⊗ TauCeti.tensorPow M.obj m ≅ Mν ⊗ TauCeti.tensorPow N' m) :
    ∃ σ : X ⟶ A', (∀ z, (φ z).val ≫ σ = (φ' z).val) ∧
      LineBundleClass.pullback σ (.mk M) = .mk N ∧ σ ≫ π = 𝟙 X := by
  classical
  -- sections `t b` of `N` with theta evaluation `γ * θ'_b`
  obtain ⟨b₀, hb₀⟩ := hθ' 0
  obtain ⟨γ, hγ, hex, hW⟩ := exists_ne_zero_forall_iSup_nonvanishingLocus_le hφ hL h hθ hd hD hn
    hnL hΛ hg hu (f := fun b z ↦ θ' z b) (fun b ↦ h'.mem_thetaSpace b)
    ⟨b₀, fun h0 ↦ hb₀ (congrFun h0 0)⟩
  choose t ht using hex
  -- the sections `t b` have no common zero
  have htop : ⨆ b, N.obj.nonvanishingLocus (t b) = ⊤ := by
    have hle := hW t ht _ (le_iSup fun b ↦ N.obj.nonvanishingLocus (t b)) fun a ha ↦
      preimage_iSup_nonvanishingLocus_le hφ' hL' hd π hπ h hθ hs h' hθ' hs'
      (fun b z ↦ congrFun (ht b) z) ν hν (hnL a ha) (T a) (hT a ha) (g a) (hTπ a ha) hΦπ hΦ₁
      hΦ₂ hm w
    rw [hs] at hle
    exact top_le_iff.1 hle
  -- a common vector `γ * θ'_b` of homogeneous coordinates of `φ z` for the `t b` and of `φ' z`
  -- for the `s' b` gives `σ` with `σ ≫ (projective map of s') = (projective map of t)`
  have hcoeff {Y : Scheme.{0}} [Y.Over (Spec (.of O))] (x : Points (R := ℂ) (Y ↘ Spec (.of O))) :
      x.val.appTop.hom.comp ((Scheme.ΓSpecIso (.of O)).inv ≫ (Y ↘ Spec (.of O)).appTop).hom =
        ((Scheme.ΓSpecIso (.of O)).inv ≫ (Spec.algebraMap O ℂ).appTop).hom := by
    calc _ = ((Scheme.ΓSpecIso (.of O)).inv ≫ (x.val ≫ Y ↘ Spec (.of O)).appTop).hom := by
          rw [Scheme.Hom.comp_appTop, ← CommRingCat.hom_comp, Category.assoc]
      _ = _ := by rw [x.property]
  have hγu : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv γ) := (IsUnit.mk0 γ hγ).map _
  obtain ⟨σ, hσ, hσφ⟩ := N.exists_comp_projectiveMap_eq_of_dense M
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (X ↘ Spec (.of O)).appTop).hom
    ((Scheme.ΓSpecIso (.of O)).inv ≫ (A' ↘ Spec (.of O)).appTop).hom htop hs'
    (x := fun z ↦ (φ z).val) (y := fun z ↦ (φ' z).val)
    (v := fun z b ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (γ * θ' z b))
    (hd.mono (by rintro _ ⟨z, rfl⟩; exact Set.mem_iUnion.2 ⟨z, _, rfl⟩))
    (fun z ↦ (hcoeff (φ z)).trans (hcoeff (φ' z)).symm)
    (fun z ↦ by simpa [ht] using h.isHomogeneousCoordinates_thetaEval z t)
    (fun z ↦ by simpa only [map_mul, IsUnit.unit_spec] using
      (h'.isHomogeneousCoordinates z).units_mul hγu.unit)
  refine ⟨σ, hσφ, InvertibleSheaf.pullback_mk_eq_of_comp_projectiveMap_eq σ hσ, ?_⟩
  -- `σ` lies over `O`, and `σ ≫ π` fixes the dense points `φ z`
  have hσO : σ ≫ A' ↘ Spec (.of O) = X ↘ Spec (.of O) := by
    rw [← M.projectiveMap_appTop_toSpecCoeff s' hs' (A' ↘ Spec (.of O)), ← Category.assoc, hσ,
      N.projectiveMap_appTop_toSpecCoeff]
  refine ext_of_dense_iUnion_range_of_isSeparated (X ↘ Spec (.of O))
    (by rw [Category.assoc, comp_over π, hσO, Category.id_comp]) (fun z ↦ (φ z).val)
    (hd.mono (by rintro _ ⟨z, rfl⟩; exact Set.mem_iUnion.2 ⟨z, _, rfl⟩)) fun z ↦ ?_
  rw [← Category.assoc, hσφ z, hπ z, Category.comp_id]

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
