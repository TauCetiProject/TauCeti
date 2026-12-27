/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.ValuationRing
import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Cover

/-!
# Over a valuation ring, theta coordinates span the sections

Let `O` be a valuation ring with fraction field `ℂ`, `X` a reduced scheme over `O`, and `φ : V →
X(ℂ)` a family of complex points over `O`, analytic everywhere, periodic under a full lattice `L`,
with dense image. Let `θ` be theta coordinates of positive type `D` along `φ` for sections `s i` of
a line bundle `M` without common zero, and suppose that for every `a` in the dual lattice `L^⊥` an
endomorphism `g a` of `X` over `O` moves `φ z` to `φ (z + a)`, with a lift `Λ a` to the sections of
`M` under which the `O`-span of the `s i` is stable. Suppose moreover that some `N` invertible in
`O` has `N • L^⊥ ⊆ L`, that each `Λ a ∘ Λ (-a)` is a scalar multiple of the identity, and that
every element of `O` invertible on all of `X` is a unit. Then the `s i` span all global sections of
`M` over `O`. A nonempty special fibre of `X` is sufficient for the last hypothesis, and so is a
surjection of `X` onto `Spec O`
(`AlgebraicGeometry.Scheme.Modules.isUnit_of_basicOpen_baseRingToGlobalSections_eq_top`).

The proof applies Schur orthogonality over `O`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`)
to the theta evaluation `f` of a section `t`, when `f ≠ 0` (for `f = 0`, `t = 0` lies in the
span): it gives `γ ≠ 0` such that the `O`-modules of
sections stable under the lifts that contain the `s i` are those that contain a section with
theta evaluation `γ • f`. The span of the `s i` therefore contains `w` with theta evaluation
`γ • f`, so `w = γ • t` when `γ ∈ O`. If `γ⁻¹ ∈ O`, then `t = γ⁻¹ • w` lies in the span. Otherwise
`γ` is a nonunit of `O`, and the sections whose nonvanishing locus lies in the locus where `γ` is
invertible form a module stable under the lifts that contains `γ • t`, hence sections with the
theta evaluations of the `s i`; so this locus contains the nonvanishing loci of the `s i`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.iSup_nonvanishingLocus_le_of_forall_mem`), which
cover `X`, although `γ` is not a unit of `O`: a contradiction with the hypothesis.

More generally, for a lift `Λ'` of a surjective morphism `f : X' ⟶ X` over `O` from `M` to a line
bundle `M'`, a section `ω` of `M'` that behaves like the image of a section with theta evaluation
`F`, for a theta function `F` of type `D`, is the image under `Λ'` of a section in the span of the
`s i`; the argument is the same, using that the nonvanishing locus of `Λ' w` is the preimage
along `f` of the nonvanishing locus of `w`. This
is the form used for the pull-back along multiplication by an integer on an abelian scheme.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_mem_span_apply_eq`: a section that behaves
  like the image of a theta function comes from the span of the coordinate sections.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.span_range_eq_top`: the coordinate sections span
  the global sections over `O`.

## Provenance

After `New.ThetaObject.TorusModel.mem_map_span_of_periodic` in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), which proves the case of the pull-back along
multiplication by `c` through the reduction of points; here the nonvanishing loci take their
place, through
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.iSup_nonvanishingLocus_le_of_forall_mem`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.HasThetaCoordinates

open SchemePointTopology

variable {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra O ℂ] [IsFractionRing O ℂ]
  {X : Scheme.{0}} [X.Over (Spec (.of O))]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))}
  {M : X.Modules} [SheafOfModules.isInvertible X M] {ι : Type*} [Finite ι]
  {s : ι → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}

/-- **Sections given by theta functions come from the span of the coordinates.** In the setting of
`exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`, suppose that the points `φ z` are dense, the `s
i` have no common zero, the `g a` are morphisms over `O` under which the `O`-span of the `s i` is
stable through the lifts `Λ a`, and no nonunit of `O` is invertible on all of `X` (a nonempty
special fibre is sufficient for this). Let `Λ'` be a lift of a surjective morphism `f : X' ⟶ X`
over `O` from `M` to a line bundle `M'`, `F` a theta function of type `D` and `ω` a section of
`M'` such that `Λ' t = r • ω` whenever `t` has theta evaluation `r • F`. Then `ω` is the image
under `Λ'` of a section in the `O`-span of the `s i`. -/
theorem exists_mem_span_apply_eq (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {N : ℕ} (hN : IsUnit (N : O))
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (hgO : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsOver (Spec (.of O)))
    (hP : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ t ∈ Submodule.span O (Set.range s),
      Λ a t ∈ Submodule.span O (Set.range s))
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤)
    (hX : ∀ r : O, X.basicOpen (Scheme.Modules.baseRingToGlobalSections O X r) = ⊤ → IsUnit r)
    {X' : Scheme.{0}} [X'.Over (Spec (.of O))] {f : X' ⟶ X} [Surjective f]
    [f.IsOver (Spec (.of O))] {M' : X'.Modules} [SheafOfModules.isInvertible X' M']
    {Λ' : Γ(M, ⊤) → Γ(M', ⊤)} (hΛ' : f.IsSectionLift M M' Λ') {F : V → ℂ}
    (hF : F ∈ D.thetaSpace) {ω : Γ(M', ⊤)}
    (hω : ∀ (t : Γ(M, ⊤)) (r : O), h.thetaEval t = algebraMap O ℂ r • F → Λ' t = r • ω) :
    ∃ t ∈ Submodule.span O (Set.range s), Λ' t = ω := by
  have hφ' (z : V) : (φ z).val ≫ X ↘ Spec (.of O) = Spec.algebraMap O ℂ := (φ z).property
  have hsmul (r : O) (t : Γ(M, ⊤)) : h.thetaEval (r • t) = algebraMap O ℂ r • h.thetaEval t :=
    funext fun z ↦ h.thetaEval_base_smul (hφ' z) r t
  have hcoord : ∀ i, ∃ t ∈ Submodule.span O (Set.range s), h.thetaEval t = fun z ↦ θ z i :=
    fun i ↦ ⟨s i, Submodule.subset_span ⟨i, rfl⟩, funext (h.thetaEval_section i)⟩
  by_cases hF0 : F = 0
  · refine ⟨0, zero_mem _, (hω 0 1 (funext fun z ↦ ?_)).trans (one_smul _ _)⟩
    simp [hF0]
  obtain ⟨γ, hγ, hM⟩ := exists_ne_zero_forall_exists_mem_thetaEval_eq_iff hφ hL h
    (h.exists_ne_zero hs) hD hN hNL hΛ hg hu (f := fun _ : Unit ↦ F) (fun _ ↦ hF) ⟨(), hF0⟩
  obtain ⟨w, hwP, hw⟩ := (hM _ hP).1 hcoord ()
  -- `γ⁻¹` lies in `O`: otherwise `γ` is a nonunit `β` of `O`, `Λ' w = β • ω`, and `w` vanishes
  -- where `β` does
  obtain ⟨β, hβ⟩ : ∃ β : O, algebraMap O ℂ β = γ⁻¹ := by
    rcases ValuationRing.isInteger_or_isInteger O γ with ⟨β, hβ⟩ | h'
    · by_cases hβu : IsUnit β
      · exact ⟨↑hβu.unit⁻¹, by rw [map_units_inv, IsUnit.unit_spec, hβ]⟩
      -- `w` does not vanish only where `β` is invertible, as `Λ' w = β • ω`
      have hwβ : M.nonvanishingLocus w ≤
          X.basicOpen (Scheme.Modules.baseRingToGlobalSections O X β) := by
        have hw' : Λ' w = β • ω := hω w β (by rw [hw, hβ])
        intro x hx
        obtain ⟨y, rfl⟩ := f.surjective x
        have hy : y ∈ M'.nonvanishingLocus (Λ' w) := by
          rw [hΛ'.nonvanishingLocus_apply]
          exact hx
        rw [hw', Scheme.Modules.base_smul_globalSections, Scheme.Modules.nonvanishingLocus_smul,
          ← Scheme.Hom.appTop_baseRingToGlobalSections f, ← Scheme.Hom.preimage_basicOpen_top] at hy
        exact hy.1
      -- the `g a` lie over `O`, so they preserve the locus where `β` is invertible
      have hgβ : ∀ a ∈ D.riemannForm.dualSubmodule L,
          g a ⁻¹ᵁ X.basicOpen (Scheme.Modules.baseRingToGlobalSections O X β) ≤
            X.basicOpen (Scheme.Modules.baseRingToGlobalSections O X β) := fun a ha ↦ by
        have := hgO a ha
        exact le_of_eq (by
          rw [Scheme.Hom.preimage_basicOpen_top, Scheme.Hom.appTop_baseRingToGlobalSections])
      -- so that locus contains the nonvanishing loci of the `s i`, which cover `X`
      refine absurd (hX β (top_le_iff.1 (hs.symm.le.trans ?_))) hβu
      exact iSup_nonvanishingLocus_le_of_forall_mem h hd hΛ (t := fun _ : Unit ↦ w)
        (fun P hP hwP ↦ (hM P hP).2 fun _ ↦ ⟨w, hwP (), hw⟩) (fun _ ↦ hwβ) hgβ
    · exact h'
  refine ⟨β • w, Submodule.smul_mem _ β hwP, (hω (β • w) 1 ?_).trans (one_smul _ _)⟩
  rw [hsmul, hw, hβ, inv_smul_smul₀ hγ, map_one, one_smul]

/-- **The coordinates span the sections over a valuative arc.** In the setting of
`exists_mem_span_apply_eq`, with `X` reduced, the `s i` span the global sections of `M` over
`O`. -/
theorem span_range_eq_top [IsReduced X] (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {N : ℕ} (hN : IsUnit (N : O))
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (hgO : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsOver (Spec (.of O)))
    (hP : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ t ∈ Submodule.span O (Set.range s),
      Λ a t ∈ Submodule.span O (Set.range s))
    (hs : ⨆ i, M.nonvanishingLocus (s i) = ⊤)
    (hX : ∀ r : O, X.basicOpen (Scheme.Modules.baseRingToGlobalSections O X r) = ⊤ → IsUnit r) :
    Submodule.span O (Set.range s) = ⊤ := by
  have hφ' (z : V) : (φ z).val ≫ X ↘ Spec (.of O) = Spec.algebraMap O ℂ := (φ z).property
  refine Submodule.eq_top_iff'.2 fun t ↦ ?_
  obtain ⟨t', ht', rfl⟩ := exists_mem_span_apply_eq hφ hL h hd hD hN hNL hΛ hg hu hgO hP hs hX
    (f := 𝟙 X) (Scheme.Hom.isSectionLift_id M) (thetaEval_mem_thetaSpace_of_isAnalyticFamilyAt
      hφ hL h (h.exists_ne_zero hs) t) (ω := t) fun t' r ht' ↦ h.thetaEval_injective hd <|
        ht'.trans (funext fun z ↦ h.thetaEval_base_smul (hφ' z) r t).symm
  exact ht'

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
