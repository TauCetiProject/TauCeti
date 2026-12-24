/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.ValuationRing

/-!
# Translates of sections with given theta evaluations vanish together only at base points

Let `O` be a valuation ring with fraction field `ℂ`, `X` a scheme over `O`, and `φ : V → X(ℂ)` a
family of complex points of `X` over `O` with dense image, analytic everywhere and periodic under
a full lattice `L`. Let `θ` be theta coordinates of positive type `D` along `φ` for sections `s i`
of a line bundle `M`, and suppose that for every `a` in the dual lattice `L^⊥` an endomorphism
`g a` of `X` moves `φ z` to `φ (z + a)`, with a lift `Λ a` to the sections of `M`, as in
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`.

For a finite family `f` of theta functions of type `D`, not all zero, that theorem gives a scalar
`γ ≠ 0` and sections `t k` with theta evaluations `γ • f k`. The sections `t k` may have common
zeros on `X` where the `s i` have none: their theta evaluations only see the complex points. But
the sections whose nonvanishing locus lies in a given open set `W` form an `O`-module, stable
under the lifts `Λ a` when `W` contains its preimages under the `g a`; if `W` contains the
nonvanishing loci of the `t k`, this module contains sections with theta evaluations `θ_i`, which
have the nonvanishing loci of the `s i`
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.nonvanishingLocus_eq_of_thetaEval_eq`), so `W`
contains these
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.iSup_nonvanishingLocus_le_of_forall_mem`). When
the `g a` compose additively, this applies to the union of the nonvanishing loci of the translates
`Λ a (t k)`: these vanish together only where the `s i` do, so nowhere if the `s i` have no common
zero.

## Main results

* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.iSup_nonvanishingLocus_le_of_forall_mem`: if
  every module of sections stable under the lifts that contains sections `t k` contains sections
  with the theta evaluations of the `s i`, an open set that contains the nonvanishing loci of the
  `t k` and its own preimages under the `g a` contains the nonvanishing loci of the `s i`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`:
  when the points `φ z` are dense in `X`, a scalar `γ ≠ 0` and sections with theta evaluations
  `γ • f k`; for any such sections, an open set that contains their nonvanishing loci and its own
  preimages under the `g a` contains the nonvanishing loci of the `s i`.
* `exists_ne_zero_forall_iSup_nonvanishingLocus_le_iSup`, in the same namespace: if moreover
  `g b ≫ g a = g (a + b)` on `L^⊥`, the translates `Λ a (t k)`, `a ∈ L^⊥`, vanish together only
  at common zeros of the `s i`.

## References

* D. Mumford, *Abelian Varieties*, §23, for the action of the lifts of translations on sections.
* Compare `New.Variety.exists_sections_of_translation_stable` and
  `New.Variety.exists_section_of_hasThetaCoords` (`Lib/Shimura/ArcExtension`, in the folder `grh`
  of https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), cited for the extension of homomorphisms of
  theta-polarised tori over a valuation ring, of which this is a step.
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

omit [IsDomain O] [ValuationRing O] [IsFractionRing O ℂ] [FiniteDimensional ℂ V]
  [DiscreteTopology L] [IsZLattice ℝ L] [Finite ι] in
/-- **Open sets stable under translation that contain the nonvanishing loci of generators.** Let
the points `φ z` be dense in `X`, let `Λ a` lift `g a` for `a ∈ L^⊥`, and let `t k` be sections
such that every `O`-module of sections stable under the `Λ a` that contains the `t k` contains
sections with the theta evaluations `θ_i` of the coordinate sections. Then an open set `W` that
contains the nonvanishing loci of the `t k` and its own preimages under the `g a` contains the
nonvanishing loci of the `s i`: the sections whose nonvanishing locus lies in `W` form such a
module. -/
theorem iSup_nonvanishingLocus_le_of_forall_mem
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    {κ : Type*} {t : κ → Γ(M, ⊤)}
    (hM : ∀ P : Submodule O Γ(M, ⊤), (∀ a ∈ D.riemannForm.dualSubmodule L, ∀ t ∈ P, Λ a t ∈ P) →
      (∀ k, t k ∈ P) → ∀ i, ∃ σ ∈ P, h.thetaEval σ = fun z ↦ θ z i)
    {W : X.Opens} (htW : ∀ k, M.nonvanishingLocus (t k) ≤ W)
    (hW : ∀ a ∈ D.riemannForm.dualSubmodule L, g a ⁻¹ᵁ W ≤ W) :
    (⨆ i, M.nonvanishingLocus (s i)) ≤ W := by
  -- the sections whose nonvanishing locus lies in `W` form an `O`-module stable under the lifts
  let Q : Submodule O Γ(M, ⊤) :=
    { carrier := {t | M.nonvanishingLocus t ≤ W}
      add_mem' := fun ha hb ↦ (M.nonvanishingLocus_add_le _ _).trans (sup_le ha hb)
      zero_mem' := by simp
      smul_mem' := fun r t ht ↦ by
        rw [Set.mem_ofPred_eq, Scheme.Modules.base_smul_globalSections,
          Scheme.Modules.nonvanishingLocus_smul]
        exact inf_le_right.trans ht }
  -- membership in `Q` is, by definition, the inclusion of the nonvanishing locus in `W`
  have mem_Q (t : Γ(M, ⊤)) : t ∈ Q ↔ M.nonvanishingLocus t ≤ W := Iff.rfl
  have hQ : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ t ∈ Q, Λ a t ∈ Q := fun a ha t ht ↦ by
    rw [mem_Q, (hΛ a ha).nonvanishingLocus_apply]
    exact ((g a).preimage_mono ((mem_Q t).1 ht)).trans (hW a ha)
  refine iSup_le fun i ↦ ?_
  obtain ⟨σ, hσ, hσe⟩ := hM Q hQ (fun k ↦ (mem_Q _).2 (htW k)) i
  -- `σ` has the theta evaluation of `s i`, hence the same nonvanishing locus, which lies in `W`
  rw [h.nonvanishingLocus_eq_of_thetaEval_eq hd ((funext (h.thetaEval_section i)).trans hσe.symm)]
  exact (mem_Q σ).1 hσ

/-- **Open sets stable under translation that contain the nonvanishing loci.** In the situation
of `exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`, let the points `φ z` be dense in `X`. For
every finite family `f` of theta functions of type `D`, not all zero, there is `γ ≠ 0` such that
sections with theta evaluations `γ • f k` exist, and such that for any such sections `t k`, an
open set `W` of `X` that contains the nonvanishing loci of the `t k` and its own preimages under
the `g a`, `a ∈ L^⊥`, contains the nonvanishing loci of the coordinate sections `s i`; so it is
all of `X` when these have no common zero. -/
theorem exists_ne_zero_forall_iSup_nonvanishingLocus_le
    (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {N : ℕ} (hN : IsUnit (N : O))
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    {κ : Type*} [Finite κ] {f : κ → V → ℂ} (hf : ∀ k, f k ∈ D.thetaSpace)
    (hf₀ : ∃ k, f k ≠ 0) :
    ∃ γ : ℂ, γ ≠ 0 ∧ (∀ k, ∃ t, h.thetaEval t = γ • f k) ∧
      ∀ t : κ → Γ(M, ⊤), (∀ k, h.thetaEval (t k) = γ • f k) → ∀ W : X.Opens,
        (∀ k, M.nonvanishingLocus (t k) ≤ W) →
        (∀ a ∈ D.riemannForm.dualSubmodule L, g a ⁻¹ᵁ W ≤ W) →
        (⨆ i, M.nonvanishingLocus (s i)) ≤ W := by
  obtain ⟨γ, hγ, hM⟩ :=
    exists_ne_zero_forall_exists_mem_thetaEval_eq_iff hφ hL h hθ hD hN hNL hΛ hg hu hf hf₀
  refine ⟨γ, hγ, fun k ↦ ?_, fun t ht W htW hW ↦ ?_⟩
  · obtain ⟨t, -, ht⟩ := (hM ⊤ fun _ _ _ _ ↦ Submodule.mem_top).1
      (fun i ↦ ⟨s i, Submodule.mem_top, funext (h.thetaEval_section i)⟩) k
    exact ⟨t, ht⟩
  exact iSup_nonvanishingLocus_le_of_forall_mem h hd hΛ
    (fun P hP htP ↦ (hM P hP).2 fun k ↦ ⟨t k, htP k, ht k⟩) htW hW

/-- **The translates of sections with given theta evaluations vanish together only at common
zeros of the coordinate sections.** In the situation of
`exists_ne_zero_forall_iSup_nonvanishingLocus_le`, suppose moreover that `g b ≫ g a = g (a + b)`
for `a`, `b` in `L^⊥`. Then for any sections `t k` with theta evaluations `γ • f k`, the
nonvanishing loci of the translates `Λ a (t k)`, for `a ∈ L^⊥` and all `k`, cover the nonvanishing
loci of the `s i`; so they cover `X` when the `s i` have no common zero. -/
theorem exists_ne_zero_forall_iSup_nonvanishingLocus_le_iSup
    (hφ : ∀ z, IsAnalyticFamilyAt φ z)
    (hL : ∀ (l : L) (z : V), φ (z + l) = φ z)
    (h : HasThetaCoordinates M s (fun z ↦ (φ z).val) D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {N : ℕ} (hN : IsUnit (N : O))
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(M, ⊤) → Γ(M, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift M M (Λ a))
    (hg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ z).val ≫ g a = (φ (z + a)).val)
    (hgg : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ b ∈ D.riemannForm.dualSubmodule L,
      g b ≫ g a = g (a + b))
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    {κ : Type*} [Finite κ] {f : κ → V → ℂ} (hf : ∀ k, f k ∈ D.thetaSpace)
    (hf₀ : ∃ k, f k ≠ 0) :
    ∃ γ : ℂ, γ ≠ 0 ∧ (∀ k, ∃ t, h.thetaEval t = γ • f k) ∧
      ∀ t : κ → Γ(M, ⊤), (∀ k, h.thetaEval (t k) = γ • f k) →
        (⨆ i, M.nonvanishingLocus (s i)) ≤ ⨆ (a : D.riemannForm.dualSubmodule L) (k : κ),
          M.nonvanishingLocus (Λ a (t k)) := by
  obtain ⟨γ, hγ, hex, hW⟩ :=
    exists_ne_zero_forall_iSup_nonvanishingLocus_le hφ hL h hθ hd hD hN hNL hΛ hg hu hf hf₀
  refine ⟨γ, hγ, hex, fun t ht ↦ ?_⟩
  set W := ⨆ (a : D.riemannForm.dualSubmodule L) (k : κ), M.nonvanishingLocus (Λ a (t k))
    with hW_def
  -- `W` contains its preimages: the preimage under `g b` of the locus of `Λ a (t k)` is the locus
  -- of `Λ (a + b) (t k)`, as `g b ≫ g a = g (a + b)`
  have hWs : ∀ b ∈ D.riemannForm.dualSubmodule L, g b ⁻¹ᵁ W ≤ W := fun b hb ↦ by
    simp only [hW_def, Scheme.Hom.preimage_iSup]
    refine iSup₂_le fun a k ↦ le_iSup₂_of_le ⟨a + b, add_mem a.property hb⟩ k ?_
    rw [(hΛ a a.property).nonvanishingLocus_apply,
      (hΛ _ (add_mem a.property hb)).nonvanishingLocus_apply, ← hgg a a.property b hb,
      Scheme.Hom.comp_preimage]
  refine hW t ht W (fun k ↦ ?_) hWs
  -- `hu` at `0` gives `t k = u • Λ 0 (Λ 0 (t k))`, so the locus of `t k` lies in the preimage
  -- under `g 0` of that of `Λ 0 (t k)`, so in the preimage of `W`, which lies in `W`
  obtain ⟨u, hu₀⟩ := hu 0 (zero_mem _)
  calc M.nonvanishingLocus (t k) ≤ M.nonvanishingLocus (Λ 0 (Λ 0 (t k))) := by
        conv_lhs => rw [← hu₀ (t k), neg_zero]
        rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.nonvanishingLocus_smul]
        exact inf_le_right
    _ = g 0 ⁻¹ᵁ M.nonvanishingLocus (Λ 0 (t k)) := (hΛ 0 (zero_mem _)).nonvanishingLocus_apply _
    _ ≤ g 0 ⁻¹ᵁ W := (g 0).preimage_mono (le_iSup₂_of_le 0 k (by rw [ZeroMemClass.coe_zero]))
    _ ≤ W := hWs 0 (zero_mem _)

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
