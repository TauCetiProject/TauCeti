/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.FirstDifferential
public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Naturality

/-!
# The critical-value spectral sequence under a change of orientations

The chains of a Bott complex on a component `C` have coefficients in the orientation line of its
negative normal bundle, so the complex depends on a choice of these orientations. Reversing the
orientations of the components with `ε C = -1`, for signs `ε : ι → ℤˣ`, replaces the Bott data `B`
by `B.reorient ε`, and negating the chains on those components is an isomorphism of Bott complexes
(`TauCeti.BottChainData.chainComplexReorientIso`). This file shows that such sign changes respect
the critical-value filtrations, so that the critical-value spectral sequences are natural under
changes of orientations.

* **Sign changes preserve sublevels.** A chain map of Bott complexes on the same components that
  multiplies the chain on each component `C` by a sign `ε C` sends a chain supported on the
  components of value at most `b` to a chain supported on the same components
  (`TauCeti.BottChainData.mapsSublevel_of_f_apply_eq_smul`). On each band it induces the same sign
  change (`TauCeti.BottChainData.bandMap_f_apply_coe_of_f_apply_eq_smul`), so by
  `TauCeti.BottChainData.spectralSequenceFirstPageXIso_hom_naturality` the induced morphism of
  critical-value spectral sequences is, on the first page, the map in homology of the sign change
  of each band. For Bott data with zero boundaries, whose first pages are the chains of the bands
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`), it is the sign change itself
  (`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_spectralSequenceMap_apply`).
* **The spectral sequences.** Hence the orientation-change isomorphism induces an isomorphism of
  critical-value spectral sequences (`TauCeti.BottChainData.spectralSequenceReorientIso`), for
  every critical-value function and every choice of cut values. On the abutment it is the map in
  homology of the orientation-change isomorphism, by
  `TauCeti.BottChainData.filtrationAbutmentIso_hom_naturality`.

## Main definitions

* `TauCeti.BottChainData.spectralSequenceReorientIso`: the isomorphism of critical-value spectral
  sequences induced by a change of orientations.

## Main results

* `TauCeti.BottChainData.mapsSublevel_of_f_apply_eq_smul`: a sign change on each component
  preserves every sublevel.
* `TauCeti.BottChainData.bandMap_f_apply_coe_of_f_apply_eq_smul`: its band maps are the same sign
  changes.
* `TauCeti.BottChainData.spectralSequenceFirstPageXIsoX_hom_spectralSequenceMap_apply`: with zero
  boundaries, the induced morphism on the first page of chains is the same sign change.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (the orientation lines of the Morse–Bott complex) and
  §6.4 (the filtrations of the Morse–Bott complex and their spectral sequences).
-/

public section

open CategoryTheory HomologicalComplex Set

universe u v

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type u} [Fintype ι] {M : ι → Type v}
  [∀ C, AddCommGroup (M C)] [∀ C, Module R (M C)] {S : ∀ C, ℤ → Submodule R (M C)}
  (ε : ι → ℤˣ) {v : ι → ℝ}

/-! ### Sign changes on the components -/

section Sign

variable {B B' : BottChainData R ι M}
  {hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1)}
  {hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D)}
  {hboundary' : ∀ C j, ∀ x ∈ S C j, B'.boundary C x ∈ S C (j - 1)}
  {hpushforward' : ∀ C D j, ∀ x ∈ S C j,
    B'.pushforward C D x ∈ S D (j + bottDegreeShift B'.rank C D)}
  {φ : B.chainComplex hboundary hpushforward ⟶ B'.chainComplex hboundary' hpushforward'}
  {ε} {v' : ι → ℝ}

/-- **A sign change on each component preserves every sublevel.** A chain map of Bott complexes on
the same components which multiplies the chain on each component `C` by a sign `ε C` sends a chain
supported on the components of value at most `b` to a chain supported on the same components, for
critical values `v'` of the target agreeing with the critical values `v` of the source. -/
theorem mapsSublevel_of_f_apply_eq_smul (hvv : ∀ C, v' C = v C)
    (hφ : ∀ k (x : B.totalDegree S k),
      ((φ.f k).hom x : B'.totalDegree S k).val = fun C ↦ ε C • x.val C) (b : ℝ) :
    MapsSublevel v v' φ b b :=
  (mapsSublevel_iff _ _).2 fun k x hx D hD ↦ by simp [hφ k x, hx D (hvv D ▸ hD)]

/-- **The band maps of a sign change are the same sign change.** If a chain map of Bott complexes
multiplies the chain on each component `C` by a sign `ε C`, so does the chain map it induces on the
Bott complexes of each band `Ioc b₀ b₁`. -/
theorem bandMap_f_apply_coe_of_f_apply_eq_smul (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
    (hv' : ∀ C D, v' C ≤ v' D → B'.pushforward C D = 0) (hvv : ∀ C, v' C = v C)
    (hφ : ∀ k (x : B.totalDegree S k),
      ((φ.f k).hom x : B'.totalDegree S k).val = fun C ↦ ε C • x.val C)
    {b₀ b₁ : ℝ} (hb : b₀ ≤ b₁) (k : ℤ)
    (x : (B.restrict (fun C ↦ v C ∈ Ioc b₀ b₁)
      (B.pushforward_comp_pushforward_eq_zero_of_ordConnected v hv _)).totalDegree
        (restrictGrading (fun C ↦ v C ∈ Ioc b₀ b₁) S) k) :
    (((bandMap hv hv' φ hb hb (mapsSublevel_of_f_apply_eq_smul hvv hφ b₀)
        (mapsSublevel_of_f_apply_eq_smul hvv hφ b₁)).f k).hom x :
        (B'.restrict (fun C ↦ v' C ∈ Ioc b₀ b₁)
          (B'.pushforward_comp_pushforward_eq_zero_of_ordConnected v' hv' _)).totalDegree
            (restrictGrading (fun C ↦ v' C ∈ Ioc b₀ b₁) S) k).val =
      fun C ↦ ε C • x.val C := by
  -- The chain `x` is an element of a term of `complexOn`, which is the total-degree piece only up
  -- to unfolding, so the band map is rewritten through `Eq.trans`.
  refine (bandMap_f_apply_coe _ _ _ _ _ _ _ k x).trans ?_
  rw [hφ]
  funext C
  rw [restrictProj_apply, Submodule.coe_inclusion]
  split_ifs with hC
  · rfl
  · rw [B.apply_eq_zero_of_mem_restrict_totalDegree _ _ x.property (hvv C ▸ hC), smul_zero]

/-- **A sign change on the first page of chains.** For Bott data with zero boundaries, whose first
pages are identified with the chains of the bands
(`TauCeti.BottChainData.spectralSequenceFirstPageXIsoX`), the morphism of critical-value spectral
sequences induced by a chain map multiplying the chain on each component `C` by a sign `ε C`
multiplies the chains of the first page by the same signs. -/
theorem spectralSequenceFirstPageXIsoX_hom_spectralSequenceMap_apply
    (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0)
    (hv' : ∀ C D, v' C ≤ v' D → B'.pushforward C D = 0) (hvv : ∀ C, v' C = v C) {a : ℤ → ℝ}
    (ha : Monotone a) (hB : ∀ C, B.boundary C = 0) (hB' : ∀ C, B'.boundary C = 0)
    (hφ : ∀ k (x : B.totalDegree S k),
      ((φ.f k).hom x : B'.totalDegree S k).val = fun C ↦ ε C • x.val C)
    (pq : ℤ × ℤ) (n : ℤ) (hn : pq.1 + pq.2 = -n)
    (hband : ∀ C D, v C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v C = v D)
    (hband' : ∀ C D, v' C ∈ Ioc (a pq.2) (a (pq.2 + 1)) → v' D ∈ Ioc (a pq.2) (a (pq.2 + 1)) →
      v' C = v' D)
    (x : ((B.spectralSequence v hv hboundary hpushforward ha).page 2).X pq) :
    ((B'.spectralSequenceFirstPageXIsoX v' hv' hboundary' hpushforward' ha hB' pq n hn
        hband').hom.hom
        ((((spectralSequenceMap hv hv' φ ha ha fun _ ↦
          mapsSublevel_of_f_apply_eq_smul hvv hφ _).hom 2 le_rfl).f pq).hom x)).val =
      fun C ↦ ε C • ((B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB pq n hn
        hband).hom.hom x).val C := by
  -- On the first page the morphism is the band map, read through the identifications of the
  -- homology of the bands, whose differentials vanish, with their chains.
  have key : ((spectralSequenceMap hv hv' φ ha ha fun _ ↦
      mapsSublevel_of_f_apply_eq_smul hvv hφ _).hom 2 le_rfl).f pq ≫
        (B'.spectralSequenceFirstPageXIsoX v' hv' hboundary' hpushforward' ha hB' pq n hn
          hband').hom =
      (B.spectralSequenceFirstPageXIsoX v hv hboundary hpushforward ha hB pq n hn hband).hom ≫
        (bandMap hv hv' φ (ha (Int.le_add_one le_rfl)) (ha (Int.le_add_one le_rfl))
          (mapsSublevel_of_f_apply_eq_smul hvv hφ _)
          (mapsSublevel_of_f_apply_eq_smul hvv hφ _)).f n := by
    rw [spectralSequenceFirstPageXIsoX_def, spectralSequenceFirstPageXIsoX_def, Iso.trans_hom,
      Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, spectralSequenceFirstPageXIso_hom_naturality_assoc,
      Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, XIsoHomologyOfDEqZero_hom_naturality _ _
      (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _)
      (B.complexOn_d_eq_zero v hv hboundary hpushforward hB _ hband _ _), Iso.inv_hom_id_assoc]
  have h := congrArg (fun f ↦ (f.hom x).val) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.trans (bandMap_f_apply_coe_of_f_apply_eq_smul hv hv' hvv hφ _ n _)

end Sign

/-! ### The spectral sequences -/

section SpectralSequence

variable (B : BottChainData R ι M) (hboundary : ∀ C j, ∀ x ∈ S C j, B.boundary C x ∈ S C (j - 1))
  (hpushforward : ∀ C D j, ∀ x ∈ S C j,
    B.pushforward C D x ∈ S D (j + bottDegreeShift B.rank C D))
  (hv : ∀ C D, v C ≤ v D → B.pushforward C D = 0) {a : ℤ → ℝ} (ha : Monotone a)

/-- **The critical-value spectral sequence does not depend on the orientations.** Negating the
chains on the components with `ε C = -1`
(`TauCeti.BottChainData.chainComplexReorientIso`) respects the critical-value filtrations, so it
induces an isomorphism from the critical-value spectral sequence of `B` to that of `B.reorient ε`,
for every critical-value function `v` and every monotone choice of cut values `a`. -/
noncomputable def spectralSequenceReorientIso :
    B.spectralSequence v hv hboundary hpushforward ha ≅
      (B.reorient ε).spectralSequence v
        (fun C D h ↦ (B.reorient_pushforward_eq_zero_iff ε C D).2 (hv C D h))
        (by simpa only [reorient_boundary] using hboundary)
        (reorient_pushforward_mem ε hpushforward) ha :=
  spectralSequenceIso _ _ ha ha (B.chainComplexReorientIso ε hboundary hpushforward)
    (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ rfl)
      (B.chainComplexReorientIso_hom_f_apply ε hboundary hpushforward) _)
    (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ rfl)
      (B.chainComplexReorientIso_inv_f_apply ε hboundary hpushforward) _)

/-- The isomorphism of critical-value spectral sequences induced by a change of orientations is
the morphism induced by the orientation-change isomorphism of Bott complexes. -/
@[simp]
theorem spectralSequenceReorientIso_hom :
    (B.spectralSequenceReorientIso ε hboundary hpushforward hv ha).hom =
      spectralSequenceMap hv _ (B.chainComplexReorientIso ε hboundary hpushforward).hom ha ha
        (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ rfl)
          (B.chainComplexReorientIso_hom_f_apply ε hboundary hpushforward) _) :=
  spectralSequenceIso_hom ..

/-- The inverse of the isomorphism of critical-value spectral sequences induced by a change of
orientations is the morphism induced by the inverse of the orientation-change isomorphism of Bott
complexes. -/
@[simp]
theorem spectralSequenceReorientIso_inv :
    (B.spectralSequenceReorientIso ε hboundary hpushforward hv ha).inv =
      spectralSequenceMap _ hv (B.chainComplexReorientIso ε hboundary hpushforward).inv ha ha
        (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ rfl)
          (B.chainComplexReorientIso_inv_f_apply ε hboundary hpushforward) _) :=
  spectralSequenceIso_inv ..

end SpectralSequence

end BottChainData

end TauCeti
