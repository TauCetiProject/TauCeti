/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Bundle.SecondPage
public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Reorient

/-!
# The second page of a pulled-back Morse function under a change of orientations

Let `π : Z → B` be a fibre bundle over a manifold carrying a Morse function with critical points
`ι`, and let `TauCeti.BottChainData.morseBundle` be the Bott data of the pullback: chains `N C` on
the fibre over `C` and transports `T C D : N C → N D` along the base trajectories. The orientation
line of the negative normal bundle of the critical fibre over `C` is that of the negative space of
the base Hessian at `C`, so the data depend on a choice of orientations of these base negative
spaces. Reversing the orientations at the critical points with `ε C = -1`, for signs
`ε : ι → ℤˣ`, multiplies the transports by `ε C ε D`
(`TauCeti.BottChainData.reorient_morseBundle`). This file shows that the identification of the
second page of the index spectral sequence with the base Morse homology with local coefficients,
`E²_(l, m) = H_l(B; L_m)` (`TauCeti.BottChainData.morseBundleIndexPageThreeXIso`), is natural
under this change.

* **The coefficient complexes.** Multiplying the chain on each critical point `C` by `ε C` is an
  isomorphism from the base Morse complex with coefficients in the fibre chains for the transports
  `T` to that for the transports `ε C ε D T C D`
  (`TauCeti.morseBundleCoefficientComplexReorientIso`): it is the change of gauge of the
  coefficient system along the critical points.
* **The spectral sequences.** The same sign change is an isomorphism of the Bott complexes
  (`TauCeti.BottChainData.morseBundleReorientIso`), which respects the index filtrations and so
  induces an isomorphism of index spectral sequences
  (`TauCeti.BottChainData.morseBundleIndexSpectralSequenceReorientIso`).
* **Naturality.** Under the identifications of the first page with the base Morse chains with
  coefficients, the isomorphism of spectral sequences is the change of gauge
  (`TauCeti.BottChainData.morseBundleIndexFirstPageXIso_hom_naturality_reorient`), and under the
  identifications of the second page with the base Morse homology with coefficients it is the map
  in homology of the change of gauge
  (`TauCeti.BottChainData.morseBundleIndexPageThreeXIso_hom_naturality_reorient`).

## Main definitions

* `TauCeti.morseBundleCoefficientComplexReorientIso`: the change of gauge of the base Morse
  complex with coefficients.
* `TauCeti.BottChainData.morseBundleReorientIso`: the induced isomorphism of Bott complexes.
* `TauCeti.BottChainData.morseBundleIndexSpectralSequenceReorientIso`: the induced isomorphism of
  index spectral sequences.

## Main results

* `TauCeti.BottChainData.reorient_morseBundle`: reversing orientations multiplies the transports
  by `ε C ε D`.
* `TauCeti.BottChainData.morseBundleIndexFirstPageXIso_hom_naturality_reorient`: naturality of
  the first page.
* `TauCeti.BottChainData.morseBundleIndexPageThreeXIso_hom_naturality_reorient`: naturality of
  `E²_(l, m) = H_l(B; L_m)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.2 (the orientation lines of the Morse–Bott complex) and
  §6.4 (the filtrations of the Morse–Bott complex and their spectral sequences).
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapter 5 (the second page of the Leray–Serre spectral sequence as the homology of the base with
  local coefficients in the homology of the fibre).
-/

public section

open CategoryTheory HomologicalComplex Set

universe u v

namespace TauCeti

variable {ι : Type u} {R : Type*} [Ring R] {N : ι → Type v} [∀ C, AddCommGroup (N C)]
  [∀ C, Module R (N C)]

/-! ### The gauged transports -/

namespace BottChainData

section Transport

variable (ε : ι → ℤˣ) {transport : ∀ C D, N C →ₗ[R] N D}

/-- The gauged transports `ε C ε D T C D` lower the index by one where they are nonzero, when the
transports `T` do. -/
theorem rank_eq_add_one_of_units_smul_ne_zero {rank : ι → ℕ}
    (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1) (C D : ι)
    (h : (ε C * ε D) • transport C D ≠ 0) : rank C = rank D + 1 :=
  htransport C D fun h' ↦ h (by rw [h', smul_zero])

/-- The gauged transports `ε C ε D T C D` are chain maps when the transports `T` are. -/
theorem comp_units_smul_eq_units_smul_comp {boundary : ∀ C, N C →ₗ[R] N C}
    (hchain : ∀ C D, boundary D ∘ₗ transport C D = transport C D ∘ₗ boundary C) (C D : ι) :
    boundary D ∘ₗ ((ε C * ε D) • transport C D) =
      ((ε C * ε D) • transport C D) ∘ₗ boundary C := by
  rw [LinearMap.comp_smul, LinearMap.smul_comp, hchain]

/-- The gauged transports `ε C ε D T C D` satisfy the relation `∑_E T E D ∘ T C E = 0` when the
transports `T` do: the sign of the intermediate critical point `E` appears twice. -/
theorem sum_units_smul_comp_units_smul_eq_zero [Fintype ι]
    (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0) (C D : ι) :
    ∑ E, ((ε E * ε D) • transport E D) ∘ₗ ((ε C * ε E) • transport C E) = 0 := by
  have h (E : ι) : ((ε E * ε D) • transport E D) ∘ₗ ((ε C * ε E) • transport C E) =
      (ε C * ε D) • (transport E D ∘ₗ transport C E) := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    -- the sign of the intermediate critical point appears twice
    exact congrArg (· • _) (by simp [mul_comm, mul_left_comm])
  rw [Finset.sum_congr rfl fun E _ ↦ h E, ← Finset.smul_sum, hcomp, smul_zero]

/-- The gauged transports `ε C ε D T C D` keep the degree of a chain when the transports `T` do. -/
theorem units_smul_mem {S : ∀ C, ℤ → Submodule R (N C)}
    (htS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j) (C D : ι) (j : ℤ) (x : N C)
    (hx : x ∈ S C j) : ((ε C * ε D) • transport C D) x ∈ S D j := by
  rw [LinearMap.smul_apply]
  exact (S D j).smul_of_tower_mem _ (htS C D j x hx)

end Transport

end BottChainData

/-! ### The change of gauge of the coefficient complexes -/

section CoefficientComplex

variable (ε : ι → ℤˣ) [Fintype ι] {rank : ι → ℕ} (S : ∀ C, ℤ → Submodule R (N C))
  {transport : ∀ C D, N C →ₗ[R] N D}
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (htS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0)

omit [Fintype ι] in
/-- Multiplying the chain on each critical point by a sign keeps the chains of index `l` with
coefficients of degree `m`. -/
private theorem map_morseBundleChains_piCongrRight (l m : ℤ) :
    (morseBundleChains rank S l m).map
        (LinearEquiv.piCongrRight fun C ↦ DistribMulAction.toLinearEquiv R (N C) (ε C) :
          (∀ C, N C) →ₗ[R] ∀ C, N C) =
      morseBundleChains rank S l m := by
  ext x
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_morseBundleChains_iff,
    mem_morseBundleChains_iff]
  refine forall_congr' fun C ↦ ?_
  simp [Submodule.smul_mem_iff']

/-- **The change of gauge of the base Morse complex with coefficients.** Multiplying the chain on
each critical point `C` by the sign `ε C` is an isomorphism from the base Morse complex with
coefficients in the fibre chains of degree `m` for the transports `T`
(`TauCeti.morseBundleCoefficientComplex`) to that for the gauged transports `ε C ε D T C D`. -/
noncomputable def morseBundleCoefficientComplexReorientIso (m : ℤ) :
    morseBundleCoefficientComplex rank S transport htransport htS hcomp m ≅
      morseBundleCoefficientComplex rank S (fun C D ↦ (ε C * ε D) • transport C D)
        (BottChainData.rank_eq_add_one_of_units_smul_ne_zero ε htransport)
        (BottChainData.units_smul_mem ε htS)
        (BottChainData.sum_units_smul_comp_units_smul_eq_zero ε hcomp) m :=
  Hom.isoOfComponents
    (fun l ↦
      (LinearEquiv.ofSubmodules _ _ _ (map_morseBundleChains_piCongrRight ε S l m)).toModuleIso)
    (by
      rintro _ l rfl
      ext x : 2
      refine Subtype.ext (funext fun D ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [morseBundleCoefficientComplex_d_apply]
      -- The components multiply the chain on each critical point by its sign, by definition.
      -- Their objects are the terms of the coefficient complexes only up to unfolding, so the
      -- components are evaluated by `change` rather than by rewriting.
      change ∑ C, ((ε C * ε D) • transport C D) (ε C • x.val C) =
        ε D • (((morseBundleCoefficientComplex rank S transport htransport htS hcomp m).d
          (l + 1) l).hom x).val D
      rw [morseBundleCoefficientComplex_d_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      -- the sign of the source critical point appears twice
      simp [smul_smul, mul_comm, mul_left_comm])

/-- The change of gauge multiplies the chain on each critical point `C` by the sign `ε C`. -/
@[simp]
theorem morseBundleCoefficientComplexReorientIso_hom_f_apply (m l : ℤ)
    (x : (morseBundleCoefficientComplex rank S transport htransport htS hcomp m).X l) :
    (((morseBundleCoefficientComplexReorientIso ε S htransport htS hcomp m).hom.f l).hom x).val =
      fun C ↦ ε C • x.val C :=
  (rfl)

/-- The inverse of the change of gauge also multiplies the chain on each critical point `C` by the
sign `ε C`. -/
@[simp]
theorem morseBundleCoefficientComplexReorientIso_inv_f_apply (m l : ℤ)
    (x : (morseBundleCoefficientComplex rank S (fun C D ↦ (ε C * ε D) • transport C D)
      (BottChainData.rank_eq_add_one_of_units_smul_ne_zero ε htransport)
      (BottChainData.units_smul_mem ε htS)
      (BottChainData.sum_units_smul_comp_units_smul_eq_zero ε hcomp) m).X l) :
    (((morseBundleCoefficientComplexReorientIso ε S htransport htS hcomp m).inv.f l).hom x).val =
      fun C ↦ ε C • x.val C :=
  -- The inverse components multiply by `(ε C)⁻¹ = ε C`, by definition.
  funext fun C ↦ congrArg (· • x.val C) (Int.units_inv_eq_self (ε C))

end CoefficientComplex

namespace BottChainData

/-! ### The change of orientations of the pulled-back data -/

section Reorient

variable [Fintype ι] (rank : ι → ℕ) (n : ℕ) (boundary : ∀ C, N C →ₗ[R] N C)
  (hboundary : ∀ C, boundary C ∘ₗ boundary C = 0) (transport : ∀ C D, N C →ₗ[R] N D)
  (htransport : ∀ C D, transport C D ≠ 0 → rank C = rank D + 1)
  (hchain : ∀ C D, boundary D ∘ₗ transport C D = transport C D ∘ₗ boundary C)
  (hcomp : ∀ C D, ∑ E, transport E D ∘ₗ transport C E = 0) (ε : ι → ℤˣ)

/-- **Reversing orientations gauges the transports.** Reversing the orientations of the negative
normal lines of the critical fibres over the critical points with `ε C = -1` turns the Bott data of
the pulled-back Morse function with transports `T` into that with the transports
`ε C ε D T C D`. -/
theorem reorient_morseBundle :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).reorient ε =
      morseBundle rank n boundary hboundary (fun C D ↦ (ε C * ε D) • transport C D)
        (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
        (comp_units_smul_eq_units_smul_comp ε hchain)
        (sum_units_smul_comp_units_smul_eq_zero ε hcomp) := by
  ext1 <;> simp [funext_iff]

variable {S : ∀ C, ℤ → Submodule R (N C)}
  (hbS : ∀ C j, ∀ x ∈ S C j, boundary C x ∈ S C (j - 1))
  (htS : ∀ C D j, ∀ x ∈ S C j, transport C D x ∈ S D j)

/-- **The change of orientations of the Bott complex of a pulled-back Morse function.**
Multiplying the chain on the fibre over each critical point `C` by `ε C` is an isomorphism from the
Bott complex of the pulled-back data with transports `T` to that with the gauged transports
`ε C ε D T C D`, which is the Bott complex after reversing the orientations at the critical points
with `ε C = -1` (`TauCeti.BottChainData.reorient_morseBundle`). -/
noncomputable def morseBundleReorientIso :
    (morseBundle rank n boundary hboundary transport htransport hchain hcomp).chainComplex
        (boundary_morseBundle_mem hbS) (pushforward_morseBundle_mem htS) ≅
      (morseBundle rank n boundary hboundary (fun C D ↦ (ε C * ε D) • transport C D)
        (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
        (comp_units_smul_eq_units_smul_comp ε hchain)
        (sum_units_smul_comp_units_smul_eq_zero ε hcomp)).chainComplex
        (boundary_morseBundle_mem hbS) (pushforward_morseBundle_mem (units_smul_mem ε htS)) :=
  chainComplexIsoOfLinearEquiv _ _ _ _ _ _
    (LinearEquiv.piCongrRight fun C ↦ DistribMulAction.toLinearEquiv R (N C) (ε C))
    (fun k ↦ by
      rw [← reorient_morseBundle rank n boundary hboundary transport htransport hchain hcomp ε,
        totalDegree_reorient, map_totalDegree_piCongrRight])
    (fun x ↦ funext fun D ↦ by
      rw [← reorient_morseBundle rank n boundary hboundary transport htransport hchain hcomp ε]
      exact differential_reorient_apply _ ε x D)

/-- The change of orientations multiplies the chain on the fibre over each critical point `C` by
`ε C`. -/
@[simp]
theorem morseBundleReorientIso_hom_f_apply (k : ℤ)
    (x : (morseBundle rank n boundary hboundary transport htransport hchain hcomp).totalDegree S
      k) :
    (((morseBundleReorientIso rank n boundary hboundary transport htransport hchain hcomp ε hbS
        htS).hom.f k).hom x :
        (morseBundle rank n boundary hboundary (fun C D ↦ (ε C * ε D) • transport C D)
          (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
          (comp_units_smul_eq_units_smul_comp ε hchain)
          (sum_units_smul_comp_units_smul_eq_zero ε hcomp)).totalDegree S k).val =
      fun C ↦ ε C • x.val C :=
  funext fun C ↦ by simp [morseBundleReorientIso]

/-- The inverse of the change of orientations also multiplies the chain on the fibre over each
critical point `C` by `ε C`. -/
@[simp]
theorem morseBundleReorientIso_inv_f_apply (k : ℤ)
    (x : (morseBundle rank n boundary hboundary (fun C D ↦ (ε C * ε D) • transport C D)
      (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
      (comp_units_smul_eq_units_smul_comp ε hchain)
      (sum_units_smul_comp_units_smul_eq_zero ε hcomp)).totalDegree S k) :
    (((morseBundleReorientIso rank n boundary hboundary transport htransport hchain hcomp ε hbS
        htS).inv.f k).hom x :
        (morseBundle rank n boundary hboundary transport htransport hchain hcomp).totalDegree S
          k).val =
      fun C ↦ ε C • x.val C :=
  funext fun C ↦ by
    simp [morseBundleReorientIso, LinearEquiv.piCongrRight_symm, Int.units_inv_eq_self]

/-- **The index spectral sequence of a pulled-back Morse function under a change of
orientations.** The change of orientations (`TauCeti.BottChainData.morseBundleReorientIso`)
respects the index filtrations, so it induces an isomorphism from the index spectral sequence of
the pulled-back data with transports `T` to that with the gauged transports `ε C ε D T C D`. -/
noncomputable def morseBundleIndexSpectralSequenceReorientIso :
    morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain hcomp
        hbS htS ≅
      morseBundleIndexSpectralSequence rank n boundary hboundary
        (fun C D ↦ (ε C * ε D) • transport C D)
        (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
        (comp_units_smul_eq_units_smul_comp ε hchain)
        (sum_units_smul_comp_units_smul_eq_zero ε hcomp) hbS (units_smul_mem ε htS) :=
  spectralSequenceIso _ _ Int.cast_mono Int.cast_mono
    (morseBundleReorientIso rank n boundary hboundary transport htransport hchain hcomp ε hbS htS)
    (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ by simp)
      (morseBundleReorientIso_hom_f_apply rank n boundary hboundary transport htransport hchain
        hcomp ε hbS htS) _)
    (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ by simp)
      (morseBundleReorientIso_inv_f_apply rank n boundary hboundary transport htransport hchain
        hcomp ε hbS htS) _)

/-- The isomorphism of index spectral sequences induced by the change of orientations is the
morphism induced by the change of orientations of the Bott complexes. -/
@[simp]
theorem morseBundleIndexSpectralSequenceReorientIso_hom :
    (morseBundleIndexSpectralSequenceReorientIso rank n boundary hboundary transport htransport
        hchain hcomp ε hbS htS).hom =
      spectralSequenceMap _ _
        (morseBundleReorientIso rank n boundary hboundary transport htransport hchain hcomp ε hbS
          htS).hom Int.cast_mono Int.cast_mono
        (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ by simp)
          (morseBundleReorientIso_hom_f_apply rank n boundary hboundary transport htransport hchain
            hcomp ε hbS htS) _) :=
  spectralSequenceIso_hom ..

/-- The inverse of the isomorphism of index spectral sequences induced by the change of
orientations is the morphism induced by the inverse of the change of orientations of the Bott
complexes. -/
@[simp]
theorem morseBundleIndexSpectralSequenceReorientIso_inv :
    (morseBundleIndexSpectralSequenceReorientIso rank n boundary hboundary transport htransport
        hchain hcomp ε hbS htS).inv =
      spectralSequenceMap _ _
        (morseBundleReorientIso rank n boundary hboundary transport htransport hchain hcomp ε hbS
          htS).inv Int.cast_mono Int.cast_mono
        (fun _ ↦ mapsSublevel_of_f_apply_eq_smul (fun _ ↦ by simp)
          (morseBundleReorientIso_inv_f_apply rank n boundary hboundary transport htransport hchain
            hcomp ε hbS htS) _) :=
  spectralSequenceIso_inv ..

variable (hB : ∀ C, boundary C = 0)

/-- **The change of orientations on the first page.** For fibre chains with zero boundary, under
the identifications of the first pages with the base Morse chains with coefficients in the fibre
chains (`TauCeti.BottChainData.morseBundleIndexFirstPageXIso`), the isomorphism of index spectral
sequences induced by the change of orientations is the change of gauge
(`TauCeti.morseBundleCoefficientComplexReorientIso`). -/
@[reassoc]
theorem morseBundleIndexFirstPageXIso_hom_naturality_reorient (pq : ℤ × ℤ) (k l m : ℤ)
    (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((morseBundleIndexSpectralSequenceReorientIso rank n boundary hboundary transport htransport
        hchain hcomp ε hbS htS).hom.hom 2).f pq ≫
        (morseBundleIndexFirstPageXIso rank n boundary hboundary
          (fun C D ↦ (ε C * ε D) • transport C D)
          (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
          (comp_units_smul_eq_units_smul_comp ε hchain)
          (sum_units_smul_comp_units_smul_eq_zero ε hcomp) hbS (units_smul_mem ε htS) hB pq k l m
          hk hl hm).hom =
      (morseBundleIndexFirstPageXIso rank n boundary hboundary transport htransport hchain hcomp
          hbS htS hB pq k l m hk hl hm).hom ≫
        (morseBundleCoefficientComplexReorientIso ε S htransport htS hcomp m).hom.f l := by
  ext x : 2
  refine Subtype.ext (funext fun C ↦ ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [morseBundleCoefficientComplexReorientIso_hom_f_apply, morseBundleIndexFirstPageXIso_hom_apply]
  beta_reduce
  rw [morseBundleIndexFirstPageXIso_hom_apply, indexSpectralSequenceFirstPageXIsoX_def,
    indexSpectralSequenceFirstPageXIsoX_def, morseBundleIndexSpectralSequenceReorientIso_hom,
    spectralSequenceFirstPageXIsoX_hom_spectralSequenceMap_apply (hvv := fun _ ↦ by simp)
      (hφ := morseBundleReorientIso_hom_f_apply rank n boundary hboundary transport htransport
        hchain hcomp ε hbS htS)]
  exact smul_comm _ _ _

/-- **`E²_(l, m) = H_l(B; L_m)` is natural under changes of orientations.** For fibre chains with
zero boundary, under the identifications of the second pages (numbered `3`) of the index spectral
sequences with the base Morse homology with coefficients in the fibre chains
(`TauCeti.BottChainData.morseBundleIndexPageThreeXIso`), the isomorphism of index spectral
sequences induced by the change of orientations is the map in homology of the change of gauge
(`TauCeti.morseBundleCoefficientComplexReorientIso`). -/
@[reassoc]
theorem morseBundleIndexPageThreeXIso_hom_naturality_reorient (pq : ℤ × ℤ) (k l m : ℤ)
    (hk : pq.1 + pq.2 = -k) (hl : pq.2 + 1 = l) (hm : l + m = k) :
    ((morseBundleIndexSpectralSequenceReorientIso rank n boundary hboundary transport htransport
        hchain hcomp ε hbS htS).hom.hom 3).f pq ≫
        (morseBundleIndexPageThreeXIso rank n boundary hboundary
          (fun C D ↦ (ε C * ε D) • transport C D)
          (rank_eq_add_one_of_units_smul_ne_zero ε htransport)
          (comp_units_smul_eq_units_smul_comp ε hchain)
          (sum_units_smul_comp_units_smul_eq_zero ε hcomp) hbS (units_smul_mem ε htS) hB pq k l m
          hk hl hm).hom =
      (morseBundleIndexPageThreeXIso rank n boundary hboundary transport htransport hchain hcomp
          hbS htS hB pq k l m hk hl hm).hom ≫
        homologyMap (morseBundleCoefficientComplexReorientIso ε S htransport htS hcomp m).hom
          l := by
  -- The classes of the cycles of the first page, carried to the second page, generate it.
  rw [← cancel_epi (((morseBundleIndexSpectralSequence rank n boundary hboundary transport
    htransport hchain hcomp hbS htS).page 2).homologyπ pq ≫
      ((morseBundleIndexSpectralSequence rank n boundary hboundary transport htransport hchain
        hcomp hbS htS).iso 2 3 pq).hom)]
  -- On such a class the morphism of the second pages is induced by that of the first pages.
  simp only [Category.assoc]
  rw [← SpectralSequence.Hom.comm_assoc _ 2 3]
  simp only [homologyπ_naturality_assoc, homologyπ_naturality,
    homologyπ_comp_iso_hom_comp_morseBundleIndexPageThreeXIso_hom,
    reassoc_of% (homologyπ_comp_iso_hom_comp_morseBundleIndexPageThreeXIso_hom rank n boundary
      hboundary transport htransport hchain hcomp hbS htS hB pq k l m hk hl hm)]
  -- Both sides are now classes of cycles of the base Morse complexes with coefficients.
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (iCycles _ l)]
  simp only [Category.assoc, liftCycles_i, cyclesMap_i, cyclesMap_i_assoc, liftCycles_i_assoc,
    morseBundleIndexFirstPageXIso_hom_naturality_reorient]

end Reorient

end BottChainData

end TauCeti
