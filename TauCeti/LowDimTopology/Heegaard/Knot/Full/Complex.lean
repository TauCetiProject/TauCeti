/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import TauCeti.LowDimTopology.Heegaard.Knot.Full.Grading

/-!
# The Maslov-graded full complex of a multi-pointed Heegaard diagram and its subcomplexes

Let `H` be a multi-pointed Heegaard diagram with basepoints `z₁, …, z_b` and `gr` a Maslov grading
of its generators (`TauCeti.HeegaardRegionSystem.IsMaslovGrading`). The full differential, with one
variable `X_{zᵢ}` for each basepoint, lowers the degree of the full complex by one
(`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_fullDifferential`), where `X^e x` has
degree `gr(x) - 2 ∑ᵢ e(zᵢ)`. Whenever the full differential squares to zero, its pieces of integer
degree, with the restricted differentials, form a chain complex of `𝔽₂`-vector spaces indexed by
`ℤ` (`TauCeti.HeegaardRegionSystem.fullGradedComplex`). The variables lower the degree by two, so
its terms are vector spaces over `𝔽₂` and not modules over the polynomial ring.

An `𝔽₂`-subspace `F` of the full complex which the full differential maps into itself, such as a
level of an Alexander filtration, cuts out a subcomplex
(`TauCeti.HeegaardRegionSystem.fullGradedSubcomplex`) whose term in degree `m` consists of the
chains of `F` of degree `m`. Inclusions of such subspaces give chain maps between these
subcomplexes (`TauCeti.HeegaardRegionSystem.fullGradedSubcomplexMap`) and into the full complex
(`TauCeti.HeegaardRegionSystem.fullGradedSubcomplexι`), compatibly with each other: an increasing
family of such subspaces is a filtration of the Maslov-graded full complex by subcomplexes.
A family of `𝔽₂`-linear equivalences of the terms with those of another chain complex which
intertwines the differentials gives an isomorphism of chain complexes
(`TauCeti.HeegaardRegionSystem.fullGradedComplexIsoOfLinearEquiv` and
`TauCeti.HeegaardRegionSystem.fullGradedSubcomplexIsoOfLinearEquiv`).

The construction of these complexes and inclusions follows the grid-side
`TauCeti.GridDiagram.gradedFilteredComplex` and
`TauCeti.OddComponentGridDiagram.alexanderFiltrationComplex`, with its inclusions
`TauCeti.OddComponentGridDiagram.alexanderFiltrationComplexMap` and
`TauCeti.OddComponentGridDiagram.alexanderFiltrationComplexι`, in
`TauCeti.KnotTheory.Grid.Filtered.Complex`.

The full differential counts domains rather than holomorphic disks, so that it squares to zero is a
hypothesis here rather than a theorem. For the Heegaard diagram of a grid diagram pointed at its
`O`-markings it holds by the filtered grid complex, and the complexes of this file are then the
filtered grid complexes (`TauCeti.LowDimTopology.Heegaard.Grid.Minus.Filtered`).

## Main definitions

* `TauCeti.HeegaardRegionSystem.fullGradedComplex`: the full complex as a chain complex of
  `𝔽₂`-vector spaces graded by the Maslov grading.
* `TauCeti.HeegaardRegionSystem.fullGradedSubcomplex`: the subcomplex cut out by a subspace
  preserved by the full differential.
* `TauCeti.HeegaardRegionSystem.fullGradedSubcomplexMap` and
  `TauCeti.HeegaardRegionSystem.fullGradedSubcomplexι`: the inclusions of these subcomplexes in
  each other and in the full complex.
* `TauCeti.HeegaardRegionSystem.fullGradedComplexIsoOfLinearEquiv` and
  `TauCeti.HeegaardRegionSystem.fullGradedSubcomplexIsoOfLinearEquiv`: isomorphisms of these
  complexes with chain complexes given by explicit linear data.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and knot invariants*, Adv. Math. **186** (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §3, for the knot filtration of the
  Maslov-graded complex.
* C. Manolescu, P. Ozsváth and S. Sarkar, *A combinatorial description of knot Floer homology*,
  Ann. of Math. **169** (2009), [arXiv:math/0607691](https://arxiv.org/abs/math/0607691), §2, for
  the multi-pointed complexes with one variable for each basepoint.
-/

public section

open CategoryTheory

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint]
  {χ : Region → ℤ} {gr : H.Generator → ℚ}

/-- The full differential maps a chain of integer degree `m + 1` to a chain of degree `m`. -/
theorem IsMaslovGrading.fullDifferential_mem_fullGradedPiece (hgr : H.IsMaslovGrading χ gr)
    {m : ℤ} {c : H.Generator →₀ MvPolynomial Basepoint (ZMod 2)}
    (hc : c ∈ H.fullGradedPiece gr ((m + 1 : ℤ) : ℚ)) :
    H.fullDifferential χ c ∈ H.fullGradedPiece gr (m : ℚ) := by
  have h := hgr.isHomogeneous_fullDifferential.map_mem hc
  rwa [Int.cast_add, Int.cast_one, add_neg_cancel_right] at h

/-! ### The Maslov-graded full complex -/

/-- The full differential restricted to the pieces of consecutive integer degrees `m + 1` and `m`
of the full complex. -/
noncomputable def fullGradedDifferential (hgr : H.IsMaslovGrading χ gr) (m : ℤ) :
    H.fullGradedPiece gr ((m + 1 : ℤ) : ℚ) →ₗ[ZMod 2] H.fullGradedPiece gr (m : ℚ) :=
  ((H.fullDifferential χ).restrictScalars (ZMod 2)).restrict fun _ hc =>
    hgr.fullDifferential_mem_fullGradedPiece hc

/-- The restricted differential is the full differential of the underlying chain. -/
@[simp]
theorem coe_fullGradedDifferential (hgr : H.IsMaslovGrading χ gr) (m : ℤ)
    (c : H.fullGradedPiece gr ((m + 1 : ℤ) : ℚ)) :
    (fullGradedDifferential hgr m c : H.Generator →₀ MvPolynomial Basepoint (ZMod 2)) =
      H.fullDifferential χ c :=
  (rfl)

/-- Consecutive restricted differentials compose to zero when the full differential squares to
zero. -/
theorem fullGradedDifferential_comp_eq_zero (hgr : H.IsMaslovGrading χ gr)
    (hsq : H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0) (m : ℤ) :
    (fullGradedDifferential hgr m).comp (fullGradedDifferential hgr (m + 1)) = 0 := by
  ext c : 1
  apply Subtype.ext
  simpa using LinearMap.congr_fun hsq (c : H.Generator →₀ MvPolynomial Basepoint (ZMod 2))

/-- The **Maslov-graded full complex** of a multi-pointed Heegaard diagram whose full differential
squares to zero: the chain complex of `𝔽₂`-vector spaces whose term in degree `m` is the span of
the chains `X^e x` with `gr(x) - 2 ∑ᵢ e(zᵢ) = m`, with the full differential. -/
noncomputable def fullGradedComplex (hgr : H.IsMaslovGrading χ gr)
    (hsq : H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0) :
    ChainComplex (ModuleCat (ZMod 2)) ℤ :=
  ChainComplex.of (fun m => ModuleCat.of (ZMod 2) (H.fullGradedPiece gr (m : ℚ)))
    (fun m => ModuleCat.ofHom (fullGradedDifferential hgr m)) fun m => by
      rw [← ModuleCat.ofHom_comp, fullGradedDifferential_comp_eq_zero hgr hsq,
        ModuleCat.ofHom_zero]

variable (hgr : H.IsMaslovGrading χ gr) (hsq : H.fullDifferential χ ∘ₗ H.fullDifferential χ = 0)

/-- The term of degree `m` of the Maslov-graded full complex is the piece of degree `m`. -/
@[simp]
theorem fullGradedComplex_X (m : ℤ) :
    (fullGradedComplex hgr hsq).X m = ModuleCat.of (ZMod 2) (H.fullGradedPiece gr (m : ℚ)) :=
  (rfl)

/-- The differential of the Maslov-graded full complex is the restricted full differential. -/
@[simp]
theorem fullGradedComplex_d (m : ℤ) :
    (fullGradedComplex hgr hsq).d (m + 1) m =
      eqToHom (fullGradedComplex_X hgr hsq (m + 1)) ≫
        ModuleCat.ofHom (fullGradedDifferential hgr m) ≫
          eqToHom (fullGradedComplex_X hgr hsq m).symm := by
  simp only [fullGradedComplex, ChainComplex.of_d]
  -- The object identifications are identities on the explicit graded pieces.
  ext c
  rfl

/-! ### Subcomplexes cut out by subspaces preserved by the differential -/

variable {F F' F'' : Submodule (ZMod 2) (H.Generator →₀ MvPolynomial Basepoint (ZMod 2))}

/-- The full differential restricted to the chains of a subspace `F`, preserved by it, of
consecutive integer degrees `m + 1` and `m`. -/
noncomputable def fullGradedSubcomplexDifferential (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (m : ℤ) :
    ↥(H.fullGradedPiece gr ((m + 1 : ℤ) : ℚ) ⊓ F) →ₗ[ZMod 2] ↥(H.fullGradedPiece gr (m : ℚ) ⊓ F) :=
  ((H.fullDifferential χ).restrictScalars (ZMod 2)).restrict fun c hc =>
    ⟨hgr.fullDifferential_mem_fullGradedPiece hc.1, hF c hc.2⟩

/-- The restricted differential is the full differential of the underlying chain. -/
@[simp]
theorem coe_fullGradedSubcomplexDifferential (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) (m : ℤ)
    (c : ↥(H.fullGradedPiece gr ((m + 1 : ℤ) : ℚ) ⊓ F)) :
    (fullGradedSubcomplexDifferential hgr hF m c :
        H.Generator →₀ MvPolynomial Basepoint (ZMod 2)) =
      H.fullDifferential χ c :=
  (rfl)

include hsq in
/-- Consecutive restricted differentials on a subspace compose to zero when the full differential
squares to zero. -/
theorem fullGradedSubcomplexDifferential_comp_eq_zero
    (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) (m : ℤ) :
    (fullGradedSubcomplexDifferential hgr hF m).comp
      (fullGradedSubcomplexDifferential hgr hF (m + 1)) = 0 := by
  ext c : 1
  apply Subtype.ext
  simpa using LinearMap.congr_fun hsq (c : H.Generator →₀ MvPolynomial Basepoint (ZMod 2))

/-- The **subcomplex cut out by a subspace** `F` of the full complex preserved by the full
differential: its term in degree `m` consists of the chains of `F` of degree `m`. For `F` a level
of an Alexander filtration this is that level of the filtered Maslov-graded complex. -/
noncomputable def fullGradedSubcomplex (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) :
    ChainComplex (ModuleCat (ZMod 2)) ℤ :=
  ChainComplex.of (fun m => ModuleCat.of (ZMod 2) ↥(H.fullGradedPiece gr (m : ℚ) ⊓ F))
    (fun m => ModuleCat.ofHom (fullGradedSubcomplexDifferential hgr hF m)) fun m => by
      rw [← ModuleCat.ofHom_comp, fullGradedSubcomplexDifferential_comp_eq_zero hgr hsq hF,
        ModuleCat.ofHom_zero]

/-- The term of degree `m` of the subcomplex cut out by `F` consists of the chains of `F` of
degree `m`. -/
@[simp]
theorem fullGradedSubcomplex_X (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) (m : ℤ) :
    (fullGradedSubcomplex hgr hsq hF).X m =
      ModuleCat.of (ZMod 2) ↥(H.fullGradedPiece gr (m : ℚ) ⊓ F) :=
  (rfl)

/-- The differential of the subcomplex cut out by `F` is the restricted full differential. -/
@[simp]
theorem fullGradedSubcomplex_d (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) (m : ℤ) :
    (fullGradedSubcomplex hgr hsq hF).d (m + 1) m =
      eqToHom (fullGradedSubcomplex_X hgr hsq hF (m + 1)) ≫
        ModuleCat.ofHom (fullGradedSubcomplexDifferential hgr hF m) ≫
          eqToHom (fullGradedSubcomplex_X hgr hsq hF m).symm := by
  simp only [fullGradedSubcomplex, ChainComplex.of_d]
  -- The object identifications are identities on the explicit graded pieces.
  ext c
  rfl

/-- The inclusion of the subcomplex cut out by `F` in the one cut out by a larger subspace `F'`. -/
noncomputable def fullGradedSubcomplexMap (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (hF' : ∀ c ∈ F', H.fullDifferential χ c ∈ F') (h : F ≤ F') :
    fullGradedSubcomplex hgr hsq hF ⟶ fullGradedSubcomplex hgr hsq hF' :=
  ChainComplex.ofHom
    (fun m => ModuleCat.ofHom (Submodule.inclusion (inf_le_inf_left _ h))) fun m => by
      simp only [fullGradedSubcomplex_d]
      ext c
      -- Both routes apply the full differential to the same chain.
      rfl

/-- The inclusion of the subcomplex cut out by `F` in the Maslov-graded full complex. -/
noncomputable def fullGradedSubcomplexι (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) :
    fullGradedSubcomplex hgr hsq hF ⟶ fullGradedComplex hgr hsq :=
  ChainComplex.ofHom
    (fun m => ModuleCat.ofHom (Submodule.inclusion inf_le_left)) fun m => by
      simp only [fullGradedSubcomplex_d, fullGradedComplex_d]
      ext c
      -- Both routes apply the full differential to the same chain.
      rfl

/-- The inclusion of subcomplexes is the inclusion of chains in each degree. -/
@[simp]
theorem fullGradedSubcomplexMap_f (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (hF' : ∀ c ∈ F', H.fullDifferential χ c ∈ F') (h : F ≤ F') (m : ℤ) :
    (fullGradedSubcomplexMap hgr hsq hF hF' h).f m =
      eqToHom (fullGradedSubcomplex_X hgr hsq hF m) ≫
        ModuleCat.ofHom (Submodule.inclusion (inf_le_inf_left _ h)) ≫
          eqToHom (fullGradedSubcomplex_X hgr hsq hF' m).symm :=
  (rfl)

/-- The inclusion in the full complex is the inclusion of chains in each degree. -/
@[simp]
theorem fullGradedSubcomplexι_f (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) (m : ℤ) :
    (fullGradedSubcomplexι hgr hsq hF).f m =
      eqToHom (fullGradedSubcomplex_X hgr hsq hF m) ≫
        ModuleCat.ofHom (Submodule.inclusion (p := H.fullGradedPiece gr (m : ℚ) ⊓ F)
          (p' := H.fullGradedPiece gr (m : ℚ)) inf_le_left) ≫
          eqToHom (fullGradedComplex_X hgr hsq m).symm :=
  (rfl)

/-- The inclusion of subcomplexes is injective in every degree. -/
instance mono_fullGradedSubcomplexMap_f (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (hF' : ∀ c ∈ F', H.fullDifferential χ c ∈ F') (h : F ≤ F') (m : ℤ) :
    Mono ((fullGradedSubcomplexMap hgr hsq hF hF' h).f m) :=
  (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective (inf_le_inf_left _ h))

/-- The inclusion in the full complex is injective in every degree. -/
instance mono_fullGradedSubcomplexι_f (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) (m : ℤ) :
    Mono ((fullGradedSubcomplexι hgr hsq hF).f m) :=
  (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective inf_le_left)

/-- The inclusion of subcomplexes is a monomorphism of chain complexes. -/
instance mono_fullGradedSubcomplexMap (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (hF' : ∀ c ∈ F', H.fullDifferential χ c ∈ F') (h : F ≤ F') :
    Mono (fullGradedSubcomplexMap hgr hsq hF hF' h) :=
  HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance

/-- The subcomplex cut out by `F` is a subcomplex of the full complex. -/
instance mono_fullGradedSubcomplexι (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) :
    Mono (fullGradedSubcomplexι hgr hsq hF) :=
  HomologicalComplex.mono_of_mono_f _ fun _ => inferInstance

/-- The inclusion of a subcomplex in itself is the identity. -/
@[simp]
theorem fullGradedSubcomplexMap_refl (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F) :
    fullGradedSubcomplexMap hgr hsq hF hF le_rfl = 𝟙 _ := by
  ext m c
  -- Self-inclusion leaves the underlying chain unchanged, as does the identity.
  rfl

/-- Inclusions of subcomplexes compose as inclusions. -/
@[simp]
theorem fullGradedSubcomplexMap_comp (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (hF' : ∀ c ∈ F', H.fullDifferential χ c ∈ F')
    (hF'' : ∀ c ∈ F'', H.fullDifferential χ c ∈ F'') (h : F ≤ F') (h' : F' ≤ F'') :
    fullGradedSubcomplexMap hgr hsq hF hF' h ≫ fullGradedSubcomplexMap hgr hsq hF' hF'' h' =
      fullGradedSubcomplexMap hgr hsq hF hF'' (h.trans h') := by
  ext m c
  -- Composite and direct inclusion differ only in their membership proofs.
  rfl

/-- Inclusions of subcomplexes commute with the inclusions in the full complex. -/
@[simp]
theorem fullGradedSubcomplexMap_ι (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (hF' : ∀ c ∈ F', H.fullDifferential χ c ∈ F') (h : F ≤ F') :
    fullGradedSubcomplexMap hgr hsq hF hF' h ≫ fullGradedSubcomplexι hgr hsq hF' =
      fullGradedSubcomplexι hgr hsq hF := by
  ext m c
  -- Both routes include the same chain in its graded piece; membership proofs are irrelevant.
  rfl

/-! ### Isomorphisms with chain complexes given by explicit linear data -/

section IsoOfLinearEquiv

variable {V : ℤ → Type (max u w)} [∀ m, AddCommGroup (V m)] [∀ m, Module (ZMod 2) (V m)]
  {C : ChainComplex (ModuleCat (ZMod 2)) ℤ} (hX : ∀ m, C.X m = ModuleCat.of (ZMod 2) (V m))
  {δ : ∀ m : ℤ, V (m + 1) →ₗ[ZMod 2] V m}
  (hd : ∀ m, C.d (m + 1) m = eqToHom (hX (m + 1)) ≫ ModuleCat.ofHom (δ m) ≫ eqToHom (hX m).symm)

include hd in
/-- The isomorphism of the Maslov-graded full complex with a chain complex `C` whose term in degree
`m` is `V m`, with differentials `δ`, given by `𝔽₂`-linear equivalences `e m` of the pieces of
degree `m` with `V m` which intertwine the full differential with `δ`. -/
noncomputable def fullGradedComplexIsoOfLinearEquiv
    (e : ∀ m : ℤ, H.fullGradedPiece gr (m : ℚ) ≃ₗ[ZMod 2] V m)
    (he : ∀ m c, e m (fullGradedDifferential hgr m c) = δ m (e (m + 1) c)) :
    fullGradedComplex hgr hsq ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => eqToIso (fullGradedComplex_X hgr hsq m) ≪≫ (e m).toModuleIso ≪≫
      eqToIso (hX m).symm) (by
    rintro _ m rfl
    rw [fullGradedComplex_d, hd]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
    ext c
    exact (he m c).symm)

/-- The isomorphism with `C` is `e m` in degree `m`. -/
@[simp]
theorem fullGradedComplexIsoOfLinearEquiv_hom_f
    (e : ∀ m : ℤ, H.fullGradedPiece gr (m : ℚ) ≃ₗ[ZMod 2] V m)
    (he : ∀ m c, e m (fullGradedDifferential hgr m c) = δ m (e (m + 1) c)) (m : ℤ) :
    (fullGradedComplexIsoOfLinearEquiv hgr hsq hX hd e he).hom.f m =
      eqToHom (fullGradedComplex_X hgr hsq m) ≫ ModuleCat.ofHom (e m).toLinearMap ≫
        eqToHom (hX m).symm :=
  (rfl)

/-- The inverse of the isomorphism with `C` is `(e m).symm` in degree `m`. -/
@[simp]
theorem fullGradedComplexIsoOfLinearEquiv_inv_f
    (e : ∀ m : ℤ, H.fullGradedPiece gr (m : ℚ) ≃ₗ[ZMod 2] V m)
    (he : ∀ m c, e m (fullGradedDifferential hgr m c) = δ m (e (m + 1) c)) (m : ℤ) :
    (fullGradedComplexIsoOfLinearEquiv hgr hsq hX hd e he).inv.f m =
      eqToHom (hX m) ≫ ModuleCat.ofHom (e m).symm.toLinearMap ≫
        eqToHom (fullGradedComplex_X hgr hsq m).symm :=
  (rfl)

include hd in
/-- The isomorphism of the subcomplex cut out by `F` with a chain complex `C` whose term in degree
`m` is `V m`, with differentials `δ`, given by `𝔽₂`-linear equivalences `e m` of the chains of `F`
of degree `m` with `V m` which intertwine the full differential with `δ`. -/
noncomputable def fullGradedSubcomplexIsoOfLinearEquiv (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (e : ∀ m : ℤ, ↥(H.fullGradedPiece gr (m : ℚ) ⊓ F) ≃ₗ[ZMod 2] V m)
    (he : ∀ m c, e m (fullGradedSubcomplexDifferential hgr hF m c) = δ m (e (m + 1) c)) :
    fullGradedSubcomplex hgr hsq hF ≅ C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => eqToIso (fullGradedSubcomplex_X hgr hsq hF m) ≪≫ (e m).toModuleIso ≪≫
      eqToIso (hX m).symm) (by
    rintro _ m rfl
    rw [fullGradedSubcomplex_d, hd]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rw [cancel_epi, ← Category.assoc, ← Category.assoc, cancel_mono]
    ext c
    exact (he m c).symm)

/-- The isomorphism of the subcomplex with `C` is `e m` in degree `m`. -/
@[simp]
theorem fullGradedSubcomplexIsoOfLinearEquiv_hom_f (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (e : ∀ m : ℤ, ↥(H.fullGradedPiece gr (m : ℚ) ⊓ F) ≃ₗ[ZMod 2] V m)
    (he : ∀ m c, e m (fullGradedSubcomplexDifferential hgr hF m c) = δ m (e (m + 1) c))
    (m : ℤ) :
    (fullGradedSubcomplexIsoOfLinearEquiv hgr hsq hX hd hF e he).hom.f m =
      eqToHom (fullGradedSubcomplex_X hgr hsq hF m) ≫ ModuleCat.ofHom (e m).toLinearMap ≫
        eqToHom (hX m).symm :=
  (rfl)

/-- The inverse of the isomorphism of the subcomplex with `C` is `(e m).symm` in degree `m`. -/
@[simp]
theorem fullGradedSubcomplexIsoOfLinearEquiv_inv_f (hF : ∀ c ∈ F, H.fullDifferential χ c ∈ F)
    (e : ∀ m : ℤ, ↥(H.fullGradedPiece gr (m : ℚ) ⊓ F) ≃ₗ[ZMod 2] V m)
    (he : ∀ m c, e m (fullGradedSubcomplexDifferential hgr hF m c) = δ m (e (m + 1) c))
    (m : ℤ) :
    (fullGradedSubcomplexIsoOfLinearEquiv hgr hsq hX hd hF e he).inv.f m =
      eqToHom (hX m) ≫ ModuleCat.ofHom (e m).symm.toLinearMap ≫
        eqToHom (fullGradedSubcomplex_X hgr hsq hF m).symm :=
  (rfl)

end IsoOfLinearEquiv

end HeegaardRegionSystem

end TauCeti
