/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Rescale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv

/-!
# Reindexing a pinning by an automorphism of the character lattice

The split maximal torus of a pinning (`TauCeti.Pinning`) is parametrized: it comes with
coordinates, hence with an identification of its characters with a fixed lattice `ℤʳ`. An
automorphism `φ` of this lattice changes the parametrization and nothing else. This file defines
the reindexed torus and the reindexed pinning. The root vector of `P.reindex φ` at `φ α` is the
root vector of `P` at `α`.

Reindexing makes it possible to say that an automorphism `θ` of a pinned group `(G, P)` is *pinned*
with lattice action `φ`: this is the equation `P.comapOfIso θ = P.reindex φ`. It says that `θ`
preserves the torus, acts by `φ` on its characters, preserves the Borel subgroup, and sends each
simple root vector to the simple root vector with the index prescribed by `φ`.

## Main declarations

* `TauCeti.SplitTorus.characterCoordinateRingIso`: the automorphism of the coordinate ring of a
  split torus given by an automorphism of its character lattice.
* `TauCeti.SplitMaximalTorus.reindex`: the reparametrized split maximal torus, with
  `TauCeti.SplitMaximalTorus.isSimpleRoot_reindex_iff` for its simple roots.
* `TauCeti.Pinning.reindex`: the reindexed pinning, with `TauCeti.Pinning.reindex_rootVector`.
* `TauCeti.Pinning.reindex_refl` and `TauCeti.Pinning.reindex_reindex`: the action laws.
* `TauCeti.Pinning.comapOfIso_reindex` and `TauCeti.Pinning.reindex_rescale`: compatibility with
  transport along isomorphisms and with rescaling of the root vectors.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Remark 6.1.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

section Torus

variable (R : Type u) [CommRing R] {σ : Type u} [Finite σ]

/-- The automorphism of the coordinate ring of a split torus given by an automorphism `φ` of its
character lattice. It sends the monomial of `χ` to the monomial of `φ χ`. -/
noncomputable def SplitTorus.characterCoordinateRingIso (φ : (σ →₀ ℤ) ≃+ (σ →₀ ℤ)) :
    (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup σ)).obj ≅
      (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup σ)).obj :=
  -- The unbundled character types keep instance search away from the bundled character groups.
  _root_.CommHopfAlgCat.isoMk (MonoidAlgebra.domCongrBialgEquiv R R
    (show Multiplicative (σ →₀ ℤ) ≃* Multiplicative (σ →₀ ℤ) from AddEquiv.toMultiplicative φ))

/-- The coordinate automorphism of `φ` is reindexing of the group algebra along `φ`. -/
theorem SplitTorus.hom_characterCoordinateRingIso_hom (φ : (σ →₀ ℤ) ≃+ (σ →₀ ℤ)) :
    (characterCoordinateRingIso R φ).hom.hom =
      (MonoidAlgebra.domCongrBialgEquiv R R
        (show Multiplicative (σ →₀ ℤ) ≃* Multiplicative (σ →₀ ℤ) from
          AddEquiv.toMultiplicative φ)).toBialgHom :=
  (rfl)

/-- The coordinate automorphism of `φ` sends the monomial of `χ` to the monomial of `φ χ`. -/
@[simp]
theorem SplitTorus.characterCoordinateRingIso_hom_single (φ : (σ →₀ ℤ) ≃+ (σ →₀ ℤ))
    (χ : Multiplicative (σ →₀ ℤ)) (a : R) :
    (characterCoordinateRingIso R φ).hom.hom (MonoidAlgebra.single χ a) =
      MonoidAlgebra.single (AddEquiv.toMultiplicative φ χ) a :=
  MonoidAlgebra.domCongrBialgEquiv_single (R := R) (AddEquiv.toMultiplicative φ) χ a

/-- The identity of the character lattice gives the identity of the coordinate ring. -/
@[simp]
theorem SplitTorus.characterCoordinateRingIso_refl :
    characterCoordinateRingIso R (AddEquiv.refl (σ →₀ ℤ)) = Iso.refl _ := by
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  refine MonoidAlgebra.algHom_ext (R := R) (A := R) (M := Multiplicative (σ →₀ ℤ))
    (fun m ↦ ?_) (Subsingleton.elim _ _)
  exact characterCoordinateRingIso_hom_single R (AddEquiv.refl _) m 1

/-- Composition of automorphisms of the character lattice becomes composition of coordinate
automorphisms. -/
theorem SplitTorus.characterCoordinateRingIso_trans (φ ψ : (σ →₀ ℤ) ≃+ (σ →₀ ℤ)) :
    characterCoordinateRingIso R (φ.trans ψ) =
      characterCoordinateRingIso R φ ≪≫ characterCoordinateRingIso R ψ := by
  apply Iso.ext
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  refine MonoidAlgebra.algHom_ext (R := R) (A := R) (M := Multiplicative (σ →₀ ℤ))
    (fun m ↦ ?_) (Subsingleton.elim _ _)
  exact (characterCoordinateRingIso_hom_single R (φ.trans ψ) m 1).trans
    ((congrArg (characterCoordinateRingIso R ψ).hom.hom
      (characterCoordinateRingIso_hom_single R φ m 1)).trans
        (characterCoordinateRingIso_hom_single R ψ _ 1)).symm

end Torus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

namespace SplitMaximalTorus

/-- **Reparametrization of a split maximal torus** by an automorphism `φ` of the character lattice.
The closed subgroup is unchanged, and the character with coordinates `χ` gets the coordinates
`φ χ`. -/
noncomputable def reindex (T : SplitMaximalTorus R H r)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) : SplitMaximalTorus R H r where
  coordinateMap := T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso R φ).hom
  surjective := CommHopfAlgCat.comp_iso_hom_surjective T.surjective _
  maximal := by
    intro k _ _ _
    have h : HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective = T.definingIdeal := by
      ext x
      rw [HopfIdeal.mem_kerOfSurjective, T.mem_definingIdeal]
    rw [CommHopfAlgCat.kerOfSurjective_comp_iso_hom T.surjective, h]
    exact T.isMaximalTorus_geometricFiber k

variable (T : SplitMaximalTorus R H r)
  (φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

/-- The coordinate map of the reparametrized torus is the original one, followed by the coordinate
automorphism of `φ`. -/
@[simp]
theorem reindex_coordinateMap :
    (T.reindex φ).coordinateMap =
      T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso R φ).hom :=
  (rfl)

/-- Reparametrization does not change the closed subgroup. -/
@[simp]
theorem definingIdeal_reindex : (T.reindex φ).definingIdeal = T.definingIdeal := by
  ext x
  rw [mem_definingIdeal, mem_definingIdeal, reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    BialgHom.coe_comp, Function.comp_apply]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (SplitTorus.characterCoordinateRingIso R φ).hom).1

/-- Reparametrization by the identity does nothing. -/
@[simp]
theorem reindex_refl : T.reindex (AddEquiv.refl _) = T :=
  ext (by rw [reindex_coordinateMap, SplitTorus.characterCoordinateRingIso_refl, Iso.refl_hom,
    Category.comp_id])

/-- Reparametrization by `φ` and then by `ψ` is reparametrization by the composite. -/
@[simp]
theorem reindex_reindex : (T.reindex φ).reindex ψ = T.reindex (φ.trans ψ) :=
  ext (by simp only [reindex_coordinateMap, SplitTorus.characterCoordinateRingIso_trans,
    Iso.trans_hom, Category.assoc])

/-- Reparametrization commutes with transport along isomorphisms. -/
theorem comapOfIso_reindex {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    (T.reindex φ).comapOfIso e = (T.comapOfIso e).reindex φ :=
  ext (by simp only [comapOfIso_coordinateMap, reindex_coordinateMap, Category.assoc])

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The weight space at `α` for the reparametrized torus is the original weight space at
`φ.symm α`. -/
theorem adjointWeightSpace_reindex (α : ULift.{u} (Fin r) →₀ ℤ) :
    Derivation.adjointWeightSpace (T.reindex φ).coordinateMap.hom (Multiplicative.ofAdd α) =
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α)) := by
  have h := Derivation.adjointWeightSpace_domCongr
    (show Multiplicative (ULift.{u} (Fin r) →₀ ℤ) ≃* Multiplicative (ULift.{u} (Fin r) →₀ ℤ) from
      AddEquiv.toMultiplicative φ) T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α))
  have hα : AddEquiv.toMultiplicative φ (Multiplicative.ofAdd (φ.symm α)) =
      Multiplicative.ofAdd α := congrArg Multiplicative.ofAdd (φ.apply_symm_apply α)
  rw [hα] at h
  exact h

/-- The positive roots of the reparametrized torus are the images under `φ` of the original
positive roots. -/
@[simp]
theorem isPositiveRoot_reindex_iff (B : HopfIdeal R H) (α : ULift.{u} (Fin r) →₀ ℤ) :
    (T.reindex φ).IsPositiveRoot B α ↔ T.IsPositiveRoot B (φ.symm α) := by
  have hW := T.adjointWeightSpace_reindex φ α
  have hα : Multiplicative.ofAdd α = 1 ↔ Multiplicative.ofAdd (φ.symm α) = 1 := by
    rw [ofAdd_eq_one, ofAdd_eq_one, EmbeddingLike.map_eq_zero_iff]
  have hroot : Multiplicative.ofAdd α ∈
        Derivation.nontrivialAdjointWeights (T.reindex φ).coordinateMap.hom ↔
      Multiplicative.ofAdd (φ.symm α) ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    Derivation.mem_nontrivialAdjointWeights.trans
      ((and_congr (not_congr hα) (not_congr (Eq.congr_left hW))).trans
        Derivation.mem_nontrivialAdjointWeights.symm)
  rw [isPositiveRoot_iff, isPositiveRoot_iff, hW]
  exact and_congr_left fun _ ↦ hroot

/-- The simple roots of the reparametrized torus are the images under `φ` of the original simple
roots. -/
@[simp]
theorem isSimpleRoot_reindex_iff (B : HopfIdeal R H) (α : ULift.{u} (Fin r) →₀ ℤ) :
    (T.reindex φ).IsSimpleRoot B α ↔ T.IsSimpleRoot B (φ.symm α) := by
  simp only [isSimpleRoot_iff, isPositiveRoot_reindex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h β γ hβ hγ hα ↦ ?_, fun h β γ hβ hγ hα ↦ ?_⟩
  · exact h (φ β) (φ γ) (by rwa [φ.symm_apply_apply]) (by rwa [φ.symm_apply_apply])
      (by rw [← map_add, ← hα, φ.apply_symm_apply])
  · exact h _ _ hβ hγ (by rw [hα, map_add])

end SplitMaximalTorus

namespace Pinning

variable [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)]

/-- **Reindexing a pinning** by an automorphism `φ` of the character lattice. The torus is
reparametrized, the Borel subgroup is unchanged, and the root vector at `φ α` is the original root
vector at `α` (`TauCeti.Pinning.reindex_rootVector`). -/
noncomputable def reindex (P : Pinning R H r)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) : Pinning R H r where
  reductive := P.reductive
  torus := P.torus.reindex φ
  borel := P.borel
  isBorel := P.isBorel
  borel_le_torus := by
    rw [SplitMaximalTorus.definingIdeal_reindex]
    exact P.borel_le_torus
  rootSpaceEquiv α :=
    (P.rootSpaceEquiv ⟨φ.symm α.val,
      (P.torus.isSimpleRoot_reindex_iff φ _ _).mp α.property⟩).trans
      (LinearEquiv.ofEq _ _ (P.torus.adjointWeightSpace_reindex φ α.val).symm)

variable (P : Pinning R H r) (φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

/-- The torus of a reindexed pinning is the reparametrized torus. -/
@[simp]
theorem reindex_torus : (P.reindex φ).torus = P.torus.reindex φ :=
  (rfl)

/-- Reindexing does not change the Borel subgroup of a pinning. -/
@[simp]
theorem reindex_borel : (P.reindex φ).borel = P.borel :=
  (rfl)

/-- The simple roots of a reindexed pinning are the images under `φ` of the original ones. -/
theorem isSimpleRoot_reindex_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    (P.reindex φ).torus.IsSimpleRoot (P.reindex φ).borel α ↔
      P.torus.IsSimpleRoot P.borel (φ.symm α) := by
  rw [reindex_torus, reindex_borel, SplitMaximalTorus.isSimpleRoot_reindex_iff]

/-- The trivializations of a reindexed pinning at `α` are those of the original pinning at
`φ.symm α`. -/
@[simp]
theorem coe_reindex_rootSpaceEquiv_apply
    (α : {α // (P.reindex φ).torus.IsSimpleRoot (P.reindex φ).borel α}) (c : R) :
    ((P.reindex φ).rootSpaceEquiv α c : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      P.rootSpaceEquiv ⟨φ.symm α.val, (P.isSimpleRoot_reindex_iff φ _).mp α.property⟩ c :=
  -- The retyping `LinearEquiv.ofEq` in the definition keeps the underlying vector.
  (rfl)

/-- **The root vector of a reindexed pinning** at `α` is the original root vector at
`φ.symm α`. -/
theorem reindex_rootVector
    (α : {α // (P.reindex φ).torus.IsSimpleRoot (P.reindex φ).borel α}) :
    (P.reindex φ).rootVector α =
      P.rootVector ⟨φ.symm α.val, (P.isSimpleRoot_reindex_iff φ _).mp α.property⟩ := by
  rw [rootVector_def, rootVector_def, coe_reindex_rootSpaceEquiv_apply]

/-- Reindexing by the identity does nothing. -/
@[simp]
theorem reindex_refl : P.reindex (AddEquiv.refl _) = P :=
  ext_rootVector (by rw [reindex_torus, SplitMaximalTorus.reindex_refl]) (reindex_borel P _)
    fun α _ _ ↦ by
      rw [reindex_rootVector]
      exact congrArg P.rootVector (Subtype.ext (DFunLike.congr_fun AddEquiv.refl_symm α))

/-- Reindexing by `φ` and then by `ψ` is reindexing by the composite. -/
@[simp]
theorem reindex_reindex : (P.reindex φ).reindex ψ = P.reindex (φ.trans ψ) :=
  ext_rootVector
    (by rw [reindex_torus, reindex_torus, reindex_torus, SplitMaximalTorus.reindex_reindex])
    (by rw [reindex_borel, reindex_borel, reindex_borel]) fun α _ _ ↦ by
      rw [reindex_rootVector, reindex_rootVector, reindex_rootVector]
      exact congrArg P.rootVector (Subtype.ext (AddEquiv.symm_trans_apply φ ψ α).symm)

/-- **Reindexing commutes with transport along isomorphisms** of coordinate Hopf algebras. -/
theorem comapOfIso_reindex {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    [Algebra.Smooth R L] (P : Pinning R L r) (e : H ≅ L) :
    (P.reindex φ).comapOfIso e = (P.comapOfIso e).reindex φ :=
  ext_rootVector
    (by rw [comapOfIso_torus, reindex_torus, reindex_torus, comapOfIso_torus,
      SplitMaximalTorus.comapOfIso_reindex])
    (by simp only [comapOfIso_borel, reindex_borel]) fun α _ _ ↦ by
      rw [comapOfIso_rootVector, reindex_rootVector, reindex_rootVector, comapOfIso_rootVector]

/-- Reindexing a rescaled pinning reindexes the family of units. -/
theorem reindex_rescale (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (P.rescale c).reindex φ = (P.reindex φ).rescale (c ∘ φ.symm) :=
  ext_rootVector (by rw [reindex_torus, rescale_torus, rescale_torus, reindex_torus])
    (by rw [reindex_borel, rescale_borel, rescale_borel, reindex_borel]) fun α _ _ ↦ by
      rw [reindex_rootVector, rescale_rootVector, rescale_rootVector, reindex_rootVector,
        Function.comp_apply]

end Pinning

end TauCeti
