/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Rescale

/-!
# Reindexing a pinning by an automorphism of the character lattice

The split maximal torus of a pinning (`TauCeti.Pinning`) is parametrized: it comes with
coordinates, hence with an identification of its characters with a fixed lattice `ℤʳ`. An
automorphism `φ` of this lattice changes the parametrization and nothing else. The reindexed torus
is `TauCeti.SplitMaximalTorus.reindex`. This file computes its root spaces, positive roots and
simple roots, and defines the reindexed pinning. The root vector of `P.reindex φ` at `φ α` is the
root vector of `P` at `α`.

Reindexing makes it possible to say that an automorphism `θ` of a pinned group `(G, P)` is *pinned*
with lattice action `φ`: this is the equation `P.comapOfIso θ = P.reindex φ`. It says that `θ`
preserves the torus, acts by `φ` on its characters, preserves the Borel subgroup, and sends each
simple root vector to the simple root vector with the index prescribed by `φ`.

## Main declarations

* `TauCeti.SplitMaximalTorus.adjointWeightSpace_reindex`,
  `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_reindex_iff`,
  `TauCeti.SplitMaximalTorus.isPositiveRoot_reindex_iff` and
  `TauCeti.SplitMaximalTorus.isSimpleRoot_reindex_iff`: the root spaces, the roots, the positive
  roots and the simple roots of a reparametrized split maximal torus.
* `TauCeti.Pinning.reindex`: the reindexed pinning, with `TauCeti.Pinning.reindex_rootVector`.
* `TauCeti.Pinning.reindex_refl` and `TauCeti.Pinning.reindex_reindex`: the action laws.
* `TauCeti.Pinning.reindex_injective`: distinct lattice automorphisms give distinct pinnings.
* `TauCeti.Pinning.comapOfIso_reindex`, `TauCeti.Pinning.reindex_rescale` and
  `TauCeti.Pinning.baseChange_reindex`: compatibility with transport along isomorphisms, with
  rescaling of the root vectors and with base change.
* `TauCeti.Pinning.comapOfIso_trans_eq_reindex` and
  `TauCeti.Pinning.comapOfIso_symm_eq_reindex`: composites and inverses of isomorphisms which
  match pinnings up to reindexing.
* `TauCeti.Pinning.hom_comp_coordinateMap_of_comapOfIso_eq_reindex`,
  `TauCeti.Pinning.comapOfSurjective_borel_of_comapOfIso_eq_reindex` and
  `TauCeti.Pinning.dualCotangentMap_rootVector_of_comapOfIso_eq_reindex`: the effect of such an
  isomorphism on the torus, the Borel subgroup and the simple root vectors.
* `TauCeti.Pinning.comapOfIso_trans_eq_rescale_reindex`: the lattice action and the multipliers of
  a composite isomorphism.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and Remark 6.1.2.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}

namespace SplitMaximalTorus

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (T : SplitMaximalTorus R H r)
  (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

/-- The weight space at `α` for the reparametrized torus is the original weight space at
`φ.symm α`. -/
@[simp↓]
theorem adjointWeightSpace_reindex (α : ULift.{u} (Fin r) →₀ ℤ) :
    Derivation.adjointWeightSpace (T.reindex φ).coordinateMap.hom (Multiplicative.ofAdd α) =
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α)) := by
  have h := Derivation.adjointWeightSpace_domCongr (AddEquiv.toMultiplicative φ)
    T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α))
  have hα : AddEquiv.toMultiplicative φ (Multiplicative.ofAdd (φ.symm α)) =
      Multiplicative.ofAdd α := by
    rw [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, φ.apply_symm_apply]
  rw [hα] at h
  rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom]
  exact h

/-- The nontrivial adjoint weights of the reparametrized torus are the images under `φ` of the
original ones. -/
@[simp↓]
theorem mem_nontrivialAdjointWeights_reindex_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd α ∈
        Derivation.nontrivialAdjointWeights (T.reindex φ).coordinateMap.hom ↔
      Multiplicative.ofAdd (φ.symm α) ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have hα : Multiplicative.ofAdd α = 1 ↔ Multiplicative.ofAdd (φ.symm α) = 1 := by
    rw [ofAdd_eq_one, ofAdd_eq_one, EmbeddingLike.map_eq_zero_iff]
  exact Derivation.mem_nontrivialAdjointWeights.trans
    ((and_congr (not_congr hα) (not_congr (Eq.congr_left (T.adjointWeightSpace_reindex φ α)))).trans
      Derivation.mem_nontrivialAdjointWeights.symm)

/-- The positive roots of the reparametrized torus are the images under `φ` of the original
positive roots. -/
@[simp]
theorem isPositiveRoot_reindex_iff (B : HopfIdeal R H) (α : ULift.{u} (Fin r) →₀ ℤ) :
    (T.reindex φ).IsPositiveRoot B α ↔ T.IsPositiveRoot B (φ.symm α) := by
  rw [isPositiveRoot_iff, isPositiveRoot_iff, T.adjointWeightSpace_reindex φ α]
  exact and_congr_left fun _ ↦ T.mem_nontrivialAdjointWeights_reindex_iff φ α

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

/-- Distinct automorphisms of the character lattice give distinct reindexed pinnings. -/
theorem reindex_injective : Function.Injective P.reindex := by
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  intro φ ψ h
  exact P.torus.reindex_injective (by simpa only [reindex_torus] using congrArg torus h)

/-- Two reindexings of a pinning are equal exactly when the lattice automorphisms are. -/
@[simp]
theorem reindex_inj {φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} :
    P.reindex φ = P.reindex ψ ↔ φ = ψ :=
  P.reindex_injective.eq_iff

/-- **Reindexing commutes with transport along isomorphisms** of coordinate Hopf algebras. -/
theorem comapOfIso_reindex {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    [Algebra.Smooth R L] (P : Pinning R L r) (e : H ≅ L) :
    (P.reindex φ).comapOfIso e = (P.comapOfIso e).reindex φ :=
  ext_rootVector
    (by rw [comapOfIso_torus, reindex_torus, reindex_torus, comapOfIso_torus,
      SplitMaximalTorus.comapOfIso_reindex])
    (by simp only [comapOfIso_borel, reindex_borel]) fun α _ _ ↦ by
      rw [comapOfIso_rootVector, reindex_rootVector, reindex_rootVector, comapOfIso_rootVector]

/-- If `σ` transports `P` to the reindexing of `Q` by `φ`, then its inverse transports `Q` to the
reindexing of `P` by `φ.symm`. -/
theorem comapOfIso_symm_eq_reindex {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    [Algebra.Smooth R L] {P : Pinning R L r} {Q : Pinning R H r} {φ} {σ : H ≅ L}
    (hσ : P.comapOfIso σ = Q.reindex φ) : Q.comapOfIso σ.symm = P.reindex φ.symm := by
  have h := congrArg (fun S : Pinning R H r ↦ (S.comapOfIso σ.symm).reindex φ.symm) hσ
  simpa only [comapOfIso_comapOfIso, comapOfIso_reindex, reindex_reindex, Iso.symm_self_id,
    comapOfIso_refl, AddEquiv.self_trans_symm, reindex_refl] using h.symm

section ComapOfIsoEqReindex

variable {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L] [Algebra.Smooth R L]
  {P : Pinning R L r} {Q : Pinning R H r} {φ} {σ : H ≅ L}

/-- If `σ` transports `P` to the reindexing of `Q` by `φ`, then it acts on the characters of the
tori as `φ`. -/
theorem hom_comp_coordinateMap_of_comapOfIso_eq_reindex (hσ : P.comapOfIso σ = Q.reindex φ) :
    σ.hom ≫ P.torus.coordinateMap =
      Q.torus.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso R φ).hom := by
  simpa only [comapOfIso_torus, reindex_torus, SplitMaximalTorus.comapOfIso_coordinateMap,
    SplitMaximalTorus.reindex_coordinateMap] using congrArg (·.torus.coordinateMap) hσ

/-- If `σ` transports `P` to a reindexing of `Q`, then it carries the Borel subgroup of `P` to that
of `Q`. -/
theorem comapOfSurjective_borel_of_comapOfIso_eq_reindex (hσ : P.comapOfIso σ = Q.reindex φ) :
    P.borel.comapOfSurjective σ.hom.hom (ConcreteCategory.bijective_of_isIso σ.hom).2 =
      Q.borel := by
  rw [← comapOfIso_borel, hσ, reindex_borel]

/-- If `σ` transports `P` to the reindexing of `Q` by `φ`, then the simple roots of `P` are the
images under `φ` of those of `Q`. -/
theorem isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex (hσ : P.comapOfIso σ = Q.reindex φ)
    (α : ULift.{u} (Fin r) →₀ ℤ) :
    Q.torus.IsSimpleRoot Q.borel (φ.symm α) ↔ P.torus.IsSimpleRoot P.borel α := by
  rw [← isSimpleRoot_reindex_iff, ← hσ, isSimpleRoot_comapOfIso_iff]

/-- If `σ` transports `P` to the reindexing of `Q` by `φ`, then its differential sends the root
vector of `P` at `α` to the root vector of `Q` at `φ.symm α`. -/
theorem dualCotangentMap_rootVector_of_comapOfIso_eq_reindex (hσ : P.comapOfIso σ = Q.reindex φ)
    (α : {α // P.torus.IsSimpleRoot P.borel α}) :
    Derivation.dualCotangentMap σ.hom.hom (P.rootVector α) =
      Q.rootVector ⟨φ.symm α.val,
        (isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex hσ _).mpr α.property⟩ := by
  have h := rootVector_congr hσ α.val ((P.isSimpleRoot_comapOfIso_iff σ _).mpr α.property)
    ((Q.isSimpleRoot_reindex_iff φ _).mpr
      ((isSimpleRoot_symm_iff_of_comapOfIso_eq_reindex hσ _).mpr α.property))
  rwa [comapOfIso_rootVector, reindex_rootVector] at h

end ComapOfIsoEqReindex

/-- Reindexing a rescaled pinning reindexes the family of units. -/
theorem reindex_rescale (c : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ) :
    (P.rescale c).reindex φ = (P.reindex φ).rescale (c ∘ φ.symm) :=
  ext_rootVector (by rw [reindex_torus, rescale_torus, rescale_torus, reindex_torus])
    (by rw [reindex_borel, rescale_borel, rescale_borel, reindex_borel]) fun α _ _ ↦ by
      rw [reindex_rootVector, rescale_rootVector, rescale_rootVector, reindex_rootVector,
        Function.comp_apply]

/-- **Reindexing commutes with base change** along any map `R → S` to a ring with
connected spectrum. -/
theorem baseChange_reindex (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] :
    (P.reindex φ).baseChange S = (P.baseChange S).reindex φ :=
  ext_rootVector
    (by rw [baseChange_torus, reindex_torus, reindex_torus, baseChange_torus,
      SplitMaximalTorus.baseChange_reindex])
    (by rw [baseChange_borel, reindex_borel, reindex_borel, baseChange_borel]) fun α _ _ ↦ by
      rw [baseChange_rootVector, reindex_rootVector, reindex_rootVector, baseChange_rootVector]

/-- **Composition of isomorphisms which match the tori and the Borel subgroups.** For pinnings `P`
and `Q`, say that `σ` has *lattice action* `φ` and *multipliers* `c` when
`P.comapOfIso σ = (Q.reindex φ).rescale c`: it acts on the characters by `φ`, and it sends the root
vector of `P` at a simple root `α` to `c α` times the root vector of `Q` at `φ.symm α`, so `c` is
indexed by the source root. If `σ` has lattice action `φ` and multipliers `c`, and `τ` has lattice
action `ψ` and multipliers `d`, then the composite `τ ≪≫ σ` (the isomorphism `τ ∘ σ` of the groups)
has lattice action `ψ.trans φ` and multipliers `(d ∘ φ.symm) * c`. -/
theorem comapOfIso_trans_eq_rescale_reindex {K L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R K]
    [Algebra.Smooth R K] [Algebra.FiniteType R L] [Algebra.Smooth R L] {P : Pinning R L r}
    {Q : Pinning R H r} {S : Pinning R K r} {φ ψ} {σ : H ≅ L} {τ : K ≅ H}
    {c d : (ULift.{u} (Fin r) →₀ ℤ) → Rˣ}
    (hσ : P.comapOfIso σ = (Q.reindex φ).rescale c)
    (hτ : Q.comapOfIso τ = (S.reindex ψ).rescale d) :
    P.comapOfIso (τ ≪≫ σ) = (S.reindex (ψ.trans φ)).rescale (d ∘ φ.symm * c) := by
  -- Transport along `τ` commutes with reindexing and with rescaling.
  have h : ((Q.reindex φ).rescale c).comapOfIso τ = ((Q.comapOfIso τ).reindex φ).rescale c := by
    rw [comapOfIso_rescale, comapOfIso_reindex]
  rw [← comapOfIso_comapOfIso, hσ, h, hτ]
  rw [reindex_rescale, reindex_reindex, rescale_rescale]

/-- **Composition of isomorphisms of pinned groups up to reindexing.** If `σ` transports `P` to the
reindexing of `Q` by `φ`, and `τ` transports `Q` to the reindexing of `S` by `ψ`, then the composite
`τ ≪≫ σ` transports `P` to the reindexing of `S` by `ψ.trans φ`. -/
theorem comapOfIso_trans_eq_reindex {K L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R K]
    [Algebra.Smooth R K] [Algebra.FiniteType R L] [Algebra.Smooth R L] {P : Pinning R L r}
    {Q : Pinning R H r} {S : Pinning R K r} {φ ψ} {σ : H ≅ L} {τ : K ≅ H}
    (hσ : P.comapOfIso σ = Q.reindex φ) (hτ : Q.comapOfIso τ = S.reindex ψ) :
    P.comapOfIso (τ ≪≫ σ) = S.reindex (ψ.trans φ) := by
  simpa only [rescale_one, Pi.one_comp, mul_one] using
    comapOfIso_trans_eq_rescale_reindex (c := 1) (d := 1) (hσ.trans (rescale_one _).symm)
      (hτ.trans (rescale_one _).symm)

end Pinning

end TauCeti
