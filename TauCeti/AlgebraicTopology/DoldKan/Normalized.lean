/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import TauCeti.AlgebraicTopology.DoldKan.Retract

/-!
# Chain maps out of the normalized Moore complex

For a simplicial object `X` in an abelian category, the normalized Moore complex `N[X]` is a
retract of the alternating face map complex `K[X]`, cut out by the idempotent `PInfty`, whose
complementary idempotent `QInfty` has image spanned by the degeneracies. Hence chain maps
`N[X] ⟶ L` are the chain maps `K[X] ⟶ L` that vanish on degeneracies: precompose with the
projection `PInftyToNormalizedMooreComplex X`, and restrict along the inclusion
`inclusionOfMooreComplexMap X`. This is how chain maps out of normalized chains are computed in
practice, for instance through the free simplicial objects on standard simplices, whose
alternating face map complexes have the simplices as a basis.

## Main definitions and results

* `AlgebraicTopology.DoldKan.DegeneraciesVanish.app_comp`: vanishing on degeneracies is preserved by
  precomposition with a morphism of simplicial objects.
* `AlgebraicTopology.DoldKan.normalizedMooreComplexRetract`: `N[X]` as a retract of `K[X]`.
* `AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv`: chain maps `N[X] ⟶ L` are the chain
  maps `K[X] ⟶ L` vanishing on degeneracies.
* `CategoryTheory.SimplicialObject.quasiIso_normalizedMooreComplex_map_iff_N`,
  `CategoryTheory.SimplicialObject.quasiIso_normalizedMooreComplex_map_iff`: quasi-isomorphism
  comparisons between `normalizedMooreComplex`, `Idempotents.DoldKan.N`, and
  `alternatingFaceMapComplex`.
-/

public section

open CategoryTheory

namespace AlgebraicTopology.DoldKan

/-- Precomposition with a component of a morphism of simplicial objects preserves the vanishing on
degeneracies. -/
lemma DegeneraciesVanish.app_comp {C : Type*} [Category* C] [Preadditive C]
    {X Y : SimplicialObject C} {n : ℕ} {T : C} {f : Y.obj (.op (.mk n)) ⟶ T}
    (hf : DegeneraciesVanish (X := Y) f) (g : X ⟶ Y) :
    DegeneraciesVanish (X := X) (g.app (.op (.mk n)) ≫ f) := by
  cases n with
  | zero => simp
  | succ n =>
    exact (degeneraciesVanish_succ_iff _).2 fun i ↦ by
      rw [SimplicialObject.σ_naturality_assoc, hf.σ_comp, Limits.comp_zero]

variable {A : Type*} [Category* A] [Abelian A]

/-- The normalized Moore complex of a simplicial object `X` as a retract of its alternating face map
complex. The inclusion is that of the subcomplex on which all but one of the faces vanish. The
projection is the quotient by the degeneracies. -/
noncomputable def normalizedMooreComplexRetract (X : SimplicialObject A) :
    Retract ((normalizedMooreComplex A).obj X) ((alternatingFaceMapComplex A).obj X) where
  i := inclusionOfMooreComplexMap X
  r := PInftyToNormalizedMooreComplex X
  retract := (splitMonoInclusionOfMooreComplexMap X).id

@[simp]
lemma normalizedMooreComplexRetract_i (X : SimplicialObject A) :
    (normalizedMooreComplexRetract X).i = inclusionOfMooreComplexMap X := (rfl)

@[simp]
lemma normalizedMooreComplexRetract_r (X : SimplicialObject A) :
    (normalizedMooreComplexRetract X).r = PInftyToNormalizedMooreComplex X := (rfl)

/-- The projection onto the normalized Moore complex vanishes on degeneracies. -/
lemma degeneraciesVanish_normalizedMooreComplexRetract_r_f (X : SimplicialObject A) (n : ℕ) :
    DegeneraciesVanish (X := X) ((normalizedMooreComplexRetract X).r.f n) := by
  rw [normalizedMooreComplexRetract_r, ← PInfty_comp_PInftyToNormalizedMooreComplex,
    HomologicalComplex.comp_f]
  exact (degeneraciesVanishPInfty_f X n).comp _

/-- A morphism out of `X _⦋n⦌` vanishes on degeneracies exactly when it factors through the
projection onto the normalized Moore complex. -/
lemma normalizedMooreComplexRetract_r_f_i_f_comp_eq_self_iff
    {X : SimplicialObject A} {n : ℕ} {T : A} (f : X.obj (.op (.mk n)) ⟶ T) :
    (normalizedMooreComplexRetract X).r.f n ≫ (normalizedMooreComplexRetract X).i.f n ≫ f = f ↔
      DegeneraciesVanish (X := X) f := by
  have h := PInfty_f_add_QInfty_f (X := X) n =≫ f
  have h' : (normalizedMooreComplexRetract X).r ≫ (normalizedMooreComplexRetract X).i = PInfty := by
    rw [normalizedMooreComplexRetract_r, normalizedMooreComplexRetract_i]
    -- the complexes in Mathlib's identity are by definition the values of the two functors on `X`
    exact PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X
  rw [Preadditive.add_comp, Category.id_comp, ← h', HomologicalComplex.comp_f, Category.assoc] at h
  rw [degeneraciesVanish_iff_QInfty_f_comp]
  exact ⟨fun hf ↦ add_eq_left.1 (h.trans hf.symm), fun hf ↦ by rwa [hf, add_zero] at h⟩

/-- Chain maps out of the normalized Moore complex of a simplicial object `X` are the chain maps
out of its alternating face map complex that vanish on degeneracies. -/
noncomputable def normalizedMooreComplexHomEquiv (X : SimplicialObject A)
    (L : ChainComplex A ℕ) :
    ((normalizedMooreComplex A).obj X ⟶ L) ≃
      {f : (alternatingFaceMapComplex A).obj X ⟶ L //
        ∀ n, DegeneraciesVanish (X := X) (f.f n)} where
  toFun φ := ⟨PInftyToNormalizedMooreComplex X ≫ φ, fun n ↦ by
    have := (degeneraciesVanishPInfty_f X n).comp ((PInftyToNormalizedMooreComplex X ≫ φ).f n)
    rwa [← HomologicalComplex.comp_f,
      (Category.assoc _ _ _).symm.trans (PInfty_comp_PInftyToNormalizedMooreComplex X =≫ φ)]
      at this⟩
  invFun f := inclusionOfMooreComplexMap X ≫ f.val
  -- Mathlib states these identities with `N[X]`, which is not reducibly the source of `φ`, so
  -- they are composed as terms rather than rewritten.
  left_inv φ :=
    (Category.assoc _ _ _).symm.trans
      (((splitMonoInclusionOfMooreComplexMap X).id =≫ φ).trans (Category.id_comp φ))
  right_inv f := Subtype.ext <| (Category.assoc _ _ _).symm.trans <|
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap X =≫ f.val).trans <| by
      ext n
      have h := PInfty_f_add_QInfty_f (X := X) n =≫ f.val.f n
      rw [Preadditive.add_comp, (degeneraciesVanish_iff_QInfty_f_comp _).1 (f.property n), add_zero,
        Category.id_comp] at h
      exact h

/-- A chain map out of the normalized Moore complex corresponds to its composite with the
projection `PInftyToNormalizedMooreComplex X`. -/
@[simp]
lemma normalizedMooreComplexHomEquiv_apply_coe (X : SimplicialObject A) (L : ChainComplex A ℕ)
    (φ : (normalizedMooreComplex A).obj X ⟶ L) :
    (normalizedMooreComplexHomEquiv X L φ).val = PInftyToNormalizedMooreComplex X ≫ φ :=
  (rfl)

/-- A chain map vanishing on degeneracies corresponds to its restriction to the normalized Moore
complex. -/
@[simp]
lemma normalizedMooreComplexHomEquiv_symm_apply (X : SimplicialObject A) (L : ChainComplex A ℕ)
    (f : {f : (alternatingFaceMapComplex A).obj X ⟶ L //
      ∀ n, DegeneraciesVanish (X := X) (f.f n)}) :
    (normalizedMooreComplexHomEquiv X L).symm f = inclusionOfMooreComplexMap X ≫ f.val :=
  (rfl)

/-- `AlgebraicTopology.DoldKan.normalizedMooreComplexHomEquiv` is natural in the simplicial
object. -/
lemma normalizedMooreComplexHomEquiv_naturality {X Y : SimplicialObject A} (g : X ⟶ Y)
    {L : ChainComplex A ℕ} (φ : (normalizedMooreComplex A).obj Y ⟶ L) :
    (normalizedMooreComplexHomEquiv X L ((normalizedMooreComplex A).map g ≫ φ)).val =
      (alternatingFaceMapComplex A).map g ≫ (normalizedMooreComplexHomEquiv Y L φ).val :=
  ((Category.assoc _ _ _).symm.trans (PInftyToNormalizedMooreComplex_naturality g =≫ φ).symm).trans
    (Category.assoc _ _ _)

end AlgebraicTopology.DoldKan

namespace CategoryTheory.SimplicialObject

open AlgebraicTopology

variable {A : Type*} [Category* A] [Abelian A]

/-- In an abelian category, a morphism `f : X ⟶ Y` of simplicial objects induces a quasi-isomorphism
on normalized Moore complexes if and only if it induces a quasi-isomorphism on pseudoabelian
normalized chains `Idempotents.DoldKan.N`. -/
theorem quasiIso_normalizedMooreComplex_map_iff_N {X Y : SimplicialObject A} (f : X ⟶ Y) :
    QuasiIso ((normalizedMooreComplex A).map f) ↔ QuasiIso (Idempotents.DoldKan.N.map f) := by
  -- `Abelian.DoldKan.N` is defined as `AlgebraicTopology.normalizedMooreComplex A`
  -- (`Equivalence.lean`), so `comparisonN` applies after exposing `Abelian.DoldKan.N.map f`.
  change QuasiIso (Abelian.DoldKan.N.map f) ↔ _
  rw [← NatIso.naturality_2 Abelian.DoldKan.comparisonN f,
    quasiIso_iff_comp_left (Abelian.DoldKan.comparisonN.hom.app X) _,
    quasiIso_iff_comp_right (Idempotents.DoldKan.N.map f)
      (Abelian.DoldKan.comparisonN.inv.app Y)]

/-- In an abelian category, a morphism `f : X ⟶ Y` of simplicial objects induces a quasi-isomorphism
on normalized Moore complexes if and only if it induces a quasi-isomorphism on alternating face map
complexes. -/
theorem quasiIso_normalizedMooreComplex_map_iff {X Y : SimplicialObject A} (f : X ⟶ Y) :
    QuasiIso ((normalizedMooreComplex A).map f) ↔
      QuasiIso ((alternatingFaceMapComplex A).map f) :=
  (quasiIso_normalizedMooreComplex_map_iff_N f).trans (quasiIso_N_map_iff f)

end CategoryTheory.SimplicialObject
