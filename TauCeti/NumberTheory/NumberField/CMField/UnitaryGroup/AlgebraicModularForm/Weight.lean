/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Representation
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FreeLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.DiscreteSeries.RegularParameter.Basic
public import TauCeti.RepresentationTheory.Intertwining.Transport
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Adjoint
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurOrthogonality
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Unitary.Irreducible
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Topology.Algebra.Star.Unitary

/-!
# Weight representations of the infinite unitary group

A weight `(κ, e)` of `U(n)` at the infinite places of a CM field `E` lists, at each infinite
place `τ`, the number `κ_τ(h)` of columns of height `h` and the power `e_τ` of the determinant.
Its highest weight at `τ` is `μ_{τ,p} = e_τ + ∑_{p<h<n} κ_τ(h)`. For a CM type `Φ`, the
representation of weight `(κ, e)` is `z ↦ ρ_{κ,e}(conj z)`: at each infinite place `τ`, the
component of `z` read through the embedding `Φ_τ`, conjugated entrywise, acts on the rational
Weyl module of highest weight `μ_τ`.

A weight can also be given by a Young diagram and a power of the determinant at each infinite place.
Its representation is stated here on coordinates indexed by bounded semistandard tableaux, the model
with a rational Gram matrix and integral structure.

## Main definitions

* `TauCeti.columnEmbeddingWeight n κ e`: the highest weights `μ_{τ,p}` of `(κ, e)`.
* `TauCeti.CMType.columnWeightRep Φ n κ e`: the representation `z ↦ ρ_{κ,e}(conj z)` of `U(n)^Φ`.
* `TauCeti.CMType.schurWeightRep Φ n μ e`: the representation `z ↦ ρ_{μ,e}(conj z)` for a weight
  given by Young diagrams, on the Weyl coordinate space `TauCeti.DualWeylModule.WeylCoord`.

## Main results

* `TauCeti.columnEmbeddingWeight_apply_coe`: the entries of `columnEmbeddingWeight` are those of
  `columnHighestWeight`.
* `TauCeti.CMType.columnWeightRep_apply`: `z` acts through `coefficientRep`, by the entrywise
  conjugates of its components on the Weyl modules.
* `TauCeti.CMType.columnWeightRep_fin_one_apply`: in rank one, the weight `(0, e)` is the character
  `z ↦ ∏_τ det (conj (Φ_τ z)) ^ e τ`.
* `TauCeti.CMType.coords_schurWeightRep_apply`: `z` acts on coordinates by the matrix of
  `TauCeti.DualWeylModule.prodSchurRep` at the entrywise conjugates of its components.
* `TauCeti.CMType.isIrreducible_schurWeightRep`,
  `TauCeti.CMType.continuous_schurWeightRep_apply`, and
  `TauCeti.CMType.isUnitary_schurWeightRep`: `schurWeightRep` is irreducible if the diagrams
  have at most `n` rows, strongly continuous, and unitary.
* `TauCeti.CMType.span_range_prodSchurRep_unitaryAt_mulVec_eq_top`: the translates of a nonzero
  coordinate vector under `z ↦ ρ_{μ,e}(z)` span.
* `TauCeti.FramedHermitianSpace.finrank_algebraicModularFormsOfLevel_schurWeightRep`: the
  dimension of algebraic modular forms of weight `schurWeightRep` at an open free level.

## Provenance

`TauCeti.CMType.columnWeightRep` follows `New.Space.weightRep` in
`grh/src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean` of lsernau/grh-lean at revision
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). Here it is stated for the standard
definite space, whose infinite unitary group is `U(n)^Φ`, and through the coefficient
representation of an embedding weight. `TauCeti.CMType.schurWeightRep` follows the same
`New.Space.weightRep`, read in the tableau coordinates of `New.weylRep` of
`grh/src/Lib/GLn/SchurModule/SchurMatrix.lean` at the same revision.
`TauCeti.CMType.span_range_prodSchurRep_unitaryAt_mulVec_eq_top` is adapted from
`New.span_translate_highestVector_eq_top` in
`src/Lib/Adelic/AutomorphicForms/SmoothAlgebraicForms.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from lsernau/grh-lean). There the vector is the highest vector and the
action is the conjugate one; here the vector is any nonzero vector.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The highest weights `μ_{τ,p} = e_τ + ∑_{p<h<n} κ_τ(h)` of the weight `(κ, e)`, with `κ_τ(h)`
columns of height `h` and the `e_τ`-th power of the determinant at each infinite place `τ`. -/
def columnEmbeddingWeight (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ) (e : InfinitePlace E → ℤ) :
    EmbeddingWeight (InfinitePlace E) n :=
  EmbeddingWeight.ofAntitone (fun τ p ↦ columnHighestWeight n (κ τ) (e τ) p) fun τ ↦
    (columnHighestWeight_antitone n (κ τ) (e τ)).comp_monotone Fin.val_strictMono.monotone

omit [NumberField E] [IsCMField E] in
/-- The entries of `columnEmbeddingWeight` are those of `columnHighestWeight`. -/
@[simp]
theorem columnEmbeddingWeight_apply_coe (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) (τ : InfinitePlace E) (p : Fin n) :
    (columnEmbeddingWeight n κ e τ).val p = columnHighestWeight n (κ τ) (e τ) p := by
  rw [columnEmbeddingWeight, EmbeddingWeight.ofAntitone_apply_coe]

namespace CMType

/-- The representation `ρ(z) = ρ_{κ,e}(conj z)` of `U(n)^Φ` of weight `(κ, e)`: at each
infinite place `τ`, the component of `z` read through the embedding `Φ_τ` of the CM type,
conjugated entrywise, acts on the rational Weyl module of highest weight
`columnEmbeddingWeight n κ e τ`. -/
def columnWeightRep (Φ : CMType E) (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (columnEmbeddingWeight n κ e).CoefficientSpace :=
  (columnEmbeddingWeight n κ e).coefficientRep.comp <| MonoidHom.pi fun τ ↦
    (GeneralLinearGroup.map (starRingEnd ℂ)).comp ((unitaryGroupOf _).subtype.comp
      (Φ.unitaryAt τ (1 : Fin n → ℤˣ)))

/-- `z` acts in `columnWeightRep` through `coefficientRep` on the Weyl modules: at each `τ`, the
entrywise conjugate of the component of `z` read through `Φ_τ` acts on the Weyl module of highest
weight `columnEmbeddingWeight n κ e τ`. -/
@[simp]
theorem columnWeightRep_apply (Φ : CMType E) (n : ℕ) (κ : InfinitePlace E → ℕ → ℕ)
    (e : InfinitePlace E → ℤ) (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) :
    Φ.columnWeightRep n κ e z = (columnEmbeddingWeight n κ e).coefficientRep
      (fun τ ↦ GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)) := by
  rw [columnWeightRep, MonoidHom.comp_apply]
  exact congrArg _ (funext fun τ ↦ by
    simp only [MonoidHom.pi_apply, MonoidHom.comp_apply, Subgroup.coe_subtype])

/-- In rank one, `z` acts in `columnWeightRep 1 0 e` by the scalar
`∏_τ det (conj (Φ_τ z)) ^ e τ`. -/
theorem columnWeightRep_fin_one_apply (Φ : CMType E) (e : InfinitePlace E → ℤ)
    (z : infiniteAdelicUnitaryGroup E (1 : Fin 1 → ℤˣ))
    (x : (columnEmbeddingWeight 1 0 e).CoefficientSpace) :
    Φ.columnWeightRep 1 0 e z x = (∏ τ, (↑(GeneralLinearGroup.det
      (GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin 1) ℂ)) ^
        e τ) : ℂ)) • x := by
  rw [columnWeightRep_apply, EmbeddingWeight.coefficientRep_fin_one_apply]
  refine congrArg (· • x) (Finset.prod_congr rfl fun τ _ ↦ ?_)
  rw [columnEmbeddingWeight_apply_coe, Fin.val_zero,
    columnHighestWeight_eq_of_le_succ (by norm_num)]

variable [DecidableEq (InfinitePlace E)]

/-- The representation `ρ(z) = ρ_{μ,e}(conj z)` of `U(n)^Φ` of the weight with the Young diagram
`μ τ` and the `e τ`-th power of the determinant at the infinite place `τ`, on the coordinate space
`TauCeti.DualWeylModule.WeylCoord`: at each `τ`, the component of `z` read through the embedding
`Φ_τ` of the CM type, conjugated entrywise, acts on the coordinates through
`TauCeti.DualWeylModule.prodSchurRep`. -/
def schurWeightRep (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] :
    Representation ℂ (infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
      (DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :=
  (Representation.ofGL <| (DualWeylModule.prodSchurRep (N := fun _ ↦ n) μ e).comp <|
    MonoidHom.pi fun τ ↦ (GeneralLinearGroup.map (starRingEnd ℂ)).comp
      ((unitaryGroupOf _).subtype.comp (Φ.unitaryAt τ (1 : Fin n → ℤˣ)))).transport
    (DualWeylModule.WeylCoord.toCoords _ μ).symm

/-- `z` acts in `schurWeightRep` on coordinates by the matrix of
`TauCeti.DualWeylModule.prodSchurRep` at the entrywise conjugates of its components, read through
the embeddings of the CM type. -/
@[simp]
theorem coords_schurWeightRep_apply (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    (e : InfinitePlace E → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ))
    (ξ : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    (Φ.schurWeightRep n μ e z ξ).coords =
      (DualWeylModule.prodSchurRep (N := fun _ ↦ n) μ e fun τ ↦
        GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)).val *ᵥ
          ξ.coords := by
  simp [schurWeightRep, Representation.transport_apply, smul_mulVec]

/-- The representation `TauCeti.CMType.schurWeightRep` of weight `(μ, e)` is irreducible if every
diagram `μ τ` has at most `n` rows. -/
theorem isIrreducible_schurWeightRep (Φ : CMType E) {n : ℕ} {μ : InfinitePlace E → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (hμ : ∀ τ, (μ τ).colLen 0 ≤ n)
    (e : InfinitePlace E → ℤ) : (Φ.schurWeightRep n μ e).IsIrreducible := by
  -- A family of unitary matrices is the family of components of a point of `U(n)^Φ`.
  have hu (u : unitaryGroup (Fin n) ℂ) : Unitary.toUnits u ∈
      unitaryGroupOf (diagonal fun i ↦ (((1 : Fin n → ℤˣ) i : ℤ) : ℂ)) := by
    simp [unitaryGroupOf_one]
  let f : (∀ _ : InfinitePlace E, unitaryGroup (Fin n) ℂ) →*
      infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ) :=
    (Φ.placeEquiv 1).symm.toMulEquiv.toMonoidHom.comp
      (MonoidHom.piMap fun _ ↦ Unitary.toUnits.codRestrict _ hu)
  have hf (u : ∀ _ : InfinitePlace E, unitaryGroup (Fin n) ℂ) (τ : InfinitePlace E) :
      (Φ.unitaryAt τ 1 (f u) : GL (Fin n) ℂ) = Unitary.toUnits (u τ) := by
    simp [f]
  -- Along this map the representation is `kroneckerPiConjSchurRep`, in coordinates.
  have : Representation.IsIrreducible ((Φ.schurWeightRep n μ e).comp f) :=
    Representation.isIrreducible_of_linearEquiv (DualWeylModule.WeylCoord.toCoords _ μ).symm
      (fun u v ↦ DualWeylModule.WeylCoord.ext <| by
        rw [MonoidHom.comp_apply, coords_schurWeightRep_apply,
          DualWeylModule.coe_prodSchurRep_eq_kroneckerPi]
        simp only [hf, DualWeylModule.kroneckerPiConjSchurRep_apply,
          DualWeylModule.WeylCoord.toCoords_symm_apply])
      (DualWeylModule.isIrreducible_kroneckerPiConjSchurRep (N := fun _ ↦ n) hμ e)
  exact Representation.IsIrreducible.of_comp f

/-- The representation `ρ = TauCeti.CMType.schurWeightRep` of weight `(μ, e)` is strongly
continuous: for every vector `v`, the orbit map `z ↦ ρ(z) v` is continuous on `U(n)^Φ`. -/
theorem continuous_schurWeightRep_apply (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (e : InfinitePlace E → ℤ)
    (v : DualWeylModule.WeylCoord (fun _ : InfinitePlace E ↦ n) μ) :
    Continuous fun z ↦ Φ.schurWeightRep n μ e z v := by
  have hU : unitaryGroupOf (diagonal fun i ↦ (((1 : Fin n → ℤˣ) i : ℤ) : ℂ)) =
      unitarySubgroup (GL (Fin n) ℂ) := by
    simpa using unitaryGroupOf_one (n := Fin n) (R := ℂ)
  -- The components of `z`, as unitary matrices.
  let u (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) (τ : InfinitePlace E) :
      unitaryGroup (Fin n) ℂ :=
    unitaryEquivOfEq hU (Φ.unitaryAt τ 1 z)
  have hu (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) (τ : InfinitePlace E) :
      Unitary.toUnits (u z τ) = (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ) :=
    Units.ext (by simp [u])
  -- Through them the representation is `kroneckerPiConjSchurRep`, in coordinates; that one is
  -- strongly continuous by `DualWeylModule.continuous_kroneckerPiConjSchurRep`.
  have h (z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ)) : Φ.schurWeightRep n μ e z v =
      (DualWeylModule.WeylCoord.toCoords _ μ).symm.toLinearMap
        (DualWeylModule.kroneckerPiConjSchurRep (fun _ ↦ n) μ e (u z) v.coords) :=
    DualWeylModule.WeylCoord.ext <| by
      rw [coords_schurWeightRep_apply, DualWeylModule.coe_prodSchurRep_eq_kroneckerPi]
      simp only [hu, DualWeylModule.kroneckerPiConjSchurRep_apply, LinearEquiv.coe_toLinearMap,
        DualWeylModule.WeylCoord.toCoords_symm_apply]
  simp only [h]
  exact (LinearMap.continuous_of_finiteDimensional _).comp
    ((DualWeylModule.continuous_kroneckerPiConjSchurRep _ μ e v.coords).comp
      (continuous_pi fun τ ↦ (continuous_unitaryEquivOfEq hU).comp (Φ.continuous_unitaryAt τ 1)))

/-- The representation `TauCeti.CMType.schurWeightRep` of weight `(μ, e)` is unitary for the
Gram inner product on `TauCeti.DualWeylModule.WeylCoord`. -/
theorem isUnitary_schurWeightRep (Φ : CMType E) (n : ℕ) (μ : InfinitePlace E → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))] (e : InfinitePlace E → ℤ) :
    (Φ.schurWeightRep n μ e).toContRepresentation.IsUnitary := by
  refine (ContRepresentation.isUnitary_iff_norm_map _).2 fun z v ↦ ?_
  have hmem (τ : InfinitePlace E) :
      ((GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ := by
    have hz := Matrix.unitaryGroupOf.conjTranspose_mul_mul_cancel (Φ.unitaryAt τ 1 z)
    have hmul : (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ).valᴴ *
        (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ).val = 1 := by
      simpa only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.one_mul] using hz
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h1 := congr_arg (fun M ↦ starRingEnd ℂ (M i j)) hmul
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, GeneralLinearGroup.map_apply,
      Matrix.one_apply, map_sum, map_mul] using h1
  let u (τ : InfinitePlace E) : unitaryGroup (Fin n) ℂ := ⟨_, hmem τ⟩
  have hu (τ : InfinitePlace E) :
      Unitary.toUnits (u τ) =
        GeneralLinearGroup.map (starRingEnd ℂ) (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ) :=
    Units.ext rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), DualWeylModule.WeylCoord.norm_sq_eq,
    DualWeylModule.WeylCoord.norm_sq_eq, DualWeylModule.WeylCoord.toCoords_apply,
    DualWeylModule.WeylCoord.toCoords_apply, Representation.toContRepresentation_apply,
    coords_schurWeightRep_apply, DualWeylModule.coe_prodSchurRep_eq_kroneckerPi]
  simp only [← hu]
  exact congrArg Complex.re
    (DualWeylModule.star_dotProduct_prodGramMatrix_mulVec_schurRep e u v.coords v.coords)

/-- **Spanning translates of a nonzero vector.** Let `z ∈ U(n)^Φ` act on coordinate vectors by
`ρ_{μ,e}(z)`, its components being read through the embeddings of the CM type and not conjugated.
This is the action dual to `TauCeti.CMType.schurWeightRep`. The translates of any nonzero vector
span the whole space. -/
theorem span_range_prodSchurRep_unitaryAt_mulVec_eq_top (Φ : CMType E) {n : ℕ}
    {μ : InfinitePlace E → YoungDiagram} [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    (e : InfinitePlace E → ℤ) {v : (∀ τ, BoundedSSYT n (μ τ)) → ℂ} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun z : infiniteAdelicUnitaryGroup E (1 : Fin n → ℤˣ) ↦
      (DualWeylModule.prodSchurRep (N := fun _ ↦ n) μ e fun τ ↦
        (Φ.unitaryAt τ 1 z : GL (Fin n) ℂ)).val *ᵥ v) = ⊤ := by
  rw [eq_top_iff,
    ← DualWeylModule.span_range_kroneckerPi_schurRep_mulVec_eq_top (N := fun _ ↦ n) e hv]
  refine Submodule.span_mono ?_
  rintro _ ⟨u, rfl⟩
  -- A family of unitary matrices is the family of components of a point of `U(n)^Φ`.
  have hu (τ : InfinitePlace E) : Unitary.toUnits (u τ) ∈
      unitaryGroupOf (diagonal fun i ↦ (((1 : Fin n → ℤˣ) i : ℤ) : ℂ)) := by
    simp [unitaryGroupOf_one]
  refine ⟨Φ.ofPlaces 1 fun τ ↦ ⟨Unitary.toUnits (u τ), hu τ⟩, ?_⟩
  simp only [unitaryAt_ofPlaces, DualWeylModule.coe_prodSchurRep_eq_kroneckerPi]

end CMType

/-- At an open level with trivial class stabilizers and trivial character, the dimension of the
algebraic modular forms of weight `Φ.schurWeightRep n μ e` is the number of rational classes times
the number of tuples of bounded semistandard tableaux of the diagrams `μ`. -/
theorem FramedHermitianSpace.finrank_algebraicModularFormsOfLevel_schurWeightRep
    [DecidableEq (InfinitePlace E)] {n : ℕ}
    (V : FramedHermitianSpace E (1 : Fin n → ℤˣ)) (Φ : CMType E)
    (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    (hK : IsOpen (K : Set (finiteAdelicUnitaryGroup E (Fin n))))
    (hfree : ∀ g, mackeySubgroup g K V.finiteRationalPoints = ⊥) :
    Module.finrank ℂ (V.algebraicModularFormsOfLevel (Φ.schurWeightRep n μ e) K 1) =
      Nat.card (DoubleCoset.Quotient
        (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n))) K) *
        Fintype.card (∀ τ : InfinitePlace E, BoundedSSYT n (μ τ)) := by
  rw [V.finrank_algebraicModularFormsOfLevel_eq_natCard_mul (Φ.schurWeightRep n μ e) hK hfree,
    (DualWeylModule.WeylCoord.toCoords _ _).finrank_eq, Module.finrank_fintype_fun_eq_card]

end TauCeti
