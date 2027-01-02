/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.FunctorOfLattices
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.RelativePosition

/-!
# Schubert cells and their unions in the lattice functor of `GL_n`

Let `R` be a commutative ring and `μ : Fin n → ℤ`. A lattice `Λ ⊆ A⸨X⸩ⁿ` over a commutative
`R`-algebra `A` has a base change `Λ_K ⊆ K⸨X⸩ⁿ` for every map from `A` to a field `K`. This file
defines two subfunctors of the lattice functor `TauCeti.AffineGrassmannian.latticeFunctor R n` by
conditions on all these base changes:

* the bounded piece `Gr_{≤μ}`, where the relative position of `K⟦X⟧ⁿ` and `Λ_K` is at most `μ` in
  the majorization order;
* the Schubert cell `Gr_μ`, where this relative position is `μ`.

Over a field `k` the relative position of `k⟦X⟧ⁿ` and a lattice does not change under a field
extension, so the `k`-points of both subfunctors are described by the relative position over `k`
itself, and they are reflected by field extensions. In particular a lattice over `k` that lies in
the cell of `μ` over some extension field is `g diag(X^μ) k⟦X⟧ⁿ` with `g ∈ GLₙ(k⟦X⟧)`: the rational
points of the cell form a single orbit of the rational points of the positive loop group.

The conditions only involve maps to fields, so over a nonreduced ring `A` they see a lattice through
its base change to the reduction of `A`. On reduced test rings these are the points of the reduced
Schubert varieties and cells. The subfunctors defined here are not claimed to be representable.

Exponents are not required to be dominant. Permuting `μ` does not change either subfunctor.

## Main definitions

* `TauCeti.AffineGrassmannian.schubertLatticeSubfunctor R n μ`: the bounded piece `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.schubertCellLatticeSubfunctor R n μ`: the Schubert cell `Gr_μ`.

## Main results

* `TauCeti.AffineGrassmannian.mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition`,
  `TauCeti.AffineGrassmannian.mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE`: the points
  over a field.
* `TauCeti.AffineGrassmannian.latticeMap_mem_schubertCellLatticeSubfunctor_iff`,
  `TauCeti.AffineGrassmannian.latticeMap_mem_schubertLatticeSubfunctor_iff`: both are reflected by
  field extensions.
* `TauCeti.AffineGrassmannian.mem_schubertCellLatticeSubfunctor_iff_exists_smul_diagonal`: the
  points of the cell over a field are one orbit of the positive loop group.
* `TauCeti.AffineGrassmannian.map_smul_mem_schubertCellLatticeSubfunctor_iff`,
  `TauCeti.AffineGrassmannian.map_smul_mem_schubertLatticeSubfunctor_iff`: stability under the
  positive loop group.
* `TauCeti.AffineGrassmannian.diagonal_mem_schubertLatticeSubfunctor_iff`: over a nontrivial ring
  `A`, the lattice `diag(X^μ) A⟦X⟧ⁿ` lies in `Gr_{≤ν}` exactly when `μ` is majorized by `ν`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017), §2.1.
* M. Kisin and R. Zhou, *Independence of `ℓ` for Frobenius conjugacy classes attached to abelian
  varieties*, Lemma 5.2.5, for the rational points of a cell.
-/

public section

open CategoryTheory Matrix TauCeti.ProjectiveLattice
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The bounded piece `Gr_{≤μ}` of the lattice functor of `GL_n`.** For `μ : Fin n → ℤ`, the
subfunctor of lattices `Λ ⊆ A⸨X⸩ⁿ` such that, for every map from `A` to a field `K`, the standard
lattice and the base change of `Λ` to `K⸨X⸩ⁿ` are in relative position at most `μ`. -/
noncomputable def schubertLatticeSubfunctor (μ : Fin n → ℤ) : Subfunctor (latticeFunctor R n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [Algebra R K] (f : A ⟶ .of R K),
    HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧)) μ
      (standard K⟦X⟧ K⸨X⸩ (Fin n)) (latticeMap n f Λ)}
  map f Λ hΛ _ _ _ φ := latticeMap_comp n f φ Λ ▸ hΛ (f ≫ φ)

/-- **The Schubert cell `Gr_μ` of the lattice functor of `GL_n`.** For `μ : Fin n → ℤ`, the
subfunctor of lattices `Λ ⊆ A⸨X⸩ⁿ` such that, for every map from `A` to a field `K`, the standard
lattice and the base change of `Λ` to `K⸨X⸩ⁿ` are in relative position `μ`. -/
noncomputable def schubertCellLatticeSubfunctor (μ : Fin n → ℤ) :
    Subfunctor (latticeFunctor R n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [Algebra R K] (f : A ⟶ .of R K),
    HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧)) μ
      (standard K⟦X⟧ K⸨X⸩ (Fin n)) (latticeMap n f Λ)}
  map f Λ hΛ _ _ _ φ := latticeMap_comp n f φ Λ ▸ hΛ (f ≫ φ)

variable {R n} {μ ν : Fin n → ℤ} {A : CommAlgCat.{u} R}

/-- A lattice lies in `Gr_{≤μ}` exactly when its relative position to the standard lattice is at
most `μ` at every map to a field. -/
theorem mem_schubertLatticeSubfunctor {Λ : (latticeFunctor R n).obj A} :
    Λ ∈ (schubertLatticeSubfunctor R n μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [Algebra R K] (f : A ⟶ .of R K),
        HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧)) μ
          (standard K⟦X⟧ K⸨X⸩ (Fin n)) (latticeMap n f Λ) :=
  Iff.rfl

/-- A lattice lies in `Gr_μ` exactly when its relative position to the standard lattice is `μ` at
every map to a field. -/
theorem mem_schubertCellLatticeSubfunctor {Λ : (latticeFunctor R n).obj A} :
    Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [Algebra R K] (f : A ⟶ .of R K),
        HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧)) μ
          (standard K⟦X⟧ K⸨X⸩ (Fin n)) (latticeMap n f Λ) :=
  Iff.rfl

/-- The Schubert cell of `μ` is contained in the bounded piece of `μ`. -/
theorem schubertCellLatticeSubfunctor_le :
    schubertCellLatticeSubfunctor R n μ ≤ schubertLatticeSubfunctor R n μ :=
  fun _ _ hΛ _ _ _ f ↦ (hΛ f).hasRelativePositionLE

/-- The bounded pieces increase with the bound in the majorization order. -/
theorem schubertLatticeSubfunctor_mono (h : Majorizes μ ν) :
    schubertLatticeSubfunctor R n μ ≤ schubertLatticeSubfunctor R n ν :=
  fun _ _ hΛ _ _ _ f ↦ (hΛ f).mono h

/-- The bounded piece only depends on the bound up to permutation. -/
@[simp]
theorem schubertLatticeSubfunctor_comp_perm (σ : Equiv.Perm (Fin n)) :
    schubertLatticeSubfunctor R n (μ ∘ σ) = schubertLatticeSubfunctor R n μ := by
  ext A Λ
  exact forall₄_congr fun _ _ _ _ ↦ hasRelativePositionLE_comp_perm_iff σ

/-- The Schubert cell only depends on the exponents up to permutation. -/
@[simp]
theorem schubertCellLatticeSubfunctor_comp_perm (σ : Equiv.Perm (Fin n)) :
    schubertCellLatticeSubfunctor R n (μ ∘ σ) = schubertCellLatticeSubfunctor R n μ := by
  ext A Λ
  exact forall₄_congr fun _ _ _ _ ↦ hasRelativePosition_comp_perm_iff σ

variable (A μ) in
/-- The lattice `diag(X^μ) A⟦X⟧ⁿ` lies in the Schubert cell of `μ`. -/
theorem diagonal_mem_schubertCellLatticeSubfunctor :
    diagonal μ (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧)) ∈
      (schubertCellLatticeSubfunctor R n μ).obj A := by
  intro K _ _ f
  rw [latticeMap_diagonal]
  exact hasRelativePosition_standard_diagonal _ _

/-- The lattice `diag(X^μ) A⟦X⟧ⁿ` lies in `Gr_{≤ν}` if `μ` is majorized by `ν`. -/
theorem diagonal_mem_schubertLatticeSubfunctor (h : Majorizes μ ν) :
    diagonal μ (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧)) ∈
      (schubertLatticeSubfunctor R n ν).obj A :=
  schubertLatticeSubfunctor_mono h _ <|
    schubertCellLatticeSubfunctor_le _ (diagonal_mem_schubertCellLatticeSubfunctor μ A)

/-! ### The action of the positive loop group -/

/-- The bounded piece `Gr_{≤μ}` is stable under the positive loop group `GLₙ(A⟦X⟧)`. -/
@[simp]
theorem map_smul_mem_schubertLatticeSubfunctor_iff (g : GL (Fin n) A⟦X⟧)
    {Λ : (latticeFunctor R n).obj A} :
    GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩) g • Λ ∈
      (schubertLatticeSubfunctor R n μ).obj A ↔ Λ ∈ (schubertLatticeSubfunctor R n μ).obj A :=
  forall₄_congr fun _ _ _ f ↦ by
    rw [latticeMap_map_algebraMap_smul, hasRelativePositionLE_standard_map_smul_iff]

/-- The Schubert cell `Gr_μ` is stable under the positive loop group `GLₙ(A⟦X⟧)`. -/
@[simp]
theorem map_smul_mem_schubertCellLatticeSubfunctor_iff (g : GL (Fin n) A⟦X⟧)
    {Λ : (latticeFunctor R n).obj A} :
    GeneralLinearGroup.map (algebraMap A⟦X⟧ A⸨X⸩) g • Λ ∈
      (schubertCellLatticeSubfunctor R n μ).obj A ↔
        Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj A :=
  forall₄_congr fun _ _ _ f ↦ by
    rw [latticeMap_map_algebraMap_smul, hasRelativePosition_standard_map_smul_iff]

/-! ### Points over fields -/

section Field

variable {k K : Type u} [Field k] [Algebra R k] [Field K] [Algebra R K]
  {Λ : (latticeFunctor R n).obj (.of R k)}

section BaseChange

attribute [local instance] instAlgebraPowerSeries instAlgebraLaurentSeries
  instIsScalarTowerPowerSeriesLaurentSeries
  instIsLocalizationPowerSeriesAlgebraMapSubmonoidPowersXLaurentSeries

/-- The relative position to the standard lattice is unchanged by an extension of the coefficient
field. -/
@[simp]
theorem hasRelativePosition_standard_latticeMap_iff (f : CommAlgCat.of R k ⟶ .of R K) :
    HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧)) μ
        (standard K⟦X⟧ K⸨X⸩ (Fin n)) (latticeMap n f Λ) ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : k⟦X⟧)) μ
        (standard k⟦X⟧ k⸨X⸩ (Fin n)) Λ := by
  let := f.hom.toRingHom.toAlgebra
  have hX : algebraMap k⟦X⟧ K⟦X⟧ PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
  rw [← latticeMap_standard n f, latticeMap_eq_baseChange, latticeMap_eq_baseChange]
  simpa only [hX] using hasRelativePosition_baseChange_iff (R := k⟦X⟧) (K := k⸨X⸩) (R' := K⟦X⟧)
    (K' := K⸨X⸩) (b := μ) (Λ := standard k⟦X⟧ k⸨X⸩ (Fin n)) (Λ' := Λ)
    (hξ := IsLocalization.Away.algebraMap_isUnit PowerSeries.X)
    (hξ' := by rw [hX]; exact IsLocalization.Away.algebraMap_isUnit _)
    (Submonoid.powers (PowerSeries.X : k⟦X⟧))

end BaseChange

/-- Bounds on the relative position to the standard lattice are unchanged by an extension of the
coefficient field. -/
@[simp]
theorem hasRelativePositionLE_standard_latticeMap_iff (f : CommAlgCat.of R k ⟶ .of R K) :
    HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : K⟦X⟧)) μ
        (standard K⟦X⟧ K⸨X⸩ (Fin n)) (latticeMap n f Λ) ↔
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : k⟦X⟧)) μ
        (standard k⟦X⟧ k⸨X⸩ (Fin n)) Λ := by
  simp only [hasRelativePositionLE_iff, hasRelativePosition_standard_latticeMap_iff]

/-- **The points of `Gr_{≤μ}` over a field** `k` are the lattices whose relative position to the
standard lattice is at most `μ`. -/
theorem mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE :
    Λ ∈ (schubertLatticeSubfunctor R n μ).obj (.of R k) ↔
      HasRelativePositionLE (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : k⟦X⟧)) μ
        (standard k⟦X⟧ k⸨X⸩ (Fin n)) Λ :=
  ⟨fun h ↦ latticeMap_id n Λ ▸ h (𝟙 _),
    fun h _ _ _ f ↦ (hasRelativePositionLE_standard_latticeMap_iff f).mpr h⟩

/-- **The points of the Schubert cell `Gr_μ` over a field** `k` are the lattices in relative
position `μ` to the standard lattice. -/
theorem mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition :
    Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R k) ↔
      HasRelativePosition (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : k⟦X⟧)) μ
        (standard k⟦X⟧ k⸨X⸩ (Fin n)) Λ :=
  ⟨fun h ↦ latticeMap_id n Λ ▸ h (𝟙 _),
    fun h _ _ _ f ↦ (hasRelativePosition_standard_latticeMap_iff f).mpr h⟩

/-- A lattice over a field lies in `Gr_{≤μ}` as soon as it does so over an extension field. -/
@[simp]
theorem latticeMap_mem_schubertLatticeSubfunctor_iff (f : CommAlgCat.of R k ⟶ .of R K) :
    latticeMap n f Λ ∈ (schubertLatticeSubfunctor R n μ).obj (.of R K) ↔
      Λ ∈ (schubertLatticeSubfunctor R n μ).obj (.of R k) := by
  rw [mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE,
    mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE,
    hasRelativePositionLE_standard_latticeMap_iff]

/-- A lattice over a field lies in the Schubert cell `Gr_μ` as soon as it does so over an extension
field. -/
@[simp]
theorem latticeMap_mem_schubertCellLatticeSubfunctor_iff (f : CommAlgCat.of R k ⟶ .of R K) :
    latticeMap n f Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R K) ↔
      Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R k) := by
  rw [mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition,
    mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition,
    hasRelativePosition_standard_latticeMap_iff]

/-- **The rational points of a Schubert cell form one orbit.** Over a field `k`, the points of the
cell `Gr_μ` are the lattices `g diag(X^μ) k⟦X⟧ⁿ` with `g ∈ GLₙ(k⟦X⟧)`. By
`TauCeti.AffineGrassmannian.latticeMap_mem_schubertCellLatticeSubfunctor_iff` it is enough that the
lattice lies in the cell over some extension field of `k`. -/
theorem mem_schubertCellLatticeSubfunctor_iff_exists_smul_diagonal :
    Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R k) ↔
      ∃ g : GL (Fin n) k⟦X⟧, GeneralLinearGroup.map (algebraMap k⟦X⟧ k⸨X⸩) g •
        diagonal μ (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : k⟦X⟧)) = Λ :=
  mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition.trans hasRelativePosition_standard_iff

/-- **A point of the Schubert cell of `μ` over a field lies in the bounded piece of `ν` exactly when
`μ` is majorized by `ν`.** -/
theorem mem_schubertLatticeSubfunctor_iff_majorizes
    (hΛ : Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R k)) :
    Λ ∈ (schubertLatticeSubfunctor R n ν).obj (.of R k) ↔ Majorizes μ ν :=
  mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE.trans <|
    (mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition.mp
      hΛ).hasRelativePositionLE_iff_majorizes PowerSeries.irreducible_X.not_isUnit

/-- Over a field, a point of the Schubert cell of `μ` lies in the cell of `ν` exactly when `μ` and
`ν` are permutations of each other. -/
theorem mem_schubertCellLatticeSubfunctor_iff_exists_perm
    (hΛ : Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R k)) :
    Λ ∈ (schubertCellLatticeSubfunctor R n ν).obj (.of R k) ↔
      ∃ σ : Equiv.Perm (Fin n), μ = ν ∘ σ :=
  mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition.trans <|
    (mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition.mp
      hΛ).hasRelativePosition_iff_exists_perm PowerSeries.irreducible_X.not_isUnit

variable (Λ) in
/-- Every lattice over a field lies in a Schubert cell. -/
theorem exists_mem_schubertCellLatticeSubfunctor :
    ∃ μ : Fin n → ℤ, Λ ∈ (schubertCellLatticeSubfunctor R n μ).obj (.of R k) :=
  (exists_hasRelativePosition _ _ Λ PowerSeries.irreducible_X).imp fun _ ↦
    mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition.mpr

/-- Over a field, the bounded piece `Gr_{≤μ}` is the union of the Schubert cells of the vectors
majorized by `μ`. -/
theorem mem_schubertLatticeSubfunctor_iff_exists_mem_schubertCellLatticeSubfunctor :
    Λ ∈ (schubertLatticeSubfunctor R n μ).obj (.of R k) ↔
      ∃ ν, Λ ∈ (schubertCellLatticeSubfunctor R n ν).obj (.of R k) ∧ Majorizes ν μ :=
  mem_schubertLatticeSubfunctor_iff_hasRelativePositionLE.trans <|
    hasRelativePositionLE_iff.trans <| exists_congr fun _ ↦
      and_congr_left' mem_schubertCellLatticeSubfunctor_iff_hasRelativePosition.symm

end Field

/-- Over a nontrivial ring, the lattice `diag(X^μ) A⟦X⟧ⁿ` lies in `Gr_{≤ν}` exactly when `μ` is
majorized by `ν`. -/
@[simp]
theorem diagonal_mem_schubertLatticeSubfunctor_iff [Nontrivial A] :
    diagonal μ (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : A⟦X⟧)) ∈
      (schubertLatticeSubfunctor R n ν).obj A ↔ Majorizes μ ν := by
  refine ⟨fun h ↦ ?_, diagonal_mem_schubertLatticeSubfunctor⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  let φ : A ⟶ .of R (A ⧸ M) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ R M)
  rw [← mem_schubertLatticeSubfunctor_iff_majorizes
    (diagonal_mem_schubertCellLatticeSubfunctor (R := R) μ (.of R (A ⧸ M))),
    ← latticeMap_diagonal n φ]
  exact (schubertLatticeSubfunctor R n ν).map φ h

end TauCeti.AffineGrassmannian
