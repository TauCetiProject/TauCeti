/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Labeled

import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate.Polynomial
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.LinearAlgebra.Basis.Span.Extend

/-!
# The Hodge–Tate cocharacter in an affine group

Let `R` be a `ℚ_p`-algebra with a map `i : R → ℂ_p`, let `G` be an affine group over `R` with
commutative coordinate ring `H`, and let `V` be a representation of `G`. Let `Γ` be a monoid with a
homomorphism `j : Γ → G_{ℚ_p} = Gal(PadicAlgCl p / ℚ_p)` whose image is a neighbourhood of `1`, and
let `ρ` be a representation of `Γ` on `V` such that `ρ g` is the action of a point of `G(R)` for `g`
near `1`. For instance `Γ` is the absolute Galois group of a finite extension of `ℚ_p` inside
`PadicAlgCl p`, `R` is a finite extension of `ℚ_p`, and `ρ` comes from a homomorphism
`Γ → G'(R)`, where `G'` contains `G` as an open subgroup.

For `m : ℤ` the *labelled Hodge–Tate space* `D_m(i)` is the `ℂ_p`-span in `ℂ_p ⊗[R] V` of the
projections of the vectors `y ∈ ℂ_p ⊗[ℚ_p] V` with `(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near
`1`, where `χ` is the cyclotomic character. The label is the map `i`. The eigenvector equation is
imposed before the projection, since `j g ⊗ ρ g` need not descend to `ℂ_p ⊗[R] V`. A cocharacter `μ`
of `G` over `ℂ_p` is the *Hodge–Tate cocharacter* of `ρ` if its weight-`m` space on `ℂ_p ⊗[R] V` is
`D_m(i)` for every `m`. The spaces `D_m(i)` are defined in
`TauCeti.NumberTheory.Padics.Complex.HodgeTate.Weight.Labeled`
(`PadicComplex.labeledHodgeTateSpace`), where it is proved that they are independent.

We prove that if `V` is faithful, then `ρ` has a Hodge–Tate cocharacter if and only if the spaces
`D_m(i)` span `ℂ_p ⊗[R] V`, that is, if and only if `ρ` is Hodge–Tate at `i`. The cocharacter is
then unique, and it is also the Hodge–Tate cocharacter of `ρ` on every other representation of `G`
on which `ρ` is Hodge–Tate at `i`. So it depends only on the homomorphism to `G`, not on `V`.

## Conventions

The cyclotomic character has weight `1`: if `Γ` acts on `V` near `1` through the composite of `χ`
and a cocharacter `l` of `G`, the Hodge–Tate cocharacter is `l`
(`PadicComplex.isHodgeTateCocharacter_baseChangeCocharacter`). The weight of a cocharacter is the
opposite of the index of `PadicComplex.hodgeTateVectors`, for which `ℂ_p(1)` is spanned by a vector
of index `-1`: the space `D_m(i)` is spanned by the projections of the vectors in
`hodgeTateVectors j ρ (-m)`, so `D_m(i)` sits in filtration degree `-m`.

## Main definitions

* `PadicComplex.IsHodgeTateCocharacter j ρ μ`: the cocharacter `μ` is the Hodge–Tate cocharacter of
  `ρ`.

## Main results

* `PadicComplex.existsUnique_isHodgeTateCocharacter_iff`: in a faithful representation, there is
  a unique Hodge–Tate cocharacter if and only if the spaces `D_m(i)` span.
* `PadicComplex.IsHodgeTateCocharacter.labeledHodgeTateSpace_le` and
  `PadicComplex.IsHodgeTateCocharacter.of_iSup_eq_top`: let `μ` be the Hodge–Tate cocharacter of a
  faithful representation `V`, and let `Γ` act on another representation `W` of `G` through the same
  points of `G` as on `V`, near `1`. Then the space `D_m(i)` of `W` is contained in the weight-`m`
  space of `μ`. If the spaces `D_m(i)` of `W` span, they are equal to the weight spaces of `μ`.
* `PadicComplex.isHodgeTateCocharacter_baseChangeCocharacter`: the Hodge–Tate cocharacter of the
  composite of the cyclotomic character with a cocharacter `l` is `l`.

## Implementation notes

The proof uses neither Sen's operator nor the Zariski closure of the image of `ρ`. Write an
eigenvector `y` of weight `m` as `∑ r, a r ⊗ v r`. Applying `(j g)⁻¹ ⊗ 1` to the eigenvector
equation gives `(1 ⊗ ρ g) y = χ(j g) ^ m • ∑ r, (j g)⁻¹ (a r) ⊗ v r`. So the matrix coefficients of
the `ℂ_p`-linear operators `1 ⊗ ρ g` at the vectors `y` are combinations of twisted Galois
translates of fixed elements of `ℂ_p`. By the Hodge–Tate cocharacter in coordinates
(`PadicComplex.aeval_C_mul_T_eq_zero_of_eventually_eval_twist_eq_zero`), a polynomial relation
between matrix coefficients which holds at `ρ g` for all `g` near `1` also holds after replacing the
coefficient of `y` by its value at the identity times `T ^ m`. Apply this to the equations of `G` in
`GLₙ`, in a basis of eigenvectors: the diagonal matrix `diag(T ^ m i)` satisfies them, so it is a
cocharacter of `G` (`Module.Basis.exists_forall_mem_cocharacterWeightSpace_iff`).

As the equation of an eigenvector is used on `ℂ_p ⊗[ℚ_p] V`, it does not matter whether the elements
of `R` have algebraic image in `ℂ_p`.

## References

* J.-P. Serre, *Groupes algébriques associés aux modules de Hodge–Tate*, Astérisque 65 (1979),
  §1.
* S. Sen, *Lie algebras of Galois groups arising from Hodge–Tate modules*, Ann. of Math. 97
  (1973), 160–170.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.4, for the Hodge–Tate cocharacter of a homomorphism to an `L`-group.
-/

public section

open Filter Topology TensorProduct Module TauCeti TauCeti.Comodule LaurentPolynomial

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Monoid Γ]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}

/-! ### The Hodge–Tate cocharacter -/

-- The scalar extension `ℂ_p ⊗[R] V` of a representation of `G`, as a representation of the scalar
-- extension of `G`.
attribute [local instance] Comodule.baseChange

section Bialgebra

variable {R H V : Type*} [CommSemiring R] [Algebra ℚ_[p] R] [Algebra R ℂ_[p]]
  [IsScalarTower ℚ_[p] R ℂ_[p]] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] R V] [Comodule R H V]
  {ρ : Representation R Γ V}

variable (j ρ) in
/-- Let `V` be a representation of the affine group `G` with coordinate ring `H` over `R`. A
cocharacter `μ` of `G` over `ℂ_p` *is the Hodge–Tate cocharacter* of a representation `ρ` of `Γ` on
`V`, at the given map `R → ℂ_p`, if for every `m` the vectors of `ℂ_p ⊗[R] V` on which `μ t` acts by
`t ^ m` form the labelled Hodge–Tate space of weight `m`. This is the span of the projections of the
`y ∈ ℂ_p ⊗[ℚ_p] V` with `(j g ⊗ ρ g) y = χ(j g) ^ m • y` for `g` near `1`: the cyclotomic character
has weight `1`, and weight `m` sits in filtration degree `-m`. -/
def IsHodgeTateCocharacter (μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]) : Prop :=
  ∀ m : ℤ, μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m = labeledHodgeTateSpace j ρ m

/-- `μ` is the Hodge–Tate cocharacter of `ρ` if and only if its weight spaces are the labelled
Hodge–Tate spaces of `ρ`. -/
theorem isHodgeTateCocharacter_iff {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} :
    IsHodgeTateCocharacter j ρ μ ↔
      ∀ m : ℤ, μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m = labeledHodgeTateSpace j ρ m :=
  Iff.rfl

/-- If `ρ` has a Hodge–Tate cocharacter, its labelled Hodge–Tate spaces span. -/
theorem IsHodgeTateCocharacter.iSup_labeledHodgeTateSpace_eq_top
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ) :
    ⨆ m, labeledHodgeTateSpace j ρ m = ⊤ := by
  simp only [← isHodgeTateCocharacter_iff.mp hμ]
  exact μ.iSup_cocharacterWeightSpace_eq_top _

/-- If the labelled Hodge–Tate spaces span, a cocharacter whose weight spaces contain them is the
Hodge–Tate cocharacter. -/
theorem isHodgeTateCocharacter_of_labeledHodgeTateSpace_le
    (hρ : ⨆ m, labeledHodgeTateSpace j ρ m = ⊤) {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ m, labeledHodgeTateSpace j ρ m ≤ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m) :
    IsHodgeTateCocharacter j ρ μ :=
  isHodgeTateCocharacter_iff.mpr fun m ↦ (congrFun (((iSupIndep.le_iff_eq_of_iSup_eq_top
    (μ.isInternal_cocharacterWeightSpace (ℂ_[p] ⊗[R] V)).submodule_iSupIndep hρ).mp hμ)) m).symm

/-- A cocharacter whose weight spaces are contained in the labelled Hodge–Tate spaces is the
Hodge–Tate cocharacter. -/
theorem isHodgeTateCocharacter_of_cocharacterWeightSpace_le (hj : Set.range j ∈ 𝓝 1)
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ m, μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) m ≤ labeledHodgeTateSpace j ρ m) :
    IsHodgeTateCocharacter j ρ μ :=
  isHodgeTateCocharacter_iff.mpr <| congrFun <|
    ((iSupIndep_labeledHodgeTateSpace hj).le_iff_eq_of_iSup_eq_top
      (μ.iSup_cocharacterWeightSpace_eq_top _)).mp hμ

/-- **The Hodge–Tate cocharacter of `l ∘ χ` is `l`.** Let `l` be a cocharacter of `G` over `R`. If
`Γ` acts on `V` near `1` through the composite of the cyclotomic character `χ` with `l`, that is, by
`χ ^ m` on the space of weight `m` of `l`, then the scalar extension of `l` to `ℂ_p` is the
Hodge–Tate cocharacter. For `l = 1` this says that the Hodge–Tate cocharacter is trivial if
`ρ g = 1` for `g` near `1`. This is the case if `Γ` is the absolute Galois group of a finite
extension of `ℚ_p` inside `PadicAlgCl p`, with `j` the inclusion, and `ρ` is continuous with finite
image. -/
theorem isHodgeTateCocharacter_baseChangeCocharacter (hj : Set.range j ∈ 𝓝 1)
    (l : H →ₐc[R] R[T;T⁻¹])
    (hρ : ∀ m, ∀ v ∈ l.cocharacterWeightSpace V m, ∀ᶠ g in comap j (𝓝 1), ρ g v =
      (((cyclotomicCharacter (PadicAlgCl p) p (j g).toRingEquiv ^ m : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
        v) :
    IsHodgeTateCocharacter j ρ (l.baseChangeCocharacter ℂ_[p]) := by
  refine isHodgeTateCocharacter_of_cocharacterWeightSpace_le hj fun m ↦ ?_
  rw [BialgHom.cocharacterWeightSpace_baseChange, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  exact one_tmul_mem_labeledHodgeTateSpace (hρ m v hv)

end Bialgebra

section AffineGroup

variable {R H V W : Type*} [CommRing R] [Algebra ℚ_[p] R] [Algebra R ℂ_[p]]
  [IsScalarTower ℚ_[p] R ℂ_[p]] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Module ℚ_[p] V] [IsScalarTower ℚ_[p] R V] [Comodule R H V]
  [AddCommMonoid W] [Module R W] [Module ℚ_[p] W] [IsScalarTower ℚ_[p] R W] [Comodule R H W]
  {ρ : Representation R Γ V} {σ : Representation R Γ W} {n : ℕ}

variable (ρ) in
/-- A faithful representation whose labelled Hodge–Tate spaces span has a basis of vectors of these
spaces after extension of scalars to `ℂ_p`, and the coordinate morphism of this basis is
surjective. -/
private theorem exists_basis_mem_labeledHodgeTateSpace {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b))
    (hρ : ⨆ m, labeledHodgeTateSpace j ρ m = ⊤) :
    ∃ (e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)) (m : Fin n → ℤ),
      Function.Surjective (coordinateBialgHom (H := ℂ_[p] ⊗[R] H) e) ∧
        ∀ i, e i ∈ labeledHodgeTateSpace j ρ (m i) := by
  obtain ⟨e, he⟩ := (b.baseChange ℂ_[p]).exists_forall_mem_of_span_eq_top
    (s := ⋃ m, (labeledHodgeTateSpace j ρ m : Set (ℂ_[p] ⊗[R] V))) (by
      rw [Submodule.span_iUnion, ← hρ]
      simp)
  choose m hm using fun i ↦ Set.mem_iUnion.mp (he i)
  exact ⟨e, m, (coordinateBialgHom_surjective_iff_of_bases _ e).mp
    (coordinateBialgHom_baseChange_surjective hb), hm⟩

/-- **Uniqueness of the Hodge–Tate cocharacter** in a faithful representation. -/
theorem IsHodgeTateCocharacter.eq {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b))
    {μ μ' : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ)
    (hμ' : IsHodgeTateCocharacter j ρ μ') : μ = μ' := by
  obtain ⟨e, m, he, hem⟩ :=
    exists_basis_mem_labeledHodgeTateSpace ρ hb hμ.iSup_labeledHodgeTateSpace_eq_top
  exact e.eq_of_forall_mem_cocharacterWeightSpace he
    (fun i ↦ (isHodgeTateCocharacter_iff.mp hμ _).ge (hem i))
    fun i ↦ (isHodgeTateCocharacter_iff.mp hμ' _).ge (hem i)

/-- The coordinates of the vectors `e k` of a basis, multiplied by `T ^ m k`, are the entries of the
diagonal matrix `diag(T ^ m k)`. -/
private theorem C_coord_mul_T_eq_diagonal {K M ι : Type*} [CommSemiring K] [AddCommMonoid M]
    [Module K M] [DecidableEq ι] (e : Basis ι K M) (m : ι → ℤ) (i k : ι) :
    (C (e.coord i (e k)) * T (m k) : K[T;T⁻¹]) = Matrix.diagonal (fun i ↦ T (m i)) i k := by
  rw [e.coord_apply, e.repr_self_apply, Matrix.diagonal_apply]
  obtain rfl | h := eq_or_ne i k
  · simp
  · simp [h, h.symm]

/-- In a basis `e` of vectors of the labelled Hodge–Tate spaces of weights `m i`, there is a
cocharacter of `G` for which each `e i` has weight `m i`. -/
private theorem exists_forall_mem_cocharacterWeightSpace (hj : Set.range j ∈ 𝓝 1)
    (hρ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R), ρ g = basePointsRepresentation V x)
    {e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)}
    (he : Function.Surjective (coordinateBialgHom (H := ℂ_[p] ⊗[R] H) e)) {m : Fin n → ℤ}
    (hem : ∀ i, e i ∈ labeledHodgeTateSpace j ρ (m i)) :
    ∃ μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹],
      ∀ i, e i ∈ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) (m i) := by
  rw [e.exists_forall_mem_cocharacterWeightSpace_iff he]
  intro F hF
  -- `F` vanishes at the matrices of `1 ⊗ ρ g` in the basis `e`, for `g` near `1`.
  have h := aeval_eq_zero_of_hasHodgeTateExpansion hj (τ := Fin n × Fin n) (m := fun q ↦ m q.2)
    (fun q ↦ hasHodgeTateExpansion_of_mem_labeledHodgeTateSpace (hem q.2) (e.coord q.1)) (F := F) ?_
  · simpa only [C_coord_mul_T_eq_diagonal] using h
  · filter_upwards [hρ] with g ⟨x, hx⟩
    -- Evaluate the relation `hF` at the point `x`, viewed in `G(ℂ_p)`.
    have hXF := congrArg (AlgHom.liftEquiv R ℂ_[p] H ℂ_[p]
      (AlgHom.mapValue (Algebra.ofId R ℂ_[p]) x).ofConv) hF
    rw [map_zero, MvPolynomial.comp_aeval_apply] at hXF
    simpa only [hx, coefficientMatrix_apply, liftEquiv_matrixCoefficient,
      endOfPoint_mapValue_algebraOfId, MvPolynomial.aeval_eq_eval] using hXF

/-- Let `e` be a basis of a faithful representation `V` consisting of vectors of the labelled
Hodge–Tate spaces of weights `m i`, and `μ` a cocharacter for which each `e i` has weight `m i`.
Then the vectors of the labelled Hodge–Tate space of weight `r` of any representation `W` have
weight `r` for `μ`. -/
private theorem labeledHodgeTateSpace_le_cocharacterWeightSpace (hj : Set.range j ∈ 𝓝 1)
    (hρσ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x ∧ σ g = basePointsRepresentation W x)
    {e : Basis (Fin n) ℂ_[p] (ℂ_[p] ⊗[R] V)}
    (he : Function.Surjective (coordinateBialgHom (H := ℂ_[p] ⊗[R] H) e)) {m : Fin n → ℤ}
    (hem : ∀ i, e i ∈ labeledHodgeTateSpace j ρ (m i))
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]}
    (hμ : ∀ i, e i ∈ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] V) (m i)) (r : ℤ) :
    labeledHodgeTateSpace j σ r ≤ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] W) r := by
  intro w hw
  rw [(Basis.ofVectorSpace ℂ_[p] _).mem_cocharacterWeightSpace_iff_matrixCoefficient]
  intro k
  rw [← Basis.coord_apply]
  set f := (Basis.ofVectorSpace ℂ_[p] (ℂ_[p] ⊗[R] W)).coord k
  -- Write the matrix coefficient `c` of `f` and `w` as a quotient `F / D` of polynomials in the
  -- entries of the coefficient matrix of `e`. Then `c * D = F` is a polynomial relation between
  -- matrix coefficients.
  obtain ⟨F, D, hD, hFD⟩ := e.exists_isUnit_mul_aeval_coefficientMatrix_eq he
    (matrixCoefficient (C := ℂ_[p] ⊗[R] H) f w)
  have h := aeval_eq_zero_of_hasHodgeTateExpansion hj (τ := Option (Fin n × Fin n))
    (m := fun t ↦ t.elim r fun q ↦ m q.2)
    (u := fun t g ↦ t.elim (f ((σ g).baseChange ℂ_[p] w))
      fun q ↦ e.coord q.1 ((ρ g).baseChange ℂ_[p] (e q.2)))
    (z := fun t ↦ t.elim (f w) fun q ↦ e.coord q.1 (e q.2))
    (by
      rintro (_ | q)
      · exact hasHodgeTateExpansion_of_mem_labeledHodgeTateSpace hw f
      · exact hasHodgeTateExpansion_of_mem_labeledHodgeTateSpace (hem q.2) (e.coord q.1))
    (F := MvPolynomial.X none * MvPolynomial.rename some D - MvPolynomial.rename some F) ?_
  · rw [map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      MvPolynomial.aeval_rename, sub_eq_zero] at h
    have hμFD := congrArg μ hFD
    rw [map_mul] at hμFD
    refine (hD.map μ).mul_right_cancel (hμFD.trans ?_)
    rw [e.map_aeval_coefficientMatrix hμ, e.map_aeval_coefficientMatrix hμ,
      LaurentPolynomial.smul_eq_C_mul]
    simpa only [Function.comp_def, Option.elim, C_coord_mul_T_eq_diagonal] using h.symm
  · filter_upwards [hρσ] with g ⟨x, hx, hx'⟩
    -- Evaluate the relation `hFD` at the point `x`, viewed in `G(ℂ_p)`.
    have hXF := congrArg (AlgHom.liftEquiv R ℂ_[p] H ℂ_[p]
      (AlgHom.mapValue (Algebra.ofId R ℂ_[p]) x).ofConv) hFD
    rw [map_mul, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at hXF
    rw [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename, MvPolynomial.eval_rename,
      sub_eq_zero]
    simpa only [Function.comp_def, Option.elim, hx, hx', coefficientMatrix_apply,
      liftEquiv_matrixCoefficient, endOfPoint_mapValue_algebraOfId,
      MvPolynomial.aeval_eq_eval] using hXF

/-- **The Hodge–Tate cocharacter grades every representation.** Let `μ` be the Hodge–Tate
cocharacter of `ρ` on a faithful representation `V` of `G`. Let `W` be any representation of `G`, on
which `Γ` acts by `σ`, through the same points of `G` as on `V` near `1`. Then `μ` acts with weight
`m` on the labelled Hodge–Tate space of weight `m` of `σ`. -/
theorem IsHodgeTateCocharacter.labeledHodgeTateSpace_le {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b)) (hj : Set.range j ∈ 𝓝 1)
    (hρσ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x ∧ σ g = basePointsRepresentation W x)
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ) (m : ℤ) :
    labeledHodgeTateSpace j σ m ≤ μ.cocharacterWeightSpace (ℂ_[p] ⊗[R] W) m := by
  obtain ⟨e, w, he, hew⟩ :=
    exists_basis_mem_labeledHodgeTateSpace ρ hb hμ.iSup_labeledHodgeTateSpace_eq_top
  exact labeledHodgeTateSpace_le_cocharacterWeightSpace hj hρσ he hew
    (fun i ↦ (isHodgeTateCocharacter_iff.mp hμ _).ge (hew i)) m

/-- **The Hodge–Tate cocharacter does not depend on the representation.** Let `μ` be the Hodge–Tate
cocharacter of `ρ` on a faithful representation `V` of `G`. Let `W` be any representation of `G`, on
which `Γ` acts by `σ`, through the same points of `G` as on `V` near `1`. If the labelled Hodge–Tate
spaces of `σ` span, then `μ` is also the Hodge–Tate cocharacter of `σ`. -/
theorem IsHodgeTateCocharacter.of_iSup_eq_top {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b)) (hj : Set.range j ∈ 𝓝 1)
    (hρσ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x ∧ σ g = basePointsRepresentation W x)
    {μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹]} (hμ : IsHodgeTateCocharacter j ρ μ)
    (hσ : ⨆ m, labeledHodgeTateSpace j σ m = ⊤) : IsHodgeTateCocharacter j σ μ :=
  isHodgeTateCocharacter_of_labeledHodgeTateSpace_le hσ
    (hμ.labeledHodgeTateSpace_le hb hj hρσ)

/-- **Existence and uniqueness of the Hodge–Tate cocharacter.** Let `V` be a faithful representation
of an affine group `G` over `R`: the map `O(GLₙ) → H` given by a basis of `V` is surjective. Let `ρ`
be a representation of `Γ` on `V` such that `ρ g` is the action of a point of `G(R)` for `g` near
`1`, and suppose that the image of `j : Γ → Gal(PadicAlgCl p / ℚ_p)` is a neighbourhood of `1`. Then
there is a unique Hodge–Tate cocharacter of `ρ`, defined over `ℂ_p` and with values in `G`, if and
only if the labelled Hodge–Tate spaces of `ρ` span `ℂ_p ⊗[R] V`. -/
theorem existsUnique_isHodgeTateCocharacter_iff {b : Basis (Fin n) R V}
    (hb : Function.Surjective (coordinateBialgHom (H := H) b)) (hj : Set.range j ∈ 𝓝 1)
    (hρ : ∀ᶠ g in comap j (𝓝 1), ∃ x : WithConv (H →ₐ[R] R),
      ρ g = basePointsRepresentation V x) :
    (∃! μ : ℂ_[p] ⊗[R] H →ₐc[ℂ_[p]] ℂ_[p][T;T⁻¹], IsHodgeTateCocharacter j ρ μ) ↔
      ⨆ m, labeledHodgeTateSpace j ρ m = ⊤ := by
  refine ⟨fun ⟨μ, hμ, _⟩ ↦ hμ.iSup_labeledHodgeTateSpace_eq_top, fun hspan ↦ ?_⟩
  obtain ⟨e, m, he, hem⟩ := exists_basis_mem_labeledHodgeTateSpace ρ hb hspan
  obtain ⟨μ, hμ⟩ := exists_forall_mem_cocharacterWeightSpace hj hρ he hem
  have hHT : IsHodgeTateCocharacter j ρ μ :=
    isHodgeTateCocharacter_of_labeledHodgeTateSpace_le hspan
      (labeledHodgeTateSpace_le_cocharacterWeightSpace hj
        (hρ.mono fun _ ⟨x, hx⟩ ↦ ⟨x, hx, hx⟩) he hem hμ)
  exact ⟨μ, hHT, fun _ hμ' ↦ hμ'.eq hb hHT⟩

end AffineGroup

end PadicComplex
