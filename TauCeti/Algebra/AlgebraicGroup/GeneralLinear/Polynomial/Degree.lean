/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Polynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Differential
public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.ScalarGrading
import TauCeti.Data.Nat.Cast.Basic

/-!
# The degree of a polynomial representation of `GLₙ` and the scalar torus

A rational representation `M` of `GLₙ` is polynomial when its coaction extends to the coordinate
bialgebra `R[Xᵢⱼ]` of the monoid of matrices. The extended comodule is the direct sum of its
homogeneous components `M_d`, the vectors whose coefficients are homogeneous coordinates of
degree `d` (`TauCeti.MatrixMonoid.homogeneousSubcomodule`). This file identifies that grading
with the action of the scalar matrices `t ↦ t • 1` of `GLₙ`, the cocharacter
`TauCeti.GeneralLinear.weightCocharacter` with all weights `1`:

* the component `M_d` is the weight space of the character `t ↦ tᵈ` of the scalar torus;
* the scalar torus has no weight `t ↦ tᶻ` with `z < 0` on a polynomial representation.

Here `BialgHom.cocharacterWeightSpace` denotes the space on which the cocharacter acts by
the given integer power of the parameter.

Both statements hold over every commutative ring and for every `n`. For `n = 0` the scalar
cocharacter is trivial, every vector has weight `0`, and accordingly `M_0 = M`
(`TauCeti.MatrixMonoid.homogeneousSubcomodule_zero_eq_top`).

Over a field this describes the representations with coefficients in one homogeneous coalgebra
`A(n, d)` (`TauCeti.MatrixMonoid.homogeneousSubcoalgebra`), Green's homogeneous polynomial
representations of degree `d`: a rational representation of `GLₙ` is a comodule over `A(n, d)`
exactly when it is polynomial and the scalar torus acts on it through `t ↦ tᵈ`. The polynomial
condition cannot be dropped: for `n = 2`, the tensor product of the inverse determinant with the
symmetric square of the standard representation has scalar weight `0`, but it is not trivial, so
it is not a comodule over `A(2, 0) = k`. The zero module is a comodule over `A(n, d)` for every
`d`, while a nonzero vector has at most one degree
(`TauCeti.MatrixMonoid.eq_of_mem_homogeneousSubcomodule`).

Restricted to polynomial coordinates, the scalar cocharacter of `GLₙ` is the scalar map
`Xᵢⱼ ↦ δᵢⱼ t` of the matrix monoid followed by the inclusion `R[t] ⊆ R[t, t⁻¹]`.
Weight spaces for the latter are those for `R[t]` pushed forward
along `ℕ → ℤ` (`TauCeti.DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp`).

## Main declarations

* `TauCeti.GeneralLinear.weightCocharacter_one_comp_polynomialCoordinateBialgHom`: on polynomial
  coordinates the scalar cocharacter of `GLₙ` is the scalar map of the matrix monoid.
* `TauCeti.GeneralLinear.cocharacterWeightSpace_weightCocharacter_one_natCast`: the weight space
  of `t ↦ tᵈ` for the scalar torus is the homogeneous component of degree `d`.
* `TauCeti.GeneralLinear.cocharacterWeightSpace_weightCocharacter_one_eq_bot_of_neg`: the scalar
  torus has no negative weight on a polynomial representation.
* `mem_cocharacterWeightSpace_weightCocharacter_one_natCast_of_coact_mem_range`
  gives the scalar weight of any vector with homogeneous coefficients.
* `TauCeti.GeneralLinear.mem_cocharacterWeightSpace_weightCocharacter_one_natCast_iff`: a vector of
  a polynomial representation has weight `t ↦ tᵈ` exactly when its coefficients are
  homogeneous coordinates of degree `d`.
* `TauCeti.GeneralLinear.existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff`: over a field, a
  rational representation is a comodule over `A(n, d)` exactly when it is polynomial and the
  scalar torus acts through `t ↦ tᵈ`.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, Lecture Notes in Math. 830, Chapter 2.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

/-- **The scalar matrices of `GLₙ` are the invertible scalar matrices.** Restricted to polynomial
coordinates, the cocharacter `t ↦ t • 1` of `GLₙ` is the coordinate map `Xᵢⱼ ↦ δᵢⱼ t` of the
scalar matrices in the matrix monoid, followed by the inclusion `R[t] ⊆ R[t, t⁻¹]` of the monoid
algebra of `ℕ` into the Laurent polynomials. -/
theorem weightCocharacter_one_comp_polynomialCoordinateBialgHom :
    (weightCocharacter (R := R) (N := n) fun _ ↦ 1).comp (polynomialCoordinateBialgHom R n) =
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).symm.toBialgHom.comp
        (MonoidAlgebra.mapDomainBialgHom R
          (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ)))).comp
        (MatrixMonoid.scalarBialgHom R (Fin n)) := by
  apply BialgHom.coe_toAlgHom_injective
  apply MatrixMonoid.coordinateBialgebra_algHom_ext
  intro i j
  by_cases h : i = j <;>
    simp [polynomialCoordinateBialgHom_apply, h,
      AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single]

section Comodule

variable (M : Type*) [AddCommMonoid M] [Module R M] [Comodule R (coordinateHopfAlgebra R n) M]
  (σ : Comodule R (MatrixMonoid.coordinateBialgebra R (Fin n)) M)
  (hσ : (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap.lTensor M ∘ₗ σ.coact =
    Comodule.coact (R := R) (C := coordinateHopfAlgebra R n))

include hσ in
/-- The weight spaces of the scalar torus of `GLₙ` on a polynomial representation are those of
the scalar matrices of the matrix monoid, with the characters pushed forward along `ℕ → ℤ`. -/
private theorem cocharacterWeightSpace_weightCocharacter_one (z : ℤ) :
    (weightCocharacter (R := R) (N := n) fun _ ↦ 1).cocharacterWeightSpace M z =
      (letI := σ
       DiagonalizableGroup.weightSpace M
        ((MonoidAlgebra.mapDomainBialgHom R
            (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))).toCoalgHom.comp
          (MatrixMonoid.scalarBialgHom R (Fin n)).toCoalgHom) (.ofAdd z)) := by
  have hcomp : ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp
        (weightCocharacter (R := R) (N := n) fun _ ↦ 1)).toCoalgHom.toLinearMap ∘ₗ
        (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap =
      ((MonoidAlgebra.mapDomainBialgHom R
          (AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ))).toCoalgHom.comp
        (MatrixMonoid.scalarBialgHom R (Fin n)).toCoalgHom).toLinearMap := by
    ext c
    simp [← BialgHom.comp_apply (weightCocharacter (R := R) (N := n) fun _ ↦ 1)
      (polynomialCoordinateBialgHom R n), weightCocharacter_one_comp_polynomialCoordinateBialgHom]
  rw [BialgHom.cocharacterWeightSpace_def]
  ext m
  rw [DiagonalizableGroup.mem_weightSpace, DiagonalizableGroup.mem_weightSpace, ← hσ,
    LinearMap.comp_apply, LinearMap.lTensor_def, TensorProduct.map_map, LinearMap.id_comp, hcomp]

include hσ in
/-- **The degree of a polynomial representation of `GLₙ` is the weight of the scalar torus.** If
the coaction of a rational representation `M` of `GLₙ` extends to the matrix monoid, then the
weight space of the character `t ↦ tᵈ` for the scalar matrices `t ↦ t • 1` is the submodule of
vectors of degree `d` of the extended comodule. -/
theorem cocharacterWeightSpace_weightCocharacter_one_natCast (d : ℕ) :
    (weightCocharacter (R := R) (N := n) fun _ ↦ 1).cocharacterWeightSpace M d =
      (letI := σ; (MatrixMonoid.homogeneousSubcomodule R (Fin n) M d).toSubmodule) := by
  have hd : (.ofAdd (d : ℤ) : Multiplicative ℤ) =
      AddMonoidHom.toMultiplicative (Nat.castAddMonoidHom ℤ) (.ofAdd d) := by simp
  rw [cocharacterWeightSpace_weightCocharacter_one R n M σ hσ, hd,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective _ _
      (Nat.castAddMonoidHom_toMultiplicative_injective ℤ),
    MatrixMonoid.toSubmodule_homogeneousSubcomodule]

include hσ in
/-- **The scalar torus has no negative weight on a polynomial representation of `GLₙ`.** If the
coaction of a rational representation `M` of `GLₙ` extends to the matrix monoid, then no nonzero
vector has weight `t ↦ tᶻ` with `z < 0` for the scalar matrices `t ↦ t • 1`. -/
theorem cocharacterWeightSpace_weightCocharacter_one_eq_bot_of_neg {z : ℤ} (hz : z < 0) :
    (weightCocharacter (R := R) (N := n) fun _ ↦ 1).cocharacterWeightSpace M z = ⊥ := by
  rw [cocharacterWeightSpace_weightCocharacter_one R n M σ hσ,
    DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp, iSup₂_eq_bot]
  intro x hx
  have hx' : (x.toAdd : ℤ) = z := by
    simpa [Set.mem_preimage, Multiplicative.ext_iff] using hx
  omega

/-- **Homogeneous coefficients imply scalar weight.** If the coaction of a single vector
of a rational representation of `GLₙ` lands in the image of `M ⊗ A(n, d)`, that vector has
scalar weight `d`. Neither polynomiality of the representation nor flatness of `M` is needed. -/
theorem mem_cocharacterWeightSpace_weightCocharacter_one_natCast_of_coact_mem_range
    {d : ℕ} {m : M} (h : Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) m ∈
      LinearMap.range (((polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ
        (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype).lTensor M)) :
    m ∈ (weightCocharacter (R := R) (N := n) fun _ ↦ 1).cocharacterWeightSpace M d := by
  obtain ⟨y, hy⟩ := h
  -- The scalar matrices send a homogeneous coordinate `c` to `ε(c) tᵈ`.
  -- Applying the counit to the image of `y` recovers `m`.
  have hm : TensorProduct.rid R M ((Coalgebra.counit ∘ₗ
      (polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ
        (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype).lTensor M y) =
      m := by
    rw [LinearMap.lTensor_comp_apply, hy, Comodule.rid_lTensor_counit_coact]
  rw [BialgHom.mem_cocharacterWeightSpace, ← hy, ← hm]
  clear hy hm
  induction y using TensorProduct.inductionOn with
  | tmul v c =>
    simp [← BialgHom.comp_apply (weightCocharacter (R := R) (N := n) fun _ ↦ 1)
      (polynomialCoordinateBialgHom R n), weightCocharacter_one_comp_polynomialCoordinateBialgHom,
      AddMonoidAlgebra.toMultiplicativeBialgEquiv_symm_single,
      MatrixMonoid.scalarBialgHom_apply_of_mem_homogeneousSubcoalgebra c.property,
      ← LaurentPolynomial.smul_eq_C_mul, TensorProduct.smul_tmul]
  | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]

include hσ in
/-- **A vector of a polynomial representation of `GLₙ` has weight `t ↦ tᵈ` for the scalar torus
exactly when its coefficients are homogeneous coordinates of degree `d`.** Here the coaction of
the rational representation `M` extends to the matrix monoid, and the coaction of the vector is
required to lie in the image of `M ⊗ A(n, d)`, for the module `A(n, d)` of homogeneous
coordinates of degree `d` on matrices, mapped into the coordinate algebra of `GLₙ`. The module
`M` need not be flat. -/
theorem mem_cocharacterWeightSpace_weightCocharacter_one_natCast_iff {d : ℕ} {m : M} :
    m ∈ (weightCocharacter (R := R) (N := n) fun _ ↦ 1).cocharacterWeightSpace M d ↔
      Comodule.coact (R := R) (C := coordinateHopfAlgebra R n) m ∈
        LinearMap.range (((polynomialCoordinateBialgHom R n).toCoalgHom.toLinearMap ∘ₗ
          (MatrixMonoid.homogeneousSubcoalgebra R (Fin n) d).toSubmodule.subtype).lTensor M) := by
  constructor
  · intro hm
    rw [cocharacterWeightSpace_weightCocharacter_one_natCast R n M σ hσ,
      Subcomodule.mem_toSubmodule, MatrixMonoid.mem_homogeneousSubcomodule] at hm
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, by rw [LinearMap.lTensor_comp_apply, hy, ← hσ, LinearMap.comp_apply]⟩
  · exact mem_cocharacterWeightSpace_weightCocharacter_one_natCast_of_coact_mem_range R n M

end Comodule

section Field

variable (k : Type u) [Field k]
variable (M : Type*) [AddCommGroup M] [Module k M] [Comodule k (coordinateHopfAlgebra k n) M]

/-- **Over a field, the comodules over the homogeneous coordinates `A(n, d)` are the polynomial
representations of `GLₙ` on which the scalar torus acts through `t ↦ tᵈ`.** The coaction of a
rational representation of `GLₙ` descends, uniquely, to the coalgebra of homogeneous coordinates
of degree `d` on matrices exactly when it takes values in polynomial coordinates and every vector
has weight `t ↦ tᵈ` for the scalar matrices `t ↦ t • 1`. The module may be infinite-dimensional,
and `n = 0` is allowed. -/
theorem existsUnique_comoduleFactor_homogeneousSubcoalgebra_iff (d : ℕ) :
    (∃! τ : Comodule k (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule M,
      ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ∘ₗ
          (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule.subtype).lTensor M ∘ₗ
        τ.coact = Comodule.coact (R := k) (C := coordinateHopfAlgebra k n)) ↔
      (∀ m, Comodule.coact (R := k) (C := coordinateHopfAlgebra k n) m ∈
        LinearMap.range ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M)) ∧
      (weightCocharacter (R := k) (N := n) fun _ ↦ 1).cocharacterWeightSpace M d = ⊤ := by
  have hj := polynomialCoordinateBialgHom_injective k n
  -- The inclusion of the homogeneous coordinates in the coordinate algebra of `GLₙ` is an
  -- injective coalgebra map, through which a coaction descends exactly when it lands in its range.
  let ι := (polynomialCoordinateBialgHom k n).toCoalgHom.comp
    (MatrixMonoid.homogeneousSubcoalgebraInclusion k (Fin n) d)
  have hι : ι.toLinearMap = (polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap ∘ₗ
      (MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule.subtype :=
    LinearMap.ext fun x ↦ by simp [ι]
  have hιinj : Function.Injective ι := by
    rw [CoalgHom.coe_comp]
    exact hj.comp (MatrixMonoid.homogeneousSubcoalgebraInclusion_injective k (Fin n) d)
  rw [← hι, CoalgHom.existsUnique_comoduleFactor_iff ι hιinj, hι, Submodule.eq_top_iff']
  constructor
  · intro h
    have hpoly (m : M) : Comodule.coact (R := k) (C := coordinateHopfAlgebra k n) m ∈
        LinearMap.range ((polynomialCoordinateBialgHom k n).toCoalgHom.toLinearMap.lTensor M) := by
      obtain ⟨y, hy⟩ := h m
      exact ⟨(MatrixMonoid.homogeneousSubcoalgebra k (Fin n) d).toSubmodule.subtype.lTensor M y,
        by rw [← hy, LinearMap.lTensor_comp_apply]⟩
    exact ⟨hpoly, fun m ↦
      mem_cocharacterWeightSpace_weightCocharacter_one_natCast_of_coact_mem_range k n M (h m)⟩
  · rintro ⟨hpoly, h⟩ m
    obtain ⟨σ, hσ, -⟩ := (existsUnique_matrixMonoidComodule_iff k n M).mpr hpoly
    exact (mem_cocharacterWeightSpace_weightCocharacter_one_natCast_iff k n M σ hσ).mp (h m)

end Field

end TauCeti.GeneralLinear
