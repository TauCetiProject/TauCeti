/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Polynomial.Linearization
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.Ideal.Split
import TauCeti.Algebra.Group.Prod
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# The group `NK₁` of a ring

For a ring `A`, not necessarily commutative, `NK₁(A)` is the kernel of the homomorphism
`K₁(A[X]) → K₁(A)` induced by `X ↦ 0`. The inclusion of constants splits this homomorphism, so
`K₁(A[X]) ≅ NK₁(A) × K₁(A)`, and `NK₁(A)` measures the failure of `K₁` to be homotopy invariant
at `A`.

A nilpotent matrix `ν` over `A` has a symbol `[1 - νX] ∈ NK₁(A)`, and by Higman's linearization
every class of `NK₁(A)` is the symbol of a single nilpotent matrix. Homomorphisms out of `NK₁(A)`
are therefore determined by their values on these symbols. Like `K₁(A)`, the group `NK₁(A)` is
written multiplicatively.

## Main definitions

* `TauCeti.algebraicNK1`: the group `NK₁(A)`, a subgroup of `K₁(A[X])`.
* `TauCeti.algebraicNK1.idealAlgebraicK1Equiv`: the isomorphism of `NK₁(A)` with the relative group
  `K₁(A[X], I)` of the ideal `I` of polynomials with vanishing constant coefficient.
* `TauCeti.algebraicNK1.splitting`: the isomorphism `K₁(A[X]) ≃* NK₁(A) × K₁(A)`.
* `TauCeti.algebraicNK1.map`: the homomorphism `NK₁(A) →* NK₁(B)` induced by a ring homomorphism.
* `TauCeti.algebraicNK1.ofNilpotent`: the symbol `[1 - νX]` of a nilpotent matrix `ν`.

## Main results

* `TauCeti.algebraicNK1.exists_ofNilpotent_eq`: every class of `NK₁(A)` is a symbol `[1 - νX]`.
* `TauCeti.algebraicNK1.hom_ext`, `TauCeti.algebraicNK1.addMonoidHom_ext`,
  `TauCeti.algebraicNK1.addMonoidEnd_ext`: homomorphisms out of `NK₁(A)`, written multiplicatively
  or additively, and endomorphisms of the additive group, which agree on symbols are equal.
* `TauCeti.algebraicNK1.ofNilpotent_submatrix`,
  `TauCeti.algebraicNK1.ofNilpotent_fromBlocks_zero₂₁`: the symbol is invariant under relabelling,
  and the symbol of a block upper triangular matrix is the product of those of its diagonal
  blocks.
* `TauCeti.algebraicNK1.map_ofNilpotent`: the symbol is natural.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, §3.
-/

public section

noncomputable section

open Matrix Polynomial

namespace TauCeti

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

variable (A) in
/-- The group **`NK₁(A)`**: the kernel of the homomorphism `K₁(A[X]) → K₁(A)` induced by
`X ↦ 0`. -/
def algebraicNK1 : Subgroup (AlgebraicK1 A[X]) :=
  (AlgebraicK1.map (constantCoeff (R := A))).ker

/-- A class of `K₁(A[X])` lies in `NK₁(A)` exactly when it becomes trivial at `X = 0`. -/
@[simp]
theorem mem_algebraicNK1_iff {x : AlgebraicK1 A[X]} :
    x ∈ algebraicNK1 A ↔ AlgebraicK1.map (constantCoeff (R := A)) x = 1 :=
  MonoidHom.mem_ker

/-- An invertible polynomial matrix which is the identity at `X = 0` has class in `NK₁(A)`. -/
theorem AlgebraicK1.mkOfFintype_mem_algebraicNK1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : GL ι A[X]} (hu : (u : Matrix ι ι A[X]).map constantCoeff = 1) :
    AlgebraicK1.mkOfFintype A[X] ι u ∈ algebraicNK1 A := by
  rw [mem_algebraicNK1_iff, AlgebraicK1.map_mkOfFintype]
  convert map_one (AlgebraicK1.mkOfFintype A ι)
  exact Units.ext (by simpa using hu)

namespace algebraicNK1

/-! ### Comparison with relative `K₁`, and the splitting of `K₁(A[X])` -/

variable (A) in
/-- `NK₁(A)` is the relative group `K₁(A[X], I)` of the ideal `I` of polynomials with vanishing
constant coefficient. The isomorphism is the forgetful map `K₁(A[X], I) → K₁(A[X])`. -/
def idealAlgebraicK1Equiv :
    idealAlgebraicK1 (TwoSidedIdeal.ker (constantCoeff (R := A))) ≃* algebraicNK1 A :=
  idealAlgebraicK1.equivKer (s := Polynomial.C) (RingHom.ext fun _ ↦ by simp)

/-- The isomorphism from relative `K₁` to `NK₁(A)` is the forgetful map. -/
@[simp]
theorem coe_idealAlgebraicK1Equiv_apply
    (x : idealAlgebraicK1 (TwoSidedIdeal.ker (constantCoeff (R := A)))) :
    (idealAlgebraicK1Equiv A x : AlgebraicK1 A[X]) = idealAlgebraicK1.toAlgebraicK1 _ x :=
  idealAlgebraicK1.coe_equivKer_apply _ x

/-- The forgetful map recovers a class of `NK₁(A)` from the corresponding class of relative
`K₁`. -/
@[simp]
theorem toAlgebraicK1_idealAlgebraicK1Equiv_symm_apply (x : algebraicNK1 A) :
    idealAlgebraicK1.toAlgebraicK1 _ ((idealAlgebraicK1Equiv A).symm x) = x := by
  rw [← coe_idealAlgebraicK1Equiv_apply, MulEquiv.apply_symm_apply]

variable (A) in
/-- The **splitting** `K₁(A[X]) ≃* NK₁(A) × K₁(A)` of the evaluation at `X = 0` by the inclusion
of constants: a class `x` has components `x · [C x(0)]⁻¹` and `x(0)`. -/
def splitting : AlgebraicK1 A[X] ≃* algebraicNK1 A × AlgebraicK1 A :=
  (AlgebraicK1.equivProdIdealAlgebraicK1 (s := Polynomial.C) (RingHom.ext fun _ ↦ by simp)).trans <|
    MulEquiv.prodComm.trans <| .prodCongr (idealAlgebraicK1Equiv A) (.refl _)

/-- The second component of the splitting of `K₁(A[X])` is evaluation at `X = 0`. -/
@[simp]
theorem splitting_apply_snd (x : AlgebraicK1 A[X]) :
    (splitting A x).2 = AlgebraicK1.map (constantCoeff (R := A)) x := by
  simp [splitting]

/-- The first component of the splitting of `K₁(A[X])` is `x · [C x(0)]⁻¹`. -/
@[simp]
theorem coe_splitting_apply_fst (x : AlgebraicK1 A[X]) :
    ((splitting A x).1 : AlgebraicK1 A[X]) =
      x * (AlgebraicK1.map ((Polynomial.C (R := A)).comp constantCoeff) x)⁻¹ := by
  simp [splitting]

/-- The inverse of the splitting of `K₁(A[X])` multiplies a class of `NK₁(A)` with a constant
class. -/
@[simp]
theorem splitting_symm_apply (p : algebraicNK1 A × AlgebraicK1 A) :
    (splitting A).symm p = p.1 * AlgebraicK1.map (Polynomial.C (R := A)) p.2 := by
  simp [splitting, mul_comm]

/-! ### Functoriality -/

/-- The homomorphism `NK₁(A) →* NK₁(B)` induced by a ring homomorphism. -/
def map (f : A →+* B) : algebraicNK1 A →* algebraicNK1 B :=
  ((AlgebraicK1.map (mapRingHom f)).comp (algebraicNK1 A).subtype).codRestrict _ fun x ↦ by
    have h : constantCoeff.comp (mapRingHom f) = f.comp (constantCoeff (R := A)) :=
      RingHom.ext fun p ↦ by simp
    rw [mem_algebraicNK1_iff, MonoidHom.comp_apply, AlgebraicK1.map_map, h, ← AlgebraicK1.map_map,
      Subgroup.coe_subtype, mem_algebraicNK1_iff.1 x.property, map_one]

/-- The homomorphism of `NK₁` induced by `f` is the restriction of the homomorphism of `K₁` of
polynomial rings induced by `f`. -/
@[simp]
theorem coe_map_apply (f : A →+* B) (x : algebraicNK1 A) :
    (map f x : AlgebraicK1 B[X]) = AlgebraicK1.map (mapRingHom f) x :=
  (rfl)

/-- The identity induces the identity of `NK₁`. -/
@[simp]
theorem map_id : map (RingHom.id A) = MonoidHom.id (algebraicNK1 A) := by
  ext x
  simp

/-- `NK₁` is functorial. -/
theorem map_comp (f : A →+* B) (g : B →+* C) : map (g.comp f) = (map g).comp (map f) := by
  ext x
  simp [mapRingHom_comp]

/-- Applying two ring homomorphisms in turn on `NK₁` is applying their composite. -/
@[simp]
theorem map_map (f : A →+* B) (g : B →+* C) (x : algebraicNK1 A) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, MonoidHom.comp_apply]

/-! ### The symbols `[1 - νX]` -/

section Symbol

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The **symbol** `[1 - νX] ∈ NK₁(A)` of a nilpotent matrix `ν` over `A`. -/
def ofNilpotent (ν : Matrix ι ι A) (hν : IsNilpotent ν) : algebraicNK1 A :=
  ⟨AlgebraicK1.mkOfFintype A[X] ι (Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν).unit,
    AlgebraicK1.mkOfFintype_mem_algebraicNK1 <| by
      ext i j
      obtain rfl | hij := eq_or_ne i j <;> simp [*]⟩

/-- The symbol of `ν` is the class of any invertible matrix equal to `1 - νX`. -/
theorem coe_ofNilpotent {ν : Matrix ι ι A} (hν : IsNilpotent ν) {u : GL ι A[X]}
    (hu : (u : Matrix ι ι A[X]) = 1 - ν.map (monomial 1)) :
    (ofNilpotent ν hν : AlgebraicK1 A[X]) = AlgebraicK1.mkOfFintype A[X] ι u := by
  obtain rfl : (Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν).unit = u := Units.ext hu.symm
  rfl

/-- The symbol of the zero matrix is trivial. -/
@[simp]
theorem ofNilpotent_zero (h : IsNilpotent (0 : Matrix ι ι A)) : ofNilpotent 0 h = 1 :=
  Subtype.ext <| by rw [coe_ofNilpotent (u := 1) h (by simp), map_one, OneMemClass.coe_one]

/-- The symbol of `ν` does not change when its indices are relabelled. -/
theorem ofNilpotent_submatrix (e : κ ≃ ι) {ν : Matrix ι ι A} (hν : IsNilpotent ν)
    (h : IsNilpotent (ν.submatrix e e)) : ofNilpotent (ν.submatrix e e) h = ofNilpotent ν hν := by
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν
  ext
  rw [coe_ofNilpotent hν hu, ← AlgebraicK1.mkOfFintype_reindexGL e.symm]
  refine coe_ofNilpotent h ?_
  simp [hu, Matrix.submatrix_sub, Matrix.submatrix_map]

/-- The symbol of a block upper triangular matrix is the product of the symbols of its diagonal
blocks. The block matrix is nilpotent when its diagonal blocks are, by
`Matrix.fromBlocks_zero₂₁_pow_add_eq_zero`. -/
theorem ofNilpotent_fromBlocks_zero₂₁ {ν : Matrix ι ι A} (Y : Matrix ι κ A) {μ : Matrix κ κ A}
    (hν : IsNilpotent ν) (hμ : IsNilpotent μ) (h : IsNilpotent (fromBlocks ν Y 0 μ)) :
    ofNilpotent (fromBlocks ν Y 0 μ) h = ofNilpotent ν hν * ofNilpotent μ hμ := by
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν
  obtain ⟨v, hv⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hμ
  obtain ⟨w, hw⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 h
  ext
  rw [Subgroup.coe_mul, coe_ofNilpotent h hw, coe_ofNilpotent hν hu, coe_ofNilpotent hμ hv]
  refine AlgebraicK1.mkOfFintype_eq_mul_of_coe_eq_fromBlocks_zero₂₁ (X := -Y.map (monomial 1)) ?_
  rw [hw, hu, hv, fromBlocks_map, ← fromBlocks_one]
  ext (i | i) (j | j) : 1 <;> simp [Matrix.one_apply]

/-- The homomorphism of `NK₁` induced by `f` sends the symbol of `ν` to the symbol of `f(ν)`. -/
@[simp]
theorem map_ofNilpotent (f : A →+* B) {ν : Matrix ι ι A} (hν : IsNilpotent ν) :
    map f (ofNilpotent ν hν) = ofNilpotent (ν.map f) (by simpa using hν.map f.mapMatrix) := by
  obtain ⟨u, hu⟩ := Matrix.isUnit_one_sub_map_monomial_one_iff.2 hν
  ext
  rw [coe_map_apply, coe_ofNilpotent hν hu, AlgebraicK1.map_mkOfFintype]
  refine (coe_ofNilpotent _ ?_).symm
  ext i j : 1
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

/-- **Higman's linearization of `NK₁`**: every class of `NK₁(A)` is the symbol `[1 - νX]` of a
single nilpotent matrix `ν` over `A`. -/
theorem exists_ofNilpotent_eq (x : algebraicNK1 A) :
    ∃ (n : ℕ) (ν : Matrix (Fin n) (Fin n) A) (hν : IsNilpotent ν), ofNilpotent ν hν = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨m, g, rfl⟩ := AlgebraicK1.exists_mk x
  obtain ⟨n, P, U, hU, hP, h⟩ := AlgebraicK1.exists_natDegree_le_one_and_mk_eq_mkOfFintype
    (RingHom.id A[X]) (g : Matrix (Fin m) (Fin m) A[X]) g (by ext; simp)
  rw [AlgebraicK1.mkOfFintype_fin] at h
  obtain rfl : (U : Matrix (Fin n) (Fin n) A[X]) = P := by simpa [Matrix.map_id] using hU
  -- `U = γ + δX` with `γ = U(0)` invertible, and `γ⁻¹ U = 1 - νX` for `ν = -γ⁻¹ δ`.
  let γ : GL (Fin n) A := Units.map (constantCoeff (R := A)).mapMatrix.toMonoidHom U
  let c : GL (Fin n) A[X] := Units.map (Polynomial.C (R := A)).mapMatrix.toMonoidHom γ
  let δ : Matrix (Fin n) (Fin n) A := (U : Matrix (Fin n) (Fin n) A[X]).map fun p ↦ p.coeff 1
  let ν : Matrix (Fin n) (Fin n) A := -((γ⁻¹ : GL (Fin n) A) * δ)
  have hc : AlgebraicK1.mk A[X] n c = 1 := by
    rw [← AlgebraicK1.map_mk, ← AlgebraicK1.map_mk, h, mem_algebraicNK1_iff.1 hx, map_one]
  have hν : ((c⁻¹ * U : GL (Fin n) A[X]) : Matrix (Fin n) (Fin n) A[X]) =
      1 - ν.map (monomial 1) := by
    have hU' : (U : Matrix (Fin n) (Fin n) A[X]) =
        c * (1 - ν.map (monomial 1)) := by
      have hν' : (γ : Matrix (Fin n) (Fin n) A) * ν = -δ := by
        simp [ν]
      have hcγ : (c : Matrix (Fin n) (Fin n) A[X]) =
          (γ : Matrix (Fin n) (Fin n) A).map (monomial 0) := by
        ext i j : 1
        simp [c]
      rw [mul_sub, mul_one, hcγ, Matrix.map_monomial_mul_map_monomial, hν', zero_add]
      ext i j : 1
      -- A polynomial of degree at most one is `p₀ + p₁ X`.
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (hP i j), C_mul_X_eq_monomial, add_comm]
      simp [γ, δ]
    rw [Units.val_mul, hU', ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨n, ν, Matrix.isUnit_one_sub_map_monomial_one_iff.1 (hν ▸ Units.isUnit _),
    Subtype.ext ?_⟩
  rw [coe_ofNilpotent _ hν, AlgebraicK1.mkOfFintype_fin, map_mul, map_inv, hc, inv_one, one_mul, h]

/-- Homomorphisms out of `NK₁(A)` are determined by their values on the symbols `[1 - νX]`. -/
@[ext high]
theorem hom_ext {G : Type*} [MulOneClass G] {f g : algebraicNK1 A →* G}
    (h : ∀ (n : ℕ) (ν : Matrix (Fin n) (Fin n) A) (hν : IsNilpotent ν),
      f (ofNilpotent ν hν) = g (ofNilpotent ν hν)) : f = g := by
  ext x
  obtain ⟨n, ν, hν, rfl⟩ := exists_ofNilpotent_eq x
  exact h n ν hν

/-- Additive homomorphisms out of the additive group `NK₁(A)` are determined by their values on the
symbols `[1 - νX]`. -/
@[ext high]
theorem addMonoidHom_ext {G : Type*} [AddZeroClass G] {f g : Additive (algebraicNK1 A) →+ G}
    (h : ∀ (n : ℕ) (ν : Matrix (Fin n) (Fin n) A) (hν : IsNilpotent ν),
      f (.ofMul (ofNilpotent ν hν)) = g (.ofMul (ofNilpotent ν hν))) : f = g :=
  AddMonoidHom.toMultiplicativeRight.injective (hom_ext fun n ν hν ↦ by simp [h])

/-- Endomorphisms of the additive group `NK₁(A)` are determined by their values on the symbols
`[1 - νX]`. -/
@[ext high]
theorem addMonoidEnd_ext {f g : AddMonoid.End (Additive (algebraicNK1 A))}
    (h : ∀ (n : ℕ) (ν : Matrix (Fin n) (Fin n) A) (hν : IsNilpotent ν),
      f (.ofMul (ofNilpotent ν hν)) = g (.ofMul (ofNilpotent ν hν))) : f = g :=
  -- `AddMonoid.End M` is by definition the type `M →+ M`.
  addMonoidHom_ext h

end Symbol

end algebraicNK1

end TauCeti
