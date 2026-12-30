/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Product
public import TauCeti.Algebra.Coalgebra.Comodule.TwistedCharacter
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import TauCeti.LinearAlgebra.Charpoly.Dual
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.TensorProduct

/-!
# Characters, determinants and characteristic polynomials of comodules

Over a commutative bialgebra whose underlying semiring is a ring,
`TauCeti.Comodule.determinantGroupLike` gives the determinant character as a group-like
element. It is invariant under isomorphisms, commutes with corestriction, is multiplicative
on products and raises a weight to the rank on a group-like comodule. Its value also
agrees with the signed constant coefficient of the characteristic polynomial.

Let `M` be a comodule over `H`, finite free as a `k`-module; when `H` is a commutative Hopf
algebra, `M` is a finite-dimensional representation of the affine group scheme `G = Spec H`. Its
**character** `TauCeti.Comodule.character k H M ∈ H` is the regular function `g ↦ tr(g | M)`, and
its **characteristic polynomial** `TauCeti.Comodule.charpoly k H M ∈ H[X]` is the polynomial
`g ↦ det(X - g | M)` with coefficients in `H`. Both are defined through the universal point
`AlgHom.id k H`, whose action on `H ⊗[k] M` is the coaction read as an `H`-linear endomorphism;
in a basis, they are the trace and the characteristic polynomial of the coefficient matrix.
Evaluating them at any point `g : H →ₐ[k] A` gives the trace and characteristic polynomial of
the action of `g` on `A ⊗[k] M`.

The character is functorial in the coalgebra (`TauCeti.Comodule.character_corestrict`),
invariant under comodule isomorphism (`TauCeti.Comodule.character_eq_of_bijective`), additive on
products (`TauCeti.Comodule.character_prod`) and multiplicative on tensor products
(`TauCeti.Comodule.character_tensor`); a group-like comodule, in particular the trivial one, has a
multiple of its group-like element as character. The characteristic polynomial is monic of degree
the rank, multiplicative on products, functorial and isomorphism invariant, and determines the
character.

Over a Hopf algebra, conjugating the point conjugates its action
(`TauCeti.Comodule.endOfPoint_mul_mul_inv`), so the trace and the characteristic polynomial of a
point action are unchanged (`TauCeti.Comodule.trace_endOfPoint_mul_mul_inv`,
`TauCeti.Comodule.charpoly_endOfPoint_mul_mul_inv`). This is what makes the character and the
coefficients of the characteristic polynomial regular class functions, in
`TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Character`.

## Main declarations

* `TauCeti.Comodule.character`: the character of a comodule, an element of `H`.
* `TauCeti.Comodule.apply_character`: its value at a point is the trace of the point action.
* `TauCeti.Comodule.determinantGroupLike`: the group-like element giving the determinant.
* `TauCeti.Comodule.determinantGroupLike_tensor`: the determinant of a tensor product.
* `TauCeti.Comodule.determinantGroupLike_dual`: the determinant of the dual.
* `TauCeti.Comodule.charpoly`: the characteristic polynomial of a comodule, in `H[X]`.
* `TauCeti.Comodule.map_charpoly`: its image under a point is the characteristic polynomial of
  the point action.
* `TauCeti.Comodule.trace_endOfPoint_mul_mul_inv` and
  `TauCeti.Comodule.charpoly_endOfPoint_mul_mul_inv`,
  `TauCeti.Comodule.charpoly_basePointsRepresentation_mul_mul_inv`: conjugate points act with equal
  traces and characteristic polynomials.
* `TauCeti.Comodule.charpoly_endOfPoint_dual`: a point acts on the dual with the characteristic
  polynomial of its inverse.
* `TauCeti.Comodule.isUnipotent_pointsAction_of_coefficientMatrix_charpoly_eq`: a universal
  characteristic-polynomial identity makes every point action unipotent.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.
* R. Steinberg, *Regular elements of semisimple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  §6.
-/
public section

open Module Polynomial TensorProduct WithConv

namespace TauCeti

namespace Comodule

universe u v w x

noncomputable section

section Coalgebra

variable (k : Type u) (H : Type v) (M : Type w)
variable [CommSemiring k] [CommSemiring H] [Algebra k H] [Coalgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The **character** of a comodule `M` over `H`: the trace of the action of the universal point
`AlgHom.id k H` on `H ⊗[k] M`, that is of the coaction read as an `H`-linear endomorphism. For
`M` free over `k` its value at every point `g` is the trace of the action of `g`
(`TauCeti.Comodule.apply_character`), and in a finite basis it is the trace of the coefficient
matrix (`TauCeti.Comodule.character_eq_trace_coefficientMatrix`). It is the case `F = 1` of
`TauCeti.Comodule.twistedCharacter` (`TauCeti.Comodule.twistedCharacter_one`). -/
def character : H :=
  LinearMap.trace H (H ⊗[k] M) (endOfPoint M (AlgHom.id k H))

variable {k H M}

theorem character_def :
    character k H M = LinearMap.trace H (H ⊗[k] M) (endOfPoint M (AlgHom.id k H)) :=
  (rfl)

/-- The twisted character of the identity is the character. -/
@[simp]
theorem twistedCharacter_one : twistedCharacter k H M 1 = character k H M := by
  rw [End.twistedCharacter_apply, LinearMap.baseChange_one, Module.End.one_eq_id, LinearMap.comp_id,
    character_def]

/-- In any finite basis, the character of a comodule is the trace of its coefficient matrix: the
sum of the diagonal matrix coefficients. -/
theorem character_eq_trace_coefficientMatrix {ι : Type x} [Fintype ι] (b : Basis ι k M) :
    character k H M = (coefficientMatrix (C := H) b).trace := by
  classical
  rw [character_def, LinearMap.trace_eq_matrix_trace H (b.baseChange H), toMatrix_endOfPoint,
    AlgHom.coe_id, Matrix.map_id]

/-- **The character computes traces.** The value of the character at a point `g` is the trace of
the action of `g` on the scalar extension. It is enough that `H ⊗ M` is free over `H`, which holds
if `M` is free over `k`. -/
@[simp]
theorem apply_character [Module.Free H (H ⊗[k] M)] {A : Type*} [CommSemiring A]
    [Algebra k A] (g : H →ₐ[k] A) :
    g (character k H M) = LinearMap.trace A (A ⊗[k] M) (endOfPoint M g) := by
  rw [← twistedCharacter_one, g.apply_twistedCharacter, LinearMap.baseChange_one,
    Module.End.one_eq_id, LinearMap.comp_id]

variable [Module.Free k M]

/-- Corestricting a comodule along a coalgebra morphism maps its character along that morphism. -/
theorem character_corestrict {H' : Type*} [CommSemiring H'] [Algebra k H'] [Coalgebra k H']
    (f : H →ₗc[k] H') :
    letI : Comodule k H' M := Corestrict f
    character k H' M = f (character k H M) := by
  let _ : Comodule k H' M := Corestrict f
  rw [← twistedCharacter_one, ← twistedCharacter_one, f.twistedCharacter_corestrict]

variable [Module.Finite k M]

attribute [local instance] Prod in
/-- **Characters are additive.** The character of the product of two comodules is the sum of their
characters. -/
@[simp]
theorem character_prod {N : Type*} [AddCommMonoid N] [Module k N] [Comodule k H N]
    [Module.Free k N] [Module.Finite k N] :
    character k H (M × N) = character k H M + character k H N := by
  let b := Free.chooseBasis k M
  let c := Free.chooseBasis k N
  rw [character_eq_trace_coefficientMatrix (b.prod c), coefficientMatrix_prod,
    Matrix.trace_fromBlocks, ← character_eq_trace_coefficientMatrix,
    ← character_eq_trace_coefficientMatrix]

end Coalgebra

section GroupLike

variable {k : Type u} {H : Type v} {M : Type w}
variable [CommSemiring k] [AddCommMonoid M] [Module k M] [Module.Free k M] [Module.Finite k M]

/-- The character of a group-like comodule is its rank times the group-like element. -/
theorem character_groupLike [CommSemiring H] [Algebra k H] [Coalgebra k H] [StrongRankCondition k]
    (x : GroupLike k H) :
    letI : Comodule k H M := groupLike (R := k) (C := H) (M := M) x
    character k H M = finrank k M • (x : H) := by
  classical
  let _ : Comodule k H M := groupLike (R := k) (C := H) (M := M) x
  let b := Free.chooseBasis k M
  rw [character_eq_trace_coefficientMatrix b, finrank_eq_card_chooseBasisIndex, Matrix.trace]
  simp [coefficientMatrix_apply, matrixCoefficient_groupLike]

attribute [local instance] trivial in
/-- The character of a trivial comodule is its rank. -/
@[simp]
theorem character_trivial [CommSemiring H] [Bialgebra k H] [StrongRankCondition k] :
    character k H M = (finrank k M : H) := by
  rw [character_groupLike, GroupLike.val_one, nsmul_eq_mul, mul_one]

end GroupLike

section HopfAlgebra

variable {k : Type u} {H : Type v} {M : Type w}
variable [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- **Traces of point actions are conjugation invariant.** Conjugate points act on a comodule with
equal traces. -/
theorem trace_endOfPoint_mul_mul_inv {A : Type*} [CommSemiring A] [Algebra k A]
    (g x : WithConv (H →ₐ[k] A)) :
    LinearMap.trace A (A ⊗[k] M) (endOfPoint M (g * x * g⁻¹).ofConv) =
      LinearMap.trace A (A ⊗[k] M) (endOfPoint M x.ofConv) := by
  rw [endOfPoint_convMul, endOfPoint_convMul, ← Module.End.mul_eq_comp,
    LinearMap.trace_mul_comm, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    endOfPoint_inv_comp, LinearMap.id_comp]

/-- Conjugate points act on a finite free comodule with equal characteristic polynomials. -/
theorem charpoly_endOfPoint_mul_mul_inv [Module.Free k M] [Module.Finite k M]
    {A : Type*} [CommRing A] [Algebra k A] (g x : WithConv (H →ₐ[k] A)) :
    (endOfPoint M (g * x * g⁻¹).ofConv).charpoly = (endOfPoint M x.ofConv).charpoly := by
  rw [endOfPoint_mul_mul_inv, LinearEquiv.charpoly_conj]

/-- Conjugate base-valued points act on a finite free comodule with equal characteristic
polynomials. -/
theorem charpoly_basePointsRepresentation_mul_mul_inv {k H M : Type*} [CommRing k] [Semiring H]
    [HopfAlgebra k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Module.Free k M]
    [Module.Finite k M] (g x : WithConv (H →ₐ[k] k)) :
    (basePointsRepresentation (H := H) M (g * x * g⁻¹)).charpoly =
      (basePointsRepresentation (H := H) M x).charpoly := by
  simp only [basePointsRepresentation_eq_conj_endOfPoint, LinearEquiv.charpoly_conj,
    charpoly_endOfPoint_mul_mul_inv]

attribute [local instance] Comodule.dual in
/-- A point acts on the dual of a finite free comodule with the characteristic polynomial of the
inverse point on the comodule. -/
theorem charpoly_endOfPoint_dual [Module.Free k M] [Module.Finite k M]
    {A : Type*} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) :
    (endOfPoint (Module.Dual k M) g.ofConv).charpoly = (endOfPoint M (g⁻¹).ofConv).charpoly := by
  rw [← LinearMap.charpoly_dualMap (endOfPoint M (g⁻¹).ofConv), dualMap_endOfPoint_inv,
    LinearEquiv.charpoly_conj]

end HopfAlgebra

section Isomorphism

variable {k : Type u} {H : Type v} {M : Type w}
variable [CommSemiring k] [Semiring H] [Algebra k H] [Coalgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- A comodule isomorphism conjugates the point actions: after scalar extension along any point,
the action on the target is the conjugate of the action on the source. -/
theorem endOfPoint_eq_conj_of_bijective {N : Type*} [AddCommMonoid N] [Module k N]
    [Comodule k H N] (f : Hom k H M N) (hf : Function.Bijective f) {A : Type*} [CommSemiring A]
    [Algebra k A] (g : H →ₐ[k] A) :
    endOfPoint N g =
      ((LinearEquiv.ofBijective f.toLinearMap hf).baseChange k A M N).conj (endOfPoint M g) := by
  rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm]
  exact (baseChange_comp_endOfPoint f g).symm

end Isomorphism

section Determinant

variable {R H M : Type*} [CommSemiring R] [CommRing H] [Bialgebra R H]
  [AddCommMonoid M] [Module R M]

section

variable [Comodule R H M]

variable (R H M) [Module.Free R M] [Module.Finite R M] in
/-- The determinant character of a finite free comodule as a group-like element of the
bialgebra. It is the determinant of the action of the universal point. -/
def determinantGroupLike : _root_.GroupLike R H :=
  ⟨LinearMap.det (endOfPoint M (AlgHom.id R H)), by
    classical
    let _ : CommRing R := (Bialgebra.counitAlgHom R H).toRingHom.commSemiringToCommRing
    rw [← det_coefficientMatrix (Free.chooseBasis R M)]
    exact isGroupLikeElem_det_coefficientMatrix _⟩

variable [Module.Free R M] [Module.Finite R M] in
theorem determinantGroupLike_def :
    (determinantGroupLike R H M).val = LinearMap.det (endOfPoint M (AlgHom.id R H)) :=
  (rfl)

/-- Compute the determinant character in any finite basis. -/
theorem val_determinantGroupLike {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R M) :
    letI := Free.of_basis b
    letI := Module.Finite.of_basis b
    (determinantGroupLike R H M).val = (coefficientMatrix (C := H) b).det :=
  (det_coefficientMatrix b).symm

variable [Module.Free R M] [Module.Finite R M]

variable (M) in
/-- Evaluation at an algebra-valued point gives the determinant after scalar extension. -/
@[simp]
theorem apply_determinantGroupLike {A : Type*} [CommRing A] [Algebra R A] (g : H →ₐ[R] A) :
    g (determinantGroupLike R H M).val = LinearMap.det (endOfPoint M g) := by
  classical
  rw [val_determinantGroupLike (Free.chooseBasis R M), map_det_coefficientMatrix]

/-- Corestricting a comodule maps its determinant along the bialgebra morphism. -/
theorem determinantGroupLike_corestrict {H' : Type*} [CommRing H'] [Bialgebra R H']
    (φ : H →ₐc[R] H') :
    letI : Comodule R H' M := Corestrict φ.toCoalgHom
    determinantGroupLike R H' M = φ.mapGroupLike (determinantGroupLike R H M) := by
  classical
  let _ : Comodule R H' M := Corestrict φ.toCoalgHom
  let b := Free.chooseBasis R M
  apply _root_.GroupLike.val_injective
  rw [BialgHom.val_mapGroupLike, val_determinantGroupLike b, val_determinantGroupLike b,
    coefficientMatrix_corestrict, BialgHom.coe_toCoalgHom, ← BialgHom.coe_toAlgHom,
    ← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply]

variable {N : Type*} [AddCommMonoid N] [Module R N] [Comodule R H N]

/-- Isomorphic comodules have the same determinant character. -/
theorem determinantGroupLike_eq_of_bijective (f : Hom R H M N) (hf : Function.Bijective f) :
    let e := LinearEquiv.ofBijective f.toLinearMap hf
    letI := Free.of_equiv e
    letI := Module.Finite.equiv e
    determinantGroupLike R H N = determinantGroupLike R H M := by
  dsimp only
  apply _root_.GroupLike.val_injective
  simp only [determinantGroupLike_def]
  rw [endOfPoint_eq_conj_of_bijective f hf, LinearMap.det_conj']

variable [Module.Free R N] [Module.Finite R N]

attribute [local instance] Prod in
/-- The determinant character is multiplicative on products of comodules. -/
@[simp]
theorem determinantGroupLike_prod :
    determinantGroupLike R H (M × N) = determinantGroupLike R H M * determinantGroupLike R H N := by
  classical
  let b := Free.chooseBasis R M
  let c := Free.chooseBasis R N
  apply _root_.GroupLike.val_injective
  rw [val_determinantGroupLike (b.prod c), coefficientMatrix_prod, Matrix.det_fromBlocks_zero₂₁,
    _root_.GroupLike.val_mul, val_determinantGroupLike b, val_determinantGroupLike c]

attribute [local instance] tensor in
/-- On a tensor product the determinant of each factor is raised to the rank of the other. -/
@[simp]
theorem determinantGroupLike_tensor :
    determinantGroupLike R H (M ⊗[R] N) =
      determinantGroupLike R H M ^ finrank R N * determinantGroupLike R H N ^ finrank R M := by
  apply _root_.GroupLike.val_injective
  rcases subsingleton_or_nontrivial H with h | h
  · exact Subsingleton.elim _ _
  have : Nontrivial R := (algebraMap R H).domain_nontrivial
  rw [determinantGroupLike_def, endOfPoint_tensor_eq_conj]
  rw [LinearMap.det_conj' (M := (H ⊗[R] M) ⊗[H] (H ⊗[R] N)),
    LinearMap.det_tensorProductMap, finrank_baseChange, finrank_baseChange,
    _root_.GroupLike.val_mul, _root_.GroupLike.val_pow, _root_.GroupLike.val_pow,
    determinantGroupLike_def, determinantGroupLike_def]

end

variable [Module.Free R M] [Module.Finite R M]

/-- On a comodule of weight `x`, the determinant is `x` raised to the rank. -/
theorem determinantGroupLike_groupLike (x : GroupLike R H) :
    letI : Comodule R H M := groupLike (R := R) (C := H) (M := M) x
    determinantGroupLike R H M = x ^ finrank R M := by
  let _ : Comodule R H M := groupLike (R := R) (C := H) (M := M) x
  apply _root_.GroupLike.val_injective
  rcases subsingleton_or_nontrivial H with h | h
  · exact Subsingleton.elim _ _
  have : Nontrivial R := (algebraMap R H).domain_nontrivial
  rw [determinantGroupLike_def, endOfPoint_groupLike, LinearMap.det_smul, LinearMap.det_id,
    mul_one, finrank_baseChange, _root_.GroupLike.val_pow, AlgHom.id_apply]

attribute [local instance] trivial in
/-- A trivial comodule has trivial determinant character. -/
@[simp]
theorem determinantGroupLike_trivial : determinantGroupLike R H M = 1 := by
  rw [determinantGroupLike_groupLike, one_pow]

end Determinant

section Dual

variable {R H M : Type*} [CommSemiring R] [CommRing H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [Module.Free R M] [Module.Finite R M]

attribute [local instance] Comodule.dual in
/-- Passing to the dual comodule inverts the determinant character. -/
@[simp]
theorem determinantGroupLike_dual :
    determinantGroupLike R H (Module.Dual R M) = (determinantGroupLike R H M)⁻¹ := by
  apply _root_.GroupLike.val_injective
  have h := congrArg LinearMap.det (dualMap_endOfPoint_inv (M := M) (toConv (AlgHom.id R H)))
  rw [LinearMap.det_dualMap, LinearMap.det_conj',
    ← apply_determinantGroupLike, algHom_inv_apply, ofConv_toConv, AlgHom.id_apply] at h
  rw [determinantGroupLike_def, _root_.GroupLike.val_inv]
  exact h.symm

end Dual

section RingCoalgebra

variable {k : Type u} {H : Type v} {M : Type w}
variable [CommSemiring k] [CommRing H] [Algebra k H] [Coalgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M]

/-- The character of a comodule is unchanged under an isomorphism of comodules. -/
theorem character_eq_of_bijective {N : Type*} [AddCommMonoid N] [Module k N] [Comodule k H N]
    (f : Hom k H M N) (hf : Function.Bijective f) :
    character k H N = character k H M := by
  rw [character_def, character_def, endOfPoint_eq_conj_of_bijective f hf,
    LinearMap.trace_conj']

variable [Module.Free k M] [Module.Finite k M]

variable (k H M) in
/-- The **characteristic polynomial** of a comodule `M` over `H`: the characteristic polynomial,
with coefficients in `H`, of the action of the universal point `AlgHom.id k H` on `H ⊗[k] M`. For
`M` finite free over `k` its image under every point `g` is the characteristic polynomial of the
action of `g` (`TauCeti.Comodule.map_charpoly`). -/
def charpoly : H[X] :=
  (endOfPoint M (AlgHom.id k H)).charpoly

theorem charpoly_def : charpoly k H M = (endOfPoint M (AlgHom.id k H)).charpoly :=
  (rfl)

/-- In any finite basis, the characteristic polynomial of a comodule is the characteristic
polynomial of its coefficient matrix. -/
theorem charpoly_eq_charpoly_coefficientMatrix {ι : Type x} [Fintype ι] [DecidableEq ι]
    (b : Basis ι k M) :
    charpoly k H M = (coefficientMatrix (C := H) b).charpoly := by
  rw [charpoly_def, ← LinearMap.charpoly_toMatrix _ (b.baseChange H), toMatrix_endOfPoint,
    AlgHom.coe_id, Matrix.map_id]

/-- **The characteristic polynomial computes characteristic polynomials.** The image of the
characteristic polynomial of a comodule under a point `g` is the characteristic polynomial of the
action of `g` on the scalar extension. -/
@[simp]
theorem map_charpoly {A : Type*} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) :
    (charpoly k H M).map (g : H →+* A) = (endOfPoint M g).charpoly := by
  rw [charpoly_def, ← charpoly_endOfPoint_comp, AlgHom.comp_id]

/-- The coefficient of the characteristic polynomial of a comodule, evaluated at a point, is the
corresponding coefficient of the characteristic polynomial of the point action. -/
@[simp]
theorem apply_coeff_charpoly {A : Type*} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (n : ℕ) :
    g ((charpoly k H M).coeff n) = (endOfPoint M g).charpoly.coeff n := by
  rw [← map_charpoly, coeff_map, AlgHom.coe_toRingHom]

/-- The characteristic polynomial of a comodule is monic. -/
theorem charpoly_monic : (charpoly k H M).Monic :=
  LinearMap.charpoly_monic _

/-- The degree of the characteristic polynomial of a comodule is its rank. -/
@[simp]
theorem natDegree_charpoly [StrongRankCondition k] :
    (charpoly k H M).natDegree = finrank k M := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · -- Over the zero coalgebra the coaction vanishes, so the comodule does.
    have : Subsingleton M := coact_eq_zero_iff (R := k) (C := H).mp (Subsingleton.elim _ _)
    rw [finrank_zero_of_subsingleton, Polynomial.natDegree_of_subsingleton]
  · rw [charpoly_def, LinearMap.charpoly_natDegree, finrank_baseChange]

/-- The character is the negative of the subleading coefficient of the characteristic
polynomial. -/
theorem character_eq_neg_coeff_charpoly [StrongRankCondition k] (h : 0 < finrank k M) :
    character k H M = -(charpoly k H M).coeff (finrank k M - 1) := by
  classical
  let b := Free.chooseBasis k M
  have : Nonempty (Free.ChooseBasisIndex k M) := by
    rw [← Fintype.card_pos_iff, ← finrank_eq_card_chooseBasisIndex]
    exact h
  rw [character_eq_trace_coefficientMatrix b, charpoly_eq_charpoly_coefficientMatrix b,
    Matrix.trace_eq_neg_charpoly_coeff, finrank_eq_card_chooseBasisIndex]

/-- The constant term of the characteristic polynomial gives the determinant up to sign. -/
theorem val_determinantGroupLike_eq_sign_coeff_charpoly
    {R B V : Type*} [CommSemiring R] [CommRing B] [Bialgebra R B]
    [AddCommMonoid V] [Module R V] [Comodule R B V] [Module.Free R V] [Module.Finite R V] :
    (determinantGroupLike R B V).val = (-1) ^ finrank R V * (charpoly R B V).coeff 0 := by
  rcases subsingleton_or_nontrivial B with h | h
  · exact Subsingleton.elim _ _
  have : Nontrivial R := (algebraMap R B).domain_nontrivial
  rw [determinantGroupLike_def, charpoly_def, LinearMap.det_eq_sign_charpoly_coeff,
    finrank_baseChange]

attribute [local instance] Prod in
/-- The characteristic polynomial of the product of two comodules is the product of their
characteristic polynomials. -/
@[simp]
theorem charpoly_prod {N : Type*} [AddCommMonoid N] [Module k N] [Comodule k H N]
    [Module.Free k N] [Module.Finite k N] :
    charpoly k H (M × N) = charpoly k H M * charpoly k H N := by
  classical
  let b := Free.chooseBasis k M
  let c := Free.chooseBasis k N
  rw [charpoly_eq_charpoly_coefficientMatrix (b.prod c), coefficientMatrix_prod,
    Matrix.charpoly_fromBlocks_zero₁₂, ← charpoly_eq_charpoly_coefficientMatrix,
    ← charpoly_eq_charpoly_coefficientMatrix]

/-- The characteristic polynomial of a comodule is unchanged under an isomorphism of
comodules. -/
theorem charpoly_eq_of_bijective {N : Type*} [AddCommMonoid N] [Module k N] [Comodule k H N]
    [Module.Free k N] [Module.Finite k N] (f : Hom k H M N) (hf : Function.Bijective f) :
    charpoly k H N = charpoly k H M := by
  rw [charpoly_def, charpoly_def, endOfPoint_eq_conj_of_bijective f hf,
    LinearEquiv.charpoly_conj]

end RingCoalgebra

section RingBialgebra

variable {k : Type u} {H : Type v} {M : Type w}
variable [CommSemiring k] [CommRing H] [Bialgebra k H]
variable [AddCommMonoid M] [Module k M] [Comodule k H M] [Module.Free k M] [Module.Finite k M]

attribute [local instance] tensor in
/-- **Characters are multiplicative.** The character of the diagonal tensor product of two
comodules is the product of their characters. -/
@[simp]
theorem character_tensor {N : Type*} [AddCommMonoid N] [Module k N] [Comodule k H N]
    [Module.Free k N] [Module.Finite k N] :
    character k H (M ⊗[k] N) = character k H M * character k H N := by
  rw [character_def, character_def, character_def, endOfPoint_tensor_eq_conj]
  exact (LinearMap.trace_conj' _ _).trans (LinearMap.trace_tensorProduct' _ _)

/-- Corestricting a comodule along a bialgebra morphism maps its characteristic polynomial along
that morphism. -/
theorem charpoly_corestrict {H' : Type*} [CommRing H'] [Bialgebra k H'] (φ : H →ₐc[k] H') :
    letI : Comodule k H' M := Corestrict φ.toCoalgHom
    charpoly k H' M = (charpoly k H M).map (φ : H →+* H') := by
  classical
  let _ : Comodule k H' M := Corestrict φ.toCoalgHom
  let b := Free.chooseBasis k M
  rw [charpoly_eq_charpoly_coefficientMatrix b, charpoly_eq_charpoly_coefficientMatrix b,
    coefficientMatrix_corestrict, ← Matrix.charpoly_map, RingHom.coe_coe]
  exact congrArg (fun F ↦ ((coefficientMatrix b).map F).charpoly) (funext φ.toCoalgHom_apply)

end RingBialgebra

section HopfAlgebraField

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H]
variable {M : Type w} [AddCommGroup M] [Module k M] [Comodule k H M]

/-- A universal `X - 1` characteristic-polynomial identity makes the action of every point on
the comodule unipotent. -/
theorem isUnipotent_pointsAction_of_coefficientMatrix_charpoly_eq
    {L : Type x} [CommRing L] [Algebra k L]
    (g : WithConv (H →ₐ[k] L)) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι k M)
    (hCcharpoly : (coefficientMatrix (C := H) b).charpoly =
      ((X - (1 : k[X])) ^ finrank k M).map (algebraMap k H)) :
    LinearMap.GeneralLinearGroup.IsUnipotent
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (pointsAction M g)) := by
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  apply LinearMap.GeneralLinearGroup.isUnipotent_of_charpoly_eq (n := finrank k M)
  have hcoe : ((LinearMap.GeneralLinearGroup.ofLinearEquiv (pointsAction M g)) :
      Module.End L (L ⊗[k] M)) = endOfPoint M g.ofConv := pointsAction_toLinearMap M g
  rw [hcoe, ← map_charpoly, charpoly_eq_charpoly_coefficientMatrix b, hCcharpoly,
    Polynomial.map_map]
  simp

end HopfAlgebraField

end

end Comodule

end TauCeti
