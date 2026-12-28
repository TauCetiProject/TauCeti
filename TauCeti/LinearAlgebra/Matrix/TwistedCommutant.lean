/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.Algebra.Matrix.BaseChange
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# The twisted commutant of a matrix

Let `S` be an algebra over a commutative ring `R`, let `σ` be an endomorphism of `S` over `R` and
let `b` be an `n × n` matrix over `S`. The matrices `g` with `g b = b σ(g)`, where `σ` acts on the
entries, form an `R`-algebra, the twisted commutant of `b`. For `S` commutative, these are the
matrices of the linear endomorphisms that commute with the `σ`-semilinear map `x ↦ b σ(x)`.

The condition is `R`-linear in `g`, so the twisted commutant is the equalizer of two linear maps and
its formation commutes with flat base change `A ⊗[R] -`: the matrices `g` over `A ⊗[R] S` with
`g b = b (id ⊗ σ)(g)` form the algebra `A ⊗[R] C`, where `C` is the twisted commutant of `b`.

If `S` is a field, `R` is its subfield of elements fixed by `σ` and `b` is invertible, then the
twisted commutant is finite-dimensional over `R`, even if `S / R` is infinite. When `S` is the
completion of the maximal unramified extension of a nonarchimedean local field and `σ` is its
Frobenius, it is the endomorphism algebra of an isocrystal
(`TauCeti.FiniteIsocrystal.endAlgEquivTwistedCommutant`).

## Main definitions

* `Matrix.twistedCommutant σ b`: the algebra of the matrices `g` with `g b = b σ(g)`.
* `Matrix.twistedCommutantBaseChangeEquiv`: its base change to a flat commutative algebra `A`, as an
  isomorphism of `A`-algebras.
* `Matrix.tensorEquivTwistedCommutant`: the same isomorphism for an algebra `C` identified with the
  twisted commutant, with `A` as the right tensor factor.
* `TauCeti.semilinearCentralizerEquivTwistedCommutant`: the comparison with the centralizer of a
  semilinear map.
* `Matrix.diagonalEquivTwistedCommutant`: the twisted commutant of certain diagonal matrices is
  the algebra of diagonal matrices with entries in the base field.

## Main results

* `Matrix.mem_units_twistedCommutant_iff`: the units of the twisted commutant are the invertible
  matrices `g` with `g b = b σ(g)`.
* `Matrix.finiteDimensional_twistedCommutant`: finite-dimensionality.
-/

public section

open scoped TensorProduct

namespace Matrix

section Semiring

variable {R S n : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Fintype n] [DecidableEq n]

/-- The **twisted commutant** of a square matrix `b` over an `R`-algebra `S` with an endomorphism
`σ`: the `R`-algebra of all matrices `g` with `g * b = b * σ(g)`, where `σ` acts on the entries. -/
def twistedCommutant (σ : S →ₐ[R] S) (b : Matrix n n S) : Subalgebra R (Matrix n n S) where
  carrier := {g | g * b = b * g.map σ}
  mul_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [Matrix.map_mul, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]
  add_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [Matrix.map_add _ (map_add σ), add_mul, mul_add, hg, hh]
  algebraMap_mem' r := by
    have h : (algebraMap R (Matrix n n S) r).map σ = algebraMap R (Matrix n n S) r := by
      rw [← AlgHom.mapMatrix_apply, AlgHom.commutes]
    rw [Set.mem_ofPred_eq, h, Algebra.commutes]

variable {σ : S →ₐ[R] S} {b g : Matrix n n S}

@[simp]
theorem mem_twistedCommutant_iff : g ∈ twistedCommutant σ b ↔ g * b = b * g.map σ :=
  Iff.rfl

/-- For `σ = id` the twisted commutant of `b` is the centralizer of `b`. -/
@[simp]
theorem twistedCommutant_id (b : Matrix n n S) :
    twistedCommutant (AlgHom.id R S) b = Subalgebra.centralizer R {b} := by
  ext g
  simp [Subalgebra.mem_centralizer_iff, eq_comm]

/-- An invertible matrix is a unit of the twisted commutant of `b` as soon as it lies in the twisted
commutant: its inverse then does as well. -/
@[simp]
theorem mem_units_twistedCommutant_iff {g : (Matrix n n S)ˣ} :
    g ∈ (twistedCommutant σ b).toSubmonoid.units ↔ (g : Matrix n n S) * b = b * g.val.map σ := by
  refine (Submonoid.mem_units_iff _ _).trans ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  have h' : SemiconjBy b (Units.map (σ.mapMatrix (m := n) : _ →* Matrix n n S) g).val g := by
    simpa [SemiconjBy] using h.symm
  simpa [← map_inv] using h'.units_inv_right.eq.symm

end Semiring

section BaseChange

variable {R S n : Type*} [CommRing R] [Ring S] [Algebra R S] [Fintype n] [DecidableEq n]
  (σ : S →ₐ[R] S) (b : Matrix n n S) (A : Type*) [CommRing A] [Algebra R A]

/-- The homomorphism from the base change of the twisted commutant to matrices over `A ⊗[R] S`. -/
private def twistedCommutantBaseChangeHom :
    A ⊗[R] twistedCommutant σ b →ₐ[A] Matrix n n (A ⊗[R] S) :=
  (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv R A n S).toAlgHom.comp
    (Algebra.TensorProduct.map (.id A A) (twistedCommutant σ b).val)

private theorem twistedCommutantBaseChangeHom_apply (x : A ⊗[R] twistedCommutant σ b) :
    twistedCommutantBaseChangeHom σ b A x = TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv R A n S
      ((twistedCommutant σ b).val.toLinearMap.baseChange A x) := by
  rw [twistedCommutantBaseChangeHom, AlgHom.comp_apply]
  induction x with
  | tmul a g => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem twistedCommutantBaseChangeHom_injective [Module.Flat R A] :
    Function.Injective (twistedCommutantBaseChangeHom σ b A) := by
  intro x y h
  rw [twistedCommutantBaseChangeHom_apply, twistedCommutantBaseChangeHom_apply,
    EmbeddingLike.apply_eq_iff_eq, LinearMap.baseChange_eq_lTensor] at h
  exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective h

private theorem range_twistedCommutantBaseChangeHom [Module.Flat R A] :
    (twistedCommutantBaseChangeHom σ b A).range =
      twistedCommutant (Algebra.TensorProduct.map (.id A A) σ)
        (b.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)) := by
  -- The twisted commutant is the equalizer of the linear maps `f` and `g`.
  let e := TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv R A n S
  let f : Matrix n n S →ₗ[R] Matrix n n S := LinearMap.mulRight R b
  let g : Matrix n n S →ₗ[R] Matrix n n S := LinearMap.mulLeft R b ∘ₗ σ.mapMatrix.toLinearMap
  have hf (x : A ⊗[R] Matrix n n S) : e (f.baseChange A x) =
      e x * b.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S) := by
    induction x with
    | tmul a m => ext i j; simp [e, f, Matrix.mul_apply, TensorProduct.tmul_sum]
    | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  have hg (x : A ⊗[R] Matrix n n S) : e (g.baseChange A x) =
      b.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S) *
        (e x).map (Algebra.TensorProduct.map (.id A A) σ) := by
    induction x with
    | tmul a m => ext i j; simp [e, g, Matrix.mul_apply, TensorProduct.tmul_sum]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, Matrix.map_add _ (map_add _)]
  ext m
  obtain ⟨x, rfl⟩ := e.surjective m
  rw [mem_twistedCommutant_iff, ← hf, ← hg, e.injective.eq_iff]
  have hC : LinearMap.eqLocus f g = Subalgebra.toSubmodule (twistedCommutant σ b) := by
    ext; simp [f, g]
  have h := SetLike.ext_iff.1 (Module.Flat.eqLocus_lTensor_eq A A f g) x
  rw [hC, LinearMap.mem_eqLocus, LinearMap.mem_range] at h
  simp only [AlgHom.mem_range, twistedCommutantBaseChangeHom_apply, e,
    EmbeddingLike.apply_eq_iff_eq]
  -- The two sides differ in whether the twisted commutant is a subalgebra or its underlying
  -- submodule. By definition both have the same elements and the same inclusion into matrices.
  exact h.symm

/-- **The twisted commutant commutes with flat base change.** For a flat commutative `R`-algebra
`A`, the matrices `g` over `A ⊗[R] S` with `g b = b (id ⊗ σ)(g)` form the base change to `A` of the
twisted commutant of `b`. -/
noncomputable def twistedCommutantBaseChangeEquiv [Module.Flat R A] :
    A ⊗[R] twistedCommutant σ b ≃ₐ[A]
      twistedCommutant (Algebra.TensorProduct.map (.id A A) σ)
        (b.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)) :=
  (twistedCommutantBaseChangeHom σ b A).equivOfRangeEq
    (twistedCommutantBaseChangeHom_injective σ b A) (range_twistedCommutantBaseChangeHom σ b A)

variable {σ b A} in
/-- The base change isomorphism sends `a ⊗ g` to the matrix with entries `a ⊗ g i j`. -/
@[simp]
theorem coe_twistedCommutantBaseChangeEquiv_tmul_apply [Module.Flat R A] (a : A)
    (g : twistedCommutant σ b) (i j : n) :
    (twistedCommutantBaseChangeEquiv σ b A (a ⊗ₜ g) : Matrix n n (A ⊗[R] S)) i j =
      a ⊗ₜ (g : Matrix n n S) i j := by
  rw [twistedCommutantBaseChangeEquiv, AlgHom.coe_equivOfRangeEq_apply]
  simp [twistedCommutantBaseChangeHom]

variable {σ b} {C : Type*} [Ring C] [Algebra R C] (e : C ≃ₐ[R] twistedCommutant σ b)
  [Module.Flat R A]

/-- Let `e` identify an `R`-algebra `C` with the twisted commutant of `b`. For a flat commutative
`R`-algebra `A`, the algebra `C ⊗[R] A` is then identified with the algebra of the matrices `g` over
`A ⊗[R] S` with `g b = b (id ⊗ σ)(g)`. -/
noncomputable def tensorEquivTwistedCommutant :
    C ⊗[R] A ≃ₐ[R] twistedCommutant (Algebra.TensorProduct.map (.id A A) σ)
      (b.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)) :=
  ((Algebra.TensorProduct.comm R C A).trans (Algebra.TensorProduct.congr .refl e)).trans
    ((twistedCommutantBaseChangeEquiv σ b A).restrictScalars R)

variable {A}

/-- The isomorphism `Matrix.tensorEquivTwistedCommutant` sends `c ⊗ a` to the matrix with entries
`a ⊗ (e c) i j`. -/
@[simp]
theorem coe_tensorEquivTwistedCommutant_tmul_apply (c : C) (a : A) (i j : n) :
    (tensorEquivTwistedCommutant A e (c ⊗ₜ a) : Matrix n n (A ⊗[R] S)) i j =
      a ⊗ₜ (e c : Matrix n n S) i j := by
  simp [tensorEquivTwistedCommutant]

/-- The isomorphism `Matrix.tensorEquivTwistedCommutant` is natural in `A`: a homomorphism
`φ : A → B` acts on the entries of matrices by `φ ⊗ id`. -/
theorem coe_tensorEquivTwistedCommutant_map {B : Type*} [CommRing B] [Algebra R B]
    [Module.Flat R B] (φ : A →ₐ[R] B) (x : C ⊗[R] A) :
    (tensorEquivTwistedCommutant B e (Algebra.TensorProduct.map (.id R C) φ x) :
        Matrix n n (B ⊗[R] S)) =
      (tensorEquivTwistedCommutant A e x : Matrix n n (A ⊗[R] S)).map
        (Algebra.TensorProduct.map φ (.id R S)) := by
  induction x with
  | tmul c a => ext i j; simp
  | add x y hx hy =>
    simp only [map_add, AddMemClass.coe_add, hx, hy, Matrix.map_add _ (map_add _)]

end BaseChange

section Semilinear

open TauCeti

variable {F E V ι : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
  [AddCommMonoid V] [Module E V] [Module F V] [IsScalarTower F E V] [Fintype ι] [DecidableEq ι]

/-- Taking matrices in a basis `e` identifies the algebra of the linear endomorphisms that commute
with a `σ`-semilinear map `φ` with the twisted commutant of the matrix of `φ`. -/
noncomputable def _root_.TauCeti.semilinearCentralizerEquivTwistedCommutant (σ : E →ₐ[F] E)
    (φ : V →ₛₗ[(σ : E →+* E)] V) (e : Module.Basis ι E V) :
    semilinearCentralizer F (σ : E →+* E) σ.commutes φ ≃ₐ[F]
      twistedCommutant σ (e.toMatrix (φ ∘ e)) :=
  (AlgEquiv.subalgebraMap ((LinearMap.toMatrixAlgEquiv e).restrictScalars F) _).trans <|
    Subalgebra.equivOfEq _ _ <| by
      ext g
      obtain ⟨f, rfl⟩ := (LinearMap.toMatrixAlgEquiv e).surjective g
      have h := LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (Φ := φ) (Ψ := φ) (e := e)
        (f := e) f
      rw [RingHom.coe_coe] at h
      rw [mem_twistedCommutant_iff, LinearMap.toMatrixAlgEquiv_eq_toMatrix, ← h,
        ← LinearMap.toMatrixAlgEquiv_eq_toMatrix, Subalgebra.mem_map]
      refine Iff.trans ?_ (mem_semilinearCentralizer_iff (hσ := σ.commutes))
      simp

/-- The matrix attached to `f` by `TauCeti.semilinearCentralizerEquivTwistedCommutant` is the matrix
of `f`. -/
@[simp]
theorem _root_.TauCeti.coe_semilinearCentralizerEquivTwistedCommutant_apply (σ : E →ₐ[F] E)
    (φ : V →ₛₗ[(σ : E →+* E)] V) (e : Module.Basis ι E V)
    (f : semilinearCentralizer F (σ : E →+* E) σ.commutes φ) :
    (semilinearCentralizerEquivTwistedCommutant σ φ e f : Matrix ι ι E) =
      LinearMap.toMatrix e e (f : Module.End E V) := by
  rw [semilinearCentralizerEquivTwistedCommutant, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.subalgebraMap_apply_coe, AlgEquiv.restrictScalars_apply,
    LinearMap.toMatrixAlgEquiv_eq_toMatrix]

/-- The endomorphism attached to a matrix `G` is the linear map with matrix `G`. -/
@[simp]
theorem _root_.TauCeti.coe_semilinearCentralizerEquivTwistedCommutant_symm_apply (σ : E →ₐ[F] E)
    (φ : V →ₛₗ[(σ : E →+* E)] V) (e : Module.Basis ι E V)
    (G : twistedCommutant σ (e.toMatrix (φ ∘ e))) :
    ((semilinearCentralizerEquivTwistedCommutant σ φ e).symm G : Module.End E V) =
      Matrix.toLin e e (G : Matrix ι ι E) := by
  rw [← (LinearMap.toMatrix e e).injective.eq_iff,
    ← coe_semilinearCentralizerEquivTwistedCommutant_apply, AlgEquiv.apply_symm_apply,
    LinearMap.toMatrix_toLin]

end Semilinear

section Finite

open TauCeti

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
  {σ : E →ₐ[F] E}

/-- The twisted commutant of an invertible matrix over a field `E` is finite-dimensional over `F` if
every element of `E` fixed by `σ` comes from `F`. The extension `E / F` may be infinite. -/
theorem finiteDimensional_twistedCommutant (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F E))
    {b : Matrix ι ι E} (hb : IsUnit b) : FiniteDimensional F (twistedCommutant σ b) := by
  have hspan : Submodule.span E (Set.range (b.mulVecSemilinear (σ : E →+* E))) = ⊤ := by
    rw [span_range_mulVecSemilinear, LinearMap.range_eq_top]
    exact mulVec_surjective_iff_isUnit.2 hb
  have : Module.Finite F (semilinearCentralizer F (σ : E →+* E) σ.commutes
      (b.mulVecSemilinear (σ : E →+* E))) :=
    finiteDimensional_semilinearCentralizer (hσ := σ.commutes) hσ hspan
  have e := semilinearCentralizerEquivTwistedCommutant σ (b.mulVecSemilinear (σ : E →+* E))
    (Pi.basisFun E ι)
  rw [toMatrix_basisFun_mulVecSemilinear] at e
  exact Module.Finite.equiv e.toLinearEquiv

end Finite

section Diagonal

variable {F E ι : Type*} [CommRing F] [CommRing E] [Algebra F E] [Fintype ι] [DecidableEq ι]
  {σ : E →ₐ[F] E} {d : ι → E}

/-- Diagonal matrices with entries in `F`, as a homomorphism of algebras. -/
private def diagonalMapHom (F E ι : Type*) [CommRing F] [CommRing E] [Algebra F E] [Fintype ι]
    [DecidableEq ι] : (ι → F) →ₐ[F] Matrix ι ι E :=
  (diagonalAlgHom F).comp ((Algebra.ofId F E).compLeft ι)

private theorem diagonalMapHom_apply (f : ι → F) :
    diagonalMapHom F E ι f = diagonal fun i ↦ algebraMap F E (f i) := by
  simp [diagonalMapHom, Algebra.ofId_apply]

private theorem diagonalMapHom_injective [FaithfulSMul F E] :
    Function.Injective (diagonalMapHom F E ι) := fun f g hfg ↦ by
  rw [diagonalMapHom_apply, diagonalMapHom_apply] at hfg
  exact funext fun i ↦
    FaithfulSMul.algebraMap_injective F E (congrFun (diagonal_injective hfg) i)

private theorem range_diagonalMapHom
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F E)) (hd : ∀ i, IsLeftRegular (d i))
    (h : ∀ i j, i ≠ j → ∀ x, d i * σ x = d j * x → x = 0) :
    (diagonalMapHom F E ι).range = twistedCommutant σ (diagonal d) := by
  ext g
  rw [AlgHom.mem_range]
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    rw [diagonalMapHom_apply, mem_twistedCommutant_iff]
    simp [diagonal_map, mul_comm]
  · have hg (i j) : d i * σ (g i j) = d j * g i j := by
      simpa [mul_comm] using (congrFun (congrFun (mem_twistedCommutant_iff.1 hg) i) j).symm
    choose f hf using fun i ↦ hσ (g i i) (hd i (hg i i))
    refine ⟨f, Matrix.ext fun i j ↦ ?_⟩
    rw [diagonalMapHom_apply]
    obtain rfl | hij := eq_or_ne i j
    · simp [hf]
    · simp [hij, h i j hij _ (hg i j)]

variable [FaithfulSMul F E]

/-- **The twisted commutant of a diagonal matrix.** Suppose that every element of `E` fixed by `σ`
comes from `F`, that the entries `d i` of a diagonal matrix are not zero divisors, and that for
`i ≠ j` the equation `d i * σ x = d j * x` has only the solution `x = 0`. Then the twisted commutant
consists of the diagonal matrices with entries in `F`. -/
noncomputable def diagonalEquivTwistedCommutant
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F E)) (hd : ∀ i, IsLeftRegular (d i))
    (h : ∀ i j, i ≠ j → ∀ x, d i * σ x = d j * x → x = 0) :
    (ι → F) ≃ₐ[F] twistedCommutant σ (diagonal d) :=
  (diagonalMapHom F E ι).equivOfRangeEq diagonalMapHom_injective (range_diagonalMapHom hσ hd h)

/-- The matrix attached to `f` by `Matrix.diagonalEquivTwistedCommutant` is the diagonal matrix with
entries `f i`. -/
@[simp]
theorem coe_diagonalEquivTwistedCommutant_apply
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F E)) (hd : ∀ i, IsLeftRegular (d i))
    (h : ∀ i j, i ≠ j → ∀ x, d i * σ x = d j * x → x = 0) (f : ι → F) :
    (diagonalEquivTwistedCommutant hσ hd h f : Matrix ι ι E) =
      diagonal fun i ↦ algebraMap F E (f i) := by
  rw [diagonalEquivTwistedCommutant, AlgHom.coe_equivOfRangeEq_apply, diagonalMapHom_apply]

/-- The family attached to a matrix `G` by `Matrix.diagonalEquivTwistedCommutant` consists of the
diagonal entries of `G`, which come from `F`. -/
@[simp]
theorem algebraMap_diagonalEquivTwistedCommutant_symm_apply
    (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap F E)) (hd : ∀ i, IsLeftRegular (d i))
    (h : ∀ i j, i ≠ j → ∀ x, d i * σ x = d j * x → x = 0) (G : twistedCommutant σ (diagonal d))
    (i : ι) :
    algebraMap F E ((diagonalEquivTwistedCommutant hσ hd h).symm G i) = (G : Matrix ι ι E) i i := by
  obtain ⟨f, rfl⟩ := (diagonalEquivTwistedCommutant hσ hd h).surjective G
  simp

end Diagonal

end Matrix
