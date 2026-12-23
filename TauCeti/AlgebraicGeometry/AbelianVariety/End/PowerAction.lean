/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Matrix
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Equivariant
public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
public import Mathlib.FieldTheory.IntermediateField.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The power construction and primitive abelian varieties of `GL₂`-type

Let `F` be a commutative `ℚ`-algebra acting on an abelian variety `B` through its rational
endomorphism algebra, by `ι : F →ₐ[ℚ] End0 B`, and let `E` be an `F`-algebra with a finite
`F`-basis `b` indexed by `n`. Multiplication by `x : E` is `F`-linear, with matrix
`Algebra.leftMulMatrix b x` in the basis `b`. Applying `ι` to its entries gives an `n × n` matrix
over `End0 B`, that is, a rational endomorphism of the power `Bⁿ = ∏ᶜ fun _ : n ↦ B` by
`AbelianVariety.end0PiAlgEquivMatrix`. This is the regular action
`AbelianVariety.powerAction B ι b : E →ₐ[ℚ] End0 Bⁿ`, written `E ⊗_F B` by Ribet. Its matrix entry
`(i, j)` at `x` is `ι` of the `i`-th coordinate of `x * b j`; a nonzero integer multiple of it is an
integral endomorphism of `Bⁿ` whose components between the factors are the corresponding multiples
of these entries.

When `F` and `E` are fields and `B` is of `GL₂(F)`-type, that is `[F : ℚ] = dim B`, the power
`Bⁿ` has dimension `[E : F] · dim B = [E : ℚ]`, so `E ⊗_F B` is of `GL₂(E)`-type. Its equivariant
isogeny class does not depend on the basis: a change of basis matrix, with entries in `F`, acts
through `ι` as an equivariant rational isomorphism between the two power actions.

An action `ι : E →ₐ[ℚ] End0 A` of a field `E` is primitive when it is not equivariantly isogenous
to any power construction `E ⊗_F B` with `F ⊆ E` an intermediate field, `B` of `GL₂(F)`-type and
`[E : F] > 1`. Primitivity is invariant under equivariant isogeny, a power construction with
`[E : F] > 1` is not primitive, and every action on a simple abelian variety is primitive in
characteristic zero: the rational endomorphism algebra of a simple abelian variety is a division
algebra, whereas that of a power with at least two factors of a positive-dimensional abelian
variety is a matrix algebra with zero divisors. Ribet proves the converse for actions of
`GL₂`-type: a primitive abelian variety of `GL₂`-type is simple.

## Main declarations

* `AbelianVariety.powerAction B ι b`: the regular action of `E` on `∏ᶜ fun _ : n ↦ B`.
* `AbelianVariety.end0PiAlgEquivMatrix_powerAction_apply`: its matrix entries.
* `AbelianVariety.exists_zsmul_powerAction_eq`: its integral description with a common
  denominator.
* `AbelianVariety.finrank_eq_dim_piObj`: the power of an abelian variety of `GL₂(F)`-type indexed by
  an `F`-basis of `E` is of `GL₂(E)`-type.
* `AbelianVariety.equivariantlyIsogenous_powerAction`: the power constructions for two bases are
  equivariantly isogenous.
* `AbelianVariety.IsPrimitive`: primitivity of an action.
* `AbelianVariety.EquivariantlyIsogenous.isPrimitive_iff`: primitivity is invariant under
  equivariant isogeny.
* `AbelianVariety.not_isPrimitive_powerAction`: the power construction with `[E : F] > 1` is not
  primitive.
* `AbelianVariety.not_isSimple_of_comp_eq_id`: an abelian variety having a power with at least two
  factors of a positive-dimensional abelian variety as a retract with rational coefficients is not
  simple.
* `AbelianVariety.not_isSimple_piObj_const`: a power with at least two factors is not simple.
* `AbelianVariety.IsSimple.isPrimitive`: in characteristic zero every action on a simple abelian
  variety is primitive.

## References

* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2.
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v w

variable {K : Type u} [Field K]

open CoefficientHom

noncomputable section

/-! ### The regular action on a power -/

section PowerAction

variable (B : AbelianVariety K) {F : Type*} [CommRing F] [Algebra ℚ F]
  {E : Type*} [Ring E] [Algebra F E] [Algebra ℚ E] [IsScalarTower ℚ F E]
  {n : Type v} [Fintype n] [DecidableEq n]

/-- The regular action `E ⊗_F B` of an `F`-algebra `E` with a finite `F`-basis `b` on the power
`∏ᶜ fun _ : n ↦ B`, for an action `ι` of `F` on `B` through rational endomorphisms. An element
`x : E` acts through the matrix of multiplication by `x` in the basis `b`, with entries in `F`
acting through `ι`, as a matrix over `End0 B`. -/
def powerAction (ι : F →ₐ[ℚ] End0 B) (b : Module.Basis n F E) :
    E →ₐ[ℚ] End0 (∏ᶜ fun _ : n ↦ B) :=
  ((end0PiAlgEquivMatrix B n).symm.toAlgHom.comp ι.mapMatrix).comp
    ((Algebra.leftMulMatrix b).restrictScalars ℚ)

variable {B}

/-- The rational endomorphism of a power by an element `x` of `E` is the matrix of multiplication
by `x` in the basis `b`, with its entries in `F` acting through `ι`. -/
lemma powerAction_apply (ι : F →ₐ[ℚ] End0 B) (b : Module.Basis n F E) (x : E) :
    powerAction B ι b x = (end0PiAlgEquivMatrix B n).symm ((Algebra.leftMulMatrix b x).map ι) :=
  (rfl)

/-- The entry `(i, j)` of the matrix of the action of `x : E` on the power is `ι` of the `i`-th
coordinate of `x * b j` in the basis `b`. -/
@[simp]
lemma end0PiAlgEquivMatrix_powerAction_apply (ι : F →ₐ[ℚ] End0 B) (b : Module.Basis n F E)
    (x : E) (i j : n) :
    end0PiAlgEquivMatrix B n (powerAction B ι b x) i j = ι (b.repr (x * b j) i) := by
  rw [powerAction_apply, AlgEquiv.apply_symm_apply, Matrix.map_apply,
    Algebra.leftMulMatrix_eq_repr_mul]

/-- On the scalars `F ⊆ E`, the power construction is the diagonal action of `F` on the factors
of the power. -/
lemma powerAction_algebraMap (ι : F →ₐ[ℚ] End0 B) (b : Module.Basis n F E) (c : F) :
    powerAction B ι b (algebraMap F E c) =
      (end0PiAlgEquivMatrix B n).symm (Matrix.diagonal fun _ ↦ ι c) := by
  rw [powerAction_apply, AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map
    (map_zero ι)]
  simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- **Integral description of the power construction.** For every `x : E`, some nonzero integer
`m` makes `m` times the action of `x` an integral endomorphism `a` of the power whose component
from the `j`-th factor to the `i`-th factor is, rationally, `m` times `ι` of the `i`-th coordinate
of `x * b j`. -/
theorem exists_zsmul_powerAction_eq (ι : F →ₐ[ℚ] End0 B) (b : Module.Basis n F E) (x : E) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ a : End (∏ᶜ fun _ : n ↦ B),
      (1 : ℚ) ⊗ₜ[ℤ] a = m • powerAction B ι b x ∧
        ∀ i j, (1 : ℚ) ⊗ₜ[ℤ] endPiRingEquivMatrix B n a i j = m • ι (b.repr (x * b j) i) := by
  obtain ⟨m, g, hm, hg⟩ :=
    exists_zsmul_eq_ofHom ((endEquiv ℚ (∏ᶜ fun _ : n ↦ B)).symm (powerAction B ι b x))
  have ha := one_tmul_ofHom_eq_zsmul_iff.mpr hg
  refine ⟨m, hm, End.ofHom g, ha, fun i j ↦ ?_⟩
  rw [← end0PiAlgEquivMatrix_tmul_apply, ha, map_zsmul, Matrix.smul_apply,
    end0PiAlgEquivMatrix_powerAction_apply]

/-- **Independence of the basis.** The power constructions for two `F`-bases of `E`, indexed by the
same type, are equivariantly isogenous: the change of basis matrix, with entries in `F` acting
through `ι`, is an equivariant rational automorphism of the power. -/
theorem equivariantlyIsogenous_powerAction (ι : F →ₐ[ℚ] End0 B) (b b' : Module.Basis n F E) :
    EquivariantlyIsogenous (powerAction B ι b) (powerAction B ι b') := by
  -- Matrices over `F` act on the power through `ι`; the power constructions factor through this.
  let Φ : Matrix n n F →ₐ[ℚ] End0 (∏ᶜ fun _ : n ↦ B) :=
    (end0PiAlgEquivMatrix B n).symm.toAlgHom.comp ι.mapMatrix
  have hΦ (c : Module.Basis n F E) (x : E) :
      powerAction B ι c x = Φ (Algebra.leftMulMatrix c x) := (rfl)
  have hinv (c c' : Module.Basis n F E) :
      comp ((endEquiv ℚ _).symm (Φ (c'.toMatrix c))) ((endEquiv ℚ _).symm (Φ (c.toMatrix c'))) =
        id ℚ (∏ᶜ fun _ : n ↦ B) := by
    rw [← endEquiv_symm_mul, ← map_mul Φ, Module.Basis.toMatrix_mul_toMatrix_flip]
    exact (congrArg _ Φ.toRingHom.map_one).trans (endEquiv_symm_one _)
  refine equivariantlyIsogenous_iff.mpr ⟨(endEquiv ℚ _).symm (Φ (b'.toMatrix b)),
    (endEquiv ℚ _).symm (Φ (b.toMatrix b')), hinv b b', hinv b' b,
    isEquivariant_iff.mpr fun x ↦ ?_⟩
  -- Both products are the matrix of multiplication by `x` from the basis `b` to the basis `b'`.
  have hx : b'.toMatrix b * Algebra.leftMulMatrix b x =
      Algebra.leftMulMatrix b' x * b'.toMatrix b := by
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      basis_toMatrix_mul_linearMap_toMatrix, linearMap_toMatrix_mul_basis_toMatrix]
  rw [intertwines_iff, ← endEquiv_symm_mul, ← endEquiv_symm_mul, hΦ, hΦ, ← map_mul Φ,
    ← map_mul Φ, hx]

end PowerAction

/-- **The power construction is of `GL₂`-type.** If `B` is of `GL₂(F)`-type, that is
`[F : ℚ] = dim B`, then the power of `B` indexed by an `F`-basis of an `F`-vector space `E` has
dimension `dim_ℚ E`. -/
theorem finrank_eq_dim_piObj {B : AbelianVariety K} {F : Type*} [Field F] [Algebra ℚ F]
    {E : Type*} [AddCommGroup E] [Module F E] [Module ℚ E] [IsScalarTower ℚ F E] {n : Type v}
    [Finite n]
    (b : Module.Basis n F E) (hB : (Module.finrank ℚ F : WithBot ℕ∞) = B.dim) :
    (Module.finrank ℚ E : WithBot ℕ∞) = (∏ᶜ fun _ : n ↦ B).dim := by
  have := Module.Free.of_basis b
  rw [dim_piObj_const, ← hB, ← Module.finrank_mul_finrank ℚ F E,
    Module.finrank_eq_nat_card_basis b, mul_comm, Nat.cast_mul]

/-! ### Primitive actions -/

section Primitive

variable {A : AbelianVariety K} {E : Type w} [Field E] [Algebra ℚ E]

/-- An action `ι` of a field `E` on an abelian variety through rational endomorphisms is primitive
when it is not equivariantly isogenous to a power construction `E ⊗_F B` with `[E : F] > 1`. Here
`F` ranges over the intermediate fields of `E / ℚ`, `B` over the abelian varieties of
`GL₂(F)`-type, that is with `[F : ℚ] = dim B`, with an action `ιF` of `F`, and the power is indexed
by an `F`-basis of `E`. By `AbelianVariety.equivariantlyIsogenous_powerAction` the choice of basis
does not matter. -/
def IsPrimitive (ι : E →ₐ[ℚ] End0 A) : Prop :=
  ∀ (F : IntermediateField ℚ E) (B : AbelianVariety K) (ιF : F →ₐ[ℚ] End0 B)
    (b : Module.Basis (Fin (Module.finrank F E)) F E),
    (Module.finrank ℚ F : WithBot ℕ∞) = B.dim →
      EquivariantlyIsogenous ι (powerAction B ιF b) → Module.finrank F E ≤ 1

/-- Unfold primitivity: every power construction equivariantly isogenous to the action has
`[E : F] ≤ 1`. -/
lemma isPrimitive_iff {ι : E →ₐ[ℚ] End0 A} :
    IsPrimitive ι ↔ ∀ (F : IntermediateField ℚ E) (B : AbelianVariety K) (ιF : F →ₐ[ℚ] End0 B)
      (b : Module.Basis (Fin (Module.finrank F E)) F E),
      (Module.finrank ℚ F : WithBot ℕ∞) = B.dim →
        EquivariantlyIsogenous ι (powerAction B ιF b) → Module.finrank F E ≤ 1 :=
  Iff.rfl

/-- **Primitivity is invariant under equivariant isogeny.** -/
theorem EquivariantlyIsogenous.isPrimitive_iff {A' : AbelianVariety K} {ι : E →ₐ[ℚ] End0 A}
    {ι' : E →ₐ[ℚ] End0 A'} (h : EquivariantlyIsogenous ι ι') :
    IsPrimitive ι ↔ IsPrimitive ι' := by
  simp only [AbelianVariety.isPrimitive_iff, equivariantlyIsogenous_congr_left h]

/-- A power construction `E ⊗_F B` with `[E : F] > 1` and `B` of `GL₂(F)`-type is not
primitive. -/
theorem not_isPrimitive_powerAction {F : IntermediateField ℚ E} {B : AbelianVariety K}
    (ιF : F →ₐ[ℚ] End0 B) (b : Module.Basis (Fin (Module.finrank F E)) F E)
    (hB : (Module.finrank ℚ F : WithBot ℕ∞) = B.dim) (hF : 1 < Module.finrank F E) :
    ¬ IsPrimitive (powerAction B ιF b) :=
  fun h ↦ (isPrimitive_iff.mp h F B ιF b hB (.refl _)).not_gt hF

/-- **A simple abelian variety has no nontrivial power as a factor up to isogeny.** In
characteristic zero, let `B` be a positive-dimensional abelian variety and `n` an index type with at
least two elements. If the power `∏ᶜ fun _ : n ↦ B` is a retract of `A` with rational coefficients,
through `g : Bⁿ → A` and `f : A → Bⁿ` with `f ∘ g = id`, as happens when `A` and `Bⁿ` are isogenous,
then `A` is not simple: the rational endomorphism algebra of `A` is a division algebra, whereas two
distinct diagonal matrix units are nonzero rational endomorphisms of the power with product zero,
and conjugation by `f` and `g` embeds these multiplicatively into the endomorphisms of `A`. -/
theorem not_isSimple_of_comp_eq_id [CharZero K] {B : AbelianVariety K} {n : Type v} [Finite n]
    (hn : 1 < Nat.card n) (hB : B.dim ≠ 0) {f : CoefficientHom ℚ A (∏ᶜ fun _ : n ↦ B)}
    {g : CoefficientHom ℚ (∏ᶜ fun _ : n ↦ B) A} (hgf : comp g f = id ℚ _) : ¬ IsSimple A := by
  classical
  intro hA
  have := Fintype.ofFinite n
  have := nontrivial_end0 hB
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  let X := ∏ᶜ fun _ : n ↦ B
  -- Conjugation by `f` carries rational endomorphisms of the power to those of `A`.
  let c (y : End0 X) : End0 A := endEquiv ℚ A (comp f (comp ((endEquiv ℚ X).symm y) g))
  have hc_mul (y z : End0 X) : c y * c z = c (y * z) := by
    simp only [c, ← endEquiv_comp, endEquiv_symm_mul, comp_assoc]
    rw [← comp_assoc g f, hgf, id_comp]
  have hc_ne (y : End0 X) (hy : y ≠ 0) : c y ≠ 0 := by
    intro h
    refine hy ((endEquiv ℚ X).symm.injective ?_)
    have h' : comp f (comp ((endEquiv ℚ X).symm y) g) = 0 :=
      (endEquiv ℚ A).injective (by rw [map_zero]; exact h)
    calc (endEquiv ℚ X).symm y = comp g (comp (comp f (comp ((endEquiv ℚ X).symm y) g)) f) := by
          rw [comp_assoc, comp_assoc, hgf, comp_id, ← comp_assoc, hgf, id_comp]
      _ = (endEquiv ℚ X).symm 0 := by
          rw [h', map_zero, LinearMap.zero_apply, map_zero, map_zero]
  -- The images of two distinct diagonal matrix units are nonzero with product zero.
  let e (k : n) : End0 X := (end0PiAlgEquivMatrix B n).symm (Matrix.single k k 1)
  have he (k : n) : e k ≠ 0 := by
    intro h
    have h' : Matrix.single k k (1 : End0 B) = 0 :=
      (end0PiAlgEquivMatrix B n).symm.injective (h.trans (map_zero _).symm)
    exact (NeZero.one (M₀ := End0 B)).out
      ((Matrix.single_apply_same k k (1 : End0 B)).symm.trans (congrFun₂ h' k k))
  have hprod : c (e i) * c (e j) = 0 := by
    have h0 : e i * e j = 0 := by
      rw [← map_mul]
      exact (congrArg _ (Matrix.single_mul_single_of_ne (α := End0 B) (h := hij) ..)).trans
        (map_zero _)
    simp only [hc_mul, h0, c, map_zero, LinearMap.zero_apply]
  exact hc_ne _ (he j)
    (((hA.isUnit_of_ne_zero (hc_ne _ (he i))).mul_right_eq_zero (M₀ := End0 A)).mp hprod)

/-- In characteristic zero, a power of an abelian variety with at least two factors is not
simple. -/
theorem not_isSimple_piObj_const [CharZero K] {B : AbelianVariety K} {n : Type v} [Finite n]
    (hn : 1 < Nat.card n) : ¬ IsSimple (∏ᶜ fun _ : n ↦ B) := by
  rcases eq_or_ne B.dim 0 with hB | hB
  · exact fun h ↦ h.dim_ne_zero (by rw [dim_piObj_const, hB, mul_zero])
  · exact not_isSimple_of_comp_eq_id hn hB (id_comp _)

/-- **Simple abelian varieties are primitive.** In characteristic zero, every action of a field on
a simple abelian variety through rational endomorphisms is primitive. -/
theorem IsSimple.isPrimitive [CharZero K] (hA : IsSimple A) (ι : E →ₐ[ℚ] End0 A) :
    IsPrimitive ι := by
  intro F B ιF b _ h
  obtain ⟨f, g, hfg, hgf, -⟩ := equivariantlyIsogenous_iff.mp h
  by_contra hF
  rcases eq_or_ne B.dim 0 with hB0 | hB0
  · -- The power of `B` is zero, so the identity of `A` factors through zero, whereas `End0 A` is
    -- nontrivial.
    have hZ : IsZero (∏ᶜ fun _ : Fin (Module.finrank F E) ↦ B) :=
      (isZero_iff_dim_eq_zero _).mpr (by rw [dim_piObj_const, hB0, mul_zero])
    have : Subsingleton (Additive (A ⟶ ∏ᶜ fun _ : Fin (Module.finrank F E) ↦ B)) :=
      ⟨fun _ _ ↦ Additive.toMul.injective (hZ.eq_of_tgt _ _)⟩
    have := nontrivial_end0 hA.dim_ne_zero
    refine (NeZero.one (M₀ := End0 A)).out ((endEquiv_id (R := ℚ) A).symm.trans ?_)
    rw [← hfg, Subsingleton.elim f 0, map_zero, LinearMap.zero_apply, map_zero]
  · exact not_isSimple_of_comp_eq_id (by simpa using not_le.mp hF) hB0 hgf hA

end Primitive

end

end TauCeti.AlgebraicGeometry.AbelianVariety
