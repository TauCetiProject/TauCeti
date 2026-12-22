/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.PrimeWeilPoint
public import TauCeti.Algebra.Coalgebra.Comodule.Weight.PointsAction
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Prime-Weil points of groups of multiplicative type

Let `H` be a Hopf algebra over `ℚ`, the coordinate algebra of an affine group `G`, and let `l` be
a natural number. Write `ℚ^al` for the algebraic closure of `ℚ`. A geometric character of `G` is a
group-like element `χ` of `ℚ^al ⊗[ℚ] H`; its value at a rational point `γ ∈ G(ℚ)` is the value at
the image of `γ` in `G(ℚ^al)`, a unit of `ℚ^al`.

When `G` is of multiplicative type, for instance a torus, the geometric characters span
`ℚ^al ⊗[ℚ] H`. This file proves that a rational point `γ` of such a group is an `l`-Weil point
(`TauCeti.HopfAlgebra.IsPrimeWeilPoint`) exactly when the value of every geometric character at
`γ` is an `l`-Weil number. The eigenvalues of `γ` in all finite-dimensional representations are
exactly these character values: every eigenvalue is the value of a character on a weight space of
the scalar-extended representation, and every character value is an eigenvalue on a
finite-dimensional subrepresentation of the regular representation
(`TauCeti.Comodule.exists_liftEquiv_eq_of_hasEigenvalue_endOfPoint` and
`TauCeti.Comodule.exists_hasEigenvalue_endOfPoint_liftEquiv`). Since `l`-Weil numbers are
preserved and reflected by field homomorphisms, reading eigenvalues in `ℚ^al` rather than `ℂ` makes
no difference.

On a torus over `ℚ` this is the criterion through which `l`-Weil points are compared with
`l`-units: both conditions become conditions on the character values `χ(γ)`.

## Main declarations

* `TauCeti.HopfAlgebra.isPrimeWeilPoint_iff_forall_characterValue`: when the group-like elements
  span `ℚ^al ⊗[ℚ] H`, a rational point is an `l`-Weil point exactly when every geometric character
  value at it is an `l`-Weil number.
* `TauCeti.HopfAlgebra.isPrimeWeilPoint_iff_forall_characterValue_of_multiplicativeType`: the
  same criterion for a finite-type group of multiplicative type, in particular for a torus.
* `TauCeti.HopfAlgebra.IsPrimeWeilPoint.mul_of_groupLikeSetSpan`,
  `TauCeti.HopfAlgebra.primeWeilPointSubgroup`: on such a group the `l`-Weil points are closed
  under products, so they form a subgroup of the rational points. Without the spanning hypothesis
  this can fail: in `GL₂(ℚ)` the unipotent matrices `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` are
  `l`-Weil points, while their product has the eigenvalues `(3 ± √5) / 2`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), §2.2.1 and proof of Lemma 2.2.4.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 12.12.
-/

public section

open WithConv Polynomial
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

variable {l : ℕ} {H : Type} [Ring H] [_root_.HopfAlgebra ℚ H]

/-- **Prime-Weil points by character values.** Let `H` be a Hopf algebra over `ℚ` whose scalar
extension `ℚ^al ⊗[ℚ] H` is spanned by its group-like elements, the geometric characters. A rational
point `γ` is an `l`-Weil point exactly when the value of every geometric character at the image
of `γ` in `G(ℚ^al)` is an `l`-Weil number, of a weight that may depend on the character. -/
theorem isPrimeWeilPoint_iff_forall_characterValue
    (hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤)
    {γ : WithConv (H →ₐ[ℚ] ℚ)} :
    IsPrimeWeilPoint l γ ↔ ∀ χ : GroupLike (AlgebraicClosure ℚ) (AlgebraicClosure ℚ ⊗[ℚ] H),
      ∃ w : ℤ, IsPrimeWeilNumber l w (χ.characterValue (AlgebraicClosure ℚ)
        (AlgHom.baseChangePointsMulEquiv
          (AlgHom.mapValue (Algebra.ofId ℚ (AlgebraicClosure ℚ)) γ)) : AlgebraicClosure ℚ) := by
  -- Eigenvalues are read in `ℚ^al` through the `ℚ^al`-point `f`, and compared with complex
  -- eigenvalues through an embedding `ι : ℚ^al → ℂ`.
  simp only [GroupLike.val_characterValue, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    AlgHom.mapValue_apply]
  rw [isPrimeWeilPoint_def]
  set f : H →ₐ[ℚ] AlgebraicClosure ℚ := (Algebra.ofId ℚ (AlgebraicClosure ℚ)).comp γ.ofConv
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  constructor
  · intro hγ χ
    obtain ⟨N, _, hN⟩ := Comodule.exists_hasEigenvalue_endOfPoint_liftEquiv f χ
    rw [← Comodule.mem_aroots_charpoly_endOfPoint_iff] at hN
    obtain ⟨w, hw⟩ := hγ N (ι (AlgHom.liftEquiv ℚ (AlgebraicClosure ℚ) H _ f χ)) <| by
      rw [mem_aroots] at hN ⊢
      exact ⟨hN.1, by rw [aeval_algHom_apply, hN.2, map_zero]⟩
    exact ⟨w, (isPrimeWeilNumber_map_iff ι).mp hw⟩
  · intro hχ M _ _ _ _ α hα
    -- The characteristic polynomial splits over `ℚ^al`, so `α` is the image under `ι` of a root
    -- `β` in `ℚ^al`.
    have hsplit : ((Comodule.endOfPoint M γ.ofConv).charpoly.map
        (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    obtain ⟨β, hβ, rfl⟩ : α ∈ ι '' (Comodule.endOfPoint M γ.ofConv).charpoly.rootSet _ := by
      rw [hsplit.image_rootSet ι, mem_rootSet', ← mem_aroots']
      exact hα
    rw [mem_rootSet', ← mem_aroots', Comodule.mem_aroots_charpoly_endOfPoint_iff] at hβ
    obtain ⟨χ, rfl⟩ := Comodule.exists_liftEquiv_eq_of_hasEigenvalue_endOfPoint hH f hβ
    obtain ⟨w, hw⟩ := hχ χ
    exact ⟨w, (isPrimeWeilNumber_map_iff ι).mpr hw⟩

/-- **Prime-Weil points of a group of multiplicative type.** For a finite-type affine group `G`
of multiplicative type over `ℚ`, for instance a torus, a rational point is an `l`-Weil point
exactly when the value of every geometric character at it is an `l`-Weil number. -/
theorem isPrimeWeilPoint_iff_forall_characterValue_of_multiplicativeType
    {G : FiniteTypeCommHopfAlgCat.{0, 0} ℚ} (hG : multiplicativeTypeCommHopfAlgProperty ℚ G)
    {γ : WithConv (G.obj →ₐ[ℚ] ℚ)} :
    IsPrimeWeilPoint l γ ↔ ∀ χ : TauCeti.CommHopfAlgCat.geometricCharacterGroup G.obj,
      ∃ w : ℤ, IsPrimeWeilNumber l w (χ.characterValue (AlgebraicClosure ℚ)
        (AlgHom.baseChangePointsMulEquiv
          (AlgHom.mapValue (Algebra.ofId ℚ (AlgebraicClosure ℚ)) γ)) : AlgebraicClosure ℚ) :=
  isPrimeWeilPoint_iff_forall_characterValue
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
      ((multiplicativeTypeCommHopfAlgProperty_iff ℚ G).mp hG))

/-- On a group whose geometric characters span `ℚ^al ⊗[ℚ] H`, such as a group of multiplicative
type, the product of two `l`-Weil points is an `l`-Weil point: character values are
multiplicative in the point, and `l`-Weil numbers are closed under products. -/
theorem IsPrimeWeilPoint.mul_of_groupLikeSetSpan
    (hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤)
    {γ δ : WithConv (H →ₐ[ℚ] ℚ)} (hγ : IsPrimeWeilPoint l γ) (hδ : IsPrimeWeilPoint l δ) :
    IsPrimeWeilPoint l (γ * δ) := by
  rw [isPrimeWeilPoint_iff_forall_characterValue hH] at hγ hδ ⊢
  intro χ
  obtain ⟨w, hw⟩ := hγ χ
  obtain ⟨w', hw'⟩ := hδ χ
  exact ⟨w + w', by simpa only [map_mul, Units.val_mul] using hw.mul hw'⟩

variable (l) in
/-- The `l`-Weil points of a group whose geometric characters span `ℚ^al ⊗[ℚ] H`, such as a group of
multiplicative type, form a subgroup of its rational points. -/
def primeWeilPointSubgroup [Fact (1 < l)]
    (hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤) :
    Subgroup (WithConv (H →ₐ[ℚ] ℚ)) where
  carrier := {γ | IsPrimeWeilPoint l γ}
  mul_mem' hγ hδ := hγ.mul_of_groupLikeSetSpan hH hδ
  one_mem' := isPrimeWeilPoint_one Fact.out
  inv_mem' := IsPrimeWeilPoint.inv

/-- A rational point lies in `primeWeilPointSubgroup l hH` exactly when it is an `l`-Weil
point. -/
@[simp]
theorem mem_primeWeilPointSubgroup [Fact (1 < l)]
    {hH : Subcoalgebra.groupLikeSetSpan (R := AlgebraicClosure ℚ)
      (C := AlgebraicClosure ℚ ⊗[ℚ] H) Set.univ = ⊤} {γ : WithConv (H →ₐ[ℚ] ℚ)} :
    γ ∈ primeWeilPointSubgroup l hH ↔ IsPrimeWeilPoint l γ :=
  Iff.rfl

end TauCeti.HopfAlgebra
