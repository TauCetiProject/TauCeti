/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
import TauCeti.Algebra.AlgebraicGroup.CharacterValue
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Splitting
import TauCeti.Algebra.Coalgebra.Comodule.Weight.PointsAction
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Neat powers of points of split groups

Let `H` be a commutative Hopf algebra over a field `k`, the coordinate algebra of an affine group
`G`, and let `L` be a field over `k` such that `L ⊗[k] H` is spanned by its group-like elements:
`G` is diagonalizable over `L`, as a torus split by `L` is. The eigenvalues of an `L`-point `g` of
`G` on any representation are then the values `χ(g) ∈ Lˣ` of the characters `χ` of `G` defined over
`L` (`TauCeti.Comodule.exists_algebraMap_liftEquiv_eq_of_hasEigenvalue_endOfPoint`), so the
eigenvalues of `g ^ m` are the `m`-th powers `χ(g) ^ m`. If `m` kills every root of unity of `L`,
an eigenvalue of `g ^ m` of finite order is `χ(g) ^ m` with `χ(g)` a root of unity, hence equals
`1`: the point `g ^ m` is neat, in any field `K` containing `L`.

For a number field `L` the roots of unity of `L` form a finite group of order
`NumberField.Units.torsionOrder L`, the number `#μ(L)` of roots of unity in `L`. So for a torus
over `ℚ` split by `L`, the `#μ(L)`-th power of every rational point is neat. Since every group of
multiplicative type over a number field splits over a finite extension, there is a single exponent
`m > 0` whose powers of all rational points are neat. This is the exponent through which Kisin,
Madapusi Pera and Shin pass from Weil points of a torus to neat ones in their density argument.

The exponent cannot be `1`: `-1` is a rational point of `𝔾ₘ` whose eigenvalue `-1` has order `2`,
and for `𝔾ₘ` over `ℚ` the exponent `#μ(ℚ) = 2` works.

## Main declarations

* `TauCeti.HopfAlgebra.eigenvalueSubgroup_ofLinearEquiv_pointsAction_mapValue_pow_le`: the
  eigenvalues of `g ^ m` are `m`-th powers of elements of `Lˣ`.
* `TauCeti.HopfAlgebra.isNeatPoint_mapValue_pow_of_span_groupLike`: if `m` kills the roots of
  unity of `L`, then `g ^ m` is neat.
* `TauCeti.HopfAlgebra.isNeatPoint_mapValue_pow_torsionOrder`: for a number field `L`, the power
  `g ^ #μ(L)` is neat.
* `TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_pos_forall_isNeatPoint_pow`: for a group
  of multiplicative type over a number field there is `m > 0` such that `γ ^ m` is neat for every
  rational point `γ`.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math.
  J. 171 (2022), proof of Lemma 2.2.10.
* A. Borel, *Introduction aux groupes arithmétiques*, §17.1.
-/

public section

open WithConv LinearMap
open scoped TensorProduct

namespace TauCeti.HopfAlgebra

universe u v x

section Split

variable {k : Type u} {H : Type v} {L : Type*} {K : Type x} [Field k] [CommRing H]
  [_root_.HopfAlgebra k H] [Field L] [Algebra k L] [Field K] [Algebra k K] [Algebra L K]
  [IsScalarTower k L K]

/-- **Eigenvalues of powers of points of a split group.** If `L ⊗[k] H` is spanned by its
group-like elements, then for an `L`-point `g`, viewed as a `K`-point, every eigenvalue of `g ^ m`
on a finite-dimensional comodule is the `m`-th power of an element of `Lˣ`, namely of the value of
a character over `L` at `g`. -/
theorem eigenvalueSubgroup_ofLinearEquiv_pointsAction_mapValue_pow_le
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (M : FGComoduleCat.{u, v, u} k H) (g : WithConv (H →ₐ[k] L)) (m : ℕ) :
    GeneralLinearGroup.eigenvalueSubgroup (GeneralLinearGroup.ofLinearEquiv
        (Comodule.pointsAction M (AlgHom.mapValue (IsScalarTower.toAlgHom k L K) g ^ m))) ≤
      (Units.map (algebraMap L K : L →* K)).range.map (powMonoidHom m) := by
  rw [eigenvalueSubgroup_ofLinearEquiv_pointsAction, Subgroup.closure_le]
  intro z hz
  rw [Set.mem_ofPred_eq, ← map_pow, AlgHom.mapValue_apply, ofConv_toConv] at hz
  obtain ⟨ψ, hψ⟩ :=
    Comodule.exists_algebraMap_liftEquiv_eq_of_hasEigenvalue_endOfPoint hspan (g ^ m).ofConv hz
  -- The value of `ψ` at `g ^ m` is the `m`-th power of its value at `g`.
  have hpow := congrArg Units.val
    (map_pow (ψ.characterValue L) (AlgHom.baseChangePointsMulEquiv g) m)
  rw [← map_pow] at hpow
  simp only [GroupLike.val_characterValue, AlgHom.baseChangePointsMulEquiv_apply_ofConv,
    Units.val_pow_eq_pow_val] at hpow
  refine ⟨Units.map (algebraMap L K : L →* K)
    (ψ.characterValue L (AlgHom.baseChangePointsMulEquiv g)), ⟨_, rfl⟩, Units.ext ?_⟩
  simp [← hψ, hpow]

/-- **Powers killing the roots of unity of a splitting field are neat.** Let `L ⊗[k] H` be spanned
by its group-like elements, so that the group splits over `L`, and let `m` kill every element of
finite order of `Lˣ`. Then for every `L`-point `g` the power `g ^ m`, viewed as a point with
values in any field `K` over `L`, is neat. -/
theorem isNeatPoint_mapValue_pow_of_span_groupLike
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    {m : ℕ} (hm : ∀ a : Lˣ, IsOfFinOrder a → a ^ m = 1) (g : WithConv (H →ₐ[k] L)) :
    IsNeatPoint (AlgHom.mapValue (IsScalarTower.toAlgHom k L K) g ^ m) := by
  rw [isNeatPoint_def]
  refine fun M ↦ GeneralLinearGroup.isNeat_iff.mpr fun z hz hfin ↦ ?_
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ :=
    eigenvalueSubgroup_ofLinearEquiv_pointsAction_mapValue_pow_le hspan M g m hz
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  -- `a ^ m` has finite order, hence so does `a`, which is then killed by `m`.
  have ha : IsOfFinOrder a := (Units.map_injective (algebraMap L K).injective).isOfFinOrder_iff.mp
    (hfin.of_pow hm0.ne')
  rw [powMonoidHom_apply, ← map_pow, hm a ha, map_one]

/-- **The number of roots of unity of a splitting number field is a neat exponent.** If the group
splits over a number field `L`, then for every `L`-point `g` the power `g ^ #μ(L)`, where
`#μ(L) = NumberField.Units.torsionOrder L` is the number of roots of unity in `L`, is neat. In
particular this applies to every rational point of a torus over `ℚ` split by `L`. -/
theorem isNeatPoint_mapValue_pow_torsionOrder
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[k] H))) = ⊤)
    (g : WithConv (H →ₐ[k] L)) :
    IsNeatPoint (AlgHom.mapValue (IsScalarTower.toAlgHom k L K) g ^
      NumberField.Units.torsionOrder L) :=
  isNeatPoint_mapValue_pow_of_span_groupLike hspan (fun a ha ↦ Units.ext <| by
    simpa using NumberField.Units.pow_torsionOrder_eq_one_of_isOfFinOrder
      (Units.isOfFinOrder_val.mpr ha)) g

end Split

/-- **A uniform neat exponent for groups of multiplicative type.** For a finite-type group of
multiplicative type over a number field `k`, for instance a torus, there is `m > 0` such that for
every rational point `γ` the power `γ ^ m`, viewed as a point over an algebraically closed field
`K`, is neat. One can take for `m` the number of roots of unity of a finite splitting field. -/
theorem _root_.TauCeti.multiplicativeTypeCommHopfAlgProperty.exists_pos_forall_isNeatPoint_pow
    {k : Type u} [Field k] [NumberField k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (K : Type*) [Field K] [Algebra k K] [IsAlgClosed K] :
    ∃ m : ℕ, 0 < m ∧ ∀ γ : WithConv (H →ₐ[k] k),
      IsNeatPoint (AlgHom.mapValue (Algebra.ofId k K) γ ^ m) := by
  -- Split the group over a finite extension `L` of `k` inside the algebraic closure, and embed
  -- the algebraic closure into `K`.
  obtain ⟨L, hfin, hL⟩ := hH.exists_finiteDimensional_groupLikeSpanned_baseChange
  have hspan := Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.mp
    ((DiagonalizableGroup.groupLikeSpannedProperty_iff L _).mp hL)
  let ι : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
  let _ : Algebra L K := (ι.comp L.val).toRingHom.toAlgebra
  have : IsScalarTower k L K := IsScalarTower.of_algHom (ι.comp L.val)
  have : NumberField L := .of_module_finite k L
  refine ⟨NumberField.Units.torsionOrder L, NumberField.Units.torsionOrder_pos L, fun γ ↦ ?_⟩
  simpa only [AlgHom.mapValue_mapValue_ofId] using
    isNeatPoint_mapValue_pow_torsionOrder (K := K) hspan (AlgHom.mapValue (Algebra.ofId k L) γ)

end TauCeti.HopfAlgebra
