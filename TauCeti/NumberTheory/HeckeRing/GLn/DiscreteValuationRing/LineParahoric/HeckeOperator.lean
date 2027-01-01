/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Adjoint
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.RepresentationTheory.HeckeOperator.Retraction

/-!
# The Hecke relation for the stabiliser of a line

Let `R` be a discrete valuation ring with uniformizer `ϖ` and residue field with `q` elements, `K`
a field containing `R` in which `ϖ` maps to `π`, `ι` a finite index type with `n ≥ 2` elements,
`i ∈ ι`, `J ⊆ GL_ι(R)` the stabiliser of the line `k eᵢ` modulo the maximal ideal
(`HeckeRing.GLn.lineParahoric`) and `t = diag(1, …, π, …, 1)` with `π` in position `i`. For a
representation `ρ` of `GL_ι(K)` on a module over a commutative semiring, the double coset operators
`T⁺ = [J t J]` and `T⁻ = [J t⁻¹ J]` act on the `J`-invariant vectors. They satisfy the
**quadratic relation**

`T⁺ T⁻ y = q^{n-2} (y + (q - 1) ∑_{h ∈ GL_ι(R) / J} ρ(h) y)`

(`Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric`): composing
Hecke operators is convolving their functions, and `1_{J t J} ⋆ 1_{J t⁻¹ J}` is
`q^{n-2} (1_J + (q - 1) 1_{GL_ι(R)})` by the count of cosets
`HeckeRing.GLn.sum_indicator_doubleCoset_inv_lineParahoric`. When the index `[GL_ι(R) : J]` is a
unit `u` of the coefficient semiring, for instance over a field of characteristic zero, it reads
`T⁺ T⁻ y = q^{n-2} (y + (qⁿ - 1) e y)` with `e = u⁻¹ ∑_{h ∈ GL_ι(R) / J} ρ(h)` the normalized
relative norm `Representation.relNorm` of `J` in `GL_ι(R)`, which carries the `J`-invariant
vectors onto the vectors fixed by `GL_ι(R)` and is the identity on the latter
(`Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean`).

For a `ρ`-invariant sesquilinear form, in particular for the inner product of a unitary
representation, `T⁺` and `T⁻` are adjoint on the `J`-invariant vectors, and so are `[J d J]` and
`[J d⁻¹ J]` for every invertible diagonal matrix `d`
(`Representation.sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv`), since `J d J`
and `J d⁻¹ J` consist of the same number of left cosets of `J`.

## Main results

* `Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric`,
  `Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean`: the
  quadratic relation for `T⁺ T⁻`.
* `Representation.sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv`: `[J d J]` and
  `[J d⁻¹ J]` are adjoint for every invertible diagonal `d`, in particular `T⁺` and `T⁻`.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), ch. 3, for Hecke operators of double cosets.

The statements follow grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic PBC), `Lib/Adelic/TraceFormula/LineStabiliser.lean` (`New.lineRaise_lineLower`,
`New.inner_lineRaise`).
-/

public section

open IsLocalRing Matrix TauCeti Function HeckeRing.GLn
open scoped Pointwise

namespace Representation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {i : ι}

section CommSemiring

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (GL ι K) W)

/-- **The quadratic relation for the stabiliser of a line.** Let `J` be the stabiliser of the line
`k eᵢ` modulo the maximal ideal, `t = diag(1, …, π, …, 1)` with `π` in position `i`, `q` the size
of the residue field and `n = |ι| ≥ 2`. On `J`-invariant vectors the double coset operators
`T⁺ = [J t J]` and `T⁻ = [J t⁻¹ J]` satisfy
`T⁺ T⁻ y = q^{n-2} (y + (q - 1) ∑_{h ∈ GL_ι(R) / J} ρ(h) y)`. -/
theorem doubleCosetOperator_doubleCosetOperator_inv_lineParahoric [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ Fintype.card ι) {y : W}
    (hy : y ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1) :
    ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
        (ρ.doubleCosetOperator (lineParahoric R K i)
          (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ y) =
      Nat.card (ResidueField R) ^ (Fintype.card ι - 2) •
        (y + (Nat.card (ResidueField R) - 1) •
          ∑ᶠ h : integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι),
            ρ h.out y) := by
  have := isFiniteRelIndex_conjAct_lineParahoric (i := i) hϖ hπ
  have := isFiniteRelIndex_conjAct_inv_lineParahoric (i := i) hϖ hπ
  have := Fintype.ofFinite (DoubleCoset.DecompQuotient (lineParahoric R K i)
    (lineParahoric R K i) (GeneralLinearGroup.diagonal (Pi.mulSingle i π)))
  have := isFiniteRelIndex_lineParahoric R K i
  have hJK : lineParahoric R K i ≤ integralGL R K ι := lineParahoric_le_integralGL
  set J := lineParahoric R K i
  set K₀ := integralGL R K ι
  set a : A := ((Nat.card (ResidueField R) ^ (Fintype.card ι - 2) : ℕ) : A)
  set b : A := ((Nat.card (ResidueField R) ^ (Fintype.card ι - 2) *
    (Nat.card (ResidueField R) - 1) : ℕ) : A)
  -- by the count of cosets, `T⁺ T⁻` is the Hecke operator of `a 1_J + b 1_{GL_ι(R)}`
  set t := GeneralLinearGroup.diagonal (Pi.mulSingle i π)
  have hfun : (fun x ↦ ∑ h : DoubleCoset.DecompQuotient J J t,
      (DoubleCoset.doubleCoset t⁻¹ (J : Set (GL ι K)) J).indicator
        (1 : GL ι K → A) (((h.out : GL ι K) * t)⁻¹ * x)) =
      fun x ↦ ∑ j ∈ Finset.univ, ![a, b] j *
        ![(J : Set (GL ι K)).indicator 1, (K₀ : Set (GL ι K)).indicator 1] j x := by
    funext x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sum_indicator_doubleCoset_inv_lineParahoric hϖ hπ hn
      (Subgroup.isCosetSystem_out_mul J J _) x
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin 2)), (support fun r : GL ι K ⧸ J ↦
      (![(J : Set (GL ι K)).indicator 1, (K₀ : Set (GL ι K)).indicator 1] j : GL ι K → A)
        r.out).Finite :=
    Fin.forall_fin_two.mpr ⟨fun _ ↦ QuotientGroup.finite_support_indicator_of_isFiniteRelIndex,
      fun _ ↦ QuotientGroup.finite_support_indicator_of_isFiniteRelIndex⟩
  rw [doubleCosetOperator_doubleCosetOperator_apply (Subgroup.isCosetSystem_out_mul J J _) hy, hfun,
    heckeOperator_sum _ _ _ hfin, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heckeOperator_indicator_self_apply hy, heckeOperator_indicator_apply hJK hy,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_add, mul_smul]

/-- **Adjointness of the Hecke operators of the stabiliser of a line.** For an invertible diagonal
matrix `d` and a `ρ`-invariant sesquilinear form `B`, in particular for the inner product of a
unitary representation, the operators `[J d J]` and `[J d⁻¹ J]` are adjoint on the `J`-invariant
vectors: `B ([J d J] x) y = B x ([J d⁻¹ J] y)`. For `d = t` these are `T⁺` and `T⁻`. The
uniformizer `ϖ` mapping to `π` identifies the inverse transpose of `J` with `t J t⁻¹`. -/
theorem sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv [StarRing A]
    {B : W →ₗ⋆[A] W →ₗ[A] A} (hB : ρ.IsInvariantSesqForm B) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (d : ι → Kˣ) {x y : W}
    (hx : x ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1) :
    B (ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal d) x) y =
      B x (ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal d)⁻¹ y) :=
  ρ.sesqForm_doubleCosetOperator_left_eq_right_inv hB.apply
    (relIndex_conjAct_inv_lineParahoric_eq hϖ hπ d) hx hy

/-- **The quadratic relation with the spherical mean.** Let `u` be a unit of the coefficient
semiring `A` whose value is the index `[GL_ι(R) : J]`, which exists for instance over a field of
characteristic zero, or over `ℤ[1/N]` for `N` a multiple of the index. On the `J`-invariant
vectors let `e = u⁻¹ ∑_{h ∈ GL_ι(R) / J} ρ(h)` be the normalized relative norm
`Representation.relNorm` of `J` in `GL_ι(R)`: it carries the `J`-invariant vectors to the vectors
fixed by `GL_ι(R)` (`Representation.relNorm_apply_eq_self`) and is the identity on the latter
(`Representation.relNorm_apply_of_forall_apply_eq`), so it is the projector onto them. Then
`T⁺ T⁻ y = q^{n-2} (y + (qⁿ - 1) e y)`. -/
theorem doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean [Finite (ResidueField R)]
    [Fintype (integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι))]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ Fintype.card ι) (u : Aˣ)
    (hu : (u : A) = (lineParahoric R K i).relIndex (integralGL R K ι)) {y : W}
    (hy : y ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1) :
    ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
        (ρ.doubleCosetOperator (lineParahoric R K i)
          (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ y) =
      Nat.card (ResidueField R) ^ (Fintype.card ι - 2) •
        (y + (Nat.card (ResidueField R) ^ Fintype.card ι - 1) •
          ((↑u⁻¹ : A) • relNorm (ρ.comp (integralGL R K ι).subtype)
            ((lineParahoric R K i).subgroupOf (integralGL R K ι)) y)) := by
  have hS (S : W) : (lineParahoric R K i).relIndex (integralGL R K ι) • ((↑u⁻¹ : A) • S) = S := by
    rw [← Nat.cast_smul_eq_nsmul A, ← hu, smul_smul, Units.mul_inv, one_smul]
  rw [ρ.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric hϖ hπ hn hy, relNorm_apply,
    finsum_eq_sum_of_fintype, ← relIndex_lineParahoric_mul (R := R) (K := K) (i := i), mul_comm,
    mul_smul, hS]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]

end CommSemiring

end Representation
