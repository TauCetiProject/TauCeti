/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitSquareClasses
public import TauCeti.NumberTheory.Padics.RatIdele
public import TauCeti.NumberTheory.QuadraticForm.OrthogonalGroup.SpinorNormImage
import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import TauCeti.FieldTheory.SquareClassGroup.Real
import TauCeti.NumberTheory.LocalField.SquareClass

/-!
# Ideles with local square classes in the spinor-norm images

Let `U` be compatible compact-open reference data for a nondegenerate rational quadratic space
`(V, Q)`, and write `θ_p(U⁺_p) ⊆ ℚ_pˣ/(ℚ_pˣ)²` for the image of its special orthogonal reference
subgroup under the local spinor norm (`OrthogonalCompactOpens.localSpinorNormImage`) and
`θ_∞(SO(V_∞)) ⊆ ℝˣ/(ℝˣ)²` for the image of the spinor norm of the real quadratic space. The
subgroup

```text
J_U = {j ∈ J : j_∞ ∈ θ_∞(SO(V_∞)) and j_p ∈ θ_p(U⁺_p) for every prime p}
```

of the idele group `J` of `ℚ`, the conditions being read on square classes, is the group by which
the ideles are cut down to count spinor genera: for the family `U` of local stabilizers of a
lattice `L`, the group `J / (ℚˣ J_U)` is the group through which O'Meara counts the proper spinor
genera in the genus of `L` (O'Meara 102:7). Spinor norms take values in square classes, so `J_U`
contains every square idele, and `J / (ℚˣ J_U)` has exponent dividing two.

If the local images contain the unit square classes at almost every prime, which is the case for
the local stabilizers of a lattice of rank at least two
(`OrthogonalCompactOpens.eventually_localSpinorNormImage_eq_unitSquareClasses`), then `ℚˣ J_U`
has finite index in `J`. Every idele is a principal idele times an idele which is a unit at every
prime (`TauCeti.RatIdeleGroup.exists_forall_inv_diagonal_mul_mem`), and a unit idele lies in
`J_U` as soon as its square classes are trivial at the real place and at the finitely many
exceptional primes. So `J / (ℚˣ J_U)` is a quotient of a subgroup of the finite group
`ℝˣ/(ℝˣ)² × ∏_{p ∈ S} ℚ_pˣ/(ℚ_pˣ)²`, for the finite set `S` of exceptional primes.

## Main definitions

* `OrthogonalCompactOpens.spinorIdeleSubgroup`: the subgroup `J_U` of the idele group of `ℚ`.

## Main results

* `OrthogonalCompactOpens.mem_spinorIdeleSubgroup_iff`: the local description of `J_U`, and
  `OrthogonalCompactOpens.mem_spinorIdeleSubgroup_iff_of_finrank_le_one` in dimension at most one,
  where `J_U` consists of the ideles with trivial square classes everywhere.
* `OrthogonalCompactOpens.sq_mem_spinorIdeleSubgroup`: `J_U` contains the square ideles.
* `OrthogonalCompactOpens.mk_snd_apply_eq_one_of_mem_range_diagonal_sup_spinorIdeleSubgroup`: in
  dimension at most one, a unit idele with real coordinate `1` lying in `ℚˣ J_U` has trivial
  square class at every prime.
* `OrthogonalCompactOpens.finiteIndex_range_diagonal_sup_spinorIdeleSubgroup`: if the local
  images contain the unit square classes at almost every prime, then `ℚˣ J_U` has finite index.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §§101–102, in particular 102:7.
-/

public section

open Filter

namespace TauCeti
namespace QuadraticMap
namespace OrthogonalCompactOpens

open _root_.QuadraticMap
open scoped TensorProduct

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {Q : QuadraticForm ℚ V} (U : OrthogonalCompactOpens Q) (hQ : Q.Nondegenerate)

/-- The subgroup `J_U` of the idele group of `ℚ`: the ideles whose square class at the real place
is the spinor norm of a proper isometry of the real quadratic space, and whose square class at
every prime `p` lies in the spinor-norm image `θ_p(U⁺_p)` of the special orthogonal reference
subgroup of `U`. -/
def spinorIdeleSubgroup : Subgroup RatIdeleGroup :=
  ((CliffordAlgebra.spinorNorm (Q.baseChange ℝ)
      (QuadraticForm.Nondegenerate.baseChange hQ)).range.comap
      (QuotientGroup.mk' (Subgroup.square ℝˣ))).prod
    (integralSubgroupOf (fun p : Nat.Primes ↦ unitFiltration ℚ_[p] 0) fun p ↦
      (U.localSpinorNormImage hQ p).comap (QuotientGroup.mk' (Subgroup.square ℚ_[p]ˣ)))

/-- An idele lies in `J_U` exactly when its real square class is a real spinor norm and its
square class at every prime `p` lies in the local spinor-norm image `θ_p(U⁺_p)`. -/
@[simp]
theorem mem_spinorIdeleSubgroup_iff (j : RatIdeleGroup) :
    j ∈ U.spinorIdeleSubgroup hQ ↔
      (j.1 : ℝˣ ⧸ Subgroup.square ℝˣ) ∈ (CliffordAlgebra.spinorNorm (Q.baseChange ℝ)
          (QuadraticForm.Nondegenerate.baseChange hQ)).range ∧
        ∀ p : Nat.Primes, ((j.2 p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) ∈
          U.localSpinorNormImage hQ p := by
  simp only [spinorIdeleSubgroup, Subgroup.mem_prod, Subgroup.mem_comap, mem_integralSubgroupOf,
    QuotientGroup.mk'_apply]

/-- In dimension at most one every spinor norm is trivial, so an idele lies in `J_U` exactly when
its square classes are trivial at the real place and at every prime. -/
theorem mem_spinorIdeleSubgroup_iff_of_finrank_le_one (hV : Module.finrank ℚ V ≤ 1)
    (j : RatIdeleGroup) :
    j ∈ U.spinorIdeleSubgroup hQ ↔
      (j.1 : ℝˣ ⧸ Subgroup.square ℝˣ) = 1 ∧
        ∀ p : Nat.Primes, ((j.2 p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) = 1 := by
  have hdim : Module.finrank ℝ (ℝ ⊗[ℚ] V) ≤ 1 := by
    simpa only [Module.finrank_baseChange] using hV
  simp only [mem_spinorIdeleSubgroup_iff, U.localSpinorNormImage_eq_bot_of_finrank_le_one hQ hV,
    CliffordAlgebra.spinorNorm_eq_one_of_finrank_le_one _ _ hdim, MonoidHom.range_one,
    Subgroup.mem_bot]

/-- **Unit ideles in `ℚˣ J_U` in dimension at most one.** In dimension at most one, an idele with
real coordinate `1` which is a `p`-adic unit at every prime and lies in `ℚˣ J_U` has trivial square
class at every prime. If it is `q j` with `j ∈ J_U`, then `q` is positive and has even valuation at
every prime, so it is the square of a rational number. -/
theorem mk_snd_apply_eq_one_of_mem_range_diagonal_sup_spinorIdeleSubgroup
    (hV : Module.finrank ℚ V ≤ 1) {e : RatIdeleGroup} (he₁ : e.1 = 1)
    (he : ∀ p : Nat.Primes, e.2 p ∈ unitFiltration ℚ_[p] 0)
    (hmem : e ∈ RatIdeleGroup.diagonal.range ⊔ U.spinorIdeleSubgroup hQ) (p : Nat.Primes) :
    ((e.2 p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) = 1 := by
  obtain ⟨_, ⟨q, rfl⟩, j, hj, rfl⟩ := Subgroup.mem_sup.mp hmem
  rw [U.mem_spinorIdeleSubgroup_iff_of_finrank_le_one hQ hV] at hj
  -- On square classes, `q` agrees with `e` at the real place and at every prime.
  have hreal : ((RatIdeleGroup.diagonal q).1 : ℝˣ ⧸ Subgroup.square ℝˣ) = 1 := by
    have := congrArg (fun x : ℝˣ ↦ (x : ℝˣ ⧸ Subgroup.square ℝˣ)) he₁
    simpa [hj.1] using this
  have hloc (p : Nat.Primes) :
      ((RatIdeleGroup.diagonal q).2 p : ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) =
        (((RatIdeleGroup.diagonal q * j).2 p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) := by
    simp [hj.2 p]
  -- So `q` is positive and has even valuation at every prime: it is a square.
  have heven (p : Nat.Primes) : Even (padicValRat p q) := by
    have hmem : (((RatIdeleGroup.diagonal q * j).2 p : ℚ_[p]ˣ) :
        ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) ∈ unitSquareClasses ℚ_[p] := by
      rw [← map_unitFiltration_zero_eq_unitSquareClasses]
      exact Subgroup.mem_map_of_mem _ (he p)
    rwa [← hloc p, mk_mem_unitSquareClasses_padic_iff,
      RatIdeleGroup.coe_diagonal_snd_apply, Padic.valuation_ratCast] at hmem
  obtain ⟨r, hr⟩ : IsSquare (q : ℚ) := by
    refine Rat.isSquare_iff_even_factorization.mpr ⟨?_, fun p hp ↦ heven ⟨p, hp⟩⟩
    have hpos := (Units.isSquare_iff_pos _).mp
      (Subgroup.mem_square.mp ((QuotientGroup.eq_one_iff _).mp hreal))
    rw [RatIdeleGroup.coe_diagonal_fst] at hpos
    exact_mod_cast hpos.le
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hqr : q = Units.mk0 r hr0 ^ 2 := Units.ext (by simp [hr, _root_.sq])
  rw [← hloc p, hqr, map_pow, Prod.pow_snd, RestrictedProduct.pow_apply]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_square.mpr (IsSquare.sq _))

/-- **Square ideles lie in `J_U`.** Spinor norms take values in square classes, so the square of
every idele has trivial square class at every place. -/
theorem sq_mem_spinorIdeleSubgroup (j : RatIdeleGroup) : j ^ 2 ∈ U.spinorIdeleSubgroup hQ := by
  rw [mem_spinorIdeleSubgroup_iff, Prod.pow_fst, Prod.pow_snd]
  refine ⟨?_, fun p ↦ ?_⟩
  · rw [(QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_square.mpr (IsSquare.sq j.1))]
    exact one_mem _
  · rw [RestrictedProduct.pow_apply,
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_square.mpr (IsSquare.sq (j.2 p)))]
    exact one_mem _

/-- A unit idele whose square classes are trivial at the real place and at every prime outside a
set `T` lies in `J_U`, provided the local spinor-norm images contain the unit square classes at
every prime outside `T`. -/
private theorem mem_spinorIdeleSubgroup_of_forall_mem (T : Set Nat.Primes)
    (hT : ∀ p ∉ T, unitSquareClasses ℚ_[p] ≤ U.localSpinorNormImage hQ p) {j : RatIdeleGroup}
    (hunit : ∀ p : Nat.Primes, j.2 p ∈ unitFiltration ℚ_[p] 0)
    (hreal : (j.1 : ℝˣ ⧸ Subgroup.square ℝˣ) = 1)
    (hsq : ∀ p ∈ T, ((j.2 p : ℚ_[p]ˣ) : ℚ_[p]ˣ ⧸ Subgroup.square ℚ_[p]ˣ) = 1) :
    j ∈ U.spinorIdeleSubgroup hQ := by
  rw [mem_spinorIdeleSubgroup_iff, hreal]
  refine ⟨one_mem _, fun p ↦ ?_⟩
  by_cases hp : p ∈ T
  · rw [hsq p hp]
    exact one_mem _
  · refine hT p hp ?_
    rw [← map_unitFiltration_zero_eq_unitSquareClasses]
    exact Subgroup.mem_map_of_mem _ (hunit p)

/-- **`ℚˣ J_U` has finite index.** If the spinor-norm images of the special orthogonal reference
subgroups of `U` contain the unit square classes at almost every prime, then the subgroup of the
idele group of `ℚ` generated by the principal ideles and by `J_U` has finite index. -/
theorem finiteIndex_range_diagonal_sup_spinorIdeleSubgroup
    (hU : ∀ᶠ p : Nat.Primes in cofinite,
      unitSquareClasses ℚ_[p] ≤ U.localSpinorNormImage hQ p) :
    (RatIdeleGroup.diagonal.range ⊔ U.spinorIdeleSubgroup hQ).FiniteIndex := by
  set H := RatIdeleGroup.diagonal.range ⊔ U.spinorIdeleSubgroup hQ
  set T : Set Nat.Primes := {p | ¬ unitSquareClasses ℚ_[p] ≤ U.localSpinorNormImage hQ p}
  have hT : T.Finite := eventually_cofinite.mp hU
  -- The unit ideles `W`, and their square classes at the real place and at the primes of `T`.
  let W : Subgroup RatIdeleGroup :=
    (integralSubgroup fun p : Nat.Primes ↦ unitFiltration ℚ_[p] 0).comap (MonoidHom.snd _ _)
  let ρ : RatIdeleGroup →* (ℝˣ ⧸ Subgroup.square ℝˣ) ×
      ((p : T) → ℚ_[(p : Nat.Primes)]ˣ ⧸ Subgroup.square ℚ_[(p : Nat.Primes)]ˣ) :=
    ((QuotientGroup.mk' _).comp (MonoidHom.fst _ _)).prod <| MonoidHom.pi fun p : T ↦
      (QuotientGroup.mk' _).comp <| (RestrictedProduct.evalMonoidHom _ (p : Nat.Primes)).comp
        (MonoidHom.snd _ _)
  -- The target of `ρ` is finite, since a local field has finitely many square classes.
  have : Finite T := hT.to_subtype
  have : ∀ p : T, Finite (ℚ_[(p : Nat.Primes)]ˣ ⧸ Subgroup.square ℚ_[(p : Nat.Primes)]ˣ) := fun _ ↦
    finite_multiplicativeSquareClassGroup_iff.mpr (finite_squareClassGroup two_ne_zero)
  have : Finite (ℝˣ ⧸ Subgroup.square ℝˣ) :=
    finite_multiplicativeSquareClassGroup_iff.mpr inferInstance
  -- A unit idele with trivial square classes at the real place and on `T` lies in `J_U`.
  have hker : (ρ.comp W.subtype).ker ≤ ((QuotientGroup.mk' H).comp W.subtype).ker := by
    intro w hw
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.prod_apply, Prod.mk_eq_one,
      funext_iff] at hw
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    refine le_sup_right (a := RatIdeleGroup.diagonal.range) <|
      U.mem_spinorIdeleSubgroup_of_forall_mem hQ T (fun p hp ↦ not_not.mp hp)
        (fun p ↦ (mem_integralSubgroup _ _).mp (Subgroup.mem_comap.mp w.prop) p) hw.1
        fun p hp ↦ hw.2 ⟨p, hp⟩
  -- Every idele is a principal idele times a unit idele, so the unit ideles map onto `J / H`.
  have hsurj : Function.Surjective ((QuotientGroup.mk' H).comp W.subtype) := by
    intro x
    obtain ⟨j, rfl⟩ := QuotientGroup.mk'_surjective H x
    obtain ⟨q, hq⟩ := RatIdeleGroup.exists_forall_inv_diagonal_mul_mem j
    refine ⟨⟨(RatIdeleGroup.diagonal q)⁻¹ * j,
      Subgroup.mem_comap.mpr ((mem_integralSubgroup _ _).mpr hq)⟩, ?_⟩
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
    simpa only [div_eq_mul_inv, mul_inv_rev, inv_inv, mul_inv_cancel_right, inv_mem_iff] using
      le_sup_left (b := U.spinorIdeleSubgroup hQ) (MonoidHom.mem_range.mpr ⟨q, rfl⟩)
  have : Finite (W ⧸ (ρ.comp W.subtype).ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (ρ.comp W.subtype))
  have : Finite (RatIdeleGroup ⧸ H) :=
    Finite.of_surjective _ (QuotientGroup.lift_surjective_of_surjective _ _ hsurj hker)
  exact Subgroup.finiteIndex_of_finite_quotient

end

end OrthogonalCompactOpens
end QuadraticMap
end TauCeti
