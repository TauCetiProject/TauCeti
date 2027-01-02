/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
public import TauCeti.RepresentationTheory.InvariantForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Stabilizer
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Charpoly.Pairing
import TauCeti.LinearAlgebra.Determinant.InvariantSum
import TauCeti.LinearAlgebra.Determinant.Quotient
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Invariant forms and the weights of a cocharacter

Let `G` be an affine group over a field `k` with infinitely many units, let `l` be a cocharacter of
`G` with centralizer `Z(l)`, and let `V` be a finite-dimensional representation of `G`. Write `V₀`
for the weight-zero space of `l` on `V`, and `V₊` and `V₋` for the sums of the weight spaces of
positive and of negative weight, so that `V = V₀ ⊕ V₊ ⊕ V₋`. Let `B` be a bilinear form on `V` that
is invariant under the rational points of `G`, and suppose that its left radical lies in `V₀`.

Weight spaces of weights `a` and `b` are orthogonal unless `a + b = 0`, so `B` restricts to a
perfect pairing of `V₊` with `V₋`. A point `m` of `Z(l)` preserves the three summands and the
pairing, which determines `det (1 - m | V₋)` from the action on `V₊`. The result is

`det (m | V₊) * det (1 - m | V / V₀) = (-1) ^ dim V₊ * det (1 - m | V₊) ^ 2`.

The second factor on the left depends on `V₀` only, and not on the choice of `V₊`. Let `l'` be a
second cocharacter and `g` a point that carries the weight-zero space of `l` to that of `l'`, and
suppose that `g m g⁻¹` is a point of `Z(l')`. Then the quotient `det (1 - m | V₊) ^ 2 / det (m |
V₊)` does not change when `l` and `m` are replaced by `l'` and `g m g⁻¹`. The last condition is not
implied by that on `g`, and without it `g m g⁻¹` need not preserve the sum of the weight spaces of
positive weight for `l'`. For the adjoint representation this compares the parabolic subgroups with
a given Levi subgroup.

The condition on the radical cannot be dropped: for `B = 0` nothing is said about the weights, and
`𝔾ₘ` acting on a line with weight one, with `l` the identity and `l'` its inverse, violates the
comparison. Nor can the field be arbitrary: over `𝔽₂` the group `𝔾ₘ` has a single rational point,
and every form is invariant.

## Main results

* `BialgHom.apply_eq_zero_of_mem_cocharacterWeightSpace_of_add_ne_zero`: weight spaces whose weights
  do not add up to zero are orthogonal for an invariant form.
* `BialgHom.isPerfPair_domRestrict₁₂_weightFiltration`: an invariant form whose left radical has
  weight zero pairs `V₊` and `V₋` perfectly.
* `BialgHom.det_restrict_mul_det_mapQ_one_sub`: the displayed identity.
* `BialgHom.det_restrict_mul_det_one_sub_restrict_sq`: the comparison of two cocharacters.
* `BialgHom.finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self`: for a point
  `m` of `G`, the point `m l(s)` has a nonzero fixed vector in `V₊` for finitely many `s` only.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d, for the weight decomposition of a cocharacter.
* R. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, in Clay Math. Proc.
  4 (2005), §7, for the use of these determinants in the descent of orbital integrals.
-/

public section

open Module TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

variable {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Comodule k H V] {l l' : H →ₐc[k] LaurentPolynomial k} {m m' g : WithConv (H →ₐ[k] k)}

/-- On the sum of the weight spaces of positive weight, `l(s)` acts as the finite sum of the
`s ^ n • pₙ`, for `pₙ` the projection to the weight space of a weight `n > 0`. -/
private theorem basePointsRepresentation_pointsHom_eq_sum [FiniteDimensional k V] {v : V}
    (hv : v ∈ l.weightFiltration V 1) (s : kˣ) :
    Comodule.basePointsRepresentation V (pointsHom k l s) v =
      ∑ n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset with 0 < n,
        (s : k) ^ n.toNat • l.cocharacterWeightProj V n v := by
  refine l.weightFiltration_induction_on hv (fun i hi v hv ↦ ?_) fun v w hv hw ↦ ?_
  · rw [l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s hv,
      Finset.sum_eq_single i (fun n _ hn ↦ by
        rw [l.cocharacterWeightProj_of_mem_of_ne hn hv, smul_zero]) fun h ↦ ?_,
      l.cocharacterWeightProj_of_mem hv]
    · lift i to ℕ using by lia
      simp
    · have hbot : l.cocharacterWeightSpace V i = ⊥ := by
        by_contra hi'
        exact h (by simp [hi', show 0 < i by lia])
      rw [hbot, Submodule.mem_bot] at hv
      simp [hv]
  · simp only [map_add, hv, hw, smul_add, Finset.sum_add_distrib]

/-- Let `m` be a rational point of `G`. Then `m l(s)` has a nonzero fixed vector in the sum of the
weight spaces of positive weight for only finitely many `s`. Such an `s` is a zero of the polynomial
`det (1 - ∑ₙ Xⁿ • m pₙ)`, where `pₙ` is the projection to the weight space of a weight `n > 0`, and
the value of this polynomial at `0` is `1`. -/
theorem finite_setOf_exists_basePointsRepresentation_mul_pointsHom_eq_self [FiniteDimensional k V]
    (l : H →ₐc[k] LaurentPolynomial k) (m : WithConv (H →ₐ[k] k)) :
    {s : kˣ | ∃ v ∈ l.weightFiltration V 1, v ≠ 0 ∧
      Comodule.basePointsRepresentation V (m * pointsHom k l s) v = v}.Finite := by
  classical
  let b := Module.finBasis k V
  let S := {n ∈ (l.finite_setOf_cocharacterWeightSpace_ne_bot V).toFinset | 0 < n}
  let A (n : ℤ) : Module.End k V :=
    Comodule.basePointsRepresentation V m * l.cocharacterWeightProj V n
  let P : Matrix _ _ (Polynomial k) :=
    1 - ∑ n ∈ S, (Polynomial.X ^ n.toNat : Polynomial k) • (LinearMap.toMatrix b b (A n)).map
      Polynomial.C
  have hP (c : k) : P.det.eval c = LinearMap.det (1 - ∑ n ∈ S, c ^ n.toNat • A n) := by
    rw [← LinearMap.det_toMatrix b, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    simpa [P, Matrix.sum_apply, Matrix.one_apply, apply_ite (Polynomial.eval c),
      Polynomial.eval_finsetSum, LinearMap.toMatrix_one] using
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hP₀ : P.det ≠ 0 := fun h ↦ by
    have h₁ := hP 0
    rw [h, Finset.sum_eq_zero fun n hn ↦ by
      rw [zero_pow (by have := (Finset.mem_filter.mp hn).right; lia), zero_smul]] at h₁
    simp at h₁
  refine ((Polynomial.finite_setOfPred_isRoot hP₀).preimage Units.val_injective.injOn).subset ?_
  rintro s ⟨v, hv, hv₀, hfix⟩
  refine (hP s).trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨v, ?_, hv₀⟩))
  rw [map_mul, mul_apply_eq_comp, basePointsRepresentation_pointsHom_eq_sum hv s] at hfix
  simpa [A, S, sub_eq_zero, LinearMap.sum_apply, map_sum] using hfix.symm

section Orthogonal

variable {R H V : Type*} [CommRing R] [IsDomain R] [Infinite Rˣ] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup V] [Module R V] [Comodule R H V] {l : H →ₐc[R] LaurentPolynomial R}
  {B : LinearMap.BilinForm R V}

/-- **Weight spaces are orthogonal for an invariant form** unless their weights add up to zero. -/
theorem apply_eq_zero_of_mem_cocharacterWeightSpace_of_add_ne_zero
    (hB : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) V) B)
    {a b : ℤ} (hab : a + b ≠ 0) {x y : V} (hx : x ∈ l.cocharacterWeightSpace V a)
    (hy : y ∈ l.cocharacterWeightSpace V b) : B x y = 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ((Units.val_zpow_injective_of_infinite R).ne hab)
  have h := hB.apply (pointsHom R l s) x y
  rw [l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s hx,
    l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s hy] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
    ← zpow_add] at h
  by_contra hxy
  exact hs (by simpa [hxy, add_comm] using h)

/-- Let `B` be an invariant form whose left radical has weight zero. A vector of the positive part
that is orthogonal to the negative part is zero. -/
theorem eq_zero_of_forall_mem_weightFiltration_oppositeCocharacter
    (hB : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) V) B)
    (hker : LinearMap.ker B ≤ l.cocharacterWeightSpace V 0) {x : V}
    (hx : x ∈ l.weightFiltration V 1)
    (h : ∀ y ∈ l.oppositeCocharacter.weightFiltration V 1, B x y = 0) : x = 0 := by
  have hxk : x ∈ LinearMap.ker B := by
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun v ↦ ?_)
    have hv : v ∈ ⨆ n, l.cocharacterWeightSpace V n := by simp
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add v w _ _ hv hw => simpa [hv] using hw
    | mem n v hv =>
      rcases lt_or_ge n 0 with hn | hn
      · refine h v (l.oppositeCocharacter.cocharacterWeightSpace_le_weightFiltration V
          (b := -n) (by lia) ?_)
        rwa [cocharacterWeightSpace_oppositeCocharacter, neg_neg]
      · refine l.weightFiltration_induction_on hx (fun i hi x hx ↦ ?_) fun x y hx hy ↦ ?_
        · exact apply_eq_zero_of_mem_cocharacterWeightSpace_of_add_ne_zero hB (by lia) hx hv
        · simpa [hx] using hy
  rw [← l.cocharacterWeightProj_of_mem (hker hxk)]
  exact l.mem_weightFiltration_iff.mp hx 0 zero_lt_one

end Orthogonal

section Form

variable [Infinite kˣ] {B : LinearMap.BilinForm k V}
  (hB : Representation.IsInvariantForm (Comodule.basePointsRepresentation (H := H) V) B)
include hB

/-- **Duality of the positive and the negative part.** An invariant form whose left radical has
weight zero restricts to a perfect pairing of the sum of the weight spaces of positive weight with
the sum of those of negative weight. -/
theorem isPerfPair_domRestrict₁₂_weightFiltration [FiniteDimensional k V]
    (hker : LinearMap.ker B ≤ l.cocharacterWeightSpace V 0) :
    (B.domRestrict₁₂ (l.weightFiltration V 1)
      (l.oppositeCocharacter.weightFiltration V 1)).IsPerfPair := by
  have h₁ : Function.Injective (B.domRestrict₁₂ (l.weightFiltration V 1)
      (l.oppositeCocharacter.weightFiltration V 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
    exact eq_zero_of_forall_mem_weightFiltration_oppositeCocharacter hB hker x.property
      fun y hy ↦ congr($hx ⟨y, hy⟩)
  have h₂ : Function.Injective (B.domRestrict₁₂ (l.oppositeCocharacter.weightFiltration V 1)
      (l.weightFiltration V 1)) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
    refine eq_zero_of_forall_mem_weightFiltration_oppositeCocharacter hB
      (l := l.oppositeCocharacter) (by simpa using hker) x.property
      fun y hy ↦ congr($hx ⟨y, by simpa using hy⟩)
  have h₃ := LinearMap.finrank_le_finrank_of_injective h₁
  have h₄ := LinearMap.finrank_le_finrank_of_injective h₂
  rw [Subspace.dual_finrank_eq] at h₃ h₄
  refine LinearMap.IsPerfPair.of_bijective _ ⟨h₁, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact h₁
  · rw [Subspace.dual_finrank_eq]; exact le_antisymm h₃ h₄

/-- Let `B` be an invariant form whose left radical lies in the weight-zero space `V₀`, and let `m`
be a rational point of `Z(l)`. With `V₊` the sum of the weight spaces of positive weight,
`det (m | V₊) * det (1 - m | V / V₀) = (-1) ^ dim V₊ * det (1 - m | V₊) ^ 2`. -/
theorem det_restrict_mul_det_mapQ_one_sub [FiniteDimensional k V]
    (hker : LinearMap.ker B ≤ l.cocharacterWeightSpace V 0) (hm : m ∈ levi k l)
    (h₀ : l.cocharacterWeightSpace V 0 ≤ (l.cocharacterWeightSpace V 0).comap
      (1 - Comodule.basePointsRepresentation V m))
    (h₁ : ∀ x ∈ l.weightFiltration V 1,
      Comodule.basePointsRepresentation V m x ∈ l.weightFiltration V 1) :
    LinearMap.det ((Comodule.basePointsRepresentation V m).restrict h₁) *
        LinearMap.det ((l.cocharacterWeightSpace V 0).mapQ _
          (1 - Comodule.basePointsRepresentation V m) h₀) =
      (-1) ^ finrank k (l.weightFiltration V 1) *
        LinearMap.det (1 - (Comodule.basePointsRepresentation V m).restrict h₁) ^ 2 := by
  have h₂ : ∀ x ∈ l.oppositeCocharacter.weightFiltration V 1,
      Comodule.basePointsRepresentation V m x ∈ l.oppositeCocharacter.weightFiltration V 1 :=
    fun x hx ↦ (l.oppositeCocharacter.map_weightFiltration_basePointsRepresentation_of_mem_parabolic
      V (levi_le_parabolic (by simpa using hm)) 1).le (Submodule.mem_map_of_mem hx)
  have := isPerfPair_domRestrict₁₂_weightFiltration hB hker
  have h := LinearMap.det_mul_det_one_sub_of_compl₁₂_eq_smul (c := 1)
    (B.domRestrict₁₂ (l.weightFiltration V 1) (l.oppositeCocharacter.weightFiltration V 1))
    (LinearMap.IsPerfPair.bijective_right _)
    (F := (Comodule.basePointsRepresentation V m).restrict h₁)
    (F' := (Comodule.basePointsRepresentation V m).restrict h₂)
    (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      simpa [LinearMap.domRestrict₁₂_apply] using hB.apply m (x : V) y)
  rw [LinearMap.det_mapQ_eq_det_restrict_mul
    (fun x hx ↦ sub_mem hx (h₁ x hx)) (fun x hx ↦ sub_mem hx (h₂ x hx)) h₀
    (l.disjoint_weightFiltration_oppositeCocharacter V (by lia))
    (l.isCompl_cocharacterWeightSpace_zero V)]
  have h₃ : (1 - Comodule.basePointsRepresentation V m).restrict
      (fun x hx ↦ sub_mem hx (h₁ x hx)) =
      1 - (Comodule.basePointsRepresentation V m).restrict h₁ := rfl
  have h₄ : (1 - Comodule.basePointsRepresentation V m).restrict
      (fun x hx ↦ sub_mem hx (h₂ x hx)) =
      1 - (Comodule.basePointsRepresentation V m).restrict h₂ := rfl
  rw [one_smul] at h
  rw [h₃, h₄, mul_left_comm, h]
  ring

/-- If an invariant form has left radical of weight zero, the sum of the weight spaces of positive
weight has half the dimension of `V / V₀`. -/
theorem finrank_cocharacterWeightSpace_zero_add [FiniteDimensional k V]
    (hker : LinearMap.ker B ≤ l.cocharacterWeightSpace V 0) :
    finrank k (l.cocharacterWeightSpace V 0) + 2 * finrank k (l.weightFiltration V 1) =
      finrank k V := by
  have := isPerfPair_domRestrict₁₂_weightFiltration hB hker
  have h := finrank_of_isPerfPair (B.domRestrict₁₂ (l.weightFiltration V 1)
    (l.oppositeCocharacter.weightFiltration V 1))
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (l.weightFiltration V 1)
    (l.oppositeCocharacter.weightFiltration V 1)
  rw [(l.disjoint_weightFiltration_oppositeCocharacter V (by lia)).eq_bot, finrank_bot] at h'
  have := Submodule.finrank_add_eq_of_isCompl (l.isCompl_cocharacterWeightSpace_zero V)
  lia

/-- **Comparison of two cocharacters with conjugate weight-zero spaces.** Let `B` be an invariant
form whose left radical has weight zero for `l`, and let `g` carry the weight-zero space of `l` to
that of `l'`. Let `m` and `m'` be rational points of `Z(l)` and `Z(l')` with `m' = g m g⁻¹`. Then
`det (1 - m | V₊) ^ 2 / det (m | V₊)` is the same for `(l, m)` and `(l', m')`. -/
theorem det_restrict_mul_det_one_sub_restrict_sq [FiniteDimensional k V]
    (hker : LinearMap.ker B ≤ l.cocharacterWeightSpace V 0)
    (hg : (l.cocharacterWeightSpace V 0).map (Comodule.basePointsRepresentation V g) =
      l'.cocharacterWeightSpace V 0) (hm : m ∈ levi k l) (hm' : m' ∈ levi k l')
    (hgm : m' * g = g * m)
    (h : ∀ x ∈ l.weightFiltration V 1,
      Comodule.basePointsRepresentation V m x ∈ l.weightFiltration V 1)
    (h' : ∀ x ∈ l'.weightFiltration V 1,
      Comodule.basePointsRepresentation V m' x ∈ l'.weightFiltration V 1) :
    LinearMap.det ((Comodule.basePointsRepresentation V m).restrict h) *
        LinearMap.det (1 - (Comodule.basePointsRepresentation V m').restrict h') ^ 2 =
      LinearMap.det ((Comodule.basePointsRepresentation V m').restrict h') *
        LinearMap.det (1 - (Comodule.basePointsRepresentation V m).restrict h) ^ 2 := by
  let e : V ≃ₗ[k] V := .ofBijective _ (Representation.apply_bijective
    (Comodule.basePointsRepresentation (H := H) V) g)
  -- `g` permutes the radical of `B`, so the hypothesis on the radical passes to `l'`
  have hker' : LinearMap.ker B ≤ l'.cocharacterWeightSpace V 0 := by
    rw [← hg]
    rw [← hB.toSubmodule_kerSubrepresentation] at hker ⊢
    exact fun x hx ↦ ⟨_, hker (hB.kerSubrepresentation.apply_mem_toSubmodule g⁻¹ hx),
      Representation.self_inv_apply _ g x⟩
  have h₀ {l : H →ₐc[k] LaurentPolynomial k} {m : WithConv (H →ₐ[k] k)} (hm : m ∈ levi k l) :
      l.cocharacterWeightSpace V 0 ≤ (l.cocharacterWeightSpace V 0).comap
        (1 - Comodule.basePointsRepresentation V m) := fun x hx ↦
    sub_mem hx (mapsTo_basePointsRepresentation_cocharacterWeightSpace V
      ((l.conjCocharacter_eq_self_iff m).mpr hm) 0 hx)
  have hQ : LinearMap.det ((l'.cocharacterWeightSpace V 0).mapQ _
      (1 - Comodule.basePointsRepresentation V m') (h₀ hm')) =
      LinearMap.det ((l.cocharacterWeightSpace V 0).mapQ _
        (1 - Comodule.basePointsRepresentation V m) (h₀ hm)) := by
    refine LinearMap.det_mapQ_eq_of_map_eq e hg (fun x ↦ ?_) _ _
    have hx := LinearMap.congr_fun
      (congrArg (Comodule.basePointsRepresentation (H := H) V) hgm) x
    simp only [map_mul, mul_apply_eq_comp] at hx
    simp [e, hx]
  have hd : finrank k (l'.weightFiltration V 1) = finrank k (l.weightFiltration V 1) := by
    have h₁ := finrank_cocharacterWeightSpace_zero_add hB hker
    have h₂ := finrank_cocharacterWeightSpace_zero_add hB hker'
    have h₃ : finrank k (l'.cocharacterWeightSpace V 0) =
      finrank k (l.cocharacterWeightSpace V 0) := by rw [← hg]; exact e.finrank_map_eq _
    lia
  have h₁ := det_restrict_mul_det_mapQ_one_sub hB hker hm (h₀ hm) h
  have h₂ := det_restrict_mul_det_mapQ_one_sub hB hker' hm' (h₀ hm') h'
  rw [hQ, hd] at h₂
  have hε : ((-1 : k) ^ finrank k (l.weightFiltration V 1)) ≠ 0 := by simp
  refine mul_left_cancel₀ hε ?_
  linear_combination (LinearMap.det ((Comodule.basePointsRepresentation V m').restrict h')) * h₁ -
    (LinearMap.det ((Comodule.basePointsRepresentation V m).restrict h)) * h₂

end Form
end BialgHom
