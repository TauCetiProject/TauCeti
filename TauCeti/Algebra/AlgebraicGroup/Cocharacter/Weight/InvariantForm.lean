/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.RepresentationTheory.InvariantForm
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.LinearAlgebra.Eigenspace.Pairing

/-!
# Invariant forms and the weights of a cocharacter

Let `l` be a cocharacter of an affine group `G` over a domain with infinitely many units, let `V` be
a representation of `G`, and let `B` be a bilinear form on `V` that is invariant under the rational
points of `G`. Weight spaces of weights `a` and `b` are orthogonal unless `a + b = 0`.

Over a field, suppose that `V` is finite-dimensional and that the left radical of `B` lies in the
weight-zero space `V₀`. Then `B` restricts to a perfect pairing of the sum `V₊` of the weight spaces
of positive weight with the sum `V₋` of those of negative weight, and `dim V₀ + 2 dim V₊ = dim V`.

## Main results

* `BialgHom.apply_eq_zero_of_mem_cocharacterWeightSpace_of_add_ne_zero`: weight spaces whose weights
  do not add up to zero are orthogonal for an invariant form.
* `BialgHom.isPerfPair_domRestrict₁₂_weightFiltration`: an invariant form whose left radical has
  weight zero pairs `V₊` and `V₋` perfectly.
* `BialgHom.finrank_cocharacterWeightSpace_zero_add_two_mul_finrank_weightFiltration`: the formula
  for the dimensions.

## References

* J. S. Milne, *Algebraic Groups* (2017), §13.d, for the weight decomposition of a cocharacter.
-/

public section

open Module TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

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
  have hmem {n : ℤ} {v : V} (hv : v ∈ l.cocharacterWeightSpace V n) :=
    Module.End.eigenspace_le_maxGenEigenspace <| Module.End.mem_eigenspace_iff.mpr <|
      l.basePointsRepresentation_pointsHom_of_mem_cocharacterWeightSpace s hv
  refine B.apply_eq_zero_of_mem_maxGenEigenspace_of_compl₁₂_eq_smul (c := 1)
    (LinearMap.ext₂ fun x y ↦ by simpa using hB.apply (pointsHom R l s) x y) ?_ (hmem hx) (hmem hy)
  rw [← Units.val_mul, ← zpow_add]
  exact fun h ↦ hs (by simpa using h)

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

variable {k H V : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Comodule k H V] {l : H →ₐc[k] LaurentPolynomial k}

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

/-- If an invariant form has left radical of weight zero, the sum of the weight spaces of positive
weight has half the dimension of `V / V₀`. -/
theorem finrank_cocharacterWeightSpace_zero_add_two_mul_finrank_weightFiltration
    [FiniteDimensional k V] (hker : LinearMap.ker B ≤ l.cocharacterWeightSpace V 0) :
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

end Form

end BialgHom
