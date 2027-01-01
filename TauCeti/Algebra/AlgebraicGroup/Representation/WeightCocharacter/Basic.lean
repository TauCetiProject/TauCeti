/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.Representation.JordanDecomposition.Eigenvalue
public import TauCeti.Algebra.AlgebraicGroup.Representation.MixedPoint
public import TauCeti.NumberTheory.WeilNumber.Mixed
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.NumberTheory.WeilNumber.Power
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The weight cocharacter of a mixed point

Let `G = Spec H` be an affine group over an algebraically closed field `k` of characteristic zero,
and let `γ ∈ G(k)` be mixed relative to `q` (`TauCeti.HopfAlgebra.IsMixedPoint`): on every
finite-dimensional representation of `G`, the eigenvalues of `γ` are Weil `q`-numbers of integral
weights. For example, `γ` is the image of a Frobenius element under a parameter whose associated
sheaves are mixed with integral weights.

The weight of a Weil number is additive on products, so it is a homomorphism from the group of
eigenvalues of `γ` to `ℤ`, and it defines a cocharacter of `G`: the **weight cocharacter**
`TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`. It is characterized by the property that its
weight-`n` space on every finite-dimensional representation is the part of weight `n` of `γ`
(`TauCeti.weightPart`). In particular its weight multiplicities are those of `γ`. It depends only on
the semisimple part of `γ`, it is centralized by the centralizer of `γ`, and it does not change when
`γ` and `q` are replaced by `γ ^ r` and `q ^ r`, that is, under a finite extension of the residue
field.

## Main definitions

* `TauCeti.HopfAlgebra.IsMixedPoint.weightHom`: the weight, as a homomorphism on the eigenvalue
  group of a mixed point.
* `TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter`: the weight cocharacter of a mixed point.

## Main results

* `BialgHom.cocharacterWeightSpace_eq_weightPart_of_forall_le`: a comparison of the weight spaces of
  a cocharacter with the weight parts of an endomorphism.
* `TauCeti.HopfAlgebra.IsMixedPoint.cocharacterWeightSpace_weightCocharacter`: its weight spaces are
  the weight parts of `γ`.
* `TauCeti.HopfAlgebra.IsMixedPoint.weightFiltration_oppositeCocharacter_weightCocharacter`: the
  filtration of its opposite is the increasing filtration by the weights of `γ`.
* `TauCeti.HopfAlgebra.IsMixedPoint.count_weightMultiset_eq_finrank`: its weight multiplicities are
  those of `γ`.
* `TauCeti.HopfAlgebra.IsMixedPoint.eq_weightCocharacter_of_forall` and
  `TauCeti.HopfAlgebra.IsMixedPoint.eq_weightCocharacter`: it is determined by its weight spaces on
  all finite-dimensional representations, or on one faithful representation.
* `TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter_mapDomain`,
  `TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter_mul_mul_inv`,
  `TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter_inv`,
  `TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter_pow_pow` and
  `TauCeti.HopfAlgebra.IsMixedPoint.weightCocharacter_semisimplePart`: its behaviour under
  morphisms, conjugation, inversion, powers and the Jordan decomposition.
* `TauCeti.HopfAlgebra.IsMixedPoint.mem_levi_weightCocharacter`: it is centralized by the
  centralizer of `γ`.

## References

* P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), §1.2, for weights.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3–2.4 and §10.1, for the weights of the image of Frobenius along all
  representations of the dual group.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter Module

/-- If all vectors of weight `n` for a cocharacter `l` have weight `n` for an endomorphism `φ`, for
every `n`, then the weight spaces of `l` are the weight parts of `φ`. -/
theorem BialgHom.cocharacterWeightSpace_eq_weightPart_of_forall_le {k H V : Type*} [Field k]
    [Algebra ℚ k] [Semiring H] [Bialgebra k H] [AddCommGroup V] [Module k V]
    [TauCeti.Comodule k H V] [FiniteDimensional k V] {q : ℝ} {φ : Module.End k V}
    {l : H →ₐc[k] LaurentPolynomial k}
    (h : ∀ n, l.cocharacterWeightSpace V n ≤ TauCeti.weightPart q n φ) (n : ℤ) :
    l.cocharacterWeightSpace V n = TauCeti.weightPart q n φ :=
  congrFun ((TauCeti.iSupIndep_weightPart.le_iff_eq_of_iSup_eq_top
    (l.iSup_cocharacterWeightSpace_eq_top V)).mp h) n

namespace TauCeti

namespace HopfAlgebra

universe u

variable {k H V : Type u} [Field k] [Algebra ℚ k] [CommRing H]
  [_root_.HopfAlgebra k H] [AddCommGroup V] [Module k V] [Comodule k H V] {q : ℝ}
  {γ : WithConv (H →ₐ[k] k)}

namespace IsMixedPoint

/-- The weight of the eigenvalues of a mixed point, as a homomorphism from its eigenvalue group to
`ℤ`. -/
noncomputable def weightHom (hγ : IsMixedPoint q γ) :
    eigenvalueSubgroup γ →* Multiplicative ℤ :=
  .mk' (fun z ↦ .ofAdd (weilWeight q ((z : kˣ) : k))) fun z z' ↦ by
    rw [Subgroup.coe_mul, Units.val_mul,
      weilWeight_mul (hγ.exists_isWeilNumber_of_mem_eigenvalueSubgroup z.property)
        (hγ.exists_isWeilNumber_of_mem_eigenvalueSubgroup z'.property), ofAdd_add]

/-- The value of `weightHom` at `z` is the weight of the Weil number `z`. -/
@[simp]
theorem pairing_weightHom (hγ : IsMixedPoint q γ) (z : eigenvalueSubgroup γ) :
    DiagonalizableGroup.pairing z hγ.weightHom = weilWeight q ((z : kˣ) : k) := by
  simp [DiagonalizableGroup.pairing_def, weightHom]

variable [IsAlgClosed k]

/-- **The weight cocharacter of a mixed point.** It is the cocharacter of `G` whose weight-`n` space
on every finite-dimensional representation is the part of weight `n` of `γ`
(`TauCeti.HopfAlgebra.IsMixedPoint.cocharacterWeightSpace_weightCocharacter`). -/
noncomputable def weightCocharacter (hγ : IsMixedPoint q γ) : H →ₐc[k] LaurentPolynomial k :=
  eigenvalueCocharacter γ hγ.weightHom

/-- The weight cocharacter is the cocharacter defined by the weights of the eigenvalues of `γ`. -/
theorem weightCocharacter_def (hγ : IsMixedPoint q γ) :
    hγ.weightCocharacter = eigenvalueCocharacter γ hγ.weightHom := (rfl)

/-- **The weight spaces of the weight cocharacter are the weight parts of `γ`.** -/
@[simp]
theorem cocharacterWeightSpace_weightCocharacter (hγ : IsMixedPoint q γ) (M : Type u)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (n : ℤ) :
    hγ.weightCocharacter.cocharacterWeightSpace M n =
      weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ) := by
  set ρ := Comodule.basePointsRepresentation (R := k) (H := H) M
  have hW (z : eigenvalueSubgroup γ) :
      IsWeilNumber q n ((z : kˣ) : k) ↔ weilWeight q ((z : kˣ) : k) = n :=
    isWeilNumber_iff_weilWeight_eq (hγ.exists_isWeilNumber_of_mem_eigenvalueSubgroup z.property)
  rw [weightCocharacter, cocharacterWeightSpace_eigenvalueCocharacter,
    weightPart_eq_iSup_maxGenEigenspace (IsAlgClosed.splits _)]
  simp only [pairing_weightHom]
  refine le_antisymm (iSup₂_le fun z hz ↦ le_iSup₂_of_le _ ((hW z).mpr hz) le_rfl)
    (iSup₂_le fun μ hμ ↦ ?_)
  by_cases h : (ρ γ).maxGenEigenspace μ = ⊥
  · exact h ▸ bot_le
  · obtain ⟨z, rfl⟩ := exists_eigenvalueSubgroup_eq_of_hasEigenvalue
      (Module.End.maxGenEigenspace_ne_bot_iff.mp h)
    exact le_iSup₂_of_le z ((hW z).mp hμ) le_rfl

/-- The decreasing filtration of the opposite of the weight cocharacter is the increasing filtration
by the weights of `γ`, with the sign of the index changed. -/
theorem weightFiltration_oppositeCocharacter_weightCocharacter
    (hγ : IsMixedPoint q γ) (M : Type u) [AddCommGroup M] [Module k M] [Comodule k H M]
    [FiniteDimensional k M] (a : ℤ) :
    hγ.weightCocharacter.oppositeCocharacter.weightFiltration M a =
      ⨆ n ≤ -a, weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ) := by
  simp only [weightFiltration_def, cocharacterWeightSpace_oppositeCocharacter,
    hγ.cocharacterWeightSpace_weightCocharacter]
  exact (Equiv.neg ℤ).iSup_congr fun n ↦ by simp

/-- The multiplicity of the weight `n` among the weights of `γ` on a representation is the dimension
of the weight-`n` space of the weight cocharacter. -/
theorem count_weightMultiset_eq_finrank (hγ : IsMixedPoint q γ) (M : Type u)
    [AddCommGroup M] [Module k M] [Comodule k H M] [FiniteDimensional k M] (n : ℤ) :
    (weightMultiset q (Comodule.basePointsRepresentation (R := k) (H := H) M γ)).count n =
      finrank k (hγ.weightCocharacter.cocharacterWeightSpace M n) := by
  rw [count_weightMultiset (hγ.isMixed_basePointsRepresentation M),
    cocharacterWeightSpace_weightCocharacter]

/-- **Characterization of the weight cocharacter.** A cocharacter whose weight-`n` vectors in one
faithful representation have weight `n` for `γ`, for all `n`, is the weight cocharacter of `γ`. -/
theorem eq_weightCocharacter (hγ : IsMixedPoint q γ) [FiniteDimensional k V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V)) {l : H →ₐc[k] LaurentPolynomial k}
    (h : ∀ n, l.cocharacterWeightSpace V n ≤
      weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) V γ)) :
    l = hγ.weightCocharacter :=
  hV.eq_of_forall_cocharacterWeightSpace_le fun n ↦ by
    rw [cocharacterWeightSpace_weightCocharacter]
    exact h n

/-- **Characterization of the weight cocharacter.** A cocharacter whose weight-`n` vectors in every
finite-dimensional representation have weight `n` for `γ`, for all `n`, is the weight cocharacter of
`γ`. If `G` has a faithful representation, it is enough to test that one
(`TauCeti.HopfAlgebra.IsMixedPoint.eq_weightCocharacter`). -/
theorem eq_weightCocharacter_of_forall (hγ : IsMixedPoint q γ) {l : H →ₐc[k] LaurentPolynomial k}
    (h : ∀ (M : FGComoduleCat.{u, u, u} k H) (n : ℤ), l.cocharacterWeightSpace M n ≤
      weightPart q n (Comodule.basePointsRepresentation (R := k) (H := H) M γ)) :
    l = hγ.weightCocharacter :=
  eq_of_forall_cocharacterWeightSpace_le fun M n ↦ by
    rw [cocharacterWeightSpace_weightCocharacter]
    exact h M n

-- This is not a `simp` lemma: `BialgHom.mapDomain_apply` is one, and it rewrites the image point on
-- the left-hand side first.
/-- The weight cocharacter is compatible with morphisms of affine groups: the weight cocharacter of
the image of a point is the image of its weight cocharacter. -/
theorem weightCocharacter_mapDomain {H' : Type u} [CommRing H'] [_root_.HopfAlgebra k H']
    {γ : WithConv (H' →ₐ[k] k)} (hγ : IsMixedPoint q γ) (φ : H →ₐc[k] H') :
    (hγ.mapDomain φ).weightCocharacter = hγ.weightCocharacter.comp φ := by
  refine (eq_weightCocharacter_of_forall _ fun M n ↦ ?_).symm
  let _ : Comodule k H' M := Comodule.Corestrict φ.toCoalgHom
  rw [← cocharacterWeightSpace_corestrict, cocharacterWeightSpace_weightCocharacter,
    Comodule.basePointsRepresentation_corestrict]

/-- The weight cocharacter of a conjugate `x γ x⁻¹` is the conjugate by `x` of the weight
cocharacter of `γ`. -/
@[simp]
theorem weightCocharacter_mul_mul_inv (hγ : IsMixedPoint q γ) (x : WithConv (H →ₐ[k] k)) :
    (isMixedPoint_conj_iff (x := x).mpr hγ).weightCocharacter =
      hγ.weightCocharacter.conjCocharacter x := by
  refine (eq_weightCocharacter_of_forall _ fun M n ↦ ?_).symm
  rw [← map_cocharacterWeightSpace_basePointsRepresentation,
    cocharacterWeightSpace_weightCocharacter]
  refine LinearMap.map_weightPart_le _ ?_
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
    inv_mul_cancel_right]

/-- **The centralizer of `γ` centralizes its weight cocharacter.** -/
theorem mem_levi_weightCocharacter (hγ : IsMixedPoint q γ) {x : WithConv (H →ₐ[k] k)}
    (hx : Commute x γ) : x ∈ levi k hγ.weightCocharacter := by
  rw [← conjCocharacter_eq_self_iff, ← weightCocharacter_mul_mul_inv]
  congr 1
  rw [hx.eq, mul_inv_cancel_right]

/-- The weight cocharacter of the inverse of a point is the opposite of its weight cocharacter. -/
@[simp]
theorem weightCocharacter_inv (hγ : IsMixedPoint q γ) :
    hγ.inv.weightCocharacter = hγ.weightCocharacter.oppositeCocharacter := by
  refine (eq_weightCocharacter_of_forall _ fun M n ↦ ?_).symm
  rw [cocharacterWeightSpace_oppositeCocharacter, cocharacterWeightSpace_weightCocharacter,
    weightPart_of_mul_eq_one (G := Comodule.basePointsRepresentation M γ⁻¹)
      (F := Comodule.basePointsRepresentation M γ) (by rw [← map_mul, inv_mul_cancel, map_one])]

/-- **Invariance under extension of the residue field.** The weight cocharacter of `γ ^ r` relative
to `q ^ r` is that of `γ` relative to `q`. -/
@[simp]
theorem weightCocharacter_pow_pow (hγ : IsMixedPoint q γ) {r : ℕ} (hr : r ≠ 0) :
    ((isMixedPoint_pow_iff hr (zero_le_one.trans hγ.one_lt.le)).mpr hγ).weightCocharacter =
      hγ.weightCocharacter := by
  refine (eq_weightCocharacter_of_forall _ fun M n ↦ ?_).symm
  rw [cocharacterWeightSpace_weightCocharacter, map_pow,
    weightPart_pow hr (zero_le_one.trans hγ.one_lt.le)]

/-- The weight cocharacter of a point is that of its semisimple part. -/
@[simp]
theorem weightCocharacter_semisimplePart (hγ : IsMixedPoint q γ) :
    (isMixedPoint_semisimplePart_iff.mpr hγ).weightCocharacter = hγ.weightCocharacter := by
  refine (eq_weightCocharacter_of_forall _ fun M n ↦ ?_).symm
  rw [cocharacterWeightSpace_weightCocharacter,
    weightPart_eq_iSup_maxGenEigenspace (IsAlgClosed.splits _),
    weightPart_eq_iSup_maxGenEigenspace (IsAlgClosed.splits _)]
  simp only [maxGenEigenspace_basePointsRepresentation_semisimplePart, le_refl]

end IsMixedPoint

end HopfAlgebra

end TauCeti
