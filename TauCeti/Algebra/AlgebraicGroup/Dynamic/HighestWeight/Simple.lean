/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector

/-!
# The highest weight of a simple representation

Let `G = Spec H` be a smooth connected affine group over a field `k`, `π : H → k[X]` the coordinate
map of a homomorphism `D(X) → G` and `ψ` a cocharacter of `D(X)`, with `l = π.cocharacter ψ` the
resulting cocharacter of `G`. Suppose that the image of `D(X)` contains the centralizer `Z(l)`: the
functions that vanish on `D(X)` lie in the ideal `TauCeti.Cocharacter.leviDefiningHopfIdeal l` of
`Z(l)`. When `D(X)` is a closed subgroup `T` of `G`, this says that `Z(l) = T`, because `T` always
lies in `Z(l)`. For a split connected reductive group with a split maximal torus `T`, the condition
holds for the cocharacters of `T` that vanish on no root. No hypothesis is made on `k`, and no root
datum is used.

This file proves that the simple representations of `G` are determined by their highest weights, in
the sense of `BialgHom.IsHighestWeight`. Representations are comodules over `H`, finite or not.

* Let `v` be a highest weight vector of weight `x` of a representation `V`, and `N` the
  subrepresentation that `v` generates. The weight space of `x` in `N` is the line `k v`
  (`BialgHom.IsHighestWeightVector.cyclic_inf_weightSpace_eq_span_singleton`), and every other
  weight `y` of `N` has `⟨y, ψ⟩ < ⟨x, ψ⟩`
  (`BialgHom.IsHighestWeightVector.pairing_lt_of_cyclic_inf_weightSpace_ne_bot`). Moreover `N` has
  a greatest proper subrepresentation, and the image of `v` in the simple quotient of `N` is a
  highest weight vector of weight `x`
  (`BialgHom.IsHighestWeightVector.exists_isGreatest_isSimpleOrder_quotient`).
* The highest weight vectors of a simple representation `L` are the nonzero vectors of one line
  (`BialgHom.IsHighestWeightVector.iff_of_isSimpleOrder`), so `L` has exactly one highest weight
  (`BialgHom.existsUnique_isHighestWeight`), and the endomorphisms of `L` are the scalars
  (`BialgHom.exists_eq_smul_id_of_isSimpleOrder`). A simple representation is finite-dimensional
  by `TauCeti.Comodule.finite_of_isSimpleOrder`.
* Two simple representations are isomorphic exactly when they have the same highest weight
  (`BialgHom.IsHighestWeight.iff_exists_bijective`).

The existence of highest weights and their behaviour under tensor products need no hypothesis on
`G`; they are in `TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector`. The proofs apply the
theorems of `TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight` to the opposite cocharacter `-l`
and the big cell `P(-l) × U(l) → G`, which is dense because `G` is smooth and connected.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §§31.2 and 31.3.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 22.2.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

universe u

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type*} [CommGroup X]
  {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}

/-! ### The opposite parabolic -/

section Opposite

variable (π ψ)

/-- The restriction of functions on `G` to the opposite dynamic parabolic subgroup `P(-l)`, for
`l = π.cocharacter ψ`. -/
private noncomputable abbrev oppositeRestriction :
    H →ₗ[k] H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal :=
  (Ideal.Quotient.mkₐ k _).toLinearMap

/-- Restriction of functions to `P(-l)` kills its defining ideal. -/
private theorem oppositeRestriction_eq_zero (h : H)
    (hh : h ∈ parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)) :
    oppositeRestriction π ψ h = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr hh

/-- **The big cell `P(-l) × U(l)` is dense**, with `P(-l)` written as the dynamic parabolic of
the inverse cocharacter `ψ⁻¹`. -/
private theorem injective_map_oppositeRestriction_comp_comul [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective (TensorProduct.map (oppositeRestriction π ψ)
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul) := by
  -- The quotient by the ideal of `P(-l)` depends on the cocharacter, so substitute a variable.
  have key (m : H →ₐc[k] LaurentPolynomial k) (hm : m = (π.cocharacter ψ).oppositeCocharacter) :
      Function.Injective (TensorProduct.map
        (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal m).toIdeal).toLinearMap
        (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
          Coalgebra.comul) := by
    subst hm
    exact (π.cocharacter ψ).injective_map_parabolic_oppositeCocharacter_unipotent_comp_comul
  exact key _ (π.cocharacter_inv ψ)

variable {π ψ}

/-- When the image of `D(X)` contains `Z(l)`, the limits of the points of `P(-l)` factor through
`D(X)`: the restriction to `P(-l)` of the constant coefficient of conjugation by `-l` is the
composite of `π` with a functional `δ` on `k[X]`. -/
private theorem exists_comp_eq_oppositeRestriction_comp_conjugationCoeff
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) :
    ∃ δ : MonoidAlgebra k X →ₗ[k] H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal,
      δ ∘ₗ π.toCoalgHom.toLinearMap =
        oppositeRestriction π ψ ∘ₗ conjugationCoeff (π.cocharacter ψ⁻¹) 0 := by
  have hker : LinearMap.ker π.toCoalgHom.toLinearMap ≤ LinearMap.ker
      (oppositeRestriction π ψ ∘ₗ conjugationCoeff (π.cocharacter ψ⁻¹) 0) := fun h hh ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, conjugationCoeff_apply]
    refine oppositeRestriction_eq_zero π ψ _
      (coeff_zero_conjugationAlgHom_mem_parabolicDefiningHopfIdeal _ ?_)
    rw [cocharacter_inv, leviDefiningHopfIdeal_oppositeCocharacter]
    exact hψ h hh
  -- Over a field, the injection `H / ker π → k[X]` has a retraction.
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective
    ((LinearMap.ker π.toCoalgHom.toLinearMap).liftQ π.toCoalgHom.toLinearMap le_rfl)
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨(LinearMap.ker π.toCoalgHom.toLinearMap).liftQ _ hker ∘ₗ s, LinearMap.ext fun h ↦ ?_⟩
  have h' := LinearMap.congr_fun hs (Submodule.Quotient.mk h)
  rw [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.id_apply] at h'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h', Submodule.liftQ_apply]

/-- A functional that factors through `π` acts on the vectors of weight `x` through its value at
the character `x`, the same in every representation. -/
private theorem lTensor_coact_eq_tmul_of_comp_eq {D V : Type*} [AddCommGroup D] [Module k D]
    [AddCommGroup V] [Module k V] [Comodule k H V] {δ : MonoidAlgebra k X →ₗ[k] D} {f : H →ₗ[k] D}
    (h : δ ∘ₗ π.toCoalgHom.toLinearMap = f) {x : X} {v : V}
    (hv : v ∈ weightSpace V π.toCoalgHom x) :
    f.lTensor V (Comodule.coact v) = v ⊗ₜ[k] δ (MonoidAlgebra.single x 1) := by
  rw [← h, LinearMap.lTensor_comp_apply, LinearMap.lTensor_def V π.toCoalgHom.toLinearMap,
    mem_weightSpace.mp hv, LinearMap.lTensor_tmul]

end Opposite

namespace IsHighestWeightVector

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {x : X} {v : V}

/-- **The highest weight space of the subrepresentation generated by a highest weight vector is a
line.** Let `G` be smooth and connected over a field, and let the image of `D(X)` contain the
centralizer `Z(l)` of the cocharacter `l` given by `ψ`. In the subrepresentation generated by a
highest weight vector `v` of weight `x`, the vectors of weight `x` are the multiples of `v`. -/
theorem cyclic_inf_weightSpace_eq_span_singleton
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) :
    (Subcomodule.cyclic k H v).toSubmodule ⊓ weightSpace V π.toCoalgHom x = k ∙ v := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_oppositeRestriction_comp_conjugationCoeff hψ
  refine le_antisymm (cyclic_inf_weightSpace_le_span_of_cocharacter π ψ⁻¹
    (injective_map_oppositeRestriction_comp_comul π ψ) hv.mem_weightSpace
    hv.lTensor_coact_eq_tmul_one (lTensor_coact_eq_tmul_of_comp_eq hδ hv.mem_weightSpace)) ?_
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr
    ⟨Subcomodule.self_mem_cyclic v, hv.mem_weightSpace⟩

/-- **The highest weight is the highest.** Let `G` be smooth and connected over a field, and let the
image of `D(X)` contain the centralizer `Z(l)` of the cocharacter `l` given by `ψ`. Every weight
`y ≠ x` of the subrepresentation generated by a highest weight vector of weight `x` satisfies
`⟨y, ψ⟩ < ⟨x, ψ⟩`. -/
theorem pairing_lt_of_cyclic_inf_weightSpace_ne_bot
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) {y : X} (hyx : y ≠ x)
    (hy : (Subcomodule.cyclic k H v).toSubmodule ⊓ weightSpace V π.toCoalgHom y ≠ ⊥) :
    pairing y ψ < pairing x ψ := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_oppositeRestriction_comp_conjugationCoeff hψ
  have hle := pairing_le_of_cyclic_inf_weightSpace_ne_bot π ψ⁻¹
    (injective_map_oppositeRestriction_comp_comul π ψ) (oppositeRestriction_eq_zero π ψ)
    hv.mem_weightSpace hv.lTensor_coact_eq_tmul_one hy
  rw [pairing_inv_right, pairing_inv_right, neg_le_neg_iff] at hle
  refine hle.lt_of_ne fun heq ↦ ?_
  -- A vector of weight `y` in `N` has the weight of `v` for the cocharacter, so it is `c • v`.
  obtain ⟨w, ⟨hwN, hwy⟩, hw₀⟩ := (Submodule.ne_bot_iff _).mp hy
  have hwl := π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ⁻¹ y hwy
  rw [pairing_inv_right, heq, ← pairing_inv_right] at hwl
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp <|
    cyclic_inf_cocharacterWeightSpace_le_span _
      (injective_map_oppositeRestriction_comp_comul π ψ)
      (π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ⁻¹ x hv.mem_weightSpace)
      hv.lTensor_coact_eq_tmul_one (lTensor_coact_eq_tmul_of_comp_eq hδ hv.mem_weightSpace)
      ⟨hwN, hwl⟩
  exact hyx (eq_of_mem_weightSpace hw₀ hwy (Submodule.smul_mem _ c hv.mem_weightSpace))

/-- The highest weight space of a representation generated by a highest weight vector `v` is the
line through `v`. -/
theorem weightSpace_eq_span_singleton
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) (hgen : Subcomodule.cyclic k H v = ⊤) :
    weightSpace V π.toCoalgHom x = k ∙ v := by
  rw [← hv.cyclic_inf_weightSpace_eq_span_singleton hψ, hgen, Subcomodule.top_toSubmodule,
    top_inf_eq]

/-- **A representation generated by a highest weight vector has a greatest proper
subrepresentation**: the largest subrepresentation in which the highest weight does not occur. -/
theorem isGreatest_maxWeightFreeSubcomodule
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) (hgen : Subcomodule.cyclic k H v = ⊤) :
    IsGreatest {N : Subcomodule k H V | N ≠ ⊤} (maxWeightFreeSubcomodule V π.toCoalgHom x) :=
  DiagonalizableGroup.isGreatest_maxWeightFreeSubcomodule (Subcomodule.cyclic_eq_top_iff.mp hgen)
    (hv.weightSpace_eq_span_singleton hψ hgen) hv.ne_zero

/-- **A representation generated by a highest weight vector has a simple quotient**, by the largest
subrepresentation in which the highest weight does not occur. -/
theorem isSimpleOrder_quotient_maxWeightFreeSubcomodule
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) (hgen : Subcomodule.cyclic k H v = ⊤) :
    IsSimpleOrder (Subcomodule k H
      (V ⧸ (maxWeightFreeSubcomodule V π.toCoalgHom x).toSubmodule)) :=
  DiagonalizableGroup.isSimpleOrder_quotient_maxWeightFreeSubcomodule
    (Subcomodule.cyclic_eq_top_iff.mp hgen) (hv.weightSpace_eq_span_singleton hψ hgen) hv.ne_zero

/-- **The simple quotient of the subrepresentation generated by a highest weight vector.** Let `G`
be smooth and connected over a field, and let the image of `D(X)` contain the centralizer `Z(l)` of
the cocharacter `l` given by `ψ`. Let `v` be a highest weight vector of weight `x`, and `N` the
subrepresentation that `v` generates. Then `N` has a greatest proper subrepresentation `K`, the
quotient `N / K` is simple, and the image of `v` in `N / K` is a highest weight vector of weight
`x`. -/
theorem exists_isGreatest_isSimpleOrder_quotient
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) :
    ∃ K : Subcomodule k H (Subcomodule.cyclic k H v),
      IsGreatest {N : Subcomodule k H (Subcomodule.cyclic k H v) | N ≠ ⊤} K ∧
      IsSimpleOrder (Subcomodule k H (Subcomodule.cyclic k H v ⧸ K.toSubmodule)) ∧
      π.IsHighestWeightVector ψ x (K.mkQ ⟨v, Subcomodule.self_mem_cyclic v⟩) := by
  have hv' : π.IsHighestWeightVector ψ x
      (⟨v, Subcomodule.self_mem_cyclic v⟩ : Subcomodule.cyclic k H v) :=
    isHighestWeightVector_coe_iff.mp hv
  have hgen := Subcomodule.cyclic_mk_self (k := k) (C := H) v
  have hK := hv'.isGreatest_maxWeightFreeSubcomodule hψ hgen
  exact ⟨_, hK, hv'.isSimpleOrder_quotient_maxWeightFreeSubcomodule hψ hgen,
    hv'.map _ (mt (Subcomodule.mkQ_eq_zero_iff _ _).mp fun h ↦
      hK.1 (Subcomodule.cyclic_eq_top_iff.mp hgen _ h))⟩

end IsHighestWeightVector

/-! ### Simple representations -/

section Simple

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {L L' : Type*} [AddCommGroup L] [Module k L] [Comodule k H L] [IsSimpleOrder (Subcomodule k H L)]
  [AddCommGroup L'] [Module k L'] [Comodule k H L'] {x y : X}

/-- **The highest weight vectors of a simple representation are the nonzero vectors of one line.**
Let `G` be smooth and connected over a field, and let the image of `D(X)` contain the centralizer
`Z(l)` of the cocharacter `l` given by `ψ`. Let `v` be a highest weight vector of weight `x` of a
simple representation. Then `w` is a highest weight vector of weight `y` exactly when `y = x` and
`w` is a nonzero multiple of `v`. -/
theorem IsHighestWeightVector.iff_of_isSimpleOrder
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) {v w : L}
    (hv : π.IsHighestWeightVector ψ x v) :
    π.IsHighestWeightVector ψ y w ↔ y = x ∧ w ≠ 0 ∧ w ∈ k ∙ v := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ⟩ := exists_comp_eq_oppositeRestriction_comp_conjugationCoeff hψ
    have hmem := mem_span_singleton_of_lTensor_coact_eq_tmul π ψ⁻¹
      (injective_map_oppositeRestriction_comp_comul π ψ) (oppositeRestriction_eq_zero π ψ)
      hv.mem_weightSpace hw.mem_weightSpace hv.lTensor_coact_eq_tmul_one
      hw.lTensor_coact_eq_tmul_one (lTensor_coact_eq_tmul_of_comp_eq hδ hv.mem_weightSpace)
      hv.ne_zero hw.ne_zero
    exact ⟨eq_of_mem_weightSpace hw.ne_zero hw.mem_weightSpace
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv.mem_weightSpace hmem), hw.ne_zero, hmem⟩
  · rintro ⟨rfl, hw₀, hw⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact hv.smul hw₀

variable (L) in
/-- **A simple representation has exactly one highest weight.** Let `G` be smooth and connected over
a field, and let the image of `D(X)` contain the centralizer `Z(l)` of the cocharacter `l` given by
`ψ`. -/
theorem existsUnique_isHighestWeight
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) :
    ∃! x, π.IsHighestWeight ψ L x := by
  have := Comodule.nontrivial_of_isSimpleOrder k H L
  obtain ⟨x, hx⟩ := π.exists_isHighestWeight ψ L
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  obtain ⟨w, hw⟩ := isHighestWeight_iff.mp hy
  exact ((hv.iff_of_isSimpleOrder hψ).mp hw).1

/-- The weight space of the highest weight of a simple representation is a line. -/
theorem IsHighestWeight.finrank_weightSpace
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hx : π.IsHighestWeight ψ L x) : Module.finrank k (weightSpace L π.toCoalgHom x) = 1 := by
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
  rw [hv.weightSpace_eq_span_singleton hψ (Subcomodule.cyclic_eq_top_of_ne_zero hv.ne_zero)]
  exact finrank_span_singleton hv.ne_zero

/-- Every weight `y` of a simple representation other than its highest weight `x` satisfies
`⟨y, ψ⟩ < ⟨x, ψ⟩`. -/
theorem IsHighestWeight.pairing_lt
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hx : π.IsHighestWeight ψ L x) (hyx : y ≠ x) (hy : weightSpace L π.toCoalgHom y ≠ ⊥) :
    pairing y ψ < pairing x ψ := by
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
  refine hv.pairing_lt_of_cyclic_inf_weightSpace_ne_bot hψ hyx ?_
  rwa [Subcomodule.cyclic_eq_top_of_ne_zero hv.ne_zero, Subcomodule.top_toSubmodule, top_inf_eq]

include π ψ in
/-- **The endomorphisms of a simple representation are the scalars.** Let `G` be smooth and
connected over a field, and let the image of `D(X)` contain the centralizer `Z(l)` of the
cocharacter `l` given by `ψ`. The field need not be algebraically closed. -/
theorem exists_eq_smul_id_of_isSimpleOrder
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (φ : Comodule.Hom k H L L) : ∃ c : k, φ = c • Comodule.Hom.id k H L :=
  let ⟨_, hx, _⟩ := existsUnique_isHighestWeight L hψ
  exists_eq_smul_id_of_finrank_weightSpace_eq_one (hx.finrank_weightSpace hψ) φ

variable [IsSimpleOrder (Subcomodule k H L')]

/-- **A simple representation is determined by its highest weight.** Let `G` be smooth and connected
over a field, and let the image of `D(X)` contain the centralizer `Z(l)` of the cocharacter `l`
given by `ψ`. Given highest weight vectors `v` and `v'` of the same weight in simple representations
`L` and `L'`, there is a bijective morphism `L → L'` taking `v` to `v'`. It is the only morphism
taking `v` to `v'`, by `TauCeti.Comodule.Hom.eq_of_apply_eq`. -/
theorem IsHighestWeightVector.exists_bijective_apply_eq
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) {v : L} {v' : L'}
    (hv : π.IsHighestWeightVector ψ x v) (hv' : π.IsHighestWeightVector ψ x v') :
    ∃ φ : Comodule.Hom k H L L', Function.Bijective φ ∧ φ v = v' := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_oppositeRestriction_comp_conjugationCoeff hψ
  exact exists_bijective_apply_eq_of_lTensor_coact_eq_tmul π ψ⁻¹
    (injective_map_oppositeRestriction_comp_comul π ψ) hv.mem_weightSpace hv'.mem_weightSpace
    hv.lTensor_coact_eq_tmul_one hv'.lTensor_coact_eq_tmul_one
    (lTensor_coact_eq_tmul_of_comp_eq hδ hv.mem_weightSpace)
    (lTensor_coact_eq_tmul_of_comp_eq hδ hv'.mem_weightSpace) hv.ne_zero hv'.ne_zero

/-- **Two simple representations are isomorphic exactly when they have the same highest weight.**
Let `G` be smooth and connected over a field, and let the image of `D(X)` contain the centralizer
`Z(l)` of the cocharacter `l` given by `ψ`. Let `x` be the highest weight of the simple
representation `L`. Then the simple representation `L'` has highest weight `x` exactly when there is
a bijective morphism `L → L'`. -/
theorem IsHighestWeight.iff_exists_bijective
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hx : π.IsHighestWeight ψ L x) :
    π.IsHighestWeight ψ L' x ↔ ∃ φ : Comodule.Hom k H L L', Function.Bijective φ := by
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
  refine ⟨fun hx' ↦ ?_, fun ⟨φ, hφ⟩ ↦
    (hv.map φ ((map_ne_zero_iff φ hφ.1).mpr hv.ne_zero)).isHighestWeight⟩
  obtain ⟨v', hv'⟩ := isHighestWeight_iff.mp hx'
  obtain ⟨φ, hφ, -⟩ := hv.exists_bijective_apply_eq hψ hv'
  exact ⟨φ, hφ⟩

end Simple

end BialgHom
