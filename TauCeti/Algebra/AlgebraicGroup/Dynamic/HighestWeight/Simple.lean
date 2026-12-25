/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse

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
* The bound on the weights of `N` holds for other cocharacters than `ψ`, and without the hypothesis
  on `Z(l)`: if every adjoint weight positive for `ψ'` is positive for `ψ`, then `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩`
  for every weight `y` of `N`
  (`BialgHom.IsHighestWeightVector.pairing_le_of_cyclic_inf_weightSpace_ne_bot_of_forall_pos`, and
  `BialgHom.IsHighestWeightVector.pairing_le_of_basis_cyclic` for the weights of a basis).
* The highest weight vectors of a simple representation `L` are the nonzero vectors of one line
  (`BialgHom.IsHighestWeightVector.iff_of_isSimpleOrder`), so `L` has exactly one highest weight
  (`BialgHom.existsUnique_isHighestWeight`), and the endomorphisms of `L` are the scalars
  (`BialgHom.exists_eq_smul_id_of_isSimpleOrder`). A simple representation is finite-dimensional
  by `TauCeti.Comodule.finite_of_isSimpleOrder`.
* Two simple representations are isomorphic exactly when they have the same highest weight
  (`BialgHom.IsHighestWeight.iff_exists_bijective`).

Two facts about the opposite dynamic parabolic subgroup `P(-l)` are used throughout. The big cell
`P(-l) × U(l) → G` is dense
(`BialgHom.injective_map_parabolic_cocharacter_inv_unipotent_comp_comul`). And for a function `f`
on `G`, the function `p ↦ f(lim p)` on `P(-l)`, with the limit taken under `-l`, depends linearly on
the restriction of `f` to `D(X)`
(`BialgHom.exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero`).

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

/-- **The big cell `P(-l) × U(l)` is dense**, for `G` smooth and connected over a field, with
`P(-l)` written as the dynamic parabolic of the inverse cocharacter `ψ⁻¹`. -/
theorem injective_map_parabolic_cocharacter_inv_unipotent_comp_comul [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] :
    Function.Injective (TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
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

/-- When the scheme-theoretic image of `D(X)` contains `Z(l)`, the restriction to `P(-l)` of the
constant coefficient of conjugation by `-l` factors `k`-linearly through `π`: it is `δ ∘ π` for a
`k`-linear map `δ` on `k[X]`. The map `δ` need not be multiplicative, so this gives no factorization
of the points of `P(-l)`, or of their limits, through `D(X)`. -/
theorem exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) :
    ∃ δ : MonoidAlgebra k X →ₗ[k] H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal,
      δ ∘ₗ π.toCoalgHom.toLinearMap =
        (Ideal.Quotient.mkₐ k
          (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap ∘ₗ
            conjugationCoeff (π.cocharacter ψ⁻¹) 0 := by
  refine (LinearMap.exists_comp_eq_iff_ker_le_of_isSemisimpleModule _ _).mpr
    (ker_le_ker_comp_conjugationCoeff_zero (fun h hh ↦ ?_)
      (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh))
  rw [cocharacter_inv, leviDefiningHopfIdeal_oppositeCocharacter]
  exact hψ h hh

end Opposite

namespace IsHighestWeightVector

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {x : X} {v : V}

/-- **The weights of the subrepresentation generated by a highest weight vector are bounded by the
highest weight.** Let `G` be smooth and connected over a field, with a homomorphism `D(X) → G`, and
let `v` be a highest weight vector of weight `x` for `ψ`. Let `ψ'` be a cocharacter such that every
adjoint weight `χ` with `⟨χ, ψ'⟩ > 0` has `⟨χ, ψ⟩ > 0`; for instance `ψ' = ψ`, or `ψ'` dominant and
`ψ` dominant regular in a reductive group. Then every weight `y` of the subrepresentation generated
by `v` satisfies `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩`. -/
theorem pairing_le_of_cyclic_inf_weightSpace_ne_bot_of_forall_pos {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {ψ ψ' : X →* Multiplicative ℤ} {x : X}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < pairing χ ψ' → 0 < pairing χ ψ)
    (hv : π.IsHighestWeightVector ψ x v) {y : X}
    (hy : (Subcomodule.cyclic k H v).toSubmodule ⊓ weightSpace V π.toCoalgHom y ≠ ⊥) :
    pairing y ψ' ≤ pairing x ψ' := by
  -- The opposite parabolic `P(-l)` lies in the opposite parabolic of `ψ'`.
  have hP : parabolicDefiningHopfIdeal (π.cocharacter ψ'⁻¹) ≤
      parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹) := by
    refine (parabolicDefiningHopfIdeal_cocharacter_le_iff (H := FiniteTypeCommHopfAlgCat.of k H)
      π ψ⁻¹ ψ'⁻¹).mpr fun χ hχ ↦ ?_
    rw [pairing_inv_right, pairing_inv_right, Left.nonneg_neg_iff, Left.nonneg_neg_iff]
    exact fun h ↦ not_lt.mp fun h' ↦ (hψ χ hχ h').not_ge h
  have hle := BialgHom.pairing_le_of_cyclic_inf_weightSpace_ne_bot π ψ'⁻¹
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ)
    (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hP hh))
    hv.mem_weightSpace hv.lTensor_coact_eq_tmul_one hy
  rwa [pairing_inv_right, pairing_inv_right, neg_le_neg_iff] at hle

/-- In a basis of weight vectors of the subrepresentation generated by a highest weight vector `v`
of weight `x`, every weight `y` satisfies `⟨y, ψ'⟩ ≤ ⟨x, ψ'⟩`, for the cocharacters `ψ'` of
`pairing_le_of_cyclic_inf_weightSpace_ne_bot_of_forall_pos`. -/
theorem pairing_le_of_basis_cyclic {X : Type u} [CommGroup X]
    {π : H →ₐc[k] MonoidAlgebra k X} {ψ ψ' : X →* Multiplicative ℤ} {x : X}
    (hψ : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 < pairing χ ψ' → 0 < pairing χ ψ)
    (hv : π.IsHighestWeightVector ψ x v) {ι : Type*}
    (b : Module.Basis ι k (Subcomodule.cyclic k H v)) {wt : ι → X}
    (hb : ∀ i, b i ∈ weightSpace (Subcomodule.cyclic k H v) π.toCoalgHom (wt i)) (i : ι) :
    pairing (wt i) ψ' ≤ pairing x ψ' := by
  refine hv.pairing_le_of_cyclic_inf_weightSpace_ne_bot_of_forall_pos hψ <|
    (Submodule.ne_bot_iff _).mpr ⟨b i, ⟨(b i).property, ?_⟩, fun h ↦ b.ne_zero i (Subtype.ext h)⟩
  simpa using map_mem_weightSpace π.toCoalgHom (Subcomodule.subtype _) (hb i)

/-- **The highest weight space of the subrepresentation generated by a highest weight vector is a
line.** Let `G` be smooth and connected over a field, and let the image of `D(X)` contain the
centralizer `Z(l)` of the cocharacter `l` given by `ψ`. In the subrepresentation generated by a
highest weight vector `v` of weight `x`, the vectors of weight `x` are the multiples of `v`. -/
theorem cyclic_inf_weightSpace_eq_span_singleton
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) :
    (Subcomodule.cyclic k H v).toSubmodule ⊓ weightSpace V π.toCoalgHom x = k ∙ v := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
  refine le_antisymm (cyclic_inf_weightSpace_le_span_of_cocharacter π ψ⁻¹
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ) hv.mem_weightSpace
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
  obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
  have hle := pairing_le_of_cyclic_inf_weightSpace_ne_bot π ψ⁻¹
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ)
    (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh)
    hv.mem_weightSpace hv.lTensor_coact_eq_tmul_one hy
  rw [pairing_inv_right, pairing_inv_right, neg_le_neg_iff] at hle
  refine hle.lt_of_ne fun heq ↦ ?_
  -- A vector of weight `y` in `N` has the weight of `v` for the cocharacter, so it is `c • v`.
  obtain ⟨w, ⟨hwN, hwy⟩, hw₀⟩ := (Submodule.ne_bot_iff _).mp hy
  have hwl := π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ⁻¹ y hwy
  rw [pairing_inv_right, heq, ← pairing_inv_right] at hwl
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp <|
    cyclic_inf_cocharacterWeightSpace_le_span _
      (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ)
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
  exact ⟨_, hv'.isGreatest_maxWeightFreeSubcomodule hψ hgen,
    hv'.isSimpleOrder_quotient_maxWeightFreeSubcomodule hψ hgen,
    hv'.map _ (mkQ_maxWeightFreeSubcomodule_ne_zero (Subcomodule.cyclic_eq_top_iff.mp hgen)
      (hv'.weightSpace_eq_span_singleton hψ hgen) hv'.ne_zero)⟩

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
  · obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
    have hmem := mem_span_singleton_of_lTensor_coact_eq_tmul π ψ⁻¹
      (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ)
      (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh)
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
  obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
  exact exists_bijective_apply_eq_of_lTensor_coact_eq_tmul π ψ⁻¹
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ)
    hv.mem_weightSpace hv'.mem_weightSpace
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
