/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Smooth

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
  (`BialgHom.IsHighestWeight.iff_exists_bijective`). A finite-dimensional representation with a
  highest weight vector of the same weight as a simple one, and of no larger dimension, is
  isomorphic to it
  (`BialgHom.IsHighestWeightVector.exists_bijective_apply_eq_of_finrank_le`).
* A highest weight vector of a simple representation `L`, of a weight fixed by an endomorphism `σ`
  of `G` that maps `U(l)` into itself, is fixed by a morphism from `L` to its twist by `σ`
  (`BialgHom.IsHighestWeightVector.exists_rTensor_comp_coact_eq`).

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

namespace IsHighestWeightVector

variable {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] {x : X} {v : V}

section Smooth

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]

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

end Smooth

variable (hbig : Function.Injective (TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap ∘ₗ
        Coalgebra.comul))

include hbig

/-- **The highest weight space of the subrepresentation generated by a highest weight vector is a
line.** Suppose restriction to the big cell is injective and the image of `D(X)` contains the
centralizer `Z(l)` of the cocharacter `l` given by `ψ`. In the subrepresentation generated by a
highest weight vector `v` of weight `x`, the vectors of weight `x` are the multiples of `v`. -/
theorem cyclic_inf_weightSpace_eq_span_singleton
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) :
    (Subcomodule.cyclic k H v).toSubmodule ⊓ weightSpace V π.toCoalgHom x = k ∙ v := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
  refine le_antisymm (cyclic_inf_weightSpace_le_span_of_cocharacter π ψ⁻¹
    hbig hv.mem_weightSpace
    hv.lTensor_coact_eq_tmul_one (lTensor_coact_eq_tmul_of_comp_eq hδ hv.mem_weightSpace)) ?_
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr
    ⟨Subcomodule.self_mem_cyclic v, hv.mem_weightSpace⟩

/-- **The highest weight is the highest.** Suppose restriction to the big cell
is injective and the image of `D(X)` contains the centralizer `Z(l)` of the cocharacter `l`
given by `ψ`. Every weight
`y ≠ x` of the subrepresentation generated by a highest weight vector of weight `x` satisfies
`⟨y, ψ⟩ < ⟨x, ψ⟩`. -/
theorem pairing_lt_of_cyclic_inf_weightSpace_ne_bot
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) {y : X} (hyx : y ≠ x)
    (hy : (Subcomodule.cyclic k H v).toSubmodule ⊓ weightSpace V π.toCoalgHom y ≠ ⊥) :
    pairing y ψ < pairing x ψ := by
  obtain ⟨δ, hδ⟩ := exists_comp_eq_mk_parabolic_comp_conjugationCoeff_zero hψ
  have hle := pairing_le_of_cyclic_inf_weightSpace_ne_bot π ψ⁻¹ hbig
    (fun _ hh ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hh)
    hv.mem_weightSpace hv.lTensor_coact_eq_tmul_one hy
  rw [pairing_inv_right, pairing_inv_right, neg_le_neg_iff] at hle
  refine hle.lt_of_ne fun heq ↦ ?_
  -- A vector of weight `y` in `N` has the weight of `v` for the cocharacter, so it is `c • v`.
  obtain ⟨w, ⟨hwN, hwy⟩, hw₀⟩ := (Submodule.ne_bot_iff _).mp hy
  have hwl := π.weightSpace_le_cocharacterWeightSpace_cocharacter V ψ⁻¹ y hwy
  rw [pairing_inv_right, heq, ← pairing_inv_right] at hwl
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp <|
    cyclic_inf_cocharacterWeightSpace_le_span _ hbig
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
  rw [← hv.cyclic_inf_weightSpace_eq_span_singleton hbig hψ, hgen, Subcomodule.top_toSubmodule,
    top_inf_eq]

/-- **A representation generated by a highest weight vector has a greatest proper
subrepresentation**: the largest subrepresentation in which the highest weight does not occur. -/
theorem isGreatest_maxWeightFreeSubcomodule
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) (hgen : Subcomodule.cyclic k H v = ⊤) :
    IsGreatest {N : Subcomodule k H V | N ≠ ⊤} (maxWeightFreeSubcomodule V π.toCoalgHom x) :=
  DiagonalizableGroup.isGreatest_maxWeightFreeSubcomodule (Subcomodule.cyclic_eq_top_iff.mp hgen)
    (hv.weightSpace_eq_span_singleton hbig hψ hgen) hv.ne_zero

/-- **A representation generated by a highest weight vector has a simple quotient**, by the largest
subrepresentation in which the highest weight does not occur. -/
theorem isSimpleOrder_quotient_maxWeightFreeSubcomodule
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hv : π.IsHighestWeightVector ψ x v) (hgen : Subcomodule.cyclic k H v = ⊤) :
    IsSimpleOrder (Subcomodule k H
      (V ⧸ (maxWeightFreeSubcomodule V π.toCoalgHom x).toSubmodule)) :=
  DiagonalizableGroup.isSimpleOrder_quotient_maxWeightFreeSubcomodule
    (Subcomodule.cyclic_eq_top_iff.mp hgen)
    (hv.weightSpace_eq_span_singleton hbig hψ hgen) hv.ne_zero

/-- **The simple quotient of the subrepresentation generated by a highest weight vector.** Suppose
restriction to the big cell is injective and the image of `D(X)` contains the centralizer `Z(l)` of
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
  exact ⟨_, hv'.isGreatest_maxWeightFreeSubcomodule hbig hψ hgen,
    hv'.isSimpleOrder_quotient_maxWeightFreeSubcomodule hbig hψ hgen,
    hv'.map _ (mkQ_maxWeightFreeSubcomodule_ne_zero (Subcomodule.cyclic_eq_top_iff.mp hgen)
      (hv'.weightSpace_eq_span_singleton hbig hψ hgen) hv'.ne_zero)⟩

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
  rw [hv.weightSpace_eq_span_singleton
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ) hψ
    (Subcomodule.cyclic_eq_top_of_ne_zero hv.ne_zero)]
  exact finrank_span_singleton hv.ne_zero

/-- Every weight `y` of a simple representation other than its highest weight `x` satisfies
`⟨y, ψ⟩ < ⟨x, ψ⟩`. -/
theorem IsHighestWeight.pairing_lt
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hx : π.IsHighestWeight ψ L x) (hyx : y ≠ x) (hy : weightSpace L π.toCoalgHom y ≠ ⊥) :
    pairing y ψ < pairing x ψ := by
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
  refine hv.pairing_lt_of_cyclic_inf_weightSpace_ne_bot
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ) hψ hyx ?_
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

/-- **A representation with the highest weight of a simple one, and no larger, is isomorphic to
it.** Let `G` be smooth and connected over a field, and let the image of `D(X)` contain the
centralizer `Z(l)` of the cocharacter `l` given by `ψ`. Let `v` and `v'` be highest weight vectors
of the same weight in a simple representation `L` and in a finite-dimensional representation `L'`
with `dim L' ≤ dim L`. Then there is a bijective morphism `L → L'` taking `v` to `v'`. -/
theorem IsHighestWeightVector.exists_bijective_apply_eq_of_finrank_le {L' : Type*}
    [AddCommGroup L'] [Module k L'] [comoduleL' : Comodule k H L'] [Module.Finite k L']
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) {v : L} {v' : L'}
    (hv : π.IsHighestWeightVector ψ x v) (hv' : π.IsHighestWeightVector ψ x v')
    (hle : Module.finrank k L' ≤ Module.finrank k L) :
    ∃ φ : Comodule.Hom k H L L', Function.Bijective φ ∧ φ v = v' := by
  have := Comodule.finite_of_isSimpleOrder (R := k) (C := H) (M := L)
  -- The subrepresentation `N` generated by `v'` has a quotient isomorphic to `L`.
  obtain ⟨K, -, hK, hKv⟩ := hv'.exists_isGreatest_isSimpleOrder_quotient
    (injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ) hψ
  obtain ⟨θ, hθ, hθv⟩ := hKv.exists_bijective_apply_eq hψ hv
  let N := Subcomodule.cyclic k H v'
  let q : Comodule.Hom k H N L := θ.comp K.mkQ
  have hq : Function.Surjective q := hθ.2.comp K.mkQ_surjective
  -- So the dimensions of `N`, `L` and `L'` agree.
  have hLN := LinearMap.finrank_le_finrank_of_surjective (f := q.toLinearMap) hq
  have hNL := N.toSubmodule.finrank_le
  have hq' : Function.Bijective q :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q.toLinearMap)
      (hNL.trans hle |>.antisymm hLN)).mpr hq, hq⟩
  have hN : N.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (hNL.antisymm (hle.trans hLN))
  have hφ (n : N) : (N.subtype.comp (q.inverse hq')) (q n) = n := by simp
  have hqv : q ⟨v', Subcomodule.self_mem_cyclic v'⟩ = v := by
    rw [Comodule.Hom.coe_comp, Function.comp_apply, hθv]
  refine ⟨N.subtype.comp (q.inverse hq'), ⟨?_, fun w ↦ ⟨_, hφ ⟨w, hN.ge trivial⟩⟩⟩, ?_⟩
  · rw [Comodule.Hom.coe_comp]
    exact N.subtype_injective.comp (q.inverse_bijective hq').1
  · rw [← hqv, hφ]

/-- **A highest weight vector of `σ`-fixed weight extends to an intertwiner with the twist.** Let
`G` be smooth and connected over a field, and let the image of `D(X)` contain the centralizer `Z(l)`
of the cocharacter `l` given by `ψ`. Let `L` be a simple representation with a highest weight vector
`v` of weight `x`, and let `σ` be an endomorphism of `G` that acts on `D(X)` through `f`, where
`f x = x`, and that maps the dynamic unipotent subgroup `U(l)` into itself. Then there is an
endomorphism `F` of `L` with `F ∘ g = σ(g) ∘ F` for all points `g` of `G`, and `F v = v`. -/
theorem IsHighestWeightVector.exists_rTensor_comp_coact_eq {σ : H →ₐc[k] H} {f : X →* X}
    (hσ : π.comp σ = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
    (hU : ∀ h ∈ (π.cocharacter ψ).unipotentDefiningHopfIdeal,
      σ h ∈ (π.cocharacter ψ).unipotentDefiningHopfIdeal)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ)) (hx : f x = x) {v : L}
    (hv : π.IsHighestWeightVector ψ x v) :
    ∃ F : Module.End k L, F.rTensor H ∘ₗ Comodule.coact (R := k) (C := H) (M := L) =
      Comodule.corestrictCoact (M := L) σ.toCoalgHom ∘ₗ F ∧ F v = v := by
  have hv' := hv.corestrict hσ hU
  rw [hx] at hv'
  have := Comodule.finite_of_isSimpleOrder (R := k) (C := H) (M := L)
  -- The target is `L` with the twisted coaction, which instance search would not choose.
  obtain ⟨⟨F, hF⟩, -, hFv⟩ := IsHighestWeightVector.exists_bijective_apply_eq_of_finrank_le
    (comoduleL' := Comodule.Corestrict σ.toCoalgHom) hψ hv hv' le_rfl
  exact ⟨F, by simpa only [LinearMap.rTensor_def, Comodule.corestrict_coact] using hF, hFv⟩

end Simple

end BialgHom
