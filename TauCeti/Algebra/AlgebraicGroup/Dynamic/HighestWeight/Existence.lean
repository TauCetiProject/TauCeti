/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Induced
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.FractionField
import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.DeterminantLine
import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.Algebra.Coalgebra.Comodule.Induced.BigCell
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.LinearAlgebra.RootSystem.Dominance.TraceForm
import TauCeti.RingTheory.Smooth.Regular

/-!
# The highest weights are the dominant weights

Let `G = Spec H` be a smooth connected affine group over a field `k` of any characteristic, `D(X)` a
closed diagonalizable subgroup, and `ψ` a cocharacter of `D(X)`, with dynamic subgroups `P(ψ)`,
`P(-ψ)` and `U(ψ)`. Suppose that `D(X)` is the centralizer of `ψ`, that the nontrivial adjoint
weights are roots of a root datum `P` with weight lattice `X` and base `b`, that `ψ` is positive on
the simple roots, and that the Weyl group of `D(X)` in `G` induces the simple reflections. These
hypotheses hold for a split maximal torus of a split connected reductive group, with `P(ψ)` and
`P(-ψ)` a pair of opposite Borel subgroups.

This file proves that the highest weights of the representations of `G` are the dominant weights.
For a weight `ν`, the following are equivalent:

* `ν` is dominant;
* the dual Weyl module `∇(ν) = Ind_{P(-ψ)}^G ν` is nonzero;
* `ν` is the highest weight of a simple representation of `G`;
* `ν` is a highest weight of some representation of `G`.

Together with `BialgHom.existsUnique_isHighestWeight` and
`BialgHom.IsHighestWeight.iff_exists_bijective`, this classifies the simple representations of `G`
by the dominant weights. The field `k` need not be algebraically closed.

For the general linear group,
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HighestWeight.Classification` has this classification
with explicit highest weight vectors, products of leading minors.

## The proof

Let `ν` be the weight of a highest weight vector `v`, and `N` the subrepresentation that `v`
generates. Then `ν` is a weight of `N`, so each reflection `s ν` in a simple root is a weight too.
All weights `y` of `N` satisfy `⟨y, ψ⟩ ≤ ⟨ν, ψ⟩`, and for `y = s ν` this says that `ν` is
nonnegative on the simple coroot. If `∇(ν) ≠ 0`, then `ν` is a highest weight of `∇(ν)`, so it is
dominant.

Conversely, let `S` be the set of the weights `x` with `∇(x) ≠ 0`. It contains the highest weights
of all representations.

* `S` is closed under sums, since `G` is integral.
* `S` is saturated: if `n x` lies in `S` for some `n ≠ 0`, then so does `x`. Indeed `∇(x) ≠ 0` means
  that the function `x ⊗ 1` on the big cell `P(-ψ) × U(ψ)` extends to `G`, and a function on the big
  cell extends to the normal variety `G` as soon as a power of it does.
* Let `U` be a representation with a basis of weight vectors of weights `ω j`, and `ξ` a cocharacter
  that is nonnegative on the positive roots. Then `∑ j, ⟨ω j, ξ⟩ • ω j` lies in `S`. For an integer
  `a`, the sum of the `ω j` with `⟨ω j, ξ⟩ ≥ a` is a highest weight of an exterior power of `U`; sum
  over `a`, and correct by a multiple of the determinant of the dual of `U`.
* If `U` is faithful and `ν` is dominant, then a nonzero multiple of `ν` has the form
  `∑ j, ⟨ω j, ξ⟩ • ω j` with `ξ` as above
  (`RootPairing.exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg`).

Humphreys constructs representations whose highest weights are multiples of the fundamental weights.
Here the trace form of a faithful representation replaces the fundamental weights, so the root datum
need not be semisimple.

## Main results

* `BialgHom.oppositeParabolicInduced_ne_bot_iff_exists_map_comul_eq_tmul_one`: `Ind_{P(-ψ)}^G χ` is
  nonzero exactly when `χ ⊗ 1` extends from the big cell to `G`.
* `BialgHom.oppositeParabolicInduced_mul_ne_bot` and
  `BialgHom.oppositeParabolicInduced_pow_eq_bot_iff`: products, powers and roots of characters with
  a nonzero induced representation.
* `BialgHom.oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber`: `∇(ν) ≠ 0` exactly when `ν` is
  dominant.
* `BialgHom.exists_isAtom_isHighestWeight_iff_mem_dominantChamber`: the highest weights of the
  simple representations are the dominant weights.
* `BialgHom.IsHighestWeight.mem_dominantChamber`: every highest weight is dominant.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §§31.3 and 31.4.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, 2.4–2.7.
-/

public section

open TauCeti TauCeti.Cocharacter TauCeti.DiagonalizableGroup
open scoped TensorProduct

namespace BialgHom

universe u

/-! ### Characters with a nonzero induced representation -/

section Nonzero

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
  {ψ : X →* Multiplicative ℤ} {x : X}
  {χ χ' : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

/-- **The induced representation is nonzero when the character extends from the big cell.** Let `G`
be smooth and connected over a field, and `χ` a character of the opposite dynamic parabolic subgroup
`P(-l)`, for the cocharacter `l` given by `ψ`. Then `Ind_{P(-l)}^G χ` is nonzero exactly when `G`
has a function `F` with `F(p u) = χ(p)` for `p` in `P(-l)` and `u` in `U(l)`. -/
theorem oppositeParabolicInduced_ne_bot_iff_exists_map_comul_eq_tmul_one :
    π.oppositeParabolicInduced ψ χ ≠ ⊥ ↔ ∃ F : H, TensorProduct.map
      (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap
      (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap
      (Coalgebra.comul F) = χ.val ⊗ₜ[k] 1 := by
  let f := (Bialgebra.Quotient.mkBialgHom (R := k)
    (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toCoalgHom
  let q := (Bialgebra.Quotient.mkBialgHom (R := k)
    (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toCoalgHom
  have hf : (f : H →ₗ[k] _) = (Ideal.Quotient.mkₐ k
      (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal).toLinearMap :=
    CommHopfAlgCat.mkQuotient_toLinearMap (_root_.CommHopfAlgCat.of k H) _
  have hq : (q : H →ₗ[k] _) = (Ideal.Quotient.mkₐ k
      (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap :=
    CommHopfAlgCat.mkQuotient_toLinearMap (_root_.CommHopfAlgCat.of k H) _
  have hfq := injective_map_parabolic_cocharacter_inv_unipotent_comp_comul π ψ
  rw [← hf, ← hq] at hfq ⊢
  constructor
  · -- A highest weight vector, divided by its value at the identity, is such a function.
    intro h
    have : Nontrivial (π.oppositeParabolicInduced ψ χ) :=
      Submodule.nontrivial_iff_ne_bot.mpr (Subcomodule.toSubmodule_eq_bot.not.mpr h)
    obtain ⟨x, hx⟩ := exists_isHighestWeight π ψ (π.oppositeParabolicInduced ψ χ)
    obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
    have hvq : (q : H →ₗ[k] _).lTensor H (Coalgebra.comul (v : H)) = (v : H) ⊗ₜ[k]
        (1 : GroupLike k (H ⧸ (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal)).val := by
      rw [hq, GroupLike.val_one]
      exact (isHighestWeightVector_coe_iff.mpr hv).lTensor_coact_eq_tmul_one
    have hε : Coalgebra.counit (R := k) (v : H) ≠ 0 := fun h ↦ hv.ne_zero <| Subtype.ext <|
      GroupLike.eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero hfq v.property hvq h
    refine ⟨(Coalgebra.counit (R := k) (v : H))⁻¹ • (v : H), ?_⟩
    rw [map_smul, map_smul, GroupLike.map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule
      v.property hvq, inv_smul_smul₀ hε, GroupLike.val_one]
  · -- The function `F` lies in the induced representation, and its value at the identity is `1`.
    rintro ⟨F, hF⟩ h
    have hF₀ : F ∈ π.oppositeParabolicInduced ψ χ :=
      GroupLike.mem_leftWeightSubcomodule_of_map_comul_eq_tmul hfq hF
    rw [h, Subcomodule.mem_bot] at hF₀
    simpa [hF₀, χ.isGroupLikeElem_val.counit_eq_one] using congrArg
      (LinearMap.mul' k k ∘ₗ TensorProduct.map Coalgebra.counit Coalgebra.counit) hF

/-- If the characters `χ` and `χ'` of `P(-l)` have nonzero induced representations, then so does
their product, since the coordinate ring of a smooth connected group is a domain. -/
theorem oppositeParabolicInduced_mul_ne_bot (h : π.oppositeParabolicInduced ψ χ ≠ ⊥)
    (h' : π.oppositeParabolicInduced ψ χ' ≠ ⊥) :
    π.oppositeParabolicInduced ψ (χ * χ') ≠ ⊥ := by
  have : IsRegularRing H := IsRegularRing.of_smooth (R := k)
  have : IsDomain H := IsRegularRing.isDomain_of_connectedSpace H
  obtain ⟨a, ha, ha₀⟩ := Subcomodule.ne_bot_iff.mp h
  obtain ⟨b, hb, hb₀⟩ := Subcomodule.ne_bot_iff.mp h'
  exact Subcomodule.ne_bot_iff.mpr
    ⟨a * b, GroupLike.mul_mem_leftWeightSubcomodule ha hb, mul_ne_zero ha₀ hb₀⟩

/-- **The characters with a nonzero induced representation are saturated.** Let `G` be smooth and
connected over a field, and `χ` a character of `P(-l)`. For `n ≠ 0`, the representation induced from
`χ ^ n` is zero exactly when the one induced from `χ` is. The exponent may be divisible by the
characteristic. -/
@[simp]
theorem oppositeParabolicInduced_pow_eq_bot_iff {n : ℕ} (hn : n ≠ 0) :
    π.oppositeParabolicInduced ψ (χ ^ n) = ⊥ ↔ π.oppositeParabolicInduced ψ χ = ⊥ := by
  refine not_iff_not.mp ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ne_eq, oppositeParabolicInduced_ne_bot_iff_exists_map_comul_eq_tmul_one] at h ⊢
    -- The quotient by the ideal of `P(-l)` depends on the cocharacter, so substitute a variable.
    have key (m : H →ₐc[k] LaurentPolynomial k) (hm : m = (π.cocharacter ψ).oppositeCocharacter)
        (χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal m).toIdeal))
        (h : ∃ F : H, TensorProduct.map
          (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal m).toIdeal).toLinearMap
          (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap
          (Coalgebra.comul F) = (χ ^ n).val ⊗ₜ[k] 1) :
        ∃ F : H, TensorProduct.map
          (Ideal.Quotient.mkₐ k (parabolicDefiningHopfIdeal m).toIdeal).toLinearMap
          (Ideal.Quotient.mkₐ k (π.cocharacter ψ).unipotentDefiningHopfIdeal.toIdeal).toLinearMap
          (Coalgebra.comul F) = χ.val ⊗ₜ[k] 1 := by
      subst hm
      have := (π.cocharacter ψ).mem_range_parabolicBigCellCoordinateMap_of_pow_mem_range
        (a := χ.val ⊗ₜ[k] 1) hn
      simpa only [AlgHom.mem_range, ← AlgHom.toLinearMap_apply,
        parabolicBigCellCoordinateMap_toLinearMap, LinearMap.comp_apply,
        Algebra.TensorProduct.tmul_pow, one_pow, ← GroupLike.val_pow, h, forall_const] using this
    exact key _ (π.cocharacter_inv ψ) χ h
  · have : IsRegularRing H := IsRegularRing.of_smooth (R := k)
    have : IsDomain H := IsRegularRing.isDomain_of_connectedSpace H
    obtain ⟨a, ha, ha₀⟩ := Subcomodule.ne_bot_iff.mp h
    exact Subcomodule.ne_bot_iff.mpr
      ⟨a ^ n, GroupLike.pow_mem_leftWeightSubcomodule ha n, pow_ne_zero n ha₀⟩

/-- **A highest weight has a nonzero induced representation.** Let `G` be smooth and connected over
a field, let the scheme-theoretic image of `D(X)` contain the centralizer `Z(l)` of the cocharacter
`l` given by `ψ`, and let `χ` be a character of `P(-l)` with restriction `x` to `D(X)`. If `x` is a
highest weight of some representation of `G`, then `Ind_{P(-l)}^G χ` is nonzero. -/
theorem IsHighestWeight.oppositeParabolicInduced_ne_bot
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single x 1)
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V] (hx : π.IsHighestWeight ψ V x) :
    π.oppositeParabolicInduced ψ χ ≠ ⊥ := by
  obtain ⟨N, K, _, hx⟩ := hx.exists_isSimpleOrder_subquotient
  obtain ⟨φ, hφ⟩ :=
    (isHighestWeight_iff_exists_injective_hom_oppositeParabolicInduced hψ hχ).mp hx
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp hx
  exact Subcomodule.ne_bot_iff.mpr ⟨φ v, (φ v).property,
    ZeroMemClass.coe_eq_zero.not.mpr ((map_ne_zero_iff φ hφ).mpr hv.ne_zero)⟩

end Nonzero

/-! ### The trace form of a representation -/

section TraceForm

attribute [local instance] Comodule.exteriorPower

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}
  {ψ ξ : X →* Multiplicative ℤ}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

open Module in
/-- **The trace form of a representation gives nonzero induced representations.** Let `G` be smooth
and connected over a field, and `D(X)` a closed diagonalizable subgroup that contains the
centralizer of the cocharacter `ψ`. Let `ξ` be a cocharacter with `⟨α, ξ⟩ ≥ 0` for every nontrivial
adjoint weight `α` with `⟨α, ψ⟩ ≥ 0`, and let `U` be a representation with a finite basis of weight
vectors, of weights `wt j`. If the character `χ` of `P(-ψ)` restricts to the product of the
`wt j ^ ⟨wt j, ξ⟩` on `D(X)`, then the representation induced from `χ` is nonzero. -/
theorem oppositeParabolicInduced_ne_bot_of_eq_prod_zpow (hπ : Function.Surjective π)
    (hψ : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hξ : ∀ α ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ pairing α ψ → 0 ≤ pairing α ξ)
    {U : Type u} [AddCommGroup U] [Module k U] [Comodule k H U] {J : Type*} [Fintype J]
    (b : Basis J k U) {wt : J → X} (hb : ∀ j, b j ∈ weightSpace U π.toCoalgHom (wt j))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (∏ j, wt j ^ pairing (wt j) ξ) 1) :
    π.oppositeParabolicInduced ψ χ ≠ ⊥ := by
  classical
  let r := Bialgebra.Quotient.liftBialgHom _ π
    (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
  have hex (x : X) := existsUnique_groupLike_liftBialgHom_eq_single (ψ := ψ⁻¹) hπ
    (by rwa [cocharacter_inv, leviDefiningHopfIdeal_oppositeCocharacter]) x
  -- The characters of `D(X)` with a nonzero induced representation, written additively. They
  -- include the highest weights of all representations.
  let S : AddSubmonoid (Additive X) :=
    { carrier := {x | ∃ χ, r χ.val = MonoidAlgebra.single x.toMul 1 ∧
        π.oppositeParabolicInduced ψ χ ≠ ⊥}
      zero_mem' := ⟨1, by simp [MonoidAlgebra.one_def], Subcomodule.ne_bot_iff.mpr
        ⟨1, GroupLike.one_mem_leftWeightSubcomodule _,
          have := Bialgebra.nontrivial (A := H) k; one_ne_zero⟩⟩
      add_mem' := by
        rintro x y ⟨χ, hχ, h⟩ ⟨χ', hχ', h'⟩
        exact ⟨χ * χ', by simp [hχ, hχ', MonoidAlgebra.single_mul_single],
          oppositeParabolicInduced_mul_ne_bot h h'⟩ }
  have hS {x : X} {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V]
      (hx : π.IsHighestWeight ψ V x) : Additive.ofMul x ∈ S := by
    obtain ⟨χ, hχ, -⟩ := hex x
    exact ⟨χ, by rw [hχ, toMul_ofMul], hx.oppositeParabolicInduced_ne_bot hψ hχ⟩
  suffices h : ∑ j, pairing (wt j) ξ • Additive.ofMul (wt j) ∈ S by
    obtain ⟨χ', hχ', h⟩ := h
    rwa [(hex _).unique hχ (by simpa [r] using hχ')]
  -- Sum the weights `∏ j with i ≤ ⟨wt j, ξ⟩, wt j` over the integers `i`.
  refine S.sum_zsmul_mem_of_forall_sum_filter_le_mem Finset.univ (fun i ↦ ?_) ?_
  · obtain ⟨_, h⟩ := b.exists_isHighestWeight_exteriorPower_prod hξ hb i
    simpa using hS h
  · -- The determinant of the dual representation has the weight `∏ j, (wt j)⁻¹`.
    have : FiniteDimensional k U := .of_basis b
    let : Comodule k H (Dual k U) := Comodule.dual k H U
    obtain ⟨m, hm⟩ := (Set.finite_range fun j ↦ pairing (wt j)⁻¹ ξ).bddBelow
    obtain ⟨_, h⟩ := b.dualBasis.exists_isHighestWeight_exteriorPower_prod hξ
      (b.dualBasis_mem_diagonalizableGroupWeightSpace π hb) m
    rw [Finset.filter_true_of_mem fun j _ ↦ hm ⟨j, rfl⟩] at h
    simpa using hS h

end TraceForm

/-! ### Dominant weights -/

section RootDatum

open RootPairing

variable {k H M : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup M] {ι N : Type*} [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
  {ψ : Multiplicative M →* Multiplicative ℤ} {ν : M}
  {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal (π.cocharacter ψ⁻¹)).toIdeal)}

/-- **Every highest weight is dominant.** Let `G` be smooth and connected over a field, and `D(M)` a
closed diagonalizable subgroup whose Weyl group in `G` induces the simple reflections of a root
datum with base `b`. Let the cocharacter `ψ` be positive on the simple roots. Then the highest
weights of every representation of `G` are dominant. The representation may be
infinite-dimensional. -/
theorem IsHighestWeight.mem_dominantChamber
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) (hπ : Function.Surjective π)
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ, ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
    {V : Type*} [AddCommGroup V] [Module k V] [Comodule k H V]
    (h : π.IsHighestWeight ψ V (.ofAdd ν)) : ν ∈ dominantChamber P b := by
  obtain ⟨v, hv⟩ := isHighestWeight_iff.mp h
  refine (RootPairing.mem_dominantChamber P b ν).mpr fun i hi ↦ ?_
  obtain ⟨σ, hσ, hσx⟩ := hW i hi
  -- The reflection of `ν` is a weight of the subrepresentation generated by `v`, so its pairing
  -- with `ψ` is at most that of `ν`.
  have hν : weightSpace (Subcomodule.cyclic k H v) π.toCoalgHom (.ofAdd ν) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨⟨v, Subcomodule.self_mem_cyclic v⟩,
      (isHighestWeightVector_coe_iff.mp hv).mem_weightSpace,
      fun h ↦ hv.ne_zero (congrArg Subtype.val h)⟩
  obtain ⟨w, hw, hw₀⟩ := (Submodule.ne_bot_iff _).mp <|
    (weightSpace_apply_eq_bot_iff_of_mem_weylGroup π hπ hσ _).not.mpr hν
  have hle := hv.pairing_le_of_cyclic_inf_weightSpace_ne_bot_of_forall_pos (ψ' := ψ)
    (y := σ (.ofAdd ν)) (fun _ _ h ↦ h) <| (Submodule.ne_bot_iff _).mpr
      ⟨w, ⟨w.property, by simpa using
        map_mem_weightSpace π.toCoalgHom (Subcomodule.subtype _) hw⟩, by simpa using hw₀⟩
  rw [hσx, P.reflection_apply, ofAdd_sub, ofAdd_zsmul] at hle
  simp only [pairing_def, map_div, map_zpow, toAdd_div, toAdd_zpow, sub_le_self_iff,
    smul_eq_mul] at hle
  exact nonneg_of_mul_nonneg_left hle (by simpa only [pairing_def] using hψ i hi)

/-- **A dual Weyl module is nonzero exactly when its weight is dominant.** Let `G` be smooth and
connected over a field of any characteristic, and `D(M)` a closed diagonalizable subgroup whose
nontrivial adjoint weights are roots of a root datum with base `b`, and whose Weyl group in `G`
induces the simple reflections. Let the cocharacter `ψ` be positive on the simple roots, and let
`D(M)` contain the centralizer of `ψ`. Let `χ` be a character of the opposite Borel subgroup `P(-ψ)`
with restriction `ν` to `D(M)`. Then the representation induced from `χ` is nonzero if and only if
`ν` is dominant. -/
theorem oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) (hπ : Function.Surjective π)
    (hlevi : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ, ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x))
    (hχ : Bialgebra.Quotient.liftBialgHom _ π (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ⁻¹)
      χ.val = MonoidAlgebra.single (.ofAdd ν) 1) :
    π.oppositeParabolicInduced ψ χ ≠ ⊥ ↔ ν ∈ dominantChamber P b := by
  refine ⟨fun h ↦ ((isHighestWeight_iff_eq_of_le_oppositeParabolicInduced_of_ne_bot hχ le_rfl
    h).mpr rfl).mem_dominantChamber hψ hπ hW, fun hν ↦ ?_⟩
  obtain ⟨U, _, _, _, J, _, bU, wt, hwt, hclosure, hperm⟩ :=
    exists_basis_closure_range_eq_top_and_exists_perm π hπ P (s := b.support) hW
  -- A nonzero multiple `n • ν` is the weight of the trace form of `U` for a dominant `ξ`.
  obtain ⟨n, ξ, hn, hξ, h⟩ := P.exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg
    hclosure hperm ((mem_dominantChamber P b ν).mp hν)
  rw [ne_eq, ← oppositeParabolicInduced_pow_eq_bot_iff hn]
  refine oppositeParabolicInduced_ne_bot_of_eq_prod_zpow (ξ := AddMonoidHom.toMultiplicative ξ)
    hπ hlevi (fun α hα h ↦ ?_) bU hwt ?_
  · obtain ⟨i, hi, rfl⟩ := exists_eq_ofAdd_root_mem_posRoots hroot hψ hα h
    simpa [pairing_def] using
      map_nonneg_of_mem_posRootCone ξ hξ (root_mem_posRootCone_of_mem_posRoots P b hi)
  · rw [GroupLike.val_pow, map_pow, hχ, MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, h,
      ofAdd_sum]
    simp [pairing_def, ofAdd_zsmul]

/-- **The highest weights of the simple representations are the dominant weights.** Let `G` be
smooth and connected over a field of any characteristic, and `D(M)` a closed diagonalizable subgroup
whose nontrivial adjoint weights are roots of a root datum with base `b`, and whose Weyl group in
`G` induces the simple reflections. Let the cocharacter `ψ` be positive on the simple roots, and let
`D(M)` contain the centralizer of `ψ`. Then the weight `ν` is dominant if and only if it is the
highest weight of a simple representation, which can be found inside the regular representation. The
simple representation is unique up to isomorphism by
`BialgHom.IsHighestWeight.iff_exists_bijective`. -/
theorem exists_isAtom_isHighestWeight_iff_mem_dominantChamber
    (hroot : ∀ α ∈ Derivation.nontrivialAdjointWeights π, ∃ i, α = .ofAdd (P.root i))
    (hψ : ∀ i ∈ b.support, 0 < pairing (.ofAdd (P.root i)) ψ) (hπ : Function.Surjective π)
    (hlevi : ∀ h, π h = 0 → h ∈ leviDefiningHopfIdeal (π.cocharacter ψ))
    (hW : ∀ i ∈ b.support, ∃ σ ∈ weylGroup π hπ,
      ∀ x : M, σ (.ofAdd x) = .ofAdd (P.reflection i x)) :
    (∃ L : Subcomodule k H H, IsAtom L ∧ π.IsHighestWeight ψ L (.ofAdd ν)) ↔
      ν ∈ dominantChamber P b := by
  refine ⟨fun ⟨L, _, hL⟩ ↦ hL.mem_dominantChamber hψ hπ hW, fun hν ↦ ?_⟩
  obtain ⟨χ, hχ, -⟩ := existsUnique_groupLike_liftBialgHom_eq_single (ψ := ψ⁻¹) hπ
    (by rwa [cocharacter_inv, leviDefiningHopfIdeal_oppositeCocharacter]) (.ofAdd ν)
  obtain ⟨L, hL, hLχ⟩ := (eq_bot_or_exists_atom_le _).resolve_left
    ((oppositeParabolicInduced_ne_bot_iff_mem_dominantChamber hroot hψ hπ hlevi hW hχ).mpr hν)
  exact ⟨L, hL,
    (isHighestWeight_iff_eq_of_le_oppositeParabolicInduced_of_ne_bot hχ hLχ hL.1).mpr rfl⟩

end RootDatum

end BialgHom
