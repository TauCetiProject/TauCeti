/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.Vector
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.ExteriorPower
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.Basis
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Faithful
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Basis
import TauCeti.Algebra.Order.BigOperators.Sum.LtSum

/-!
# Highest weights separate cocharacters

Let `G = Spec H` be an affine group over a field `k`, let `D(X) → G` be a homomorphism from a
diagonalizable group, and let `ψ` be a cocharacter of `D(X)`. Every weight `x` of `D(X)` on a
representation of `G` is the quotient of two highest weights for `ψ`. So a cocharacter `φ` of `D(X)`
is determined, as a cocharacter of `G`, by the integers `⟨y, φ⟩` for the highest weights `y` of the
finite-dimensional representations of `G`. There is no hypothesis on `G`, which may be disconnected
or not smooth, and `D(X) → G` need not be injective.

## The proof

Let `M` be a representation with a basis of weight vectors, and let `s` be a finite set of basis
vectors such that the weights of `ψ` on `s` are at least its weights on the other basis vectors.
Then the wedge product of the elements of `s` has the largest weight of `ψ` on the exterior power
of `M`, so it is a highest weight vector. For a basis vector `b` of weight `x` this applies to the
set `s` of the basis vectors with a larger weight of `ψ` than `b`, and to `s ∪ {b}`. The weights of
the two wedge products differ by `x`.

## Main results

* `Module.Basis.isHighestWeightVector_exteriorPower`: the wedge product of basis vectors with the
  largest weights of `ψ` is a highest weight vector.
* `Module.Basis.exists_isHighestWeight_exteriorPower_mul` and
  `BialgHom.exists_isHighestWeight_mul_of_weightSpace_ne_bot`: every weight is a quotient of two
  highest weights.
* `BialgHom.cocharacter_eq_of_forall_isHighestWeight`: two cocharacters of `D(X)` with the same
  pairings with all highest weights induce the same cocharacter of `G`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, §31.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part II, §2.
-/

public section

open Module TauCeti TauCeti.DiagonalizableGroup

namespace BialgHom

attribute [local instance] Comodule.exteriorPower

section Basis

variable {R H M X J : Type*} [CommRing R] [Nontrivial R] [CommRing H] [HopfAlgebra R H]
  [AddCommGroup M] [Module R M] [Comodule R H M] [CommGroup X] {π : H →ₐc[R] MonoidAlgebra R X}

/-- **The wedge product of the basis vectors with the largest weights is a highest weight vector.**
Let `M` have a basis of weight vectors `b j`, of weights `wt j`, and let `s` be a set of `d` indices
such that `⟨wt j, ψ⟩ ≤ ⟨wt i, ψ⟩` for `i ∈ s` and `j ∉ s`. Then the wedge product of the `b i` with
`i ∈ s` is a highest weight vector of `⋀ᵈ M`, of weight `∏ i ∈ s, wt i`. -/
theorem _root_.Module.Basis.isHighestWeightVector_exteriorPower [LinearOrder J] (b : Basis J R M)
    {wt : J → X} (hb : ∀ j, b j ∈ weightSpace M π.toCoalgHom (wt j)) {ψ : X →* Multiplicative ℤ}
    {d : ℕ} (s : Set.powersetCard J d)
    (hs : ∀ i ∈ s.val, ∀ j ∉ s.val, pairing (wt j) ψ ≤ pairing (wt i) ψ) :
    π.IsHighestWeightVector ψ (∏ i ∈ s.val, wt i) (b.exteriorPower d s) := by
  have hwt (t : Set.powersetCard J d) := b.exteriorPower_mem_diagonalizableGroupWeightSpace π hb t
  refine isHighestWeightVector_of_forall_cocharacterWeightSpace_eq_bot
    ((b.exteriorPower d).ne_zero s) (hwt s) fun m hm ↦ ?_
  -- The weights of `ψ` on `⋀ᵈ M` are the sums over the subsets of `J` with `d` elements.
  rw [(b.exteriorPower d).cocharacterWeightSpace_eq_span _
    (fun t ↦ π.weightSpace_le_cocharacterWeightSpace_cocharacter _ ψ _ (hwt t)) m,
    Set.eq_empty_of_forall_notMem (s := {t | _}), Set.image_empty, Submodule.span_empty]
  rintro t rfl
  simp only [pairing_def, map_prod, toAdd_prod] at hm hs
  exact hm.not_ge <| Finset.sum_le_sum_of_card_eq _ (t.prop.trans s.prop.symm)
    fun i hi _ j _ hj ↦ hs i hi j hj

/-- **The weight of a basis vector is a quotient of two highest weights.** In a basis of weight
vectors of `M`, of weights `wt j`, there is for each `j` a highest weight `x` of an exterior power
`⋀ᵈ M` such that `x * wt j` is a highest weight of `⋀ᵈ⁺¹ M`. -/
theorem _root_.Module.Basis.exists_isHighestWeight_exteriorPower_mul [Finite J] (b : Basis J R M)
    {wt : J → X} (hb : ∀ j, b j ∈ weightSpace M π.toCoalgHom (wt j)) (ψ : X →* Multiplicative ℤ)
    (j : J) : ∃ (d : ℕ) (x : X), π.IsHighestWeight ψ (⋀[R]^d M) x ∧
      π.IsHighestWeight ψ (⋀[R]^(d + 1) M) (x * wt j) := by
  classical
  have := Fintype.ofFinite J
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Equiv.injective _)
  let s : Finset J := {i | pairing (wt j) ψ < pairing (wt i) ψ}
  have hj : j ∉ s := by simp [s]
  refine ⟨s.card, ∏ i ∈ s, wt i,
    (b.isHighestWeightVector_exteriorPower hb ⟨s, rfl⟩ fun i hi i' hi' ↦ ?_).isHighestWeight, ?_⟩
  · simp only [s, Finset.mem_filter_univ, not_lt] at hi hi'
    exact hi'.trans hi.le
  · rw [mul_comm, ← Finset.prod_insert hj]
    refine (b.isHighestWeightVector_exteriorPower hb ⟨insert j s, Finset.card_insert_of_notMem hj⟩
      fun i hi i' hi' ↦ ?_).isHighestWeight
    simp only [s, Finset.mem_insert, Finset.mem_filter_univ, not_or, not_lt] at hi hi'
    obtain rfl | hi := hi
    · exact hi'.2
    · exact hi'.2.trans hi.le

end Basis

section Field

universe u v

variable {k : Type u} {H : Type v} {X : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X}

/-- **Every weight is a quotient of two highest weights.** Let `x` be a weight of `D(X)` on a
representation `V` of `G`, possibly of infinite dimension. Then there are a finite-dimensional
subrepresentation `N` of `V` and a highest weight `y` of an exterior power `⋀ᵈ N` such that `y * x`
is a highest weight of `⋀ᵈ⁺¹ N`. -/
theorem exists_isHighestWeight_mul_of_weightSpace_ne_bot {V : Type*} [AddCommGroup V] [Module k V]
    [Comodule k H V] (ψ : X →* Multiplicative ℤ) {x : X}
    (hx : weightSpace V π.toCoalgHom x ≠ ⊥) :
    ∃ (N : Subcomodule k H V) (_ : FiniteDimensional k N) (d : ℕ) (y : X),
      π.IsHighestWeight ψ (⋀[k]^d N) y ∧ π.IsHighestWeight ψ (⋀[k]^(d + 1) N) (y * x) := by
  obtain ⟨v, hv, hv₀⟩ := (Submodule.ne_bot_iff _).mp hx
  let N := Subcomodule.cyclic k H v
  have : FiniteDimensional k N := Subcomodule.finite_cyclic v
  have hN : weightSpace N π.toCoalgHom x ≠ ⊥ := by
    rw [weightSpace_eq_comap_of_injective _ _ (Subcomodule.subtype_injective N)]
    exact (Submodule.ne_bot_iff _).mpr
      ⟨⟨v, Subcomodule.self_mem_cyclic v⟩, by simpa using hv, fun h ↦ hv₀ (congrArg Subtype.val h)⟩
  obtain ⟨J, _, b, wt, hb⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace N π.toCoalgHom
  obtain ⟨j, rfl⟩ := (b.diagonalizableGroupWeightSpace_ne_bot_iff π.toCoalgHom hb x).mp hN
  exact ⟨N, this, b.exists_isHighestWeight_exteriorPower_mul hb ψ j⟩

/-- **Highest weights separate cocharacters.** If the cocharacters `φ` and `φ'` of `D(X)` have the
same pairing with every highest weight, for the cocharacter `ψ`, of every finite-dimensional
representation of `G`, then they induce the same cocharacter of `G`. -/
theorem cocharacter_eq_of_forall_isHighestWeight {ψ φ φ' : X →* Multiplicative ℤ}
    (h : ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] [Comodule k H V]
      [FiniteDimensional k V] (x : X), π.IsHighestWeight ψ V x → pairing x φ = pairing x φ') :
    π.cocharacter φ = π.cocharacter φ' := by
  refine eq_of_forall_cocharacterWeightSpace_self_eq fun n ↦ ?_
  simp only [cocharacterWeightSpace_cocharacter]
  refine iSup_congr fun x ↦ ?_
  by_cases hx : weightSpace H π.toCoalgHom x = ⊥
  · simp [hx]
  obtain ⟨N, _, d, y, hy, hyx⟩ := exists_isHighestWeight_mul_of_weightSpace_ne_bot ψ hx
  have h₁ := h _ _ hy
  have h₂ := h _ _ hyx
  have : pairing x φ = pairing x φ' := by
    simp only [pairing_def, map_mul, toAdd_mul] at h₁ h₂ ⊢
    lia
  rw [this]

end Field

end BialgHom
