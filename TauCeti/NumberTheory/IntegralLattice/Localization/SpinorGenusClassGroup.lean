/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Localization.Stabilizer
public import TauCeti.NumberTheory.QuadraticForm.OrthogonalGroup.AdelicSpinorNorm.Idele

/-!
# The group of proper spinor genera of a lattice

Let `L` be a nondegenerate integral lattice in the rational quadratic space `V`, let `J` be the
idele group of `ℚ`, and let `K_p⁺(L)` be the proper local stabilizers of `L`. Put

```text
J_L = {j ∈ J : j_∞ ∈ θ_∞(SO(V_∞)) and j_p ∈ θ_p(K_p⁺(L)) for every prime p},
```

the conditions being read on square classes, where `θ` denotes the spinor norm; at the real place
`θ_∞(SO(V_∞))` is trivial when `V` is definite and everything when `V` is indefinite. The group

```text
ProperSpinorGenusClassGroup L = J / (ℚˣ J_L)
```

is the group through which O'Meara counts the proper spinor genera in the genus of `L`: in rank at
least three its order is their number (O'Meara 102:7). That comparison is not made here.

Every element of this group has order dividing two, since `J_L` contains the square ideles. In rank
at least two the group is finite: at almost every prime `p` the lattice `L_p` has an orthogonal
basis of unit norms, so `θ_p(K_p⁺(L))` is the group of unit square classes (O'Meara 92:5,
`OrthogonalCompactOpens.eventually_localSpinorNormImage_eq_unitSquareClasses`), and
`J / (ℚˣ J_L)` is a quotient of a subgroup of `ℝˣ/(ℝˣ)² × ∏_{p ∈ S} ℚ_pˣ/(ℚ_pˣ)²` for a finite set
`S` of primes. In rank at most one every spinor norm is trivial, so `J_L` consists of the ideles
whose square classes are trivial everywhere, and the group is infinite: the ideles which are a
nonsquare unit at one prime and `1` elsewhere have pairwise distinct classes, because a positive
rational number with even valuation at every prime is a square. So the group is finite exactly in
rank at least two.

## Main definitions

* `TauCeti.IntegralLattice.ProperSpinorGenusClassGroup`: the group `J / (ℚˣ J_L)`.

## Main results

* `TauCeti.IntegralLattice.properSpinorGenusClassGroup_sq_eq_one`: every element has order dividing
  two.
* `TauCeti.IntegralLattice.finite_properSpinorGenusClassGroup`: in rank at least two the group is
  finite.
* `TauCeti.IntegralLattice.infinite_properSpinorGenusClassGroup`: in rank at most one the group is
  infinite.
* `TauCeti.IntegralLattice.finite_properSpinorGenusClassGroup_iff`: the group is finite exactly in
  rank at least two.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), 92:5 and §102, in particular 102:7.
-/

public section

open Filter Module TauCeti.QuadraticMap

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  (L : IntegralLattice V) [L.IsNondegenerate]

/-- **The group of proper spinor genera** `J / (ℚˣ J_L)` of a nondegenerate lattice `L`: the
quotient of the idele group of `ℚ` by the principal ideles and by the subgroup `J_L` of ideles
whose square class is a spinor norm of a proper isometry of `V_∞` at the real place, and of an
element of the proper local stabilizer `K_p⁺(L)` at every prime `p`.

The instance `FiniteDimensional ℚ V`, which the lattice `L` already forces
(`TauCeti.IntegralLattice.finiteDimensional`), is the one under which the spinor norms are
formed. -/
abbrev ProperSpinorGenusClassGroup : Type :=
  RatIdeleGroup ⧸ (RatIdeleGroup.diagonal.range ⊔
    L.orthogonalCompactOpens.spinorIdeleSubgroup L.nondegenerate_norm)

/-- **The group of proper spinor genera has exponent dividing two.** -/
theorem properSpinorGenusClassGroup_sq_eq_one (x : L.ProperSpinorGenusClassGroup) : x ^ 2 = 1 := by
  obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact le_sup_right (a := RatIdeleGroup.diagonal.range)
    (OrthogonalCompactOpens.sq_mem_spinorIdeleSubgroup _ _ j)

/-- **The group of proper spinor genera is finite in rank at least two.** For a nondegenerate
lattice `L` of rank at least two, `J / (ℚˣ J_L)` is finite. -/
theorem finite_properSpinorGenusClassGroup (hL : 2 ≤ finrank ℤ L) :
    Finite L.ProperSpinorGenusClassGroup := by
  classical
  -- At every prime the stabilizer family of `L` is the integral family of a basis of `L`.
  have hU (p : Nat.Primes) : L.orthogonalCompactOpens.orthogonal p =
      integralOrthogonalSubgroup (L.norm.baseChange ℚ_[p])
        (((Free.chooseBasis ℤ L).extendOfIsFullLattice ℚ).baseChange ℚ_[p]) := by
    rw [orthogonalCompactOpens_orthogonal,
      L.localStabilizer_eq_integralOrthogonalSubgroup p (Free.chooseBasis ℤ L)]
  have hfin := OrthogonalCompactOpens.finiteIndex_range_diagonal_sup_spinorIdeleSubgroup
    L.orthogonalCompactOpens L.nondegenerate_norm <|
    (OrthogonalCompactOpens.eventually_localSpinorNormImage_eq_unitSquareClasses
      L.orthogonalCompactOpens L.nondegenerate_norm _ (.of_forall hU)
      (L.finrank_carrier ▸ hL)).mono fun _ hp ↦ hp.ge
  exact Subgroup.finite_quotient_of_finiteIndex

/-- **In rank at most one the group of proper spinor genera is infinite.** Every spinor norm is
then trivial, so `J_L` consists of the ideles with trivial square classes everywhere. The ideles
which are a nonsquare unit at one prime and `1` at every other place have pairwise distinct classes
in `J / (ℚˣ J_L)`: a rational number which is positive and a unit times a square at every prime is
a square. -/
theorem infinite_properSpinorGenusClassGroup (hL : finrank ℤ L ≤ 1) :
    Infinite L.ProperSpinorGenusClassGroup := by
  classical
  -- At every prime `ℓ` choose a unit `u ℓ` of `ℤ_ℓ` which is not a square in `ℚ_ℓ`.
  have hu (ℓ : Nat.Primes) : ∃ u ∈ unitFiltration ℚ_[ℓ] 0,
      (u : ℚ_[ℓ]ˣ ⧸ Subgroup.square ℚ_[ℓ]ˣ) ≠ 1 := by
    obtain ⟨c, hc⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp (unitSquareClasses_ne_bot ℚ_[ℓ] two_ne_zero)
    obtain ⟨x, hx, hxc⟩ := (map_unitFiltration_zero_eq_unitSquareClasses (K := ℚ_[ℓ])).ge c.prop
    refine ⟨x, hx, ?_⟩
    rwa [← QuotientGroup.mk'_apply, hxc, ne_eq, OneMemClass.coe_eq_one]
  choose u hu hu1 using hu
  -- The idele `e ℓ` is `u ℓ` at `ℓ` and `1` at every other place.
  let e (ℓ : Nat.Primes) : RatIdeleGroup := (1, RestrictedProduct.mulSingle _ ℓ (u ℓ))
  have he (ℓ p : Nat.Primes) : (e ℓ).2 p ∈ unitFiltration ℚ_[p] 0 := by
    rcases eq_or_ne p ℓ with rfl | hpℓ
    · simpa [e] using hu p
    · simp [e, RestrictedProduct.mulSingle_eq_of_ne _ _ hpℓ]
  refine Infinite.of_injective (fun ℓ ↦ (e ℓ : L.ProperSpinorGenusClassGroup)) fun ℓ ℓ' h ↦ ?_
  by_contra hne
  -- The idele `(e ℓ)⁻¹ · e ℓ'` lies in `ℚˣ J_L`, so its square class at `ℓ`, that of
  -- `(u ℓ)⁻¹`, is trivial.
  have := OrthogonalCompactOpens.mk_snd_apply_eq_one_of_mem_range_diagonal_sup_spinorIdeleSubgroup
    _ _ (L.finrank_carrier ▸ hL) (e := (e ℓ)⁻¹ * e ℓ') (by simp [e])
    (fun p ↦ mul_mem (inv_mem (he ℓ p)) (he ℓ' p)) (QuotientGroup.eq.mp h) ℓ
  refine hu1 ℓ (inv_eq_one.mp ?_)
  rw [← QuotientGroup.mk_inv, ← this]
  simp [e, RestrictedProduct.mulSingle_eq_of_ne _ _ hne]

/-- **The group of proper spinor genera is finite exactly in rank at least two.** -/
theorem finite_properSpinorGenusClassGroup_iff :
    Finite L.ProperSpinorGenusClassGroup ↔ 2 ≤ finrank ℤ L := by
  refine ⟨fun _ ↦ ?_, L.finite_properSpinorGenusClassGroup⟩
  by_contra hL
  have := L.infinite_properSpinorGenusClassGroup (by omega)
  exact not_finite L.ProperSpinorGenusClassGroup

end TauCeti.IntegralLattice
