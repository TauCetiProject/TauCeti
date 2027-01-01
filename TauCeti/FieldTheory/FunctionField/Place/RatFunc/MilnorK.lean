/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.MilnorK
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Automorphism
import TauCeti.RingTheory.MilnorK.BassTate

/-!
# Unramified Milnor K-classes of a rational function field

Let `K / k` be isomorphic to the rational function field `k(t)`. A class of `K_nᴹ(K)` whose residues
vanish at every place comes from `K_nᴹ(k)`. It is enough that the residues vanish away from one
rational place: moving that place to infinity by an automorphism of `k(t)`, this is the exactness of
the Bass–Tate sequence, whose residues are those at the finite places
(`TauCeti.MilnorK.exact_degreeMap_ratFunc_C_ratFuncTotalResidue`). In geometric terms, the classes
unramified on the affine line are the constants.

## Main results

* `TauCeti.MilnorK.mem_range_degreeMap_algebraMap_iff_of_degree_eq_one`: a class of `K_nᴹ(K)` comes
  from `K_nᴹ(k)` exactly when its residues vanish at all the places other than a given rational one.
* `TauCeti.MilnorK.mem_range_degreeMap_algebraMap_iff`: the same with the residues at all places.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.4.
-/

public section

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace MilnorK

/-- The Bass–Tate sequence in terms of places: a class of `K_nᴹ(k(t))` whose residues at the finite
places vanish comes from `K_nᴹ(k)`. -/
private theorem mem_range_degreeMap_C {n : ℕ} {x : degree (RatFunc k) n}
    (hx : ∀ Q : Place k (RatFunc k), Q ≠ Place.infty k → ∀ (s : (RatFunc k)ˣ)
      (hs : Q.valuation.ord (s : RatFunc k) = 1), Q.valuation.milnorResidue s hs x = 0) :
    x ∈ LinearMap.range (degreeMap (RatFunc.C : k →+* RatFunc k) n) := by
  cases n with
  | zero =>
    obtain ⟨m, rfl⟩ := degreeZeroEquiv.surjective x
    exact ⟨degreeZeroEquiv m, degreeMap_degreeZeroEquiv _ m⟩
  | succ n =>
    refine (exact_degreeMap_ratFunc_C_ratFuncTotalResidue n x).1 ?_
    ext π
    have ht := Place.ord_valuation_adicOfIrreducible_polyUnit_self π.property.2
    rw [coe_ratFuncTotalResidue_apply, ratFuncResidue_eq_map_milnorResidue π.property.2 ht,
      hx _ (Place.adicOfIrreducible_ne_infty _) _ ht]
    simp

/-- **Classes of a rational function field that ramify at most at one rational place are constant**:
let `K / k` be isomorphic to `k(t)` and let `P₀` be a place of degree one. A class of `K_nᴹ(K)`
comes from `K_nᴹ(k)` exactly when its residues vanish at every place other than `P₀`. -/
theorem mem_range_degreeMap_algebraMap_iff_of_degree_eq_one (h : Nonempty (K ≃ₐ[k] RatFunc k))
    {P₀ : Place k K} (hP₀ : P₀.degree = 1) {n : ℕ} {x : degree K n} :
    x ∈ LinearMap.range (degreeMap (algebraMap k K) n) ↔
      ∀ P : Place k K, P ≠ P₀ → ∀ (t : Kˣ) (ht : P.valuation.ord (t : K) = 1),
        P.valuation.milnorResidue t ht x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ P - t ht
    rw [coe_degreeMap, P.milnorResidue_map_algebraMap_eq_zero]
  · intro hx
    -- Choose an isomorphism with `k(t)` that carries `P₀` to infinity.
    obtain ⟨e₀⟩ := h
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_infty (P := P₀.map e₀) (by rwa [Place.degree_map])
    let e : K ≃ₐ[k] RatFunc k := e₀.trans σ
    have he : P₀.map e = Place.infty k := by
      rw [← hσ, Place.smul_eq_map_self, Place.map_map]
    obtain ⟨y, hy⟩ := mem_range_degreeMap_C (x := degreeMap (e : K →+* RatFunc k) n x)
      fun Q hQ s hs ↦ by
        obtain ⟨P, rfl⟩ : ∃ P : Place k K, P.map e = Q := ⟨_, Place.map_map_symm e Q⟩
        obtain ⟨t, ht⟩ := P.valuation.surjective_iff_exists_ord_eq_one.1 P.valuation_surjective
        rw [coe_degreeMap]
        exact (P.milnorResidue_map_algEquiv_eq_zero_iff e ht hs _).2
          (hx P (fun h ↦ hQ (h ▸ he)) t ht)
    refine ⟨y, degreeMap_injective_of_comp_eq_id (RingEquiv.symm_comp e.toRingEquiv) n ?_⟩
    refine (degreeMap_degreeMap _ _ n y).trans (.trans ?_ hy)
    congr 2
    ext c
    simp [RatFunc.algebraMap_eq_C]

/-- **Unramified classes of a rational function field are constant**: if `K / k` is isomorphic to
`k(t)`, a class of `K_nᴹ(K)` comes from `K_nᴹ(k)` exactly when its residues vanish at every
place. -/
theorem mem_range_degreeMap_algebraMap_iff (h : Nonempty (K ≃ₐ[k] RatFunc k)) {n : ℕ}
    {x : degree K n} :
    x ∈ LinearMap.range (degreeMap (algebraMap k K) n) ↔
      ∀ (P : Place k K) (t : Kˣ) (ht : P.valuation.ord (t : K) = 1),
        P.valuation.milnorResidue t ht x = 0 := by
  obtain ⟨e⟩ := h
  have hP₀ : ((Place.infty k).map e.symm).degree = 1 := by simp
  refine ⟨fun hx P t ht ↦ ?_, fun hx ↦
    (mem_range_degreeMap_algebraMap_iff_of_degree_eq_one ⟨e⟩ hP₀).2 fun P _ ↦ hx P⟩
  obtain ⟨y, rfl⟩ := hx
  rw [coe_degreeMap, P.milnorResidue_map_algebraMap_eq_zero]

end MilnorK

end TauCeti
