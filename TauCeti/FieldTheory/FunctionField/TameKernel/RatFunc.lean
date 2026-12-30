/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.MilnorK
public import TauCeti.FieldTheory.FunctionField.TameKernel.Extension
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Automorphism
import TauCeti.RingTheory.MilnorK.BassTate

/-!
# The tame kernel of a rational function field

Let `K / k` be isomorphic to the rational function field `k(t)`. A class of `K_nᴹ(K)` whose residues
vanish at every place comes from `K_nᴹ(k)`. It is enough that the residues vanish away from one
rational place: moving that place to infinity by an automorphism of `k(t)`, this is the exactness of
the Bass–Tate sequence, whose residues are those at the finite places
(`TauCeti.MilnorK.exact_degreeMap_ratFunc_C_ratFuncTotalResidue`). In geometric terms, the classes
unramified on the affine line are the constants.

In degree two the classes without residues form the tame kernel. So the tame kernel of a rational
function field is a copy of `K₂ᴹ(k)`. This identification is compatible with every automorphism of
`K` that carries `k` to itself, even if it does not fix `k`. Consequently, for such an automorphism
`σ`, a class `u` of `K₂ᴹ(k)` whose image in `K₂ᴹ(K)` is `σ v - v` for a class `v` of the tame kernel
is of the form `σ c - c` with `c` in `K₂ᴹ(k)`
(`TauCeti.tameKernel.exists_degreeMap_sub_eq_iff`).

A main example is the conic `x² = a y² + b` over a field `k₀`, with `k = k₀(√a)`: the function field
of the conic becomes rational over `k` (`TauCeti.RatFunc.nonempty_algEquiv_of_sq_eq`), and `σ` is
the automorphism of `K = k(x, y)` that fixes `x` and `y` and moves `√a`. The statement on `u` is
then a step of the proof of Hilbert's Theorem 90 for `K₂` of the quadratic extension `k / k₀`.

## Main definitions

* `TauCeti.tameKernel.constantsEquiv`: the isomorphism of `K₂ᴹ(k)` with the tame kernel of a
  rational function field.

## Main results

* `TauCeti.MilnorK.mem_range_degreeMap_algebraMap_iff_of_degree_eq_one`: a class of `K_nᴹ(K)` comes
  from `K_nᴹ(k)` exactly when its residues vanish at all the places other than a given rational one.
* `TauCeti.MilnorK.mem_range_degreeMap_algebraMap_iff`: the same with the residues at all places.
* `TauCeti.tameKernel_eq_range_degreeMap_algebraMap`: the tame kernel is the image of `K₂ᴹ(k)`.
* `TauCeti.tameKernel.galoisRepresentation_constantsEquiv`: `constantsEquiv` is equivariant.
* `TauCeti.tameKernel.exists_degreeMap_sub_eq_iff`: `σ c - c = u` has a solution in `K₂ᴹ(k)` exactly
  when `σ v - v = u` has a solution in the tame kernel.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.4.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §47, for the use in Hilbert's Theorem 90 for `K₂`.
-/

public section

open Polynomial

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

/-- **The tame kernel of a rational function field `K / k` is the image of `K₂ᴹ(k)`.** -/
theorem tameKernel_eq_range_degreeMap_algebraMap (h : Nonempty (K ≃ₐ[k] RatFunc k)) :
    tameKernel k K = (MilnorK.degreeMap (algebraMap k K) 2).toAddMonoidHom.range := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨y, hy⟩ := (MilnorK.mem_range_degreeMap_algebraMap_iff h).2 fun P t ht ↦
      (P.tameHom_eq_zero_iff (by rwa [← Place.ord_valuation]) x).1 (mem_tameKernel_iff.1 hx P)
    exact ⟨y, hy⟩
  · rintro _ ⟨y, rfl⟩
    exact degreeMap_algebraMap_mem_tameKernel y

namespace tameKernel

/-- **The tame kernel of a rational function field `K / k` is a copy of `K₂ᴹ(k)`**: the isomorphism
is induced by the inclusion of the constants (`TauCeti.tameKernel.coe_constantsEquiv_apply`). -/
noncomputable def constantsEquiv (h : Nonempty (K ≃ₐ[k] RatFunc k)) :
    MilnorK.degree k 2 ≃ₗ[ℤ] tameKernel k K :=
  (AddEquiv.ofBijective
    ((MilnorK.degreeMap (algebraMap k K) 2).toAddMonoidHom.codRestrict (tameKernel k K)
      degreeMap_algebraMap_mem_tameKernel)
    ⟨fun x y hxy ↦ by
      obtain ⟨e⟩ := h
      exact ((Place.infty k).map e.symm).degreeMap_algebraMap_injective (by simp) 2
        (congrArg Subtype.val hxy),
    fun ⟨x, hx⟩ ↦ by
      rw [tameKernel_eq_range_degreeMap_algebraMap h] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, Subtype.ext hy⟩⟩).toIntLinearEquiv

/-- `TauCeti.tameKernel.constantsEquiv` is the map induced by the inclusion of the constants. -/
@[simp]
theorem coe_constantsEquiv_apply (h : Nonempty (K ≃ₐ[k] RatFunc k)) (y : MilnorK.degree k 2) :
    (constantsEquiv h y : MilnorK.degree K 2) = MilnorK.degreeMap (algebraMap k K) 2 y :=
  (rfl)

/-- The inverse of `TauCeti.tameKernel.constantsEquiv` sends an unramified class to the class of
constants it comes from. -/
@[simp]
theorem degreeMap_algebraMap_constantsEquiv_symm (h : Nonempty (K ≃ₐ[k] RatFunc k))
    (v : tameKernel k K) :
    MilnorK.degreeMap (algebraMap k K) 2 ((constantsEquiv h).symm v) = v := by
  rw [← coe_constantsEquiv_apply h, LinearEquiv.apply_symm_apply]

/-- **The identification of the tame kernel with `K₂ᴹ` of the constants is equivariant**: let
`F' / k'` be a rational function field, where `k'` is a normal extension of a subfield `k` of `F`.
An automorphism of `F' / F` acts on the tame kernel of `F' / k'` as its restriction to `k'` acts on
`K₂ᴹ(k')`. -/
theorem galoisRepresentation_constantsEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [Normal k k']
    (h : Nonempty (F' ≃ₐ[k'] RatFunc k')) (σ : F' ≃ₐ[F] F') (y : MilnorK.degree k' 2) :
    galoisRepresentation k k' F F' σ (constantsEquiv h y) =
      constantsEquiv h (MilnorK.degreeMap
        (IntermediateField.restrictRestrictAlgEquivMapHom k k' F F' σ : k' →+* k') 2 y) :=
  Subtype.ext <| by
    rw [coe_galoisRepresentation_apply, coe_constantsEquiv_apply, coe_constantsEquiv_apply,
      MilnorK.degreeMap_algebraMap_degreeMap_restrictRestrictAlgEquivMapHom]

/-- **Descent of `σ v - v` from the tame kernel of a rational function field.** Let `K / k` be
isomorphic to `k(t)`, let `σ` be an endomorphism of `K` that restricts to an endomorphism `σ₀` of
`k`, and let `u` be a class of `K₂ᴹ(k)`. Then `u = σ₀ c - c` for a class `c` of `K₂ᴹ(k)` exactly
when the image of `u` is `σ v - v` for a class `v` of the tame kernel. -/
theorem exists_degreeMap_sub_eq_iff (h : Nonempty (K ≃ₐ[k] RatFunc k)) {σ₀ : k →+* k}
    {σ : K →+* K} (hσ : σ.comp (algebraMap k K) = (algebraMap k K).comp σ₀)
    {u : MilnorK.degree k 2} :
    (∃ c, MilnorK.degreeMap σ₀ 2 c - c = u) ↔ ∃ v ∈ tameKernel k K,
      MilnorK.degreeMap σ 2 v - v = MilnorK.degreeMap (algebraMap k K) 2 u := by
  have hsub (c : MilnorK.degree k 2) :
      MilnorK.degreeMap (algebraMap k K) 2 (MilnorK.degreeMap σ₀ 2 c - c) =
        MilnorK.degreeMap σ 2 (constantsEquiv h c) - constantsEquiv h c := by
    rw [coe_constantsEquiv_apply, map_sub, MilnorK.degreeMap_degreeMap,
      MilnorK.degreeMap_degreeMap, hσ]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨constantsEquiv h c, (constantsEquiv h c).property, (hsub c).symm⟩
  · rintro ⟨v, hv, hvu⟩
    obtain ⟨c, hc⟩ := (constantsEquiv h).surjective ⟨v, hv⟩
    refine ⟨c, (constantsEquiv h).injective (Subtype.ext ?_)⟩
    rw [coe_constantsEquiv_apply, coe_constantsEquiv_apply, hsub, hc, hvu]

end tameKernel

end TauCeti
