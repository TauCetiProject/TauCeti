/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.TameKernel.Extension
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.MilnorK

/-!
# The tame kernel of a rational function field

Let `K / k` be isomorphic to the rational function field `k(t)`. The classes of `K₂ᴹ(K)` without
residues form the tame kernel, and they are the classes of constants
(`TauCeti.MilnorK.mem_range_degreeMap_algebraMap_iff`). So the tame kernel of a rational function
field is a copy of `K₂ᴹ(k)`. This identification is compatible with every automorphism of `K` that
carries `k` to itself, even if it does not fix `k`. Consequently, for such an automorphism `σ`, a
class `u` of `K₂ᴹ(k)` whose image in `K₂ᴹ(K)` is `σ v - v` for a class `v` of the tame kernel
is of the form `σ c - c` with `c` in `K₂ᴹ(k)`
(`TauCeti.tameKernel.exists_degreeMap_sub_eq_iff`).

A main example is the conic `x² = a y² + b` over a field `k₀` of characteristic different from two,
where `a` is not a square in `k₀` and `b ≠ 0`. Let `k = k₀(√a)`. The function field `K = k(x, y)` of
the conic over `k` is rational (`TauCeti.RatFunc.nonempty_algEquiv_of_sq_eq`), and `σ` is the
automorphism of `K` that fixes `x` and `y` and sends `√a` to `-√a`. The statement on `u` is then a
step of the proof of Hilbert's Theorem 90 for `K₂` of the quadratic extension `k / k₀`.

## Main definitions

* `TauCeti.tameKernel.constantsEquiv`: the isomorphism of `K₂ᴹ(k)` with the tame kernel of a
  rational function field.

## Main results

* `TauCeti.tameKernel_eq_range_degreeMap_algebraMap`: the tame kernel is the image of `K₂ᴹ(k)`.
* `TauCeti.tameKernel.galoisRepresentation_constantsEquiv`: `constantsEquiv` is equivariant.
* `TauCeti.tameKernel.exists_degreeMap_sub_eq_iff`: `σ c - c = u` has a solution in `K₂ᴹ(k)` exactly
  when `σ v - v = u` has a solution in the tame kernel.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Theorem III.7.4, for the Bass–Tate sequence.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  AMS Colloquium Publications 56 (2008), §47, for the use in Hilbert's Theorem 90 for `K₂`.
-/

public section

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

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
  ((AddMonoidHom.ofInjective (f := (MilnorK.degreeMap (algebraMap k K) 2).toAddMonoidHom) <| by
      obtain ⟨e⟩ := h
      exact MilnorK.degreeMap_algebraMap_injective_of_degree_eq_one
        ((Place.infty k).map e.symm) (by simp) 2).trans
    (AddEquiv.addSubgroupCongr (tameKernel_eq_range_degreeMap_algebraMap h).symm)).toIntLinearEquiv

/-- `TauCeti.tameKernel.constantsEquiv` is the map induced by the inclusion of the constants. -/
@[simp]
theorem coe_constantsEquiv_apply (h : Nonempty (K ≃ₐ[k] RatFunc k)) (y : MilnorK.degree k 2) :
    (constantsEquiv h y : MilnorK.degree K 2) = MilnorK.degreeMap (algebraMap k K) 2 y := by
  simp [constantsEquiv, AddMonoidHom.ofInjective_apply]

/-- The inverse of `TauCeti.tameKernel.constantsEquiv` sends an unramified class to the class of
constants it comes from. -/
@[simp]
theorem degreeMap_algebraMap_constantsEquiv_symm (h : Nonempty (K ≃ₐ[k] RatFunc k))
    (v : tameKernel k K) :
    MilnorK.degreeMap (algebraMap k K) 2 ((constantsEquiv h).symm v) = v := by
  rw [← coe_constantsEquiv_apply h, LinearEquiv.apply_symm_apply]

/-- **The identification of the tame kernel with `K₂ᴹ` of the constants is equivariant**: let
`F' / k'` be a rational function field, where `k'` is an algebraic extension of a subfield `k` of
`F`. An automorphism `σ` of `F' / F` that restricts to an endomorphism `σ₀` of `k'` acts on the tame
kernel of `F' / k'` as `σ₀` acts on `K₂ᴹ(k')`. If `k' / k` is normal, every `σ` has such a
restriction, `IntermediateField.restrictRestrictAlgEquivMapHom k k' F F' σ`. -/
theorem galoisRepresentation_constantsEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F]
    [Field F'] [Algebra k k'] [Algebra k F] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'] [Algebra.IsIntegral k k']
    (h : Nonempty (F' ≃ₐ[k'] RatFunc k')) {σ : F' ≃ₐ[F] F'} {σ₀ : k' →+* k'}
    (hσ : (σ : F' →+* F').comp (algebraMap k' F') = (algebraMap k' F').comp σ₀)
    (y : MilnorK.degree k' 2) :
    galoisRepresentation k k' F F' σ (constantsEquiv h y) =
      constantsEquiv h (MilnorK.degreeMap σ₀ 2 y) :=
  Subtype.ext <| by
    rw [coe_galoisRepresentation_apply, coe_constantsEquiv_apply, coe_constantsEquiv_apply,
      MilnorK.degreeMap_degreeMap, MilnorK.degreeMap_degreeMap, hσ]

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
