/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.NumberTheory.NumberField.CMType.InfinitePlace
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.CMType.Induced
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension

/-!
# Relative norms and induced CM types

The representatives in an induced CM type over a fixed base place are exactly the
extensions of the representative selected at that place. Their product evaluates the
relative norm. Multiplying over all base places gives the norm formula for an induced
CM type, in the infinite-place coordinates used in archimedean character factors.
At a single place over a CM type, the local norm of completions read in the CM
coordinates is the identity (`TauCeti.CMType.completionEmbedding_norm_induced`).

The one-place formula is `New.Parameters.prod_phi_eq_norm` in
`New/Reduction/Data/FieldsAndPlaces.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/Data/FieldsAndPlaces.lean
-/

public section

open NumberField InfinitePlace
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.CMType

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The product of the induced CM representatives over `placesOver L v` evaluates the
relative norm at the chosen embedding of `v`. -/
theorem finprod_mem_placesOver_embedding_induced_eq_norm [FiniteDimensional K L] (Φ : CMType K)
    (v : InfinitePlace K) (x : L) :
    (∏ᶠ w ∈ placesOver L v, (Φ.induced (algebraMap K L)).embedding w x) =
      Φ.embedding v (Algebra.norm K x) := by
  calc
    _ = ∏ᶠ w ∈ placesOver L (InfinitePlace.mk (Φ.embedding v)),
        (Φ.induced (algebraMap K L)).embedding w x := by simp only [mk_embedding]
    _ = Φ.embedding v (Algebra.norm K x) := by
      rw [← finprod_set_coe_eq_finprod_mem]
      simp_rw [Φ.embedding_induced_of_mem_placesOver (Φ.embedding_mem v)]
      exact ComplexEmbedding.Extension.prod_equivPlacesOver_symm_apply
        (Φ.ringHom_star_ne_self (Φ.embedding v)) x

/-- The product over all representatives of an induced CM type equals the product over the
base CM type evaluated on the relative norm. If there are infinitely many places, both
finitary products are `1`. -/
theorem finprod_embedding_induced_eq_finprod_norm [FiniteDimensional K L] (Φ : CMType K) (x : L) :
    (∏ᶠ w : InfinitePlace L, (Φ.induced (algebraMap K L)).embedding w x) =
      ∏ᶠ v : InfinitePlace K, Φ.embedding v (Algebra.norm K x) := by
  let g (w : InfinitePlace L) := w.comap (algebraMap K L)
  have hfib (v : InfinitePlace K) : placesOver L v = {w | g w = v} :=
    Set.ext fun _ ↦ liesOver_iff_comap_eq
  rcases finite_or_infinite (InfinitePlace L) with hL | hL
  · let f (w : InfinitePlace L) := (Φ.induced (algebraMap K L)).embedding w x
    rw [← TauCeti.finprod_fiberwise g f (Set.toFinite _)]
    refine finprod_congr fun v ↦ ?_
    calc
      _ = ∏ᶠ w ∈ {w | g w = v}, f w := finprod_set_coe_eq_finprod_mem _
      _ = Φ.embedding v (Algebra.norm K x) :=
        hfib v ▸ Φ.finprod_mem_placesOver_embedding_induced_eq_norm v x
  · have : Infinite (InfinitePlace K) := not_finite_iff_infinite.mp fun hK ↦ by
      have (v : InfinitePlace K) : Finite {w // g w = v} := by
        rw [← Set.coe_ofPred, ← hfib v, ← Φ.mk_embedding v]
        let σ := Φ.embedding v
        exact Finite.of_equiv _ ((ComplexEmbedding.Extension.equivAlgHom L σ).symm.trans
          (ComplexEmbedding.Extension.equivPlacesOver (Φ.ringHom_star_ne_self σ)))
      exact (not_finite_iff_infinite.mpr hL) (Finite.of_equiv _ (Equiv.sigmaFiberEquiv g))
    by_cases hx : x = 1
    · simp [hx]
    have hl := Function.mulSupport_eq_univ fun w : InfinitePlace L ↦
      (map_eq_one_iff _ ((Φ.induced (algebraMap K L)).embedding w).injective).not.mpr hx
    rw [finprod_of_infinite_mulSupport (hl ▸ Set.infinite_univ)]
    by_cases hy : Algebra.norm K x = 1
    · simp [hy]
    have hr := Function.mulSupport_eq_univ fun v : InfinitePlace K ↦
      (map_eq_one_iff _ (Φ.embedding v).injective).not.mpr hy
    rw [finprod_of_infinite_mulSupport (hr ▸ Set.infinite_univ)]

/-- If the base has just one infinite place, the product of the induced representatives over
all infinite places of the extension evaluates the relative norm at the selected base embedding. -/
theorem finprod_embedding_induced_eq_norm_of_subsingleton [Subsingleton (InfinitePlace K)]
    [FiniteDimensional K L] (Φ : CMType K) {σ : K →+* ℂ} (hσ : σ ∈ Φ) (x : L) :
    (∏ᶠ w : InfinitePlace L, (Φ.induced (algebraMap K L)).embedding w x) =
      σ (Algebra.norm K x) := by
  simp_rw [Φ.embedding_induced hσ]
  exact ComplexEmbedding.Extension.prod_equivInfinitePlace_symm_apply
    (Φ.ringHom_star_ne_self σ) x

/-- **The local norm at an infinite place, in CM coordinates.** For `w` over `v`, the local norm
`N_{L_w/K_v}` read through `Φ_v` is the coordinate `Ψ_w` of the induced CM type `Ψ`: both places
are complex, so `L_w = K_v`, and `Ψ_w` restricts to `Φ_v` on `K`. -/
theorem completionEmbedding_norm_induced (Φ : CMType K) {v : InfinitePlace K}
    {w : InfinitePlace L} [w.LiesOver v] (z : w.Completion) :
    Φ.completionEmbedding v (Algebra.norm v.Completion z) =
      (Φ.induced (algebraMap K L)).completionEmbedding w z := by
  have := nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  have hw : w.IsUnramified K := isUnramified_iff.mpr (Or.inr (IsTotallyComplex.isComplex _))
  obtain ⟨a, rfl⟩ :=
    (Module.Free.bijective_algebraMap_of_finrank_eq_one (hw.finrank_eq_one v)).surjective z
  rw [Algebra.norm_algebraMap, hw.finrank_eq_one v, pow_one]
  -- `Ψ_w ∘ (K_v → L_w)` is a continuous extension of `Φ_v`, hence `Φ.completionEmbedding v`
  have h := Φ.eq_completionEmbedding (w := v)
    (f := ((Φ.induced (algebraMap K L)).completionEmbedding w).comp
      (algebraMap v.Completion w.Completion))
    ((continuous_completionEmbedding _ w).comp (continuous_algebraMap _ _)) fun x ↦ by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply K L w.Completion, completionEmbedding_algebraMap,
        ← RingHom.comp_apply, embedding_induced_comp, LiesOver.comap_eq w v]
  exact (DFunLike.congr_fun h a).symm

end TauCeti.CMType
