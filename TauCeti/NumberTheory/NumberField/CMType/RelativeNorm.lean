/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.NumberTheory.NumberField.CMType.Induced
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension

/-!
# Relative norms and induced CM types

The representatives in an induced CM type over a fixed base place are exactly the
extensions of the representative selected at that place. Their product evaluates the
relative norm. Multiplying over all base places gives the norm formula for an induced
CM type, in the infinite-place coordinates used in archimedean character factors.

The one-place formula is `New.Parameters.prod_phi_eq_norm` in
`New/Reduction/Data/FieldsAndPlaces.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/Data/FieldsAndPlaces.lean
-/

public section

open NumberField InfinitePlace

namespace TauCeti.CMType

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The product of the induced CM representatives above a base place evaluates the relative
norm at that place's chosen embedding. -/
theorem finprod_embedding_induced_eq_norm [FiniteDimensional K L] (Φ : CMType K)
    (v : InfinitePlace K) (x : L) :
    (∏ᶠ w ∈ placesOver L v, (Φ.induced (algebraMap K L)).embedding w x) =
      Φ.embedding v (Algebra.norm K x) := by
  let σ := Φ.embedding v
  have hσ : ¬ ComplexEmbedding.IsReal σ := fun h ↦
    Φ.ringHom_star_ne_self σ (ComplexEmbedding.isReal_iff.mp h)
  have hemb (w : placesOver L (InfinitePlace.mk σ)) :
      (Φ.induced (algebraMap K L)).embedding w.val =
        ((ComplexEmbedding.Extension.equivPlacesOver hσ).symm w).val := by
    refine (embedding_eq_iff _).mpr
      ⟨?_, ComplexEmbedding.Extension.mk_equivPlacesOver_symm_apply hσ w⟩
    rw [mem_induced, ComplexEmbedding.Extension.comp_eq]
    exact Φ.embedding_mem v
  calc
    _ = ∏ᶠ w ∈ placesOver L (InfinitePlace.mk σ),
        (Φ.induced (algebraMap K L)).embedding w x := by simp only [σ, mk_embedding]
    _ = σ (Algebra.norm K x) := by
      rw [← finprod_set_coe_eq_finprod_mem]
      simp_rw [hemb]
      exact ComplexEmbedding.Extension.prod_equivPlacesOver_symm_apply hσ x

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
      _ = Φ.embedding v (Algebra.norm K x) := hfib v ▸ Φ.finprod_embedding_induced_eq_norm v x
  · have : Infinite (InfinitePlace K) := not_finite_iff_infinite.mp fun hK ↦ by
      have (v : InfinitePlace K) : Finite {w // g w = v} := by
        rw [← Set.coe_ofPred, ← hfib v, ← Φ.mk_embedding v]
        let σ := Φ.embedding v
        have hσ : ¬ ComplexEmbedding.IsReal σ := fun h ↦
          Φ.ringHom_star_ne_self σ (ComplexEmbedding.isReal_iff.mp h)
        exact Finite.of_equiv _ ((ComplexEmbedding.Extension.equivAlgHom L σ).symm.trans
          (ComplexEmbedding.Extension.equivPlacesOver hσ))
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

/-- If the base has just one infinite place, the product of the chosen embeddings on the
extension evaluates the relative norm at the selected base embedding. -/
theorem finprod_embedding_induced_eq_norm_of_subsingleton [Subsingleton (InfinitePlace K)]
    [FiniteDimensional K L] (Φ : CMType K) {σ : K →+* ℂ} (hσ : σ ∈ Φ) (x : L) :
    (∏ᶠ w : InfinitePlace L, (Φ.induced (algebraMap K L)).embedding w x) =
      σ (Algebra.norm K x) := by
  simp_rw [Φ.embedding_induced hσ]
  exact ComplexEmbedding.Extension.prod_equivInfinitePlace_symm_apply
    (fun h ↦ Φ.ringHom_star_ne_self σ (ComplexEmbedding.isReal_iff.mp h)) x

end TauCeti.CMType
