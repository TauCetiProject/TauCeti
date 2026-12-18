/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal

/-!
# Global Artin maps at a finite place

For a number field `K` and a finite place `v`, let `ι_v : K_vˣ → 𝔸_{K,f}^×` be the embedding of
the units of the completion as finite ideles concentrated at `v`
(`IsDedekindDomain.FiniteAdeleRing.unitsOfAdicCompletion`). The global Artin map
`Art_K = finiteIdeleArtinMap K` agrees on `ι_v(x)` with the geometric local Artin symbol
`Art_v(x)` of `x`, read in `G_K^ab` through an embedding of the separable closure of `K` into
that of `K_v`.

On a finite Galois layer `L/K` this is local–global compatibility, `globalArtinMap_local`, read
through the inversion in the definition of `Art_K`. Since the finite abelian layers separate the
points of `G_K^ab` (`TauCeti.ClassFieldTheory.eq_of_forall_decompositionRestrict_eq`), the
layerwise statements give the statement in `G_K^ab`.

## Main results

* `TauCeti.ClassFieldTheory.decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion`: on a
  finite Galois extension `L/K`, the restriction of `Art_K(ι_v(x))` is the inverse of the local
  Artin symbol `localArtinAt K L v x`.
* `TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_mk_eq_geometricArtinMap`
  compares a representative `σ` of the geometric local Artin symbol of `x` with its global class.
* `TauCeti.ClassFieldTheory.absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap`
  gives the corresponding arithmetic formula on the idele class group. Inverting the representative
  cancels the inversion in the finite-idele map. Restriction to finite abelian layers identifies
  the images from the separable and algebraic closures.

## Provenance

The statement follows `New.artinMap_locIdele` in `src/Lib/ClassField/Global/ArtinMap.lean` of
[lsernau/grh-lean][grh] at `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). The proof here
is new, on Tau Ceti's global class formation and its local–global compatibility.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Global/ArtinMap.lean

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- **The global Artin map at one place, on a finite layer.** For a finite Galois extension `L/K`
of number fields and a finite place `v` of `K`, the restriction to `Gal(L/K)^ab` of the global
Artin symbol of the finite idele concentrated at `v` with component `x ∈ K_vˣ` is the inverse of
the local Artin symbol of `x` at `v` (the inverse being the geometric normalisation of
`finiteIdeleArtinMap`). -/
@[simp]
theorem decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
    (x : (v.adicCompletion K)ˣ) :
    decompositionRestrict K K L
        (finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v x)) =
      (localArtinAt K L v x)⁻¹ := by
  rw [finiteIdeleArtinMap_apply, map_inv, ← v.ofAdicCompletion_eq_ofFiniteIdele,
    decompositionRestrict_absoluteGlobalArtinMap_apply, globalArtinMap_local, toMul_ofMul]

/-- **The global Artin map at one place.** Let `v` be a finite place of a number field `K`,
`τ : Kˢ →ₐ[K] K_vˢ` an embedding of separable closures and `σ ∈ G_{K_v}` a representative of the
geometric local Artin symbol of `x ∈ K_vˣ`. Then the global Artin symbol of the finite idele
concentrated at `v` with component `x` is the class in `G_K^ab` of the image of `σ` in `G_K`
under `absoluteGaloisGroupMap τ`. -/
theorem finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_mk_eq_geometricArtinMap
    (v : HeightOneSpectrum (𝓞 K)) {x : (v.adicCompletion K)ˣ}
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {σ : Field.absoluteGaloisGroup (v.adicCompletion K)}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization (v.adicCompletion K)) =
      geometricArtinMap (v.adicCompletion K) x) :
    finiteIdeleArtinMap K (FiniteAdeleRing.unitsOfAdicCompletion K v x) =
      ((absoluteGaloisGroupRestrictEquiv K).symm
        (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv (v.adicCompletion K) σ)) :
        Field.absoluteGaloisGroupAbelianization K) := by
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have := NumberField.of_module_finite K L
  rw [decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
    decompositionRestrict_mk_eq_restrictNormalHom_separableClosure IsSepClosed.lift,
    ContinuousMulEquiv.apply_symm_apply,
    ← decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap IsSepClosed.lift τ σ,
    hσ, geometricArtinMap_apply, map_inv, localArtinAt_apply]

section

variable (v : HeightOneSpectrum (𝓞 K))
  [Algebra (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]
  [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure (v.adicCompletion K))]

local notation "F" => HeightOneSpectrum.adicCompletion K v

/-- At a finite place, any representative of the arithmetic local Artin symbol of `x`
maps to a representative of the absolute global Artin symbol of the idele class
concentrated at this place with component `x`. -/
theorem absoluteGlobalArtinMap_ofAdicCompletion_eq_of_mk_eq_artinMap
    (x : Fˣ) {σ : Field.absoluteGaloisGroup F}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization F) = artinMap F x) :
    absoluteGlobalArtinMap K (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v x) =
      (Field.absoluteGaloisGroup.mapOfAlgebra K F σ :
        Field.absoluteGaloisGroupAbelianization K) := by
  let τ : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  have h := finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_mk_eq_geometricArtinMap
    v (x := x) τ (σ := σ⁻¹) (by rw [geometricArtinMap_apply, ← hσ, QuotientGroup.mk_inv])
  rw [finiteIdeleArtinMap_apply, ← v.ofAdicCompletion_eq_ofFiniteIdele] at h
  simp only [map_inv, QuotientGroup.mk_inv, inv_inj] at h
  rw [IdeleClassGroup.ofAdicCompletion_apply, h]
  -- The two choices of closure embedding give the same class in the abelianization.
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  rw [decompositionRestrict_mk_mapOfAlgebra,
    decompositionRestrict_mk_eq_restrictNormalHom_separableClosure IsSepClosed.lift,
    ContinuousMulEquiv.apply_symm_apply,
    decompositionRestrict_mk_eq_restrictNormalHom_absoluteGaloisGroupMap IsSepClosed.lift τ]

end

end TauCeti.ClassFieldTheory
