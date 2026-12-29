/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Protected
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Transitivity

/-!
# Protection of the restriction to a decomposition group

Let `F` be a number field, `v` a finite place of `F` and `j : Fˢ →ₐ[F] F_vˢ` an embedding of
separable closures. A homomorphism `ρ : G_F →* GL n R` restricts along `j` to `G_{F_v}`
(`IsDedekindDomain.HeightOneSpectrum.localRestriction`). This file compares protection of the
restriction at the inertia group of `F_v` (`MonoidHom.IsProtectedAt`) with protection of `ρ` at
inertia groups in `G_F`.

## Main results

* `TauCeti.GaloisRep.isProtectedAt_localRestriction_iff_map`: protection of the restriction is
  protection at the image of the inertia group of `F_v`.
* `TauCeti.GaloisRep.isProtectedAt_localRestriction_iff`: protection at `v` may be tested on the
  restriction to `G_{F_v}` or at the inertia group of a prime of `F^alg` above `v`.
* `TauCeti.GaloisRep.isProtectedAt_localRestriction_iff_of_embedding`: protection of the restriction
  does not depend on `j`.
-/

public section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
  (j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))

/-- The restriction of `ρ` to `G_{F_v}` along `j` is protected at inertia exactly when `ρ` is
protected at the image of the inertia group of `F_v` under the decomposition map. -/
theorem isProtectedAt_localRestriction_iff_map {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {ρ : Field.absoluteGaloisGroup F →* GL n R} :
    (v.localRestriction j ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) ↔
      ρ.IsProtectedAt ((separableClosureInertiaSubgroup (v.adicCompletion F)).map
        (v.decompositionMap j : AbsoluteGaloisGroup (v.adicCompletion F) →*
          Field.absoluteGaloisGroup F)) := by
  have h : v.localRestriction j ρ = ρ.comp ((v.decompositionMap j :
      AbsoluteGaloisGroup (v.adicCompletion F) →* Field.absoluteGaloisGroup F).comp
        (absoluteGaloisGroupRestrictEquiv _).toMonoidHom) := by ext1; simp
  rw [h, MonoidHom.isProtectedAt_comp_iff, ← Subgroup.map_map,
    ← separableClosureInertiaSubgroup_def]

/-- **Protection at a place.** For every embedding `j : Fˢ →ₐ[F] F_vˢ` and every prime `Q` of the
integral closure of `𝓞 F` in `F^alg` over `v`, the restriction of `ρ` to `G_{F_v}` along `j` is
protected at inertia exactly when `ρ` is protected at `inertiaGroup F Q`. -/
theorem isProtectedAt_localRestriction_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {ρ : Field.absoluteGaloisGroup F →* GL n R}
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} [Q.IsPrime]
    (hQ : Q.under (𝓞 F) = v.asIdeal) :
    (v.localRestriction j ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) ↔
      ρ.IsProtectedAt (inertiaGroup F Q) := by
  obtain ⟨Q', _, hQ', -, hI⟩ := v.exists_isMaximal_range_decompositionMap_eq j
  obtain ⟨σ, hσ⟩ := exists_inertiaGroup_eq_map_conj Q' Q (hQ'.trans hQ.symm)
  -- The inertia groups at `Q'` and `Q` are conjugate, and protection does not depend on the basis.
  have hconj : ρ.comp (MulAut.conj σ : Field.absoluteGaloisGroup F →* Field.absoluteGaloisGroup F) =
      (MulAut.conj (ρ σ) : GL n R →* GL n R).comp ρ := by ext1; simp
  rw [isProtectedAt_localRestriction_iff_map, hI, hσ, ← MonoidHom.isProtectedAt_comp_iff, hconj,
    MonoidHom.isProtectedAt_conj_iff]

/-- Protection of the restriction of `ρ` to `G_{F_v}` does not depend on the embedding
`j : Fˢ →ₐ[F] F_vˢ`. -/
theorem isProtectedAt_localRestriction_iff_of_embedding {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {ρ : Field.absoluteGaloisGroup F →* GL n R}
    (j' : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)) :
    (v.localRestriction j ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) ↔
      (v.localRestriction j' ρ).IsProtectedAt (inertiaSubgroup (v.adicCompletion F)) := by
  obtain ⟨Q, _, hQ, -⟩ := v.exists_isMaximal_range_decompositionMap_eq j
  rw [isProtectedAt_localRestriction_iff v j hQ, isProtectedAt_localRestriction_iff v j' hQ]

end TauCeti.GaloisRep
