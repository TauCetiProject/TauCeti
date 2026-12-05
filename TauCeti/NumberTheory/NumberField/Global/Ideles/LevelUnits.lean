/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Log.FiniteIndex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The units of a number field at a level of the finite ideles

Let `K` be a number field with ring of integers `𝓞 K`, and let `U` be a subgroup of the finite
ideles `𝔸_{K,f}ˣ`, a *level* when it is compact and open. The **units at level `U`** are the units
of `𝓞 K` whose principal finite idele lies in `U`, `Γ_U = 𝓞_Kˣ ∩ U`
(`TauCeti.levelUnits U`). They are the arithmetic subgroup of `GL₁` cut out by `U`, the
congruence units when `U` is a principal congruence level.

When `U` is contained in the everywhere-integral units `Ôˣ`, as every compact subgroup is
(`TauCeti.le_integralUnits_of_isCompact`), an element of `Kˣ` whose principal finite idele lies
in `U` is a unit at every finite place, hence a unit of `𝓞 K`; so `Γ_U` is all of `Kˣ ∩ U`
(`TauCeti.map_levelUnits_eq_comap_unitEmbedding`). When `U` is open, `Γ_U` has finite index in
`𝓞_Kˣ`: the units of `𝓞 K` land in the compact group `Ôˣ`, in which `U ∩ Ôˣ` is open and hence of
finite index (`TauCeti.finiteIndex_levelUnits`).

Consequently, by Dirichlet's unit theorem, the weighted logarithms of the units at an open level
form a full lattice of rank `r₁ + r₂ − 1` in the hyperplane of vectors on the infinite places with
coordinate sum zero (`TauCeti.isZLattice_unitLogLattice_levelUnits`,
`TauCeti.finrank_unitLogLattice_levelUnits`). Logarithmic lattices of this kind, for the units at
a level and their totally positive subgroups, are the lattices by which the archimedean logarithmic
space is divided in the connected components of the arithmetic quotients of `GL₁`.

## Main definitions

* `TauCeti.levelUnits`: the units of `𝓞 K` at a level `U` of the finite ideles.

## Main results

* `TauCeti.map_levelUnits_eq_comap_unitEmbedding`: for `U ≤ Ôˣ`, the elements of `Kˣ` with
  principal finite idele in `U` are exactly the units at level `U`.
* `TauCeti.finiteIndex_levelUnits`: for open `U`, the units at level `U` have finite index.
* `TauCeti.isZLattice_unitLogLattice_levelUnits` and `TauCeti.finrank_unitLogLattice_levelUnits`:
  for open `U`, their logarithms form a full lattice of rank `r₁ + r₂ − 1`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent.
  Math. 211 (2018), §8.2, p. 78.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module NumberField
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- The **units at level `U`**, `Γ_U = 𝓞_Kˣ ∩ U`: the units of the ring of integers of `K` whose
principal finite idele lies in the subgroup `U` of the finite ideles. -/
def levelUnits (U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) : Subgroup (𝓞 K)ˣ :=
  U.comap ((unitEmbedding (𝓞 K) K).comp (Units.map (algebraMap (𝓞 K) K)))

/-- A unit of `𝓞 K` lies at level `U` exactly when its principal finite idele lies in `U`. -/
@[simp]
theorem mem_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ} {u : (𝓞 K)ˣ} :
    u ∈ levelUnits U ↔ unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) ∈ U :=
  Iff.rfl

/-- The units at level `U` grow with `U`. -/
theorem levelUnits_mono : Monotone (levelUnits (K := K)) := fun _ _ h _ hu ↦ h hu

variable (K) in
/-- At the full level `Ôˣ` of everywhere-integral finite ideles, every unit of `𝓞 K` lies at
level `Ôˣ`. -/
@[simp]
theorem levelUnits_integralUnits : levelUnits (integralUnits (𝓞 K) K) = ⊤ :=
  eq_top_iff.2 fun u _ ↦ unitEmbedding_map_algebraMap_mem_integralUnits u

/-- **The rational points of a level inside `Ôˣ` are units at that level.** If `U` is contained in
the everywhere-integral finite ideles `Ôˣ`, for instance if `U` is compact
(`TauCeti.le_integralUnits_of_isCompact`), then the elements of `Kˣ` whose principal finite idele
lies in `U`, that is `Kˣ ∩ U`, are exactly the images of the units at level `U`. -/
theorem map_levelUnits_eq_comap_unitEmbedding {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : U ≤ integralUnits (𝓞 K) K) :
    (levelUnits U).map (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) =
      U.comap (unitEmbedding (𝓞 K) K) := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun u hu ↦ hu) fun x hx ↦ ?_
  -- an element of `Kˣ` whose principal finite idele lies in `Ôˣ` is a unit of `𝓞 K`
  have hx' : x ∈ (integralUnits (𝓞 K) K).comap (unitEmbedding (𝓞 K) K) := hU hx
  rw [← sIntegralUnits_empty, comap_unitEmbedding_sIntegralUnits, Set.mem_unit_empty_iff] at hx'
  obtain ⟨u, hu⟩ := hx'
  have hux : Units.map (algebraMap (𝓞 K) K) u = x := Units.ext hu
  exact ⟨u, mem_levelUnits.2 (hux ▸ hx), hux⟩

/-- **The units at an open level have finite index.** If `U` is an open subgroup of the finite
ideles, then `Γ_U = 𝓞_Kˣ ∩ U` has finite index in `𝓞_Kˣ`. -/
theorem finiteIndex_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) : (levelUnits U).FiniteIndex := by
  set f := (unitEmbedding (𝓞 K) K).comp (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))
  -- the units of `𝓞 K` land in `Ôˣ`, in which the open subgroup `U` has finite index
  have hf : f.range ≤ integralUnits (𝓞 K) K := by
    rintro _ ⟨u, rfl⟩
    exact unitEmbedding_map_algebraMap_mem_integralUnits u
  have hUf : U.relIndex f.range ≠ 0 :=
    Subgroup.relIndex_ne_zero_trans
      (Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact hU (isCompact_integralUnits (𝓞 K) K))
      (Subgroup.relIndex_eq_one.2 hf ▸ one_ne_zero)
  exact ⟨(Subgroup.index_comap U f).trans_ne hUf⟩

/-- **Units at an open level form a full logarithmic lattice.** If `U` is an open subgroup of the
finite ideles, then the weighted logarithms of the units at level `U` form a full lattice in the
hyperplane of vectors on the infinite places with coordinate sum zero. -/
theorem isZLattice_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    IsZLattice ℝ (unitLogLattice (levelUnits U)) :=
  have := finiteIndex_levelUnits hU
  inferInstance

/-- **Units at an open level form a lattice of rank `r₁ + r₂ − 1`.** If `U` is an open subgroup of
the finite ideles, then the logarithmic lattice of the units at level `U` has rank
`NumberField.Units.rank K = r₁ + r₂ − 1`. -/
theorem finrank_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    finrank ℤ (unitLogLattice (levelUnits U)) = Units.rank K :=
  have := finiteIndex_levelUnits hU
  finrank_unitLogLattice _

end TauCeti
