/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.DualGroup
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.ReductiveGroup

/-!
# Inertia acts trivially on the dual group at almost all places

Let `G` be a connected reductive group over a number field `K`. For a finite place `v` of `K`, the
absolute Galois group of the completion `K_v` acts on the based root datum of `G_{K_v}` and on the
dual group. At all but finitely many places `G_{K_v}` splits over an unramified extension of
`K_v`, so the inertia subgroup at `v` acts trivially on both. No Borel subgroup over `K` is needed.

The statements hold for every choice of absolute root data of `G_{K_v}`: the exceptional set of
places depends on `G` only.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.eventually_inertiaSubgroup_le_ker_galoisAction`: at almost all
  places inertia acts trivially on the based root datum.
* `FiniteTypeCommHopfAlgCat.eventually_comap_inertiaSubgroup_le_ker_pinnedAction_coordinate`:
  at almost all places inertia acts trivially on the dual group.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic Forms, Representations, and L-functions*
  (Corvallis 1977), Part 2.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u v

variable {K : Type u} [Field K] [NumberField K] (G : FiniteTypeCommHopfAlgCat.{u, u} K)

/-- **At almost all places inertia acts trivially on the based root datum.** For all but finitely
many finite places `v` of `K`, the inertia subgroup of `K_v` acts trivially on the based root datum
of every absolute root data of `G_{K_v}`. -/
theorem eventually_inertiaSubgroup_le_ker_galoisAction :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
        (D : AbsoluteRootData (baseChange (K := v.adicCompletion K) G) ι X Y),
        inertiaSubgroup (v.adicCompletion K) ≤ D.galoisAction.ker := by
  filter_upwards [G.eventually_splitsOverUnramified_adicCompletion] with v hv
  exact fun D ↦ D.inertiaSubgroup_le_ker_galoisAction hv

/-- **At almost all places inertia acts trivially on the dual group.** For all but finitely many
finite places `v` of `K`, the following holds. Let `H` with the pinning `p` be a pinned reductive
group over `R`, for example the dual group over `ℂ`. If `W → Γ_{K_v}` is a homomorphism, for example
from the Weil group of `K_v`, and `W` acts on `H` through it and through the based root datum of
`G_{K_v}`, then the elements of `W` which map to the inertia subgroup act trivially on `H`. -/
theorem eventually_comap_inertiaSubgroup_le_ker_pinnedAction_coordinate :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ {R : Type v} [CommRing R] [IsDomain R] [CharZero R] {H : _root_.CommHopfAlgCat.{v} R}
        [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {p : Pinning R H r}
        {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
        (D : AbsoluteRootData (baseChange (K := v.adicCompletion K) G) ι X Y)
        {W : Type*} [Group W] {f : W →* Field.absoluteGaloisGroup (v.adicCompletion K)}
        {N : p.torus.RootModel p.borel D.base.flip}
        (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f)),
        (inertiaSubgroup (v.adicCompletion K)).comap f ≤ L.coordinate.ker := by
  filter_upwards [G.eventually_splitsOverUnramified_adicCompletion] with v hv
  exact fun D _ _ _ _ L ↦ D.comap_inertiaSubgroup_le_ker_pinnedAction_coordinate L hv

end TauCeti.FiniteTypeCommHopfAlgCat
