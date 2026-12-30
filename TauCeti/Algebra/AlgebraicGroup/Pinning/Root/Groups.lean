/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange

/-!
# The pinning given by a system of root groups

Let `G = Spec H` be a smooth reductive group over a ring `R` with connected spectrum, let `T` be a
split maximal torus of `G` with a system of root groups `x_i : 𝔾ₐ → G` for a root datum `P`
(`TauCeti.SplitMaximalTorus.RootGroups`), and let `B` be a Borel subgroup of `G` that contains `T`.
The simple roots of `(T, B)` are roots of `P`, and the differential of `x_i` trivializes the root
space of `α_i`. So the root groups of the simple roots normalize a pinning of `G` with torus `T` and
Borel subgroup `B`, whose root vectors are the images `X_i = dx_i(1)` of the unit tangent vector.

This works over any connected base, for instance over `ℤ`, and it commutes with base change to every
ring with connected spectrum: the base change of the pinning given by the root groups is the pinning
given by the base-changed root groups. For a field of characteristic zero, where all root spaces are
known to be lines, `TauCeti.SplitMaximalTorus.pinningOfRootVector` constructs pinnings from root
vectors alone.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.pinning`: the pinning given by a system of root groups and a
  Borel subgroup containing the torus.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.exists_root_eq_of_isSimpleRoot`: every simple root is a root
  of `P`.
* `TauCeti.SplitMaximalTorus.RootGroups.pinning_rootVector`: the root vectors of the pinning.
* `TauCeti.SplitMaximalTorus.RootGroups.baseChange_pinning`: the pinning commutes with base change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Définition 1.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

section Roots

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

include D in
/-- If `T` has a system of root groups for the root datum `P`, then every positive root for a closed
subgroup is a root of `P`. -/
theorem exists_root_eq_of_isPositiveRoot {B : HopfIdeal R H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsPositiveRoot B α) : ∃ i, P.root i = α := by
  obtain ⟨i, hi⟩ :=
    D.nontrivialAdjointWeights_subset_range_root ((T.isPositiveRoot_iff B α).mp hα).1
  exact ⟨i, Multiplicative.ofAdd.injective hi⟩

include D in
/-- If `T` has a system of root groups for the root datum `P`, then every simple root for a closed
subgroup is a root of `P`. -/
theorem exists_root_eq_of_isSimpleRoot {B : HopfIdeal R H} {α : ULift.{u} (Fin r) →₀ ℤ}
    (hα : T.IsSimpleRoot B α) : ∃ i, P.root i = α :=
  D.exists_root_eq_of_isPositiveRoot hα.isPositiveRoot

end Roots

variable [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)]
  (hG : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
  {B : HopfIdeal R H} (hB : B.IsBorelOver R H) (hBT : B ≤ T.definingIdeal)

/-- **The pinning given by a system of root groups.** Let `T` be a split maximal torus of a smooth
reductive group over a base with connected spectrum, with root groups `x_i`, and let `B` be a Borel
subgroup containing `T`. The pinning has torus `T` and Borel subgroup `B`, and the root space of a
simple root `α_i` is trivialized by the differential of `x_i`. -/
noncomputable def pinning : Pinning R H r where
  reductive := hG
  torus := T
  borel := B
  isBorel := hB
  borel_le_torus := hBT
  rootSpaceEquiv α :=
    have h := D.exists_root_eq_of_isSimpleRoot α.property
    D.rootSpaceEquiv h.choose ≪≫ₗ LinearEquiv.ofEq _ _
      (congrArg (fun β ↦ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd β))
        h.choose_spec)

/-- The torus of the pinning given by a system of root groups. -/
@[simp]
theorem pinning_torus : (D.pinning hG hB hBT).torus = T :=
  (rfl)

/-- The Borel subgroup of the pinning given by a system of root groups. -/
@[simp]
theorem pinning_borel : (D.pinning hG hB hBT).borel = B :=
  (rfl)

/-- The trivialization of the root space of a simple root `α_i` is the differential of `x_i`. The
attribute is `simp↓` so that `simp` applies it before it rewrites the torus of the pinning in the
type of the left side. -/
@[simp↓]
theorem coe_pinning_rootSpaceEquiv_apply (i : ι)
    (hi : (D.pinning hG hB hBT).torus.IsSimpleRoot (D.pinning hG hB hBT).borel (P.root i))
    (c : R) :
    ((D.pinning hG hB hBT).rootSpaceEquiv ⟨P.root i, hi⟩ c :
        Module.Dual R (Bialgebra.CotangentSpace R H)) = D.rootSpaceEquiv i c := by
  have h := D.exists_root_eq_of_isSimpleRoot hi
  have hchoose : h.choose = i := P.root.injective h.choose_spec
  -- By definition the left side is the trivialization by the root group of index `h.choose`, read
  -- in the root space of `P.root i`.
  calc _ = (D.rootSpaceEquiv h.choose c : Module.Dual R (Bialgebra.CotangentSpace R H)) :=
        LinearEquiv.coe_ofEq_apply (congrArg (fun β ↦ Derivation.adjointWeightSpace
          T.coordinateMap.hom (.ofAdd β)) h.choose_spec) _
    _ = _ := by rw [hchoose]

/-- **The root vectors of the pinning given by a system of root groups**: at a simple root `α_i` the
root vector is the image of the unit tangent vector of `𝔾ₐ` under the differential of `x_i`. -/
@[simp↓]
theorem pinning_rootVector (i : ι)
    (hi : (D.pinning hG hB hBT).torus.IsSimpleRoot (D.pinning hG hB hBT).borel (P.root i)) :
    (D.pinning hG hB hBT).rootVector ⟨P.root i, hi⟩ = D.rootSpaceEquiv i 1 := by
  rw [Pinning.rootVector_def, coe_pinning_rootSpaceEquiv_apply]

/-- **The pinning given by root groups commutes with base change** along any map `R → S` to a ring
with connected spectrum: the base change of the pinning given by the `x_i` is the pinning given by
the base changes of the `x_i`. -/
theorem baseChange_pinning (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] :
    (D.pinning hG hB hBT).baseChange S =
      (D.baseChange S).pinning (hG.baseChange S) (hB.baseChange S)
        (by
          rw [definingIdeal_baseChange]
          exact CommHopfAlgCat.baseChangeHopfIdeal_mono hBT) := by
  refine Pinning.ext_rootVector ?_ ?_ fun α hα hα' ↦ ?_
  · rw [Pinning.baseChange_torus, pinning_torus, pinning_torus]
  · rw [Pinning.baseChange_borel, pinning_borel, pinning_borel]
  · obtain ⟨i, rfl⟩ := (D.baseChange S).exists_root_eq_of_isSimpleRoot hα'
    rw [Pinning.baseChange_rootVector, pinning_rootVector, pinning_rootVector,
      coe_baseChange_rootSpaceEquiv_apply]

end TauCeti.SplitMaximalTorus.RootGroups
