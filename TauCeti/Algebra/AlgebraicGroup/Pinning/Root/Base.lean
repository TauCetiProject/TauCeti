/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Borel

/-!
# The pinning of a system of root groups and a base

Let `G` be a reductive group over a commutative ring `R` with connected spectrum, for instance over
`ℤ`. Let `T` be a split maximal torus of `G` with a system of root groups `x_i : 𝔾ₐ → G` for a root
datum `P`, and let `b` be a base of `P`. These data determine a pinning of `G`: its torus is `T`,
its Borel subgroup is the closed subgroup `TauCeti.SplitMaximalTorus.borelOfBase` of `b`, its simple
roots are the members of `b`, and its root vectors are the `X_i` for the members of `b`. In contrast
to `TauCeti.SplitMaximalTorus.RootGroups.pinning`, no Borel subgroup has to be supplied.

The pinning commutes with base change to every ring with connected spectrum, so a pinning over `ℤ`
gives the pinnings of all fibres, in every characteristic.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.pinningOfBase`: the pinning of a system of root groups and a
  base.
* `TauCeti.SplitMaximalTorus.RootGroups.pinningOfBaseSimpleRootEquiv`: the members of the base as
  the simple roots of this pinning.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isPositiveRoot_borelOfBase_iff` and
  `TauCeti.SplitMaximalTorus.RootGroups.isSimpleRoot_borelOfBase_iff`: the positive and the simple
  roots relative to the closed subgroup of a base, over a nonzero ring.
* `TauCeti.SplitMaximalTorus.RootGroups.pinningOfBase_rootVector`: the root vectors of the pinning.
* `TauCeti.SplitMaximalTorus.RootGroups.baseChange_pinningOfBase`: the pinning commutes with base
  change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Définition 1.1.
* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
  {ι : Type v} {Y : Type w} [AddCommGroup Y] [Finite ι]
  {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (b : P.Base)

section Roots

variable [Nontrivial R] [Module.Projective R (Bialgebra.CotangentSpace R H)]

include D

/-- **The positive roots relative to the closed subgroup `T.borelOfBase b`** are the positive roots
of the base `b`, over a nonzero ring. -/
theorem isPositiveRoot_borelOfBase_iff (i : ι) :
    T.IsPositiveRoot (T.borelOfBase b) (P.root i) ↔ b.IsPos i :=
  (D.isPositiveRoot_root_iff _ i).trans (D.rootVector_mem_lieSubalgebra_borelOfBase_iff b i)

/-- **The simple roots relative to the closed subgroup `T.borelOfBase b`** are the members of the
base `b`, over a nonzero ring. -/
theorem isSimpleRoot_borelOfBase_iff (i : ι) :
    T.IsSimpleRoot (T.borelOfBase b) (P.root i) ↔ i ∈ b.support :=
  D.isSimpleRoot_root_iff (D.rootVector_mem_lieSubalgebra_borelOfBase_iff b) i

end Roots

variable [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)]
  (hG : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))

/-- **The pinning of a system of root groups and a base.** Let `T` be a split maximal torus of a
reductive group over a base with connected spectrum, with root groups `x_i` for the root datum `P`,
and let `b` be a base of `P`. The pinning has torus `T` and Borel subgroup `T.borelOfBase b`, and
the root space of a simple root `α_i` is trivialized by the differential of `x_i`. -/
noncomputable def pinningOfBase : Pinning R H r :=
  D.pinning hG (D.isBorelOver_borelOfBase b hG) (T.borelOfBase_le_definingIdeal b)

/-- The pinning of a base is the pinning given by the root groups and the Borel subgroup of the
base. -/
theorem pinningOfBase_def : D.pinningOfBase b hG =
    D.pinning hG (D.isBorelOver_borelOfBase b hG) (T.borelOfBase_le_definingIdeal b) :=
  (rfl)

/-- The torus of the pinning is the given one. -/
@[simp]
theorem pinningOfBase_torus : (D.pinningOfBase b hG).torus = T :=
  D.pinning_torus hG (D.isBorelOver_borelOfBase b hG) (T.borelOfBase_le_definingIdeal b)

/-- The Borel subgroup of the pinning is that of the base. -/
@[simp]
theorem pinningOfBase_borel : (D.pinningOfBase b hG).borel = T.borelOfBase b :=
  D.pinning_borel hG (D.isBorelOver_borelOfBase b hG) (T.borelOfBase_le_definingIdeal b)

/-- The members of the base `b` as the simple roots of the pinning. -/
noncomputable def pinningOfBaseSimpleRootEquiv : b.support ≃ {α //
    (D.pinningOfBase b hG).torus.IsSimpleRoot (D.pinningOfBase b hG).borel α} :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  D.pinningSimpleRootEquiv hG (D.isBorelOver_borelOfBase b hG) (T.borelOfBase_le_definingIdeal b)
    (D.rootVector_mem_lieSubalgebra_borelOfBase_iff b)

/-- The simple root of the pinning for a member of the base is the root itself. -/
@[simp]
theorem coe_pinningOfBaseSimpleRootEquiv_apply (i : b.support) :
    (D.pinningOfBaseSimpleRootEquiv b hG i : ULift.{u} (Fin r) →₀ ℤ) = P.root i :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  D.coe_pinningSimpleRootEquiv_apply hG (D.isBorelOver_borelOfBase b hG)
    (T.borelOfBase_le_definingIdeal b) (D.rootVector_mem_lieSubalgebra_borelOfBase_iff b) i

/-- The root of the member of the base which gives a simple root of the pinning is that simple
root. -/
@[simp]
theorem root_pinningOfBaseSimpleRootEquiv_symm (α : {α //
    (D.pinningOfBase b hG).torus.IsSimpleRoot (D.pinningOfBase b hG).borel α}) :
    P.root ((D.pinningOfBaseSimpleRootEquiv b hG).symm α) = α := by
  rw [← D.coe_pinningOfBaseSimpleRootEquiv_apply b hG, Equiv.apply_symm_apply]

/-- **The root vectors of the pinning are those of the root groups of the members of the base.** -/
@[simp↓]
theorem pinningOfBase_rootVector (i : b.support) :
    (D.pinningOfBase b hG).rootVector (D.pinningOfBaseSimpleRootEquiv b hG i) =
      Derivation.cotangentLinearEquiv.symm (D.rootVector i) :=
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  D.pinning_rootVector hG (D.isBorelOver_borelOfBase b hG) (T.borelOfBase_le_definingIdeal b)
    (D.rootVector_mem_lieSubalgebra_borelOfBase_iff b) i

/-- **The pinning of a base commutes with base change** along any map `R → S` to a ring with
connected spectrum: the base change of the pinning is the pinning of the base-changed root groups
for the same base. -/
theorem baseChange_pinningOfBase (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] :
    (D.pinningOfBase b hG).baseChange S = (D.baseChange S).pinningOfBase b (hG.baseChange S) := by
  rw [pinningOfBase_def, baseChange_pinning, pinningOfBase_def]
  congr 1
  exact T.baseChangeHopfIdeal_borelOfBase b S

end TauCeti.SplitMaximalTorus.RootGroups
