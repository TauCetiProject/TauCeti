/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# The pinning of a system of root groups

Let `T` be a split maximal torus of an affine group `G` over a commutative ring `R` with connected
spectrum, let `x_i : 𝔾ₐ → G` be a system of root groups for `T` and a root datum `P`, and let `B` be
a closed subgroup of `G`. The root vector `X_i` (`TauCeti.SplitMaximalTorus.RootGroups.rootVector`)
generates the root space of the root `α_i`.

The simple roots of `T` relative to `B` are roots of `P`. So suppose that `G` is smooth and
reductive and that `B` is a Borel subgroup containing `T`. Then `T`, `B` and the root vectors of the
simple roots form a pinning of `G`. This works over any connected base, for instance over `ℤ`, and
it commutes with base change to every ring with connected spectrum: the base change of the pinning
given by the root groups is the pinning given by the base-changed root groups. For a field of
characteristic zero, where all root spaces are known to be lines,
`TauCeti.SplitMaximalTorus.pinningOfRootVector` constructs pinnings from root vectors alone.

This file also reads off the positive and the simple roots of `T` relative to `B` from the root
vectors. The positive roots are the `α_i` with `X_i ∈ Lie B`. If these are the positive roots of a
base `b` of `P`, then the simple roots are the members of `b`, and the root vectors of the pinning
are the `X_i` for the members of `b`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.simpleRootEquiv`: the members of the base `b` as the simple
  roots of `T` relative to `B`.
* `TauCeti.SplitMaximalTorus.RootGroups.pinning`: the pinning given by a system of root groups and a
  Borel subgroup containing the torus.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.isPositiveRoot_iff_exists_root`: the positive roots.
* `TauCeti.SplitMaximalTorus.RootGroups.isSimpleRoot_iff_exists_root`: the simple roots.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_root_eq_of_isSimpleRoot`: every simple root is a root
  of `P`.
* `TauCeti.SplitMaximalTorus.RootGroups.coe_pinning_rootSpaceEquiv_apply`: the trivializations of
  the simple root spaces in the pinning are the differentials of the root groups.
* `TauCeti.SplitMaximalTorus.RootGroups.pinning_rootVector`: the root vectors of the pinning are
  those of the system of root groups.
* `TauCeti.SplitMaximalTorus.RootGroups.baseChange_pinning`: the pinning commutes with base change.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_unit_baseChange_rootVector`: the root vectors of any
  pinning with the torus `T` are unit multiples of the `X_i`, compatibly with base change.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Définition 1.1.
* B. Conrad, *Reductive Group Schemes* (2014), §5.1 and Definition 6.1.1.
* J. S. Milne, *Algebraic Groups* (2017), §21.1 (positive and simple roots).
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-! ### Positive and simple roots -/

section Positive

variable [Module.Projective R (Bialgebra.CotangentSpace R H)] (D : T.RootGroups P)
  (B : HopfIdeal R H)

/-- The root `α_i` is positive relative to `B` exactly when `X_i ∈ Lie B`. Over the zero ring no
character is a positive root. -/
theorem isPositiveRoot_root_iff [Nontrivial R] (i : ι) :
    T.IsPositiveRoot B (P.root i) ↔ D.rootVector i ∈ B.lieSubalgebra := by
  rw [isPositiveRoot_iff, D.forall_mem_lieSubalgebra_iff, and_iff_right_iff_imp,
    D.nontrivialAdjointWeights_eq_range_root]
  exact fun _ ↦ ⟨i, rfl⟩

include D in
/-- Every positive root relative to `B` is a root of `P`. -/
theorem exists_root_eq_of_isPositiveRoot {B} {α : ULift.{u} (Fin r) →₀ ℤ}
    (h : T.IsPositiveRoot B α) : ∃ i, P.root i = α := by
  obtain ⟨i, hi⟩ := D.nontrivialAdjointWeights_subset_range_root ((T.isPositiveRoot_iff B α).mp h).1
  exact ⟨i, Multiplicative.ofAdd.injective hi⟩

include D in
/-- Every simple root relative to `B` is a root of `P`. -/
theorem exists_root_eq_of_isSimpleRoot {B} {α : ULift.{u} (Fin r) →₀ ℤ}
    (h : T.IsSimpleRoot B α) : ∃ i, P.root i = α :=
  D.exists_root_eq_of_isPositiveRoot h.isPositiveRoot

/-- **The positive roots relative to `B`** are the roots `α_i` of `P` with `X_i ∈ Lie B`. -/
theorem isPositiveRoot_iff_exists_root [Nontrivial R] (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsPositiveRoot B α ↔ ∃ i, P.root i = α ∧ D.rootVector i ∈ B.lieSubalgebra := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := D.exists_root_eq_of_isPositiveRoot h
    exact ⟨i, rfl, (D.isPositiveRoot_root_iff B i).mp h⟩
  · rintro ⟨i, rfl, hi⟩
    exact (D.isPositiveRoot_root_iff B i).mpr hi

variable {B} {b : P.Base} (hB : ∀ i, D.rootVector i ∈ B.lieSubalgebra ↔ b.IsPos i)

include hB

/-- If the roots `α_i` with `X_i ∈ Lie B` are the positive roots of the base `b`, then `α_i` is
simple relative to `B` exactly when it belongs to `b`. -/
theorem isSimpleRoot_root_iff (i : ι) : T.IsSimpleRoot B (P.root i) ↔ i ∈ b.support := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · -- Over the zero ring every root would be positive, also the negative of `α_i`.
    have := Module.subsingleton R (Derivation R H (Bialgebra.CounitAlgebra R H R))
    have hpos (j : ι) : b.IsPos j := (hB j).mp <| by
      rw [Subsingleton.elim (D.rootVector j) 0]
      exact B.lieSubalgebra.zero_mem
    exact (not_isPos_of_root_eq_neg (hpos i) (P.root_reflectionPerm_self i) (hpos _)).elim
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  rw [isSimpleRoot_iff, mem_support_iff_isPos_and_forall_ne_add, D.isPositiveRoot_root_iff, hB]
  refine and_congr_right fun _ ↦ ⟨fun h j k hj hk ↦ h _ _ ?_ ?_, fun h β γ hβ hγ ↦ ?_⟩
  · exact (D.isPositiveRoot_root_iff B j).mpr ((hB j).mpr hj)
  · exact (D.isPositiveRoot_root_iff B k).mpr ((hB k).mpr hk)
  · obtain ⟨j, rfl, hj⟩ := (D.isPositiveRoot_iff_exists_root B β).mp hβ
    obtain ⟨k, rfl, hk⟩ := (D.isPositiveRoot_iff_exists_root B γ).mp hγ
    exact h j k ((hB j).mp hj) ((hB k).mp hk)

/-- **The simple roots relative to `B` are the members of the base `b`**, if the roots `α_i` with
`X_i ∈ Lie B` are the positive roots of `b`. -/
theorem isSimpleRoot_iff_exists_root (α : ULift.{u} (Fin r) →₀ ℤ) :
    T.IsSimpleRoot B α ↔ ∃ i ∈ b.support, P.root i = α := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := D.exists_root_eq_of_isSimpleRoot h
    exact ⟨i, (D.isSimpleRoot_root_iff hB i).mp h, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (D.isSimpleRoot_root_iff hB i).mpr hi

/-- The members of the base `b` as the simple roots relative to `B`. -/
noncomputable def simpleRootEquiv : b.support ≃ {α // T.IsSimpleRoot B α} :=
  Equiv.ofBijective (fun i ↦ ⟨P.root i, (D.isSimpleRoot_root_iff hB i).mpr i.property⟩)
    ⟨fun _ _ h ↦ Subtype.ext (P.root.injective (congrArg Subtype.val h)), fun α ↦
      let ⟨i, hi, h⟩ := (D.isSimpleRoot_iff_exists_root hB α.val).mp α.property
      ⟨⟨i, hi⟩, Subtype.ext h⟩⟩

/-- The simple root of a member of the base is the root itself. -/
@[simp]
theorem coe_simpleRootEquiv_apply (i : b.support) :
    (D.simpleRootEquiv hB i : ULift.{u} (Fin r) →₀ ℤ) = P.root i :=
  (rfl)

/-- The root of the member of the base which gives a simple root is that simple root. -/
@[simp]
theorem root_simpleRootEquiv_symm (α : {α // T.IsSimpleRoot B α}) :
    P.root ((D.simpleRootEquiv hB).symm α) = α := by
  rw [← D.coe_simpleRootEquiv_apply hB, Equiv.apply_symm_apply]

end Positive

/-! ### The pinning -/

section Pinning

variable [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)]
  (D : T.RootGroups P) {B : HopfIdeal R H}
  (hG : reductiveCommHopfAlgPropertyOver R (FiniteTypeCommHopfAlgCat.of R H))
  (hBorel : B.IsBorelOver R H) (hT : B ≤ T.definingIdeal)

/-- **The pinning given by a system of root groups.** Let `T` be a split maximal torus of a smooth
reductive group over a base with connected spectrum, with root groups `x_i`, and let `B` be a Borel
subgroup containing `T`. The pinning has torus `T` and Borel subgroup `B`, and the root space of a
simple root `α_i` is trivialized by the differential of `x_i`. -/
noncomputable def pinning : Pinning R H r where
  reductive := hG
  torus := T
  borel := B
  isBorel := hBorel
  borel_le_torus := hT
  rootSpaceEquiv α :=
    have h := D.exists_root_eq_of_isSimpleRoot α.property
    D.rootSpaceEquiv h.choose ≪≫ₗ LinearEquiv.ofEq _ _
      (congrArg (fun β ↦ Derivation.adjointWeightSpace T.coordinateMap.hom (.ofAdd β))
        h.choose_spec)

/-- The torus of the pinning is the given one. -/
@[simp]
theorem pinning_torus : (D.pinning hG hBorel hT).torus = T :=
  (rfl)

/-- The Borel subgroup of the pinning is the given one. -/
@[simp]
theorem pinning_borel : (D.pinning hG hBorel hT).borel = B :=
  (rfl)

/-- The trivialization of the root space of a simple root `α_i` is the differential of `x_i`. The
attribute is `simp↓` so that `simp` applies it before it rewrites the torus of the pinning in the
type of the left side. -/
@[simp↓]
theorem coe_pinning_rootSpaceEquiv_apply (i : ι)
    (hi : (D.pinning hG hBorel hT).torus.IsSimpleRoot (D.pinning hG hBorel hT).borel (P.root i))
    (c : R) :
    ((D.pinning hG hBorel hT).rootSpaceEquiv ⟨P.root i, hi⟩ c :
        Module.Dual R (Bialgebra.CotangentSpace R H)) = D.rootSpaceEquiv i c := by
  have h := D.exists_root_eq_of_isSimpleRoot hi
  have hchoose : h.choose = i := P.root.injective h.choose_spec
  -- By definition the left side is the trivialization by the root group of index `h.choose`, read
  -- in the root space of `P.root i`.
  calc _ = (D.rootSpaceEquiv h.choose c : Module.Dual R (Bialgebra.CotangentSpace R H)) :=
        LinearEquiv.coe_ofEq_apply (congrArg (fun β ↦ Derivation.adjointWeightSpace
          T.coordinateMap.hom (.ofAdd β)) h.choose_spec) _
    _ = _ := by rw [hchoose]

/-- **The pinning given by root groups commutes with base change** along any map `R → S` to a ring
with connected spectrum: the base change of the pinning given by the `x_i` is the pinning given by
the base changes of the `x_i`. -/
theorem baseChange_pinning (S : Type u) [CommRing S] [Algebra R S]
    [ConnectedSpace (PrimeSpectrum S)] :
    (D.pinning hG hBorel hT).baseChange S =
      (D.baseChange S).pinning (hG.baseChange S) (hBorel.baseChange S)
        (by
          rw [definingIdeal_baseChange]
          exact CommHopfAlgCat.baseChangeHopfIdeal_mono hT) := by
  refine Pinning.ext_rootVector ?_ ?_ fun α hα hα' ↦ ?_
  · rw [Pinning.baseChange_torus, pinning_torus, pinning_torus]
  · rw [Pinning.baseChange_borel, pinning_borel, pinning_borel]
  · obtain ⟨i, rfl⟩ := (D.baseChange S).exists_root_eq_of_isSimpleRoot hα'
    rw [Pinning.baseChange_rootVector, Pinning.rootVector_def, Pinning.rootVector_def,
      coe_pinning_rootSpaceEquiv_apply, coe_pinning_rootSpaceEquiv_apply,
      coe_baseChange_rootSpaceEquiv_apply]

/-! ### The simple roots of the pinning as the members of a base -/

variable {b : P.Base} (hB : ∀ i, D.rootVector i ∈ B.lieSubalgebra ↔ b.IsPos i)

/-- The members of the base `b` as the simple roots of the pinning, if the roots `α_i` with
`X_i ∈ Lie B` are the positive roots of `b`. This is `simpleRootEquiv`, with the torus and the Borel
subgroup those of the pinning. -/
noncomputable def pinningSimpleRootEquiv :
    b.support ≃ {α // (D.pinning hG hBorel hT).torus.IsSimpleRoot
      (D.pinning hG hBorel hT).borel α} :=
  D.simpleRootEquiv hB

/-- The simple root of the pinning for a member of the base is the root itself. -/
@[simp]
theorem coe_pinningSimpleRootEquiv_apply (i : b.support) :
    (D.pinningSimpleRootEquiv hG hBorel hT hB i : ULift.{u} (Fin r) →₀ ℤ) = P.root i :=
  (rfl)

/-- The root of the member of the base which gives a simple root of the pinning is that simple
root. -/
@[simp]
theorem root_pinningSimpleRootEquiv_symm
    (α : {α // (D.pinning hG hBorel hT).torus.IsSimpleRoot
      (D.pinning hG hBorel hT).borel α}) :
    P.root ((D.pinningSimpleRootEquiv hG hBorel hT hB).symm α) = α :=
  D.root_simpleRootEquiv_symm hB α

/-- **The root vectors of the pinning are those of the root groups.** -/
@[simp↓]
theorem pinning_rootVector (i : b.support) :
    (D.pinning hG hBorel hT).rootVector (D.pinningSimpleRootEquiv hG hBorel hT hB i) =
      Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
  rw [Pinning.rootVector_def]
  refine (D.coe_pinning_rootSpaceEquiv_apply hG hBorel hT i
    (D.pinningSimpleRootEquiv hG hBorel hT hB i).property 1).trans ?_
  rw [coe_rootSpaceEquiv_apply, one_smul]

end Pinning

/-- **The root vectors of a pinning are unit multiples of those of the root groups.** Let `p` be a
pinning whose torus has a system of root groups `x_i`, and let `α_i` be a simple root of `p`. Then
there is a unit `c` of `R` such that the root vector of `p` at `α_i` is `c X_i`, also after every
base change to a ring with connected spectrum. -/
theorem exists_unit_baseChange_rootVector [Algebra.Smooth R H] [ConnectedSpace (PrimeSpectrum R)]
    {p : Pinning R H r} (D : p.torus.RootGroups P) {i : ι}
    (hi : p.torus.IsSimpleRoot p.borel (P.root i)) :
    ∃ c : Rˣ, ∀ (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]
      (h : (p.baseChange S).torus.IsSimpleRoot (p.baseChange S).borel (P.root i)),
      (p.baseChange S).rootVector ⟨P.root i, h⟩ = algebraMap R S c •
        Derivation.cotangentLinearEquiv.symm ((D.baseChange S).rootVector i) := by
  let a := (p.rootSpaceEquiv ⟨P.root i, hi⟩).trans (D.rootSpaceEquiv i).symm
  refine ⟨a.isUnit_apply_one.unit, fun S _ _ _ h ↦ ?_⟩
  have ha : p.rootVector ⟨P.root i, hi⟩ =
      a 1 • Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
    rw [← D.coe_rootSpaceEquiv_apply, Pinning.rootVector_def, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  have hX := D.coe_baseChange_rootSpaceEquiv_apply S i 1
  rw [coe_rootSpaceEquiv_apply, one_smul, coe_rootSpaceEquiv_apply, one_smul] at hX
  rw [Pinning.baseChange_rootVector, ha, hX, TensorProduct.tmul_smul, ← algebraMap_smul S, map_smul,
    IsUnit.unit_spec]

end TauCeti.SplitMaximalTorus.RootGroups
