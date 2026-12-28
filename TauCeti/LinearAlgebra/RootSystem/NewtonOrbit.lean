/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Rational
public import TauCeti.LinearAlgebra.RootSystem.DualAction.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Dominance
public import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.RootSystem.RootSpan

/-!
# Newton orbits and rational dominance

Let `P` be an integral root datum with cocharacter lattice `N`, on which a group `Γ` acts by
`μ : Γ →* P.Aut`. The case of interest is the absolute Galois group of a `p`-adic field acting on
the root datum of a reductive group `G`. A **Newton orbit** (`RootPairing.NewtonOrbit`) is a Weyl
orbit in `ℚ ⊗ N` which is fixed by `Γ`. The Newton map of `G` takes its values in this set: a
homomorphism from the slope protorus to `G` over an algebraic closure is, up to conjugacy, a
rational cocharacter of a maximal torus up to the Weyl group. That identification is not made here;
this file concerns the combinatorial set and its order.

The Newton orbits are preordered by **dominance**, defined without a choice of base as the dominance
order on Weyl orbits (`RootPairing.weylOrbitLE`): the convex hull of `ν` is contained in that of
`ν'`. When the root datum is finite, this is a partial order. When it is also reduced, every Newton
orbit has, for each base `b` of `P`, a unique dominant representative, and `ν ≤ ν'` exactly when
the dominant representative of `ν'` minus that of `ν` is a nonnegative rational combination of the
simple coroots.

The action `μ` need not preserve a base. When it does and the root datum is finite and reduced, as
for a quasi-split group and a rational Borel subgroup, the Newton orbits are exactly the dominant
rational cocharacters fixed by `Γ`. In general the Galois action of `G` differs from that of its
quasi-split inner form by the Weyl group, and the Newton orbits of the two groups are the same: an
equivalence of root data under which the actions correspond up to the Weyl group induces an order
isomorphism between the Newton orbits, which depends on the equivalence only up to the Weyl group
(`RootPairing.NewtonOrbit.twist`).

Dominance preserves the image of a Newton orbit in `ℚ ⊗ π₁`, where `π₁ = N ⧸ ℤΦ^∨` is the algebraic
fundamental group. In particular it is not the order of rational numbers on the slopes of `𝔾ₘ`:
when there are no roots, dominance is equality.

## Implementation notes

The cocharacters are the weights of the flipped pairing, so the Weyl group and the chamber are those
of `P.flip.baseChange ℚ` and `b.flip.baseChange ℚ`. As in
`TauCeti.LinearAlgebra.RootSystem.HodgeInvariants`, reducedness is the assumption
`[P.flip.IsReduced]`; it follows from that of `P` (`RootPairing.flip_isReduced`).

## Main definitions

* `RootPairing.NewtonOrbit μ`: the Weyl orbits of rational cocharacters fixed by `Γ`, preordered by
  dominance; for a finite root datum this is a partial order.
* `RootPairing.NewtonOrbit.ofCocharacter` and `RootPairing.NewtonOrbit.ofTrivialAction`: the Newton
  orbit of a rational cocharacter which `Γ` carries into its Weyl orbit, and of an arbitrary one
  when `Γ` acts trivially.
* `RootPairing.NewtonOrbit.dominant b ν`: the dominant representative of `ν`, for a finite reduced
  root datum.
* `RootPairing.NewtonOrbit.equivDominantInvariants`: for a finite reduced root datum and an action
  preserving `b`, the bijection between Newton orbits and dominant rational cocharacters fixed
  by `Γ`.
* `RootPairing.NewtonOrbit.fundamentalGroupClass ν`: the image of `ν` in `ℚ ⊗ π₁`.
* `RootPairing.NewtonOrbit.twist`: transport of Newton orbits along an inner twisting.

## Main results

* `RootPairing.NewtonOrbit.le_iff_exists_nonneg`: for a finite reduced root datum, `ν ≤ ν'`
  exactly when the difference of the dominant representatives is a nonnegative rational combination
  of the simple coroots. `RootPairing.NewtonOrbit.le_iff_exists_nonneg_rationalCocharacterEquiv` is
  the same criterion for the values of the dominant representatives at the weights.
* `RootPairing.NewtonOrbit.dominant_mem_invariants`: the dominant representative is fixed by an
  action which preserves the base.
* `RootPairing.NewtonOrbit.fundamentalGroupClass_eq_of_le` and
  `RootPairing.NewtonOrbit.fundamentalGroupClass_mem_invariants`: the image in `ℚ ⊗ π₁` is fixed by
  `Γ`, and comparable orbits have the same image.
* `RootPairing.NewtonOrbit.twist_id`, `RootPairing.NewtonOrbit.twist_comp` and
  `RootPairing.NewtonOrbit.twist_symm`: the transport is functorial.
* `RootPairing.NewtonOrbit.twist_comp_of_mem_weylGroup`: the transport does not depend on the
  representative of the inner twisting.
* `RootPairing.NewtonOrbit.le_iff_eq_of_isEmpty`: for a torus, dominance is equality.

## References

* M. Kisin, K. Madapusi Pera, S. W. Shin, *Honda–Tate theory for Shimura varieties*, Duke Math. J.
  171 (2022), §1.1.1.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, §2.1.
-/

public section

open MulAction Representation TauCeti TensorProduct

namespace RootPairing

variable {ι ι₂ M N M₂ N₂ Γ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]
  [Monoid Γ] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂}

/-! ### Newton orbits -/

/-- **A Newton orbit** for an action `μ` of `Γ` on an integral root datum `P`: a Weyl orbit of
rational cocharacters, that is, of weights of `P.flip.baseChange ℚ`, which is fixed by `Γ`. The
action need not preserve a base, and the individual cocharacters of the orbit need not be fixed. -/
@[ext]
structure NewtonOrbit (μ : Γ →* P.Aut) where
  /-- The underlying Weyl orbit of rational cocharacters. -/
  orbit : orbitRel.Quotient (P.flip.baseChange ℚ).weylGroup (ℚ ⊗[ℤ] N)
  /-- The Weyl orbit is fixed by `Γ`. -/
  smul_orbit (σ : Γ) : (Equiv.baseChangeHom P.flip ℚ (dualGaloisAction μ σ) :
    (P.flip.baseChange ℚ).Aut ⧸ (P.flip.baseChange ℚ).weylGroup) • orbit = orbit

namespace NewtonOrbit

variable {μ : Γ →* P.Aut}

/-- The Newton orbit of a rational cocharacter `x` whose translates under `Γ` lie in its Weyl
orbit. -/
noncomputable def ofCocharacter (x : ℚ ⊗[ℤ] N)
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) : NewtonOrbit μ where
  orbit := Quotient.mk'' x
  smul_orbit σ := by
    rw [orbitRel.Quotient.mk_smul_mk, baseChangeHom_dualGaloisAction_smul]
    exact Quotient.sound' (orbitRel_apply.mpr (hx σ))

/-- The Weyl orbit underlying `NewtonOrbit.ofCocharacter`. -/
@[simp]
theorem orbit_ofCocharacter {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) :
    (ofCocharacter x hx).orbit = Quotient.mk'' x :=
  (rfl)

/-- The trivial action carries every rational cocharacter into its Weyl orbit. -/
theorem dualGaloisRepresentation_one_mem_orbit (x : ℚ ⊗[ℤ] N) (σ : Γ) :
    (P.dualGaloisRepresentation 1).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x := by
  rw [Representation.baseChange_apply, isTrivial_def, LinearMap.baseChange_id, LinearMap.id_apply]
  exact mem_orbit_self x

/-- **When `Γ` acts trivially, as for a split group, every rational cocharacter has a Newton
orbit.** -/
noncomputable def ofTrivialAction (x : ℚ ⊗[ℤ] N) : NewtonOrbit (1 : Γ →* P.Aut) :=
  ofCocharacter x (dualGaloisRepresentation_one_mem_orbit x)

/-- For the trivial action, the Newton orbit of `x` is `NewtonOrbit.ofCocharacter x`. -/
@[simp]
theorem ofTrivialAction_eq_ofCocharacter (x : ℚ ⊗[ℤ] N) :
    (ofTrivialAction x : NewtonOrbit (1 : Γ →* P.Aut)) =
      ofCocharacter x (dualGaloisRepresentation_one_mem_orbit x) :=
  (rfl)

/-- A cocharacter representing a Newton orbit is carried by `Γ` into its Weyl orbit. -/
theorem dualGaloisRepresentation_mem_orbit (ν : NewtonOrbit μ) {x : ℚ ⊗[ℤ] N}
    (hx : ν.orbit = Quotient.mk'' x) (σ : Γ) :
    (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x := by
  have h := ν.smul_orbit σ
  rw [hx, orbitRel.Quotient.mk_smul_mk, baseChangeHom_dualGaloisAction_smul] at h
  exact orbitRel_apply.mp (Quotient.exact' h)

/-- Every Newton orbit is the orbit of a rational cocharacter. -/
theorem exists_ofCocharacter_eq (ν : NewtonOrbit μ) : ∃ x hx, ofCocharacter x hx = ν := by
  obtain ⟨x, hx⟩ := Quotient.mk''_surjective ν.orbit
  exact ⟨x, ν.dualGaloisRepresentation_mem_orbit hx.symm,
    NewtonOrbit.ext ((orbit_ofCocharacter _).trans hx)⟩

/-- Two cocharacters have the same Newton orbit exactly when they lie in one Weyl orbit. -/
@[simp]
theorem ofCocharacter_eq_iff {x y : ℚ ⊗[ℤ] N}
    {hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x}
    {hy : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ y ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup y} :
    ofCocharacter x hx = ofCocharacter y hy ↔
      x ∈ MulAction.orbit (P.flip.baseChange ℚ).weylGroup y := by
  rw [NewtonOrbit.ext_iff, orbit_ofCocharacter, orbit_ofCocharacter, Quotient.eq'']
  exact orbitRel_apply

/-! ### The dominance order -/

/-- **The dominance order on Newton orbits**: `ν ≤ ν'` when the convex hull of the Weyl orbit `ν` is
contained in that of `ν'`. In general this is a preorder, and for a finite root datum it is a
partial order. When the root datum is also reduced, it says, for every base `b` of `P`, that the
difference of the dominant representatives is a nonnegative rational combination of the simple
coroots
(`RootPairing.NewtonOrbit.le_iff_exists_nonneg`). -/
instance : Preorder (NewtonOrbit μ) where
  le ν ν' := (P.flip.baseChange ℚ).weylOrbitLE ν.orbit ν'.orbit
  le_refl _ := weylOrbitLE_refl _
  le_trans _ _ _ := weylOrbitLE_trans

/-- The order on Newton orbits is the dominance order on the underlying Weyl orbits. -/
theorem le_iff_weylOrbitLE {ν ν' : NewtonOrbit μ} :
    ν ≤ ν' ↔ (P.flip.baseChange ℚ).weylOrbitLE ν.orbit ν'.orbit :=
  Iff.rfl

/-- The Newton orbit of `x` lies below that of `y` exactly when `x` lies in the convex hull of the
Weyl orbit of `y`. -/
@[simp]
theorem ofCocharacter_le_iff {x y : ℚ ⊗[ℤ] N}
    {hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x}
    {hy : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ y ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup y} :
    ofCocharacter x hx ≤ ofCocharacter y hy ↔
      x ∈ convexHull ℚ (MulAction.orbit (P.flip.baseChange ℚ).weylGroup y) := by
  rw [le_iff_weylOrbitLE, orbit_ofCocharacter, orbit_ofCocharacter, weylOrbitLE_mk_iff]

/-- **For a torus, dominance is equality.** -/
theorem le_iff_eq_of_isEmpty [IsEmpty ι] {ν ν' : NewtonOrbit μ} : ν ≤ ν' ↔ ν = ν' := by
  rw [le_iff_weylOrbitLE, weylOrbitLE_iff_eq_of_isEmpty, NewtonOrbit.ext_iff]

/-- **For a torus, the dominance order compares rational cocharacters by equality.** For instance
the cocharacters `0` and `1` of `𝔾ₘ` are incomparable. -/
theorem ofCocharacter_le_iff_eq_of_isEmpty [IsEmpty ι] {x y : ℚ ⊗[ℤ] N}
    {hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x}
    {hy : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ y ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup y} :
    ofCocharacter x hx ≤ ofCocharacter y hy ↔ x = y := by
  rw [le_iff_eq_of_isEmpty, ofCocharacter_eq_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ hw.symm.trans ?_, fun h ↦ h ▸ mem_orbit_self _⟩
  exact weylGroup_smul_eq_self_of_mem_corootKer (mem_corootKer.mpr isEmptyElim) w

/-- Dominance of Newton orbits of a root datum with finitely many roots is antisymmetric. -/
protected theorem le_antisymm [Finite ι] {ν ν' : NewtonOrbit μ} (h : ν ≤ ν') (h' : ν' ≤ ν) :
    ν = ν' := by
  cases nonempty_fintype ι
  have := (P.flip.baseChange ℚ).finite_weylGroup_of_isAnisotropic
  exact NewtonOrbit.ext
    (weylOrbitLE_antisymm (le_iff_weylOrbitLE.mp h) (le_iff_weylOrbitLE.mp h'))

/-- Dominance of Newton orbits of a root datum with finitely many roots is a partial order. -/
instance [Finite ι] : PartialOrder (NewtonOrbit μ) where
  le_antisymm _ _ := NewtonOrbit.le_antisymm

/-! ### The dominant representative -/

section Dominant

variable [Finite ι] [P.flip.IsReduced] (b : P.Base)

/-- **The dominant representative** of a Newton orbit, for the chamber of a base `b`: the unique
dominant rational cocharacter in the orbit. -/
noncomputable def dominant (ν : NewtonOrbit μ) : ℚ ⊗[ℤ] N :=
  (P.flip.baseChange ℚ).weylOrbitEquivDominantChamber (b.flip.baseChange ℚ) ν.orbit

/-- The dominant representative is dominant. -/
theorem dominant_mem_dominantChamber (ν : NewtonOrbit μ) :
    ν.dominant b ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) := by
  rw [dominant]
  exact Subtype.property _

/-- The Newton orbit is the Weyl orbit of its dominant representative. -/
@[simp]
theorem mk_dominant (ν : NewtonOrbit μ) : Quotient.mk'' (ν.dominant b) = ν.orbit := by
  rw [dominant, Quotient.mk''_eq_mk, ← weylOrbitEquivDominantChamber_symm_apply,
    Equiv.symm_apply_apply]

/-- The dominant representative of the orbit of `x` is the dominant representative of `x`. -/
@[simp]
theorem dominant_ofCocharacter {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) :
    (ofCocharacter x hx).dominant b =
      (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ) x := by
  rw [dominant, orbit_ofCocharacter, Quotient.mk''_eq_mk, coe_weylOrbitEquivDominantChamber_mk]

/-- The dominant representative of the orbit of a dominant cocharacter is that cocharacter. -/
theorem dominant_ofCocharacter_eq_self {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x)
    (hdom : x ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ)) :
    (ofCocharacter x hx).dominant b = x := by
  rw [dominant_ofCocharacter, dominantRepresentative_eq_self_iff.mpr hdom]

/-- A Newton orbit is determined by its dominant representative. -/
theorem dominant_injective : Function.Injective (dominant b : NewtonOrbit μ → ℚ ⊗[ℤ] N) :=
  fun ν ν' h ↦ NewtonOrbit.ext (by rw [← mk_dominant b ν, h, mk_dominant])

/-- **Dominance of Newton orbits is cone dominance of the dominant representatives**, for every
base `b`, whether or not `Γ` preserves it. -/
theorem le_iff_rootConeLE_dominant {ν ν' : NewtonOrbit μ} :
    ν ≤ ν' ↔ (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (ν.dominant b)
      (ν'.dominant b) := by
  rw [le_iff_weylOrbitLE, weylOrbitLE_iff_rootConeLE (b.flip.baseChange ℚ), dominant, dominant]

/-- **Rational dominance**: `ν ≤ ν'` exactly when the dominant representative of `ν'` minus that
of `ν` is a nonnegative rational combination of the simple coroots. -/
theorem le_iff_exists_nonneg {ν ν' : NewtonOrbit μ} :
    ν ≤ ν' ↔ ∃ c : ι → ℚ, (∀ i ∈ b.support, 0 ≤ c i) ∧
      ν'.dominant b - ν.dominant b = ∑ i ∈ b.support, c i ⊗ₜ[ℤ] P.coroot i := by
  rw [le_iff_rootConeLE_dominant b, rootConeLE_iff_exists_nonneg]
  simp [smul_tmul']

/-- The dominant representative takes nonnegative values at the simple roots. -/
theorem rationalCocharacterEquiv_dominant_root_nonneg (ν : NewtonOrbit μ) {i : ι}
    (hi : i ∈ b.support) : 0 ≤ P.rationalCocharacterEquiv (ν.dominant b) (P.root i) := by
  have h := (mem_dominantChamber _ _ _).mp (ν.dominant_mem_dominantChamber b) i (by simpa using hi)
  simpa [rationalCocharacterEquiv_apply, coroot'] using h

/-- **Rational dominance in terms of the values at the weights**: `ν ≤ ν'` exactly when the
dominant representative of `ν'`, as an additive map from the weights to `ℚ`, is the sum of that of
`ν` and a nonnegative rational combination of the simple coroots. -/
theorem le_iff_exists_nonneg_rationalCocharacterEquiv {ν ν' : NewtonOrbit μ} :
    ν ≤ ν' ↔ ∃ c : ι → ℚ, (∀ i ∈ b.support, 0 ≤ c i) ∧
      ∀ x, P.rationalCocharacterEquiv (ν'.dominant b) x =
        P.rationalCocharacterEquiv (ν.dominant b) x + ∑ i ∈ b.support, P.coroot' i x • c i := by
  rw [le_iff_exists_nonneg b]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← P.rationalCocharacterEquiv.injective.eq_iff, DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp [sub_eq_iff_eq_add', sum_apply, mul_comm]

end Dominant

/-! ### Newton orbits of a based action -/

section Based

variable {Γ : Type*} [Group Γ] {μ : Γ →* P.Aut} [Finite ι] [P.flip.IsReduced] (b : P.Base)
  (hμ : ∀ σ, μ σ ∈ b.basedAut)
include hμ

/-- **The dominant representative of a Newton orbit is fixed by `Γ`**, when `Γ` preserves the
base. -/
theorem dominant_mem_invariants (ν : NewtonOrbit μ) :
    ν.dominant b ∈ ((P.dualGaloisRepresentation μ).baseChange ℚ).invariants := by
  refine (mem_invariants _ _).mpr fun σ ↦ ?_
  have hσ : Equiv.baseChangeHom P.flip ℚ (dualGaloisAction μ σ) ∈
      (b.flip.baseChange ℚ).basedAut :=
    Base.baseChangeHom_mem_basedAut_iff ℚ |>.mpr (dualGaloisAction_preserves_dualBase hμ σ)
  have horbit := ν.dualGaloisRepresentation_mem_orbit (mk_dominant b ν).symm σ
  have hdom := dominantRepresentative_eq_self_iff.mpr (ν.dominant_mem_dominantChamber b)
  rw [← dominantRepresentative_eq_iff (b := b.flip.baseChange ℚ), hdom,
    ← baseChangeHom_dualGaloisAction_smul, dominantRepresentative_smul_of_mem_basedAut _ _ hσ,
    hdom, baseChangeHom_dualGaloisAction_smul] at horbit
  exact horbit

/-- **Newton orbits are the dominant rational cocharacters fixed by `Γ`**, when `Γ` preserves the
base `b`: a Newton orbit corresponds to its dominant representative. This is the description of the
Newton orbits of a quasi-split group. -/
noncomputable def equivDominantInvariants :
    NewtonOrbit μ ≃ {x : ℚ ⊗[ℤ] N //
      x ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) ∧
        x ∈ ((P.dualGaloisRepresentation μ).baseChange ℚ).invariants} where
  toFun ν := ⟨ν.dominant b, ν.dominant_mem_dominantChamber b, ν.dominant_mem_invariants b hμ⟩
  invFun x := ofCocharacter x.val fun σ ↦ by
    rw [(mem_invariants _ _).mp x.property.2 σ]
    exact mem_orbit_self _
  left_inv ν := NewtonOrbit.ext ((orbit_ofCocharacter _).trans (mk_dominant b ν))
  right_inv x := Subtype.ext (dominant_ofCocharacter_eq_self b _ x.property.1)

/-- The bijection sends a Newton orbit to its dominant representative. -/
@[simp]
theorem coe_equivDominantInvariants (ν : NewtonOrbit μ) :
    (equivDominantInvariants b hμ ν : ℚ ⊗[ℤ] N) = ν.dominant b :=
  (rfl)

/-- The inverse bijection sends a dominant cocharacter fixed by `Γ` to its Weyl orbit. -/
@[simp]
theorem orbit_equivDominantInvariants_symm (x) :
    ((equivDominantInvariants b hμ).symm x).orbit = Quotient.mk'' x.val :=
  (rfl)

end Based

/-! ### The projection to the algebraic fundamental group -/

/-- **The image of a Newton orbit in `ℚ ⊗ π₁`**, where `π₁ = N ⧸ ℤΦ^∨` is the algebraic
fundamental group: the common class of the cocharacters of the orbit. It is fixed by `Γ`
(`RootPairing.NewtonOrbit.fundamentalGroupClass_mem_invariants`). -/
noncomputable def fundamentalGroupClass (ν : NewtonOrbit μ) : ℚ ⊗[ℤ] (N ⧸ P.corootSpan ℤ) :=
  MulAction.orbitRelQuotientLift ((P.corootSpan ℤ).mkQ.baseChange ℚ)
    (fun w x ↦
      by
        rw [← rootSpan_flip]
        exact (baseChange_mkQ_rootSpan_eq_iff ℚ).mpr (weylGroup.mk_rootSpan_smul w x))
    ν.orbit

/-- The image of the orbit of `x` in `ℚ ⊗ π₁` is the class of `x`. -/
@[simp]
theorem fundamentalGroupClass_ofCocharacter {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) :
    (ofCocharacter x hx).fundamentalGroupClass = (P.corootSpan ℤ).mkQ.baseChange ℚ x := by
  rw [fundamentalGroupClass, orbit_ofCocharacter, MulAction.orbitRelQuotientLift_mk]

/-- **Comparable Newton orbits have the same image in `ℚ ⊗ π₁`**: dominance does not change the
central component. -/
theorem fundamentalGroupClass_eq_of_le {ν ν' : NewtonOrbit μ} (h : ν ≤ ν') :
    ν.fundamentalGroupClass = ν'.fundamentalGroupClass := by
  obtain ⟨x, hx, rfl⟩ := ν.exists_ofCocharacter_eq
  obtain ⟨y, hy, rfl⟩ := ν'.exists_ofCocharacter_eq
  rw [le_iff_weylOrbitLE, orbit_ofCocharacter, orbit_ofCocharacter] at h
  rw [fundamentalGroupClass_ofCocharacter, fundamentalGroupClass_ofCocharacter, ← rootSpan_flip]
  exact (baseChange_mkQ_rootSpan_eq_iff ℚ).mpr (mk_rootSpan_eq_of_weylOrbitLE h)

/-- The image in `ℚ ⊗ π₁` is the class of the dominant representative. -/
@[simp]
theorem baseChange_mkQ_dominant [Finite ι] [P.flip.IsReduced] (b : P.Base) (ν : NewtonOrbit μ) :
    (P.corootSpan ℤ).mkQ.baseChange ℚ (ν.dominant b) = ν.fundamentalGroupClass := by
  obtain ⟨x, hx, rfl⟩ := ν.exists_ofCocharacter_eq
  rw [dominant_ofCocharacter, baseChange_mkQ_corootSpan_dominantRepresentative,
    fundamentalGroupClass_ofCocharacter]

/-- **The image of a Newton orbit in `ℚ ⊗ π₁` is fixed by `Γ`**, although the cocharacters of the
orbit need not be. -/
theorem fundamentalGroupClass_mem_invariants {Γ : Type*} [Group Γ] {μ : Γ →* P.Aut}
    (ν : NewtonOrbit μ) :
    ν.fundamentalGroupClass ∈ ((P.fundamentalGroupRepresentation μ).baseChange ℚ).invariants := by
  obtain ⟨x, hx, rfl⟩ := ν.exists_ofCocharacter_eq
  refine (mem_invariants _ _).mpr fun σ ↦ ?_
  obtain ⟨w, hw⟩ := hx σ
  have h := IntertwiningMap.isIntertwining _ _ ((P.fundamentalGroupMk μ).baseChange ℚ) σ x
  rw [IntertwiningMap.coe_baseChange, toLinearMap_fundamentalGroupMk] at h
  rw [fundamentalGroupClass_ofCocharacter, ← h, ← hw, ← rootSpan_flip]
  exact (baseChange_mkQ_rootSpan_eq_iff ℚ).mpr (weylGroup.mk_rootSpan_smul w x)

/-! ### Inner twisting -/

section Twist

variable {ν : Γ →* Q.Aut} (e : P.Equiv Q) (h : ∀ σ, ν σ * (e.autCongr (μ σ))⁻¹ ∈ Q.weylGroup)

/-- **An inner twisting transports Newton orbits.** Let `Γ` act on `P` by `μ` and on `Q` by `ν`, and
let `e : P ≃ Q` be an equivalence under which the two actions correspond up to the Weyl group of
`Q`. Then `e` induces an order isomorphism between the preorders of Newton orbits. When the root
datum `Q` is finite and reduced and `ν` preserves a base of it, the right-hand side is described by
`RootPairing.NewtonOrbit.equivDominantInvariants`. -/
noncomputable def twist : NewtonOrbit μ ≃o NewtonOrbit ν where
  toFun x := ⟨(e.dualBaseChange ℚ).weylOrbitEquiv x.orbit, fun σ ↦ by
    rw [Equiv.smul_weylOrbitEquiv_of_mul_inv_mem _
        (e.baseChangeHom_dualGaloisAction_mul_inv_mem_weylGroup ℚ (h σ)),
      x.smul_orbit]⟩
  invFun y := ⟨(e.dualBaseChange ℚ).weylOrbitEquiv.symm y.orbit, fun σ ↦ by
    rw [Equiv.eq_symm_apply,
      ← Equiv.smul_weylOrbitEquiv_of_mul_inv_mem _
        (e.baseChangeHom_dualGaloisAction_mul_inv_mem_weylGroup ℚ (h σ)),
      Equiv.apply_symm_apply, y.smul_orbit]⟩
  left_inv x := NewtonOrbit.ext (Equiv.symm_apply_apply _ _)
  right_inv y := NewtonOrbit.ext (Equiv.apply_symm_apply _ _)
  map_rel_iff' := le_iff_weylOrbitLE.trans <|
    (Equiv.weylOrbitLE_weylOrbitEquiv_iff _).trans le_iff_weylOrbitLE.symm

/-- The Weyl orbit underlying a transported Newton orbit. -/
@[simp]
theorem orbit_twist (x : NewtonOrbit μ) :
    (twist e h x).orbit = (e.dualBaseChange ℚ).weylOrbitEquiv x.orbit :=
  (rfl)

/-- The inverse transport of Newton orbits is the inverse transport of Weyl orbits. -/
@[simp]
theorem orbit_twist_symm (y : NewtonOrbit ν) :
    ((twist e h).symm y).orbit = (e.dualBaseChange ℚ).weylOrbitEquiv.symm y.orbit :=
  (rfl)

include h in
/-- If `Γ` carries `x` into its Weyl orbit, then it does so for the image of `x` under `e`. -/
theorem dualGaloisRepresentation_coweightEquiv_symm_mem_orbit {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) (σ : Γ) :
    (Q.dualGaloisRepresentation ν).baseChange ℚ σ
        ((e.coweightEquiv.symm : N →ₗ[ℤ] N₂).baseChange ℚ x) ∈
      MulAction.orbit (Q.flip.baseChange ℚ).weylGroup
        ((e.coweightEquiv.symm : N →ₗ[ℤ] N₂).baseChange ℚ x) :=
  (twist e h (ofCocharacter x hx)).dualGaloisRepresentation_mem_orbit (by
    rw [orbit_twist, orbit_ofCocharacter, Equiv.weylOrbitEquiv_mk,
      Equiv.weightEquiv_dualBaseChange]) σ

/-- The transport sends the Newton orbit of `x` to the Newton orbit of the image of `x`. -/
@[simp]
theorem twist_ofCocharacter {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) :
    twist e h (ofCocharacter x hx) =
      ofCocharacter ((e.coweightEquiv.symm : N →ₗ[ℤ] N₂).baseChange ℚ x)
        (dualGaloisRepresentation_coweightEquiv_symm_mem_orbit e h hx) :=
  NewtonOrbit.ext <| by
    rw [orbit_twist, orbit_ofCocharacter, orbit_ofCocharacter, Equiv.weylOrbitEquiv_mk,
      Equiv.weightEquiv_dualBaseChange]

/-- The transport of Newton orbits along the identity equivalence is the identity. -/
@[simp]
theorem twist_id (h : ∀ σ, μ σ * ((Equiv.id P).autCongr (μ σ))⁻¹ ∈ P.weylGroup) :
    twist (Equiv.id P) h = OrderIso.refl (NewtonOrbit μ) := by
  refine OrderIso.ext (funext fun x ↦ NewtonOrbit.ext ?_)
  rw [orbit_twist, Equiv.dualBaseChange_id, Equiv.weylOrbitEquiv_id, Equiv.refl_apply,
    OrderIso.refl_apply]

/-- The transport of Newton orbits along a composite is the composite of the transports. -/
theorem twist_comp {ι₃ M₃ N₃ : Type*} [AddCommGroup M₃] [AddCommGroup N₃] [Module.Free ℤ M₃]
    [Module.Finite ℤ M₃] {T : RootPairing ι₃ ℤ M₃ N₃} {ρ : Γ →* T.Aut} (f : Q.Equiv T)
    (h' : ∀ σ, ρ σ * (f.autCongr (ν σ))⁻¹ ∈ T.weylGroup) :
    twist (Equiv.comp f e)
        (fun σ ↦ e.mul_inv_autCongr_comp_mem_weylGroup f (h σ) (h' σ)) =
      (twist e h).trans (twist f h') := by
  refine OrderIso.ext (funext fun x ↦ NewtonOrbit.ext ?_)
  rw [orbit_twist, Equiv.dualBaseChange_comp, Equiv.weylOrbitEquiv_comp, Equiv.trans_apply,
    OrderIso.trans_apply, orbit_twist, orbit_twist]

/-- The transport of Newton orbits along the inverse equivalence is the inverse transport. -/
theorem twist_symm :
    twist (Equiv.symm P Q e) (fun σ ↦ e.mul_inv_autCongr_symm_mem_weylGroup (h σ)) =
      (twist e h).symm := by
  refine OrderIso.ext (funext fun y ↦ NewtonOrbit.ext ?_)
  rw [orbit_twist, orbit_twist_symm, Equiv.dualBaseChange_symm, Equiv.weylOrbitEquiv_symm]

/-- **The transport of Newton orbits does not depend on the representative of the inner twisting**:
equivalences which differ by the Weyl group induce the same map. The actions correspond under
`w ∘ e` because they do under `e`
(`RootPairing.Equiv.mul_inv_autCongr_comp_mem_weylGroup_iff`). -/
theorem twist_comp_of_mem_weylGroup {w : Q.Aut} (hw : w ∈ Q.weylGroup) :
    twist (Equiv.comp w e)
      (fun σ ↦ (e.mul_inv_autCongr_comp_mem_weylGroup_iff hw).mpr (h σ)) = twist e h := by
  refine OrderIso.ext (funext fun x ↦ NewtonOrbit.ext ?_)
  rw [orbit_twist, orbit_twist, Equiv.dualBaseChange_comp, Equiv.dualBaseChange_aut,
    Equiv.weylOrbitEquiv_comp_of_mem_weylGroup _
      (Equiv.baseChangeHom_mem_weylGroup ℚ (Equiv.autFlip_mem_weylGroup hw))]

/-- **Transport of Newton orbits is compatible with the projection to `ℚ ⊗ π₁`.** -/
theorem fundamentalGroupClass_twist (x : NewtonOrbit μ) :
    (twist e h x).fundamentalGroupClass =
      (e.fundamentalGroupEquiv : _ →ₗ[ℤ] _).baseChange ℚ x.fundamentalGroupClass := by
  obtain ⟨x, hx, rfl⟩ := x.exists_ofCocharacter_eq
  have hcomm : (e.fundamentalGroupEquiv : _ →ₗ[ℤ] _) ∘ₗ (P.corootSpan ℤ).mkQ =
      (Q.corootSpan ℤ).mkQ ∘ₗ (e.coweightEquiv.symm : N →ₗ[ℤ] N₂) :=
    LinearMap.ext fun y ↦ e.fundamentalGroupEquiv_mk y
  have hbase := congr(LinearMap.baseChange ℚ $hcomm x)
  simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at hbase
  rw [twist_ofCocharacter, fundamentalGroupClass_ofCocharacter, fundamentalGroupClass_ofCocharacter,
    hbase]

end Twist

end NewtonOrbit

end RootPairing
