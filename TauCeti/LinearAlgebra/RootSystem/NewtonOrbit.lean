/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction.BaseChange
public import TauCeti.LinearAlgebra.RootSystem.DualAction.FundamentalGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Dominance
public import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.RootSystem.Base.Integral

/-!
# Newton orbits and rational dominance

Let `P` be an integral root datum with cocharacter lattice `N`, on which a group `Γ` acts by
`μ : Γ →* P.Aut`. The case of interest is the absolute Galois group of a `p`-adic field acting on
the root datum of a reductive group `G`. A **Newton orbit** (`RootPairing.NewtonOrbit`) is a Weyl
orbit in `ℚ ⊗ N` which is fixed by `Γ`. The Newton map of `G` takes its values in this set: a
homomorphism from the slope protorus to `G` over an algebraic closure is, up to conjugacy, a
rational cocharacter of a maximal torus up to the Weyl group. That identification is not made here;
this file concerns the combinatorial set and its order.

The Newton orbits are partially ordered by **dominance**. For a base `b` of `P`, every orbit has a
unique dominant representative, and `ν ≤ ν'` when the difference of the dominant representatives of
`ν'` and `ν` is a nonnegative rational combination of the simple coroots. The order is defined
without a choice of base, as the dominance order on Weyl orbits
(`RootPairing.weylOrbitLE`), and the comparison holds for every base.

The action `μ` need not preserve a base. When it does, as for a quasi-split group and a rational
Borel subgroup, the Newton orbits are exactly the dominant rational cocharacters fixed by `Γ`. In
general the Galois action of `G` differs from that of its quasi-split inner form by the Weyl group,
and the Newton orbits of the two groups are the same: an equivalence of root data under which the
actions correspond up to the Weyl group induces an isomorphism of ordered sets, which depends on the
equivalence only up to the Weyl group (`RootPairing.NewtonOrbit.twist`).

Dominance preserves the image of a Newton orbit in `ℚ ⊗ π₁`, where `π₁ = N ⧸ ℤΦ^∨` is the algebraic
fundamental group. In particular it is not the order of rational numbers on the slopes of `𝔾ₘ`:
when there are no roots, dominance is equality.

## Implementation notes

The cocharacters are the weights of the flipped pairing, so the Weyl group and the chamber are those
of `P.flip.baseChange ℚ` and `b.flip.baseChange ℚ`. As in
`TauCeti.LinearAlgebra.RootSystem.HodgeInvariants`, reducedness is the assumption
`[P.flip.IsReduced]`; it follows from that of `P` (`RootPairing.flip_isReduced`).

## Main definitions

* `RootPairing.NewtonOrbit μ`: the Weyl orbits of rational cocharacters fixed by `Γ`, partially
  ordered by dominance.
* `RootPairing.NewtonOrbit.dominant b ν`: the dominant representative of `ν`.
* `RootPairing.NewtonOrbit.equivDominantInvariants`: for an action preserving `b`, the bijection
  between Newton orbits and dominant rational cocharacters fixed by `Γ`.
* `RootPairing.NewtonOrbit.fundamentalGroupClass ν`: the image of `ν` in `ℚ ⊗ π₁`.
* `RootPairing.NewtonOrbit.twist`: transport of Newton orbits along an inner twisting.

## Main results

* `RootPairing.NewtonOrbit.le_iff_exists_nonneg`: `ν ≤ ν'` exactly when the difference of the
  dominant representatives is a nonnegative rational combination of the simple coroots.
* `RootPairing.NewtonOrbit.dominant_mem_invariants`: the dominant representative is fixed by an
  action which preserves the base.
* `RootPairing.NewtonOrbit.fundamentalGroupClass_eq_of_le` and
  `RootPairing.NewtonOrbit.fundamentalGroupClass_mem_invariants`: the image in `ℚ ⊗ π₁` is fixed by
  `Γ`, and comparable orbits have the same image.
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
  exact ⟨x, ν.dualGaloisRepresentation_mem_orbit hx.symm, NewtonOrbit.ext hx⟩

/-- Two cocharacters have the same Newton orbit exactly when they lie in one Weyl orbit. -/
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
contained in that of `ν'`. For every base `b` of `P`, this says that the difference of the
dominant representatives is a nonnegative rational combination of the simple coroots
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
theorem ofCocharacter_le_iff {x y : ℚ ⊗[ℤ] N}
    {hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x}
    {hy : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ y ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup y} :
    ofCocharacter x hx ≤ ofCocharacter y hy ↔
      x ∈ convexHull ℚ (MulAction.orbit (P.flip.baseChange ℚ).weylGroup y) :=
  weylOrbitLE_mk_iff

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

/-! ### The dominant representative -/

section Dominant

variable [Finite ι] [P.flip.IsReduced] (b : P.Base)

/-- Dominance of Newton orbits is antisymmetric. No base is mentioned: one exists, since `P` is a
finite reduced integral root datum. -/
protected theorem le_antisymm {ν ν' : NewtonOrbit μ} (h : ν ≤ ν') (h' : ν' ≤ ν) : ν = ν' :=
  P.flip.nonempty_base_int.elim fun b ↦
    NewtonOrbit.ext (weylOrbitLE_antisymm (b.baseChange ℚ) h h')

/-- Dominance of Newton orbits is a partial order. -/
instance : PartialOrder (NewtonOrbit μ) where
  le_antisymm _ _ := NewtonOrbit.le_antisymm

/-- **The dominant representative** of a Newton orbit, for the chamber of a base `b`: the unique
dominant rational cocharacter in the orbit. -/
noncomputable def dominant (ν : NewtonOrbit μ) : ℚ ⊗[ℤ] N :=
  (P.flip.baseChange ℚ).weylOrbitEquivDominantChamber (b.flip.baseChange ℚ) ν.orbit

/-- The dominant representative is dominant. -/
theorem dominant_mem_dominantChamber (ν : NewtonOrbit μ) :
    ν.dominant b ∈ dominantChamber (P.flip.baseChange ℚ) (b.flip.baseChange ℚ) :=
  Subtype.property _

/-- The Newton orbit is the Weyl orbit of its dominant representative. -/
theorem mk_dominant (ν : NewtonOrbit μ) : Quotient.mk'' (ν.dominant b) = ν.orbit := by
  refine Eq.trans ?_ (((P.flip.baseChange ℚ).weylOrbitEquivDominantChamber
    (b.flip.baseChange ℚ)).symm_apply_apply ν.orbit)
  rw [weylOrbitEquivDominantChamber_symm_apply]
  rfl

/-- The dominant representative of the orbit of `x` is the dominant representative of `x`. -/
@[simp]
theorem dominant_ofCocharacter {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) :
    (ofCocharacter x hx).dominant b =
      (P.flip.baseChange ℚ).dominantRepresentative (b.flip.baseChange ℚ) x :=
  coe_weylOrbitEquivDominantChamber_mk _ _ x

/-- A Newton orbit is determined by its dominant representative. -/
theorem dominant_injective : Function.Injective (dominant b : NewtonOrbit μ → ℚ ⊗[ℤ] N) :=
  fun ν ν' h ↦ NewtonOrbit.ext (by rw [← mk_dominant b ν, h, mk_dominant])

/-- **Dominance of Newton orbits is cone dominance of the dominant representatives**, for every
base `b`, whether or not `Γ` preserves it. -/
theorem le_iff_rootConeLE_dominant {ν ν' : NewtonOrbit μ} :
    ν ≤ ν' ↔ (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (ν.dominant b)
      (ν'.dominant b) :=
  weylOrbitLE_iff_rootConeLE (b.flip.baseChange ℚ)

/-- **Rational dominance**: `ν ≤ ν'` exactly when the dominant representative of `ν'` minus that
of `ν` is a nonnegative rational combination of the simple coroots. -/
theorem le_iff_exists_nonneg {ν ν' : NewtonOrbit μ} :
    ν ≤ ν' ↔ ∃ c : ι → ℚ, (∀ i ∈ b.support, 0 ≤ c i) ∧
      ν'.dominant b - ν.dominant b = ∑ i ∈ b.support, c i ⊗ₜ[ℤ] P.coroot i := by
  rw [le_iff_rootConeLE_dominant b, rootConeLE_iff_exists_nonneg]
  simp [smul_tmul']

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
  left_inv ν := NewtonOrbit.ext (mk_dominant b ν)
  right_inv x := Subtype.ext <| (dominant_ofCocharacter b _).trans
    (dominantRepresentative_eq_self_iff.mpr x.property.1)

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
    (fun w x ↦ (baseChange_mkQ_corootSpan_eq_iff ℚ).mpr (weylGroup.mk_rootSpan_smul w x)) ν.orbit

/-- The image of the orbit of `x` in `ℚ ⊗ π₁` is the class of `x`. -/
@[simp]
theorem fundamentalGroupClass_ofCocharacter {x : ℚ ⊗[ℤ] N}
    (hx : ∀ σ, (P.dualGaloisRepresentation μ).baseChange ℚ σ x ∈
      MulAction.orbit (P.flip.baseChange ℚ).weylGroup x) :
    (ofCocharacter x hx).fundamentalGroupClass = (P.corootSpan ℤ).mkQ.baseChange ℚ x :=
  MulAction.orbitRelQuotientLift_mk _

/-- **Comparable Newton orbits have the same image in `ℚ ⊗ π₁`**: dominance does not change the
central component. -/
theorem fundamentalGroupClass_eq_of_le {ν ν' : NewtonOrbit μ} (h : ν ≤ ν') :
    ν.fundamentalGroupClass = ν'.fundamentalGroupClass := by
  obtain ⟨x, hx, rfl⟩ := ν.exists_ofCocharacter_eq
  obtain ⟨y, hy, rfl⟩ := ν'.exists_ofCocharacter_eq
  rw [fundamentalGroupClass_ofCocharacter, fundamentalGroupClass_ofCocharacter]
  exact (baseChange_mkQ_corootSpan_eq_iff ℚ).mpr (mk_rootSpan_eq_of_weylOrbitLE h)

/-- The image in `ℚ ⊗ π₁` is the class of the dominant representative. -/
theorem baseChange_mkQ_dominant [Finite ι] [P.flip.IsReduced] (b : P.Base) (ν : NewtonOrbit μ) :
    (P.corootSpan ℤ).mkQ.baseChange ℚ (ν.dominant b) = ν.fundamentalGroupClass := by
  rw [fundamentalGroupClass, ← mk_dominant b ν, MulAction.orbitRelQuotientLift_mk]

/-- **The image of a Newton orbit in `ℚ ⊗ π₁` is fixed by `Γ`**, although the cocharacters of the
orbit need not be. -/
theorem fundamentalGroupClass_mem_invariants {Γ : Type*} [Group Γ] {μ : Γ →* P.Aut}
    (ν : NewtonOrbit μ) :
    ν.fundamentalGroupClass ∈ ((P.fundamentalGroupRepresentation μ).baseChange ℚ).invariants := by
  obtain ⟨x, hx, rfl⟩ := ν.exists_ofCocharacter_eq
  refine (mem_invariants _ _).mpr fun σ ↦ ?_
  have hcomm : P.fundamentalGroupRepresentation μ σ ∘ₗ (P.corootSpan ℤ).mkQ =
      (P.corootSpan ℤ).mkQ ∘ₗ P.dualGaloisRepresentation μ σ :=
    LinearMap.ext fun y ↦ P.fundamentalGroupRepresentation_mk μ σ y
  obtain ⟨w, hw⟩ := hx σ
  rw [fundamentalGroupClass_ofCocharacter, Representation.baseChange_apply,
    ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hcomm, LinearMap.baseChange_comp,
    LinearMap.comp_apply, ← Representation.baseChange_apply, ← hw]
  exact (baseChange_mkQ_corootSpan_eq_iff ℚ).mpr (weylGroup.mk_rootSpan_smul w x)

/-! ### Inner twisting -/

section Twist

variable {ν : Γ →* Q.Aut} (e : P.Equiv Q) (h : ∀ σ, ν σ * (e.autCongr (μ σ))⁻¹ ∈ Q.weylGroup)

/-- **An inner twisting transports Newton orbits.** Let `Γ` act on `P` by `μ` and on `Q` by `ν`, and
let `e : P ≃ Q` be an equivalence under which the two actions correspond up to the Weyl group of
`Q`. Then `e` induces an isomorphism of the ordered sets of Newton orbits. When `ν` preserves a base
of `Q`, the right-hand side is described by `RootPairing.NewtonOrbit.equivDominantInvariants`. -/
noncomputable def twist : NewtonOrbit μ ≃o NewtonOrbit ν where
  toFun x := ⟨(e.dualBaseChange ℚ).weylOrbitEquiv x.orbit, fun σ ↦ by
    rw [Equiv.smul_weylOrbitEquiv_of_mul_inv_mem _ (e.dualBaseChange_mul_inv_mem ℚ (h σ)),
      x.smul_orbit]⟩
  invFun y := ⟨(e.dualBaseChange ℚ).weylOrbitEquiv.symm y.orbit, fun σ ↦ by
    rw [Equiv.eq_symm_apply,
      ← Equiv.smul_weylOrbitEquiv_of_mul_inv_mem _ (e.dualBaseChange_mul_inv_mem ℚ (h σ)),
      Equiv.apply_symm_apply, y.smul_orbit]⟩
  left_inv x := NewtonOrbit.ext (Equiv.symm_apply_apply _ _)
  right_inv y := NewtonOrbit.ext (Equiv.apply_symm_apply _ _)
  map_rel_iff' := Equiv.weylOrbitLE_weylOrbitEquiv_iff _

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

/-- **The transport of Newton orbits does not depend on the representative of the inner twisting**:
equivalences which differ by the Weyl group induce the same map. -/
theorem twist_comp_of_mem_weylGroup {w : Q.Aut} (hw : w ∈ Q.weylGroup)
    (h' : ∀ σ, ν σ * ((Equiv.comp w e).autCongr (μ σ))⁻¹ ∈ Q.weylGroup) :
    twist (Equiv.comp w e) h' = twist e h := by
  refine OrderIso.ext (funext fun x ↦ NewtonOrbit.ext ?_)
  rw [orbit_twist, orbit_twist, Equiv.dualBaseChange_comp_aut,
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
  rw [fundamentalGroupClass, orbit_twist, orbit_ofCocharacter, Equiv.weylOrbitEquiv_mk,
    MulAction.orbitRelQuotientLift_mk, fundamentalGroupClass_ofCocharacter, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, hcomm, LinearMap.baseChange_comp, LinearMap.comp_apply,
    Equiv.dualBaseChange_weightEquiv]

end Twist

end NewtonOrbit

end RootPairing
