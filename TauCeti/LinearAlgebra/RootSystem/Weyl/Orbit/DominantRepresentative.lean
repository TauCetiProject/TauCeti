/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import TauCeti.LinearAlgebra.RootSystem.Opposition.BasedAut
import Mathlib.GroupTheory.GroupAction.Blocks
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# The dominant representative of a Weyl orbit

Let `P` be a finite reduced crystallographic root pairing over a linearly ordered domain and `b` a
base. The closed dominant chamber of `b` is a strict fundamental domain for the Weyl group
(`TauCeti.existsUnique_mem_orbit_inter_dominantChamber`), so every weight `x` has exactly one
dominant weight in its Weyl orbit. This file names it `RootPairing.dominantRepresentative P b x`
and proves its calculus: it depends only on the Weyl orbit of `x`, it is idempotent, it is
equivariant for automorphisms of the root pairing once the base is transported, and it carries
negation to the opposition automorphism `-w₀`. An integral weight, one on which every coroot takes
an integer value, lies below its dominant representative in integral root dominance.

Applied to the flipped pairing `P.flip` this gives the dominant representative of a Weyl orbit of
coweights, for instance of the geometric conjugacy class of a cocharacter of a reductive group.

## Main definitions

* `RootPairing.dominantRepresentative P b x`: the dominant weight in the Weyl orbit of `x`.
* `RootPairing.weylOrbitEquivDominantChamber P b`: the bijection from Weyl orbits of weights to
  dominant weights.

## Main results

* `RootPairing.eq_dominantRepresentative_iff`: the characterization by orbit and dominance.
* `RootPairing.dominantRepresentative_eq_iff`: two weights have the same dominant representative
  exactly when they lie in one Weyl orbit.
* `RootPairing.dominantRepresentative_map_smul`: equivariance under automorphisms, and
  `RootPairing.dominantRepresentative_smul_of_mem_basedAut` for those preserving the base.
* `RootPairing.dominantRepresentative_neg`: the representative of `-x` is `-w₀` applied to that of
  `x`.
* `RootPairing.rootLE_dominantRepresentative`: an integral weight lies below its dominant
  representative.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Chapter V, §3.3, Theorem 2, and
  Chapter VI, §1.10.
-/

public section

open MulAction TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [Finite ι] [IsDomain R] [IsOrderedAddMonoid R]
  (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **The dominant representative** of the Weyl orbit of a weight `x`: the only weight in the orbit
of `x` lying in the closed dominant chamber of the base `b`. -/
noncomputable def dominantRepresentative (x : M) : M :=
  (existsUnique_mem_orbit_inter_dominantChamber P b x).choose

/-- The dominant representative lies in the Weyl orbit. -/
theorem dominantRepresentative_mem_orbit (x : M) :
    P.dominantRepresentative b x ∈ orbit P.weylGroup x :=
  (existsUnique_mem_orbit_inter_dominantChamber P b x).choose_spec.1.1

/-- The dominant representative is dominant. -/
theorem dominantRepresentative_mem_dominantChamber (x : M) :
    P.dominantRepresentative b x ∈ dominantChamber P b :=
  (existsUnique_mem_orbit_inter_dominantChamber P b x).choose_spec.1.2

variable {P b}

/-- **Characterization of the dominant representative**: it is the dominant weight in the Weyl
orbit. -/
theorem eq_dominantRepresentative_iff {x y : M} :
    y = P.dominantRepresentative b x ↔ y ∈ orbit P.weylGroup x ∧ y ∈ dominantChamber P b := by
  refine ⟨?_, fun h ↦ (existsUnique_mem_orbit_inter_dominantChamber P b x).unique h
    ⟨P.dominantRepresentative_mem_orbit b x, P.dominantRepresentative_mem_dominantChamber b x⟩⟩
  rintro rfl
  exact ⟨P.dominantRepresentative_mem_orbit b x, P.dominantRepresentative_mem_dominantChamber b x⟩

/-- **Two weights have the same dominant representative exactly when they lie in one Weyl
orbit.** -/
theorem dominantRepresentative_eq_iff {x y : M} :
    P.dominantRepresentative b x = P.dominantRepresentative b y ↔ x ∈ orbit P.weylGroup y := by
  rw [eq_dominantRepresentative_iff,
    and_iff_left (P.dominantRepresentative_mem_dominantChamber b x),
    ← orbit_eq_iff, ← orbit_eq_iff,
    orbit_eq_iff.mpr (P.dominantRepresentative_mem_orbit b x)]

/-- A weight is its own dominant representative exactly when it is dominant. -/
@[simp]
theorem dominantRepresentative_eq_self_iff {x : M} :
    P.dominantRepresentative b x = x ↔ x ∈ dominantChamber P b := by
  rw [eq_comm, eq_dominantRepresentative_iff, and_iff_right (mem_orbit_self x)]

variable (P b)

/-- Taking the dominant representative is idempotent. -/
@[simp]
theorem dominantRepresentative_dominantRepresentative (x : M) :
    P.dominantRepresentative b (P.dominantRepresentative b x) = P.dominantRepresentative b x :=
  dominantRepresentative_eq_self_iff.mpr (P.dominantRepresentative_mem_dominantChamber b x)

/-- The dominant representative depends only on the Weyl orbit. -/
@[simp]
theorem dominantRepresentative_weylGroup_smul (w : P.weylGroup) (x : M) :
    P.dominantRepresentative b (w • x) = P.dominantRepresentative b x :=
  dominantRepresentative_eq_iff.mpr (mem_orbit x w)

/-- The dominant representative of `0` is `0`. -/
@[simp]
theorem dominantRepresentative_zero : P.dominantRepresentative b 0 = 0 :=
  dominantRepresentative_eq_self_iff.mpr (zero_mem_dominantChamber P b)

/-- **Transport of structure**: an automorphism `g` of the root pairing carries the representative
dominant for `b` to the representative dominant for `b.map g`. -/
theorem dominantRepresentative_map_smul (g : P.Aut) (x : M) :
    P.dominantRepresentative (b.map g) (g • x) = g • P.dominantRepresentative b x := by
  refine (eq_dominantRepresentative_iff.mpr ⟨?_, ?_⟩).symm
  · rw [← smul_orbit_eq_orbit_smul]
    exact Set.smul_mem_smul_set (P.dominantRepresentative_mem_orbit b x)
  · rw [← smul_dominantChamber]
    exact Set.smul_mem_smul_set (P.dominantRepresentative_mem_dominantChamber b x)

/-- **Equivariance**: an automorphism preserving the base commutes with taking the dominant
representative. -/
theorem dominantRepresentative_smul_of_mem_basedAut {g : P.Aut} (hg : g ∈ b.basedAut) (x : M) :
    P.dominantRepresentative b (g • x) = g • P.dominantRepresentative b x := by
  conv_lhs => rw [← Base.map_eq_of_mem_basedAut hg]
  exact P.dominantRepresentative_map_smul b g x

/-- **Weyl orbits of weights correspond to dominant weights.** -/
noncomputable def weylOrbitEquivDominantChamber :
    orbitRel.Quotient P.weylGroup M ≃ dominantChamber P b where
  toFun := Quotient.lift
    (fun x ↦ ⟨P.dominantRepresentative b x, P.dominantRepresentative_mem_dominantChamber b x⟩)
    fun _ _ h ↦ Subtype.ext (dominantRepresentative_eq_iff.mpr (orbitRel_apply.mp h))
  invFun x := Quotient.mk _ x.val
  left_inv := Quotient.ind fun x ↦
    Quotient.sound (orbitRel_apply.mpr (P.dominantRepresentative_mem_orbit b x))
  right_inv x := Subtype.ext (dominantRepresentative_eq_self_iff.mpr x.property)

/-- The bijection sends the orbit of `x` to its dominant representative. -/
@[simp]
theorem coe_weylOrbitEquivDominantChamber_mk (x : M) :
    (P.weylOrbitEquivDominantChamber b (Quotient.mk _ x) : M) = P.dominantRepresentative b x :=
  (rfl)

/-- The inverse bijection sends a dominant weight to its orbit. -/
@[simp]
theorem weylOrbitEquivDominantChamber_symm_apply (x : dominantChamber P b) :
    (P.weylOrbitEquivDominantChamber b).symm x = Quotient.mk _ x.val :=
  (rfl)

/-- Taking the dominant representative commutes with nonnegative scaling. -/
theorem dominantRepresentative_smul_of_nonneg [PosMulMono R] {t : R} (ht : 0 ≤ t) (x : M) :
    P.dominantRepresentative b (t • x) = t • P.dominantRepresentative b x := by
  obtain ⟨w, hw⟩ := P.dominantRepresentative_mem_orbit b x
  refine (eq_dominantRepresentative_iff.mpr ⟨⟨w, ?_⟩, smul_mem_dominantChamber P b ht
    (P.dominantRepresentative_mem_dominantChamber b x)⟩).symm
  exact (smul_comm w t x).trans congr(t • $hw)

/-- **The dominant representative of `-x`** is the opposition automorphism `-w₀` applied to the
dominant representative of `x`. -/
theorem dominantRepresentative_neg [CharZero R] (x : M) :
    P.dominantRepresentative b (-x) = oppositionAut P b • P.dominantRepresentative b x := by
  rw [← dominantRepresentative_smul_of_mem_basedAut P b (oppositionAut_mem_basedAut P b),
    oppositionAut_smul, ← smul_neg, dominantRepresentative_weylGroup_smul]

end RootPairing

/-! ### Integral weights -/

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Finite ι] {P : RootPairing ι R M N}
  [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- **A dominant integral weight dominates its Weyl orbit**: if `x` is dominant and every coroot
takes an integer value on it, then `w • x ≤ x` for every `w` in the Weyl group. -/
theorem rootLE_weylGroup_smul_of_mem_dominantChamber {x : M} (hx : x ∈ dominantChamber P b)
    (hint : x ∈ P.flip.coweightLattice) (w : P.weylGroup) : P.rootLE b (w • x) x := by
  rw [rootLE_iff_sub_mem_posRootCone]
  refine sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral (fun i hi ↦ ?_) w
  obtain ⟨z, hz⟩ := P.flip.mem_coweightLattice.mp hint i
  rw [flip_root'] at hz
  have h0 := (mem_dominantChamber P b x).mp hx i hi
  rw [hz, Int.cast_nonneg_iff] at h0
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact ⟨n, by simpa using hz⟩

/-- **An integral weight lies below its dominant representative** in integral root dominance: the
difference is a natural combination of simple roots. -/
theorem rootLE_dominantRepresentative {x : M} (hint : x ∈ P.flip.coweightLattice) :
    P.rootLE b x (P.dominantRepresentative b x) := by
  obtain ⟨w, hw : w • x = P.dominantRepresentative b x⟩ := P.dominantRepresentative_mem_orbit b x
  have hwx : w • x ∈ P.flip.coweightLattice := by
    rw [Subgroup.smul_def]
    exact Equiv.smul_mem_coweightLattice_flip _ hint
  have hdom := P.dominantRepresentative_mem_dominantChamber b x
  rw [← hw] at hdom ⊢
  simpa only [inv_smul_smul] using rootLE_weylGroup_smul_of_mem_dominantChamber b hdom hwx w⁻¹

/-- An integral weight differs from its dominant representative by an element of the root
lattice. -/
theorem dominantRepresentative_sub_self_mem_rootSpan {x : M} (hint : x ∈ P.flip.coweightLattice) :
    P.dominantRepresentative b x - x ∈ P.rootSpan ℤ :=
  (P.exists_rootLE_and_rootLE_iff b).mp
    ⟨_, P.rootLE_refl b _, rootLE_dominantRepresentative b hint⟩

end RootPairing
