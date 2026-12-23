/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.WittVector.AdicLift
public import TauCeti.Topology.Algebra.Valued.Integer
public import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Algebra.CharP.Quotient
import TauCeti.RingTheory.WittVector.Units

/-!
# Cohen coefficients in a normed extension

Let `K` be a complete discretely valued field with perfect residue field `k` of characteristic
`p`. The Cohen map `W(k) → 𝒪[K]` is the unique lift of the identity of `k` by
`TauCeti.WittVector.adicLift`. In a normed extension `C` we take its composite with the
inclusion of integer rings. Only the base needs to be complete for its maximal ideal.
In particular this constructs coefficients in the completed algebraic closure even though
its valuation is no longer discrete.

For a tower of base fields inside a common extension, the two maps agree after applying
Witt vectors to the residue field map (`cohenInclusion_map`).
The coefficients are fixed by every isometric action over `K`. This supplies the fixed
integral map needed to give crystalline invariants their unramified scalars.

## References

* Serre, *Local Fields*, Chapter II, §§4–5.
* Brinon and Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

namespace TauCeti

open IsLocalRing
open scoped _root_.NormedField Valued

variable (p : ℕ) [Fact p.Prime] (K C : Type*) [NontriviallyNormedField K]
  [IsUltrametricDist K] [IsAdicComplete (maximalIdeal 𝒪[K]) 𝒪[K]]
  [CharP 𝓀[K] p] [PerfectRing 𝓀[K] p]
  [NormedField C] [IsUltrametricDist C] [NormedAlgebra K C]

/-- The Cohen coefficient map into the integers of a normed extension of `K`. -/
def cohenInclusion : _root_.WittVector p 𝓀[K] →+* 𝒪[C] :=
  ((algebraMap K C).integerRestrict (fun x ↦ (norm_algebraMap' C x).le)).comp
    (WittVector.adicLift (maximalIdeal 𝒪[K]) (RingHom.id 𝓀[K]))

/-- The coefficients come from the base field, via its canonical Witt lift. -/
@[simp]
theorem coe_cohenInclusion (x : _root_.WittVector p 𝓀[K]) :
    (cohenInclusion p K C x : C) = algebraMap K C
      (WittVector.adicLift (maximalIdeal 𝒪[K]) (RingHom.id 𝓀[K]) x : K) := by
  rw [cohenInclusion, RingHom.comp_apply, RingHom.coe_integerRestrict_apply]

/-- Reduction gives the ordinary residue field embedding on the zeroth Witt coordinate. -/
@[simp]
theorem residue_cohenInclusion (x : _root_.WittVector p 𝓀[K]) :
    residue 𝒪[C] (cohenInclusion p K C x) =
      ResidueField.map ((algebraMap K C).integerRestrict
        (fun y ↦ (norm_algebraMap' C y).le)) (x.coeff 0) := by
  rw [cohenInclusion, RingHom.comp_apply, ← ResidueField.map_residue]
  apply congrArg (ResidueField.map _)
  exact WittVector.mk_adicLift (I := maximalIdeal 𝒪[K]) (RingHom.id 𝓀[K]) x

/-- The Cohen coefficient map is an embedding exactly in mixed characteristic. -/
theorem cohenInclusion_injective_iff :
    Function.Injective (cohenInclusion p K C) ↔ (p : K) ≠ 0 := by
  have hp : (p : 𝒪[C]) = 0 ↔ (p : K) = 0 := by
    rw [← (algebraMap K C).injective.eq_iff, map_natCast, map_zero,
      ← Subtype.coe_injective.eq_iff]
    simp
  constructor
  · intro h he
    have hz := hp.mpr he
    rw [← map_natCast (cohenInclusion p K C), ← map_zero (cohenInclusion p K C),
      h.eq_iff] at hz
    exact _root_.WittVector.p_ne_zero _ _ hz
  · intro h
    apply RingHom.injective_of_not_isNilpotent_natCast
    rwa [isNilpotent_iff_eq_zero, hp]

/-- Enlarging the base from `K` to `L` inside `C` is compatible with extending the residue
field on Witt coefficients. The uniqueness of lifts is used in `𝒪[L]`. -/
theorem cohenInclusion_map (L : Type*) [NontriviallyNormedField L] [IsUltrametricDist L]
    [IsAdicComplete (maximalIdeal 𝒪[L]) 𝒪[L]] [CharP 𝓀[L] p] [PerfectRing 𝓀[L] p]
    [NormedAlgebra K L] [NormedAlgebra L C] [IsScalarTower K L C]
    (x : _root_.WittVector p 𝓀[K]) :
    cohenInclusion p L C (_root_.WittVector.map (ResidueField.map
      ((algebraMap K L).integerRestrict (fun y ↦ (norm_algebraMap' L y).le))) x) =
      cohenInclusion p K C x := by
  let f := (algebraMap K L).integerRestrict (fun y ↦ (norm_algebraMap' L y).le)
  let j := WittVector.adicLift (p := p) (maximalIdeal 𝒪[L]) (RingHom.id 𝓀[L])
  have h : j.comp (_root_.WittVector.map (ResidueField.map f)) = cohenInclusion p K L := by
    apply WittVector.eq_of_mk_comp_eq
      (Ideal.natCast_mem_of_ringHom_charP p (RingHom.id 𝓀[L]))
    refine RingHom.ext fun w ↦ ?_
    simp only [RingHom.comp_apply]
    rw [← residue_def (cohenInclusion p K L w), residue_cohenInclusion]
    exact (WittVector.mk_adicLift (I := maximalIdeal 𝒪[L]) (RingHom.id 𝓀[L]) _).trans
      (_root_.WittVector.map_coeff (ResidueField.map f) w 0)
  apply Subtype.ext
  rw [coe_cohenInclusion, coe_cohenInclusion, IsScalarTower.algebraMap_apply K L C]
  apply congrArg (algebraMap L C)
  exact (congrArg (fun z : 𝒪[L] ↦ (z : L)) (DFunLike.congr_fun h x)).trans
    (coe_cohenInclusion p K L x)

variable {G : Type*} [Monoid G] [MulSemiringAction G C] [IsIsometricSMul G C]
  [SMulCommClass G K C]

/-- An isometric action over the base fixes the Cohen coefficients pointwise. -/
@[simp]
theorem smul_cohenInclusion (g : G) (x : _root_.WittVector p 𝓀[K]) :
    g • cohenInclusion p K C x = cohenInclusion p K C x := by
  apply Subtype.ext
  have h := map_smul (IsInvariantSubring.subtypeHom G 𝒪[C]) g (cohenInclusion p K C x)
  rw [IsInvariantSubring.coe_subtypeHom, coe_cohenInclusion, smul_algebraMap] at h
  exact h.trans (coe_cohenInclusion p K C x).symm

/-- Bundled fixedness for transport of coefficients through functorial period rings. -/
@[simp]
theorem toRingHom_comp_cohenInclusion (g : G) :
    (_root_.MulSemiringAction.toRingHom G 𝒪[C] g).comp (cohenInclusion p K C) =
      cohenInclusion p K C :=
  RingHom.ext (smul_cohenInclusion p K C g)

end TauCeti
