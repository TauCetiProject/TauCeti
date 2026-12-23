/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.WittVector.AdicLift
public import TauCeti.Topology.Algebra.Valued.Integer
public import TauCeti.Topology.Algebra.Valued.NormedValued
import TauCeti.Algebra.Ring.Action.Invariant
import TauCeti.RingTheory.WittVector.Units

/-!
# Cohen coefficients in a normed extension

Let `K` be an ultrametric normed field with perfect residue field `k` of characteristic `p`.
Assume that `𝒪[K]` is complete for its maximal ideal. The Cohen map `W(k) → 𝒪[K]` is the unique
lift of the identity of `k` by `TauCeti.WittVector.adicLift`. In a normed extension `C` we take
its composite with the inclusion of integer rings. We need no completeness assumption on `C`.
In particular this constructs coefficients in the completed algebraic closure even though
its valuation is no longer discrete.

For a tower of base fields inside a common extension, the two maps agree after applying
Witt vectors to the residue field map (`cohenHom_map`).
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

variable (p : ℕ) [Fact p.Prime] (K C : Type*) [NormedField K]
  [IsUltrametricDist K] [IsAdicComplete (maximalIdeal 𝒪[K]) 𝒪[K]]
  [CharP 𝓀[K] p] [PerfectRing 𝓀[K] p]
  [NormedField C] [IsUltrametricDist C] [NormedAlgebra K C]

/-- The Cohen coefficient map into the integers of a normed extension of `K`. -/
def cohenHom : _root_.WittVector p 𝓀[K] →+* 𝒪[C] :=
  ((algebraMap K C).integerRestrict (fun x ↦ (norm_algebraMap' C x).le)).comp
    (WittVector.adicLift (maximalIdeal 𝒪[K]) (RingHom.id 𝓀[K]))

/-- The coefficients come from the base field, via its canonical Witt lift. -/
@[simp]
theorem coe_cohenHom (x : _root_.WittVector p 𝓀[K]) :
    (cohenHom p K C x : C) = algebraMap K C
      (WittVector.adicLift (maximalIdeal 𝒪[K]) (RingHom.id 𝓀[K]) x : K) := by
  rw [cohenHom, RingHom.comp_apply, RingHom.coe_integerRestrict_apply]

/-- Reduction gives the ordinary residue field embedding on the zeroth Witt coordinate. -/
@[simp]
theorem residue_cohenHom (x : _root_.WittVector p 𝓀[K]) :
    residue 𝒪[C] (cohenHom p K C x) =
      ResidueField.map ((algebraMap K C).integerRestrict
        (fun y ↦ (norm_algebraMap' C y).le)) (x.coeff 0) := by
  rw [cohenHom, RingHom.comp_apply, ← ResidueField.map_residue]
  apply congrArg (ResidueField.map _)
  rw [residue_def]
  -- The residue field 𝓀[K] is definitionally the quotient by the maximal ideal.
  exact WittVector.mk_adicLift (I := maximalIdeal 𝒪[K]) (RingHom.id 𝓀[K]) x

/-- The Cohen coefficient map is an embedding exactly in mixed characteristic. -/
theorem cohenHom_injective_iff :
    Function.Injective (cohenHom p K C) ↔ (p : K) ≠ 0 := by
  have hp : (p : 𝒪[C]) = 0 ↔ (p : K) = 0 := by
    rw [← (algebraMap K C).injective.eq_iff, map_natCast, map_zero,
      ← Subtype.coe_injective.eq_iff]
    simp
  constructor
  · intro h he
    have hz := hp.mpr he
    rw [← map_natCast (cohenHom p K C), ← map_zero (cohenHom p K C),
      h.eq_iff] at hz
    exact _root_.WittVector.p_ne_zero _ _ hz
  · intro h
    apply RingHom.injective_of_not_isNilpotent_natCast
    rwa [isNilpotent_iff_eq_zero, hp]

/-- Enlarging the base from `K` to `L` inside `C` is compatible with extending the residue
field on Witt coefficients. -/
theorem cohenHom_map (L : Type*) [NormedField L] [IsUltrametricDist L]
    [IsAdicComplete (maximalIdeal 𝒪[L]) 𝒪[L]] [CharP 𝓀[L] p] [PerfectRing 𝓀[L] p]
    [NormedAlgebra K L] [NormedAlgebra L C] [IsScalarTower K L C]
    (x : _root_.WittVector p 𝓀[K]) :
    cohenHom p L C (_root_.WittVector.map (ResidueField.map
      ((algebraMap K L).integerRestrict (fun y ↦ (norm_algebraMap' L y).le))) x) =
      cohenHom p K C x := by
  let f := (algebraMap K L).integerRestrict (fun y ↦ (norm_algebraMap' L y).le)
  let j := WittVector.adicLift (p := p) (maximalIdeal 𝒪[L]) (RingHom.id 𝓀[L])
  have h : j.comp (_root_.WittVector.map (ResidueField.map f)) = cohenHom p K L := by
    have hf := Ideal.map_le_iff_le_comap.mp (map_maximalIdeal_le f)
    -- Both maps are the lift of f to the quotients by the maximal ideals.
    have hmap : Ideal.quotientMap (maximalIdeal 𝒪[L]) f hf = ResidueField.map f := rfl
    refine (WittVector.adicLift_comp_map (I := maximalIdeal 𝒪[L]) (ResidueField.map f)
      (RingHom.id 𝓀[L])).trans ?_
    refine Eq.trans ?_ (WittVector.comp_adicLift (maximalIdeal 𝒪[L]) f hf
      (RingHom.id 𝓀[K])).symm
    exact congrArg (WittVector.adicLift (p := p) (maximalIdeal 𝒪[L])) hmap.symm
  apply Subtype.ext
  rw [coe_cohenHom, coe_cohenHom, IsScalarTower.algebraMap_apply K L C]
  apply congrArg (algebraMap L C)
  exact (congrArg (fun z : 𝒪[L] ↦ (z : L)) (DFunLike.congr_fun h x)).trans
    (coe_cohenHom p K L x)

variable {G : Type*} [Monoid G] [MulSemiringAction G C] [IsIsometricSMul G C]
  [SMulCommClass G K C]

/-- An isometric action over the base fixes the Cohen coefficients pointwise. -/
@[simp]
theorem smul_cohenHom (g : G) (x : _root_.WittVector p 𝓀[K]) :
    g • cohenHom p K C x = cohenHom p K C x := by
  apply Subtype.ext
  rw [IsInvariantSubring.coe_smul, coe_cohenHom, smul_algebraMap]

/-- Bundled fixedness for transport of coefficients through functorial period rings. -/
@[simp]
theorem toRingHom_comp_cohenHom (g : G) :
    (_root_.MulSemiringAction.toRingHom G 𝒪[C] g).comp (cohenHom p K C) =
      cohenHom p K C :=
  RingHom.ext (smul_cohenHom p K C g)

end TauCeti
