/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Relative

/-!
# Unit kernels in the ray class tower

For a nonzero natural number `p` and a modulus `𝔣` prime to `p`, the relative residue
isomorphism identifies the kernel over the base ray class group, including at level zero.
By `rayTowerUnitMap_mk_eq_idealClass`, a nonzero lift congruent to one at the base and
positive at its real places represents the image by its principal ideal.
Reduction of residues corresponds to projection of classes, giving a morphism of towers.

The finite sequence uses Milne, *Class Field Theory*, V, Theorem 1.7.
-/

public noncomputable section

open NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}

/-- Residue units modulo the image of units congruent to one at the base. -/
abbrev RayTowerUnitQuotient (𝔣 : Modulus K) (n : ℕ) :=
  (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ ⧸
    (unitsCongruenceSubgroup 𝔣).map
      (Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart))

/-- Reduction on relative unit quotients. -/
def rayTowerUnitTransition (𝔣 : Modulus K) {m n : ℕ} (h : m ≤ n) :
    RayTowerUnitQuotient p 𝔣 n →* RayTowerUnitQuotient p 𝔣 m :=
  QuotientGroup.map _ _ (finiteUnitsMap
    (Modulus.dvd_iff.mp (Modulus.spanNat_pow_dvd_spanNat_pow p h)).1) (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, (finiteUnitsMap_unitsMap_mk _ u).symm⟩)

@[simp] theorem rayTowerUnitTransition_mk (𝔣 : Modulus K) {m n : ℕ} (h : m ≤ n)
    (u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ) :
    rayTowerUnitTransition p 𝔣 h u = ↑(finiteUnitsMap (Modulus.dvd_iff.mp
      (Modulus.spanNat_pow_dvd_spanNat_pow (K := K) p h)).1 u) :=
  QuotientGroup.map_mk _ _ _ _ u

@[simp] theorem rayTowerUnitTransition_refl (𝔣 : Modulus K) (n : ℕ) :
    rayTowerUnitTransition p 𝔣 (le_refl n) = MonoidHom.id _ := by
  simp only [rayTowerUnitTransition, finiteUnitsMap_refl, QuotientGroup.map_id]

@[simp] theorem rayTowerUnitTransition_comp (𝔣 : Modulus K)
    {l m n : ℕ} (h : l ≤ m) (k : m ≤ n) :
    (rayTowerUnitTransition p 𝔣 h).comp (rayTowerUnitTransition p 𝔣 k) =
      rayTowerUnitTransition p 𝔣 (h.trans k) := by
  simp only [rayTowerUnitTransition, QuotientGroup.map_comp_map _ _ _ _ _ _ _,
    finiteUnitsMap_comp_finiteUnitsMap]

/-- Successive transitions of a unit class agree with the direct transition. -/
@[simp] theorem rayTowerUnitTransition_rayTowerUnitTransition (𝔣 : Modulus K)
    {l m n : ℕ} (h : l ≤ m) (k : m ≤ n) (u : RayTowerUnitQuotient p 𝔣 n) :
    rayTowerUnitTransition p 𝔣 h (rayTowerUnitTransition p 𝔣 k u) =
      rayTowerUnitTransition p 𝔣 (h.trans k) u := by
  rw [← MonoidHom.comp_apply, rayTowerUnitTransition_comp]

/-- The inverse system of relative unit quotients. -/
def rayTowerUnitTower (𝔣 : Modulus K) : GroupTower (RayTowerUnitQuotient p 𝔣) :=
  fun n ↦ rayTowerUnitTransition p 𝔣 n.le_succ

@[simp] theorem rayTowerUnitTower_apply (𝔣 : Modulus K) (n : ℕ) :
    rayTowerUnitTower p 𝔣 n = rayTowerUnitTransition p 𝔣 n.le_succ := (rfl)

/-- The coordinates of a compatible family agree under reduction to every lower level. -/
@[simp] theorem rayTowerUnitTransition_lim (𝔣 : Modulus K) (x : (rayTowerUnitTower p 𝔣).lim)
    {m n : ℕ} (h : m ≤ n) :
    rayTowerUnitTransition p 𝔣 h (x.val n) = x.val m :=
  (rayTowerUnitTower p 𝔣).map_coe_of_le (rayTowerUnitTransition p 𝔣)
    (rayTowerUnitTransition_refl p 𝔣) (fun h ↦ rayTowerUnitTransition_comp p 𝔣 h _) x h

variable (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- The left map of the ray class exact sequence at level `n`. -/
def rayTowerUnitMap (n : ℕ) :
    RayTowerUnitQuotient p 𝔣 n →* RayClassGroup (rayTowerModulus p 𝔣 n) :=
  (classMap (𝔫 := Modulus.spanNat K (p ^ n) * 𝔣) (by rw [rayTowerModulus_def])).comp <|
    (classMap (𝔣.dvd_mul_left (Modulus.spanNat K (p ^ n)))).ker.subtype.comp
      ((Modulus.isCoprime_spanNat_pow_finitePart p hc n).relativeResidueEquivKerClassMap
        (by classical simp)).toMonoidHom

-- The tower modulus is opaque here. Project from its product presentation by the class map.
private theorem rayTowerUnitMap_eq (n : ℕ) (u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ) :
    rayTowerUnitMap p hc n u =
      classMap (𝔫 := Modulus.spanNat K (p ^ n) * 𝔣) (by rw [rayTowerModulus_def])
        ((Modulus.isCoprime_spanNat_pow_finitePart p hc n).relativeResidueRayClass u) := by
  simp only [rayTowerUnitMap, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, IsCoprime.coe_relativeResidueEquivKerClassMap_mk]

/-- On representatives the injection transports the relative residue class. -/
theorem rayTowerUnitMap_mk (n : ℕ) (u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ) :
    rayTowerUnitMap p hc n u =
      MulEquiv.cast (M := RayClassGroup) (rayTowerModulus_def p 𝔣 n).symm
        ((Modulus.isCoprime_spanNat_pow_finitePart p hc n).relativeResidueRayClass u) := by
  rw [rayTowerUnitMap_eq]
  -- For equal moduli, projection and transport both reduce to the identity.
  generalize_proofs
  generalize rayTowerModulus p 𝔣 n = 𝔪 at *
  subst 𝔪
  exact classMap_refl_apply _ _

/-- A residue unit at level `n` with components `u` and `1` represents the image of `u`
with trivial signs, even when the base has real places. -/
theorem rayTowerUnitMap_mk_eq_residueRayClass (n : ℕ)
    {u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ}
    {w : (𝓞 K ⧸ (rayTowerModulus p 𝔣 n).finitePart)ˣ}
    (hu : finiteUnitsMap (Modulus.dvd_iff.mp (spanNat_dvd_rayTowerModulus p 𝔣 n)).1 w = u)
    (h1 : finiteUnitsMap (Modulus.dvd_iff.mp (dvd_rayTowerModulus p 𝔣 n)).1 w = 1) :
    rayTowerUnitMap p hc n u = residueRayClass (rayTowerModulus p 𝔣 n) w := by
  have d : Modulus.spanNat K (p ^ n) * 𝔣 ∣ rayTowerModulus p 𝔣 n := by rw [rayTowerModulus_def]
  rw [rayTowerUnitMap_eq, IsCoprime.relativeResidueRayClass_apply]
  have hw : finiteUnitsMap (Modulus.dvd_iff.mp d).1 w =
      (Modulus.isCoprime_spanNat_pow_finitePart p hc n).extendResidueUnit u := by
    rw [IsCoprime.eq_extendResidueUnit_iff, finiteUnitsMap_finiteUnitsMap,
      finiteUnitsMap_finiteUnitsMap]
    exact ⟨hu, h1⟩
  rw [← hw, ← classMap_residueRayClass d, classMap_classMap, classMap_refl_apply]

/-- Any nonzero simultaneous lift positive at the real places of the base computes the map. -/
theorem rayTowerUnitMap_mk_eq_idealClass (n : ℕ)
    {u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ} {a : 𝓞 K} (ha : a ≠ 0)
    (hu : Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart a = u)
    (h1 : Ideal.Quotient.mk 𝔣.finitePart a = 1)
    (hpos : ∀ w ∈ 𝔣.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (a : K)) :
    rayTowerUnitMap p hc n u = idealClass (rayTowerModulus p 𝔣 n)
      ⟨Ideal.span {a}, by
        rw [rayTowerModulus_def, span_singleton_mem_integralIdealsPrimeTo_mul_iff ha]
        exact ⟨hu.symm ▸ u.isUnit, h1.symm ▸ isUnit_one⟩⟩ := by
  rw [rayTowerUnitMap, MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom,
    IsCoprime.coe_relativeResidueEquivKerClassMap_mk_eq_idealClass _ _ ha hu h1 hpos,
    classMap_idealClass]
  exact congrArg (idealClass _) (Subtype.ext (coe_integralIdealsPrimeToInclusion _ _))

/-- The relative residue quotient embeds in the ray class group, even at level zero. -/
theorem rayTowerUnitMap_injective (n : ℕ) :
    Function.Injective (rayTowerUnitMap p hc n) := by
  have d : Modulus.spanNat K (p ^ n) * 𝔣 ∣ rayTowerModulus p 𝔣 n := by rw [rayTowerModulus_def]
  rw [rayTowerUnitMap, MonoidHom.coe_comp, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  refine Function.Injective.comp (Function.LeftInverse.injective (g := classMap d) ?_)
    ((Subgroup.subtype_injective _).comp (MulEquiv.injective _))
  intro x
  simp

@[simp] theorem rayTowerUnitMap_eq_one_iff (n : ℕ) (u : RayTowerUnitQuotient p 𝔣 n) :
    rayTowerUnitMap p hc n u = 1 ↔ u = 1 := map_eq_one_iff _ (rayTowerUnitMap_injective p hc n)

/-- At each level the image of the units is the kernel of projection to the base. -/
theorem mulExact_rayTowerUnitMap_classMap (n : ℕ) :
    Function.MulExact (rayTowerUnitMap p hc n) (classMap (dvd_rayTowerModulus p 𝔣 n)) := by
  rw [MonoidHom.mulExact_iff, rayTowerUnitMap, MonoidHom.range_comp,
    MonoidHom.range_comp_of_surjective _ _ (MulEquiv.surjective _), Subgroup.range_subtype,
    ← classMap_comp_classMap (dvd_rayTowerModulus p 𝔣 n)
      (𝔭 := Modulus.spanNat K (p ^ n) * 𝔣) (by rw [rayTowerModulus_def]),
    ← MonoidHom.comap_ker,
    Subgroup.map_comap_eq_self_of_surjective (classMap_surjective _)]

@[simp] theorem classMap_rayTowerUnitMap_eq_one (n : ℕ) (u : RayTowerUnitQuotient p 𝔣 n) :
    classMap (dvd_rayTowerModulus p 𝔣 n) (rayTowerUnitMap p hc n u) = 1 :=
  (mulExact_rayTowerUnitMap_classMap p hc n).apply_apply_eq_one u

-- Project before the simplifier reduces `p ^ 0` to one.
@[simp↓] theorem classMap_rayTowerUnitMap_mk (n : ℕ)
    (u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ) :
    classMap (spanNat_dvd_rayTowerModulus p 𝔣 n) (rayTowerUnitMap p hc n u) =
      residueRayClass (Modulus.spanNat K (p ^ n)) u := by
  rw [rayTowerUnitMap_eq, classMap_classMap, IsCoprime.classMap_relativeResidueRayClass_left]

/-- Compatibility with projection through any number of levels. -/
@[simp↓] theorem classMap_rayTowerUnitMap {m n : ℕ} (h : m ≤ n) (u : RayTowerUnitQuotient p 𝔣 n) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h) (rayTowerUnitMap p hc n u) =
      rayTowerUnitMap p hc m (rayTowerUnitTransition p 𝔣 h u) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
  rw [rayTowerUnitTransition_mk, rayTowerUnitMap_eq, rayTowerUnitMap_eq, classMap_classMap,
    ← classMap_classMap _ (Modulus.mul_dvd_mul (Modulus.spanNat_pow_dvd_spanNat_pow p h)
      (Modulus.dvd_refl 𝔣)), IsCoprime.classMap_relativeResidueRayClass]

/-- The unit injections as a morphism of inverse systems. -/
def rayTowerUnitTowerHom :
    (rayTowerUnitTower p 𝔣).Hom (rayTowerClassGroupTower p 𝔣) where
  app := rayTowerUnitMap p hc
  comm n u := by
    rw [rayTowerClassGroupTower_apply, rayTowerUnitTower_apply]
    exact classMap_rayTowerUnitMap p hc n.le_succ u

@[simp] theorem rayTowerUnitTowerHom_app (n : ℕ) :
    (rayTowerUnitTowerHom p hc).app n = rayTowerUnitMap p hc n := (rfl)

end TauCeti.ClassFieldTheory
