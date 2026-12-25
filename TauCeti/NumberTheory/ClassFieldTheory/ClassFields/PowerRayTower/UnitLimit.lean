/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.UnitKernel

/-!
# The unit exact sequence of the ray class tower of `p^∞ 𝔣`

Let `K` be a number field, `p` a nonzero natural number and `𝔣` a modulus of `K` whose finite part
is prime to `p`. At each level `n` of the tower of moduli `pⁿ 𝔣` the sequence

```text
U_𝔣 → (𝓞 K ⧸ pⁿ)ˣ → Cl_{pⁿ 𝔣} → Cl_𝔣 → 1
```

is exact (`TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PowerRayTower.UnitKernel`), where
`U_𝔣 = unitsCongruenceSubgroup 𝔣` is the group of units of `𝓞 K` congruent to one modulo `𝔣`. This
file passes to the inverse limit over `n`, and proves that

```text
1 → Ū_𝔣 → lim_n (𝓞 K ⧸ pⁿ)ˣ → lim_n Cl_{pⁿ 𝔣} → Cl_𝔣 → 1
```

is exact, where `Ū_𝔣` is the subgroup of compatible families that agree at every level with the
image of some unit in `U_𝔣`. When the finite groups `(𝓞 K ⧸ pⁿ)ˣ` are given the discrete
topology, `Ū_𝔣` is the closure of the diagonal image of `U_𝔣` in the inverse limit; no topology is
used here. Through the Artin isomorphism
`lim_n Cl_{pⁿ 𝔣} ≃* Gal(K(p^∞ 𝔣)/K)` (`TauCeti.ClassFieldTheory.rayTowerArtinEquiv`), the image of
`lim_n (𝓞 K ⧸ pⁿ)ˣ` is the subgroup of automorphisms of `K(p^∞ 𝔣)` trivial on the ray class field
`K(𝔣)`.

For the narrow modulus `𝔣 = ∞` of a number field, whose finite part is `𝓞 K` and whose infinite
part is every real place, `U_𝔣` is the group of totally positive units
(`TauCeti.GlobalNumberFields.unitsCongruenceSubgroup_narrowModulus`). The sequence then reads

```text
1 → Ū⁺ → lim_n (𝓞 K ⧸ pⁿ)ˣ → Gal(K(p^∞ ∞)/K) → Cl⁺(K) → 1,
```

the unit sequence of the narrow ray class tower of `p^∞`, where `Ū⁺` consists of the families
that agree at every level with the image of a totally positive unit.

Exactness in the middle is the only step that is not levelwise. A family `(xₙ)` in the kernel of
the map to `Cl_𝔣` has each `xₙ` in the image of `(𝓞 K ⧸ pⁿ)ˣ`, and these preimages can be chosen
compatibly because the kernels at consecutive levels are the images of the same group `U_𝔣`, so
reduction maps the kernel at level `n + 1` onto the kernel at level `n`
(`TauCeti.GroupTower.Hom.mem_range_limMap_iff`).

## Main definitions

* `TauCeti.ClassFieldTheory.rayTowerUnitsTower K p`: the tower `(𝓞 K ⧸ pⁿ)ˣ` along reduction, with
  limit `lim_n (𝓞 K ⧸ pⁿ)ˣ`.
* `TauCeti.ClassFieldTheory.rayTowerIntegerUnitsHom K p`: the diagonal map
  `(𝓞 K)ˣ →* lim_n (𝓞 K ⧸ pⁿ)ˣ`.
* `TauCeti.ClassFieldTheory.rayTowerUnitsTowerHom p 𝔣 hcop`: the morphism of towers given at level
  `n` by `rayTowerUnitsRayClass`; its `TauCeti.GroupTower.Hom.limMap` is the map
  `lim_n (𝓞 K ⧸ pⁿ)ˣ →* lim_n Cl_{pⁿ 𝔣}`.
* `TauCeti.ClassFieldTheory.rayTowerClassMap p 𝔣`: the map `lim_n Cl_{pⁿ 𝔣} →* Cl_𝔣`.

## Main results

* `TauCeti.ClassFieldTheory.mem_ker_limMap_rayTowerUnitsTowerHom_iff`: exactness at
  `lim_n (𝓞 K ⧸ pⁿ)ˣ`, the kernel being the families that agree at every level with the image of a
  unit in `U_𝔣`.
* `TauCeti.ClassFieldTheory.range_limMap_rayTowerUnitsTowerHom`: exactness at
  `lim_n Cl_{pⁿ 𝔣}`.
* `TauCeti.ClassFieldTheory.rayTowerClassMap_surjective`: exactness at `Cl_𝔣`.
* `TauCeti.ClassFieldTheory.range_rayTowerArtinEquiv_comp_limMap_rayTowerUnitsTowerHom`: the image
  of `lim_n (𝓞 K ⧸ pⁿ)ˣ` in `Gal(K(p^∞ 𝔣)/K)` is the kernel of restriction to `K(𝔣)`.
* `TauCeti.ClassFieldTheory.mem_ker_limMap_rayTowerUnitsTowerHom_narrowModulus_iff`: for the
  narrow modulus, the kernel consists of the families that agree at every level with the image of a
  totally positive unit.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1 and Chapter VI, §6.
* M. Dimitrov, F. Januszewski and A. Raghuram, *L-functions of GL(2n): p-adic properties and
  non-vanishing of twists*, Compos. Math. 156 (2020), §1.2.
-/

public noncomputable section

open IntermediateField NumberField TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p]

/-! ### The tower of units modulo `pⁿ` -/

variable (K) in
/-- **The tower of units modulo `pⁿ`**: `(𝓞 K ⧸ p⁰)ˣ ← (𝓞 K ⧸ p)ˣ ← (𝓞 K ⧸ p²)ˣ ← ⋯` along the
reduction maps `finiteUnitsMap`. Its limit `(rayTowerUnitsTower K p).lim` is
`lim_n (𝓞 K ⧸ pⁿ)ˣ`. -/
def rayTowerUnitsTower :
    GroupTower fun n ↦ (𝓞 K ⧸ (Modulus.spanNat K (p ^ n)).finitePart)ˣ :=
  fun n ↦ finiteUnitsMap
    (Modulus.dvd_iff.mp (Modulus.spanNat_dvd_spanNat_iff.mpr (pow_dvd_pow p n.le_succ))).1

variable (K) in
@[simp]
theorem rayTowerUnitsTower_apply (n : ℕ)
    (u : (𝓞 K ⧸ (Modulus.spanNat K (p ^ (n + 1))).finitePart)ˣ) :
    rayTowerUnitsTower K p n u = finiteUnitsMap
      (Modulus.dvd_iff.mp (Modulus.spanNat_dvd_spanNat_iff.mpr (pow_dvd_pow p n.le_succ))).1 u :=
  (rfl)

variable (K) in
/-- **The diagonal map of the units of `𝓞 K`** into `lim_n (𝓞 K ⧸ pⁿ)ˣ`, sending `u` to the family
of its residues. -/
def rayTowerIntegerUnitsHom : (𝓞 K)ˣ →* (rayTowerUnitsTower K p).lim :=
  (rayTowerUnitsTower K p).lift
    (fun n ↦ Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart : 𝓞 K →* _))
    fun n u ↦ by rw [rayTowerUnitsTower_apply, finiteUnitsMap_unitsMap_mk]

variable (K) in
@[simp]
theorem coe_rayTowerIntegerUnitsHom_apply (u : (𝓞 K)ˣ) (n : ℕ) :
    (rayTowerIntegerUnitsHom K p u).val n =
      Units.map (Ideal.Quotient.mk (Modulus.spanNat K (p ^ n)).finitePart : 𝓞 K →* _) u :=
  GroupTower.coe_lift_apply _ _ _ _ _

/-! ### The map to the inverse limit of ray class groups -/

variable (𝔣 : Modulus K)

/-- **The morphism from the units modulo `pⁿ` to the ray class groups of `pⁿ 𝔣`**: at level `n`,
the class `rayTowerUnitsRayClass` of a unit modulo `pⁿ`. Its `GroupTower.Hom.limMap` is the map
`lim_n (𝓞 K ⧸ pⁿ)ˣ →* lim_n Cl_{pⁿ 𝔣}`. -/
def rayTowerUnitsTowerHom (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) :
    GroupTower.Hom (rayTowerUnitsTower K p) (rayTowerClassGroupTower p 𝔣) where
  app := rayTowerUnitsRayClass p 𝔣 hcop
  comm n u := by
    rw [rayTowerClassGroupTower_apply, rayTowerUnitsTower_apply]
    exact classMap_rayTowerUnitsRayClass p 𝔣 hcop n.le_succ u

@[simp]
theorem rayTowerUnitsTowerHom_app (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart)
    (n : ℕ) : (rayTowerUnitsTowerHom p 𝔣 hcop).app n = rayTowerUnitsRayClass p 𝔣 hcop n :=
  (rfl)

/-- **The map `lim_n Cl_{pⁿ 𝔣} →* Cl_𝔣`**: the class of the coordinate at level `0`, read in
`Cl_𝔣`. By `rayTowerClassMap_apply` it is the image of the coordinate at any level. -/
def rayTowerClassMap : (rayTowerClassGroupTower p 𝔣).lim →* RayClassGroup 𝔣 :=
  (classMap (dvd_rayTowerModulus p 𝔣 0)).comp ((rayTowerClassGroupTower p 𝔣).proj 0)

/-- `rayTowerClassMap` sends a compatible family to the image in `Cl_𝔣` of its coordinate at any
level `n`. -/
theorem rayTowerClassMap_apply (x : (rayTowerClassGroupTower p 𝔣).lim) (n : ℕ) :
    rayTowerClassMap p 𝔣 x = classMap (dvd_rayTowerModulus p 𝔣 n) (x.val n) := by
  rw [rayTowerClassMap, MonoidHom.comp_apply, GroupTower.proj_apply,
    ← classMap_rayTowerClassGroupTower_lim p 𝔣 x (Nat.zero_le n), classMap_classMap]

/-- **Exactness at `Cl_𝔣`**: the map `lim_n Cl_{pⁿ 𝔣} → Cl_𝔣` is surjective. -/
theorem rayTowerClassMap_surjective : Function.Surjective (rayTowerClassMap p 𝔣) :=
  (classMap_surjective _).comp (proj_rayTowerClassGroupTower_surjective 0)

/-- **`rayTowerClassMap` is restriction to `K(𝔣)`**: the restriction of `rayTowerArtinEquiv p 𝔣 x`
to the ray class field `K(𝔣)` is the Artin symbol of `rayTowerClassMap p 𝔣 x`. -/
@[simp]
theorem restrictNormalHom_rayTowerArtinEquiv_self (x : (rayTowerClassGroupTower p 𝔣).lim) :
    (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom
        (rayTowerArtinEquiv p 𝔣 x) =
      rayClassArtinEquiv 𝔣 (rayTowerClassMap p 𝔣 x) := by
  rw [rayTowerClassMap_apply p 𝔣 x 0, ← restrictNormalHom_inclusion_rayClassArtinEquiv,
    ← restrictNormalHom_rayTowerArtinEquiv, restrictNormalHom_inclusion_restrictNormalHom_inclusion]

/-! ### Exactness -/

/-- **Exactness at `lim_n (𝓞 K ⧸ pⁿ)ˣ`.** For `𝔣` prime to `p`, a compatible family of units modulo
`pⁿ` has trivial image in `lim_n Cl_{pⁿ 𝔣}` exactly when at every level it agrees with the image of
a unit of `𝓞 K` congruent to one modulo `𝔣`, that is with the image under
`rayTowerIntegerUnitsHom` of an element of `unitsCongruenceSubgroup 𝔣`. -/
theorem mem_ker_limMap_rayTowerUnitsTowerHom_iff
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) {x : (rayTowerUnitsTower K p).lim} :
    x ∈ (rayTowerUnitsTowerHom p 𝔣 hcop).limMap.ker ↔
      ∀ n, ∃ u ∈ unitsCongruenceSubgroup 𝔣, (rayTowerIntegerUnitsHom K p u).val n = x.val n := by
  simp only [GroupTower.Hom.mem_ker_limMap_iff, rayTowerUnitsTowerHom_app,
    ker_rayTowerUnitsRayClass, Subgroup.mem_map, GroupTower.proj_apply,
    coe_rayTowerIntegerUnitsHom_apply]

/-- The image of `unitsCongruenceSubgroup 𝔣` under the diagonal map lies in the kernel of the map
`lim_n (𝓞 K ⧸ pⁿ)ˣ →* lim_n Cl_{pⁿ 𝔣}`. -/
theorem map_rayTowerIntegerUnitsHom_le_ker_limMap
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) :
    (unitsCongruenceSubgroup 𝔣).map (rayTowerIntegerUnitsHom K p) ≤
      (rayTowerUnitsTowerHom p 𝔣 hcop).limMap.ker := by
  rintro _ ⟨u, hu, rfl⟩
  exact (mem_ker_limMap_rayTowerUnitsTowerHom_iff p 𝔣 hcop).mpr fun _ ↦ ⟨u, hu, rfl⟩

/-- Reduction carries the kernel of `rayTowerUnitsRayClass` at level `n + 1` onto the kernel at
level `n`: both are images of `unitsCongruenceSubgroup 𝔣`. -/
private theorem ker_rayTowerUnitsRayClass_le_map
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) (n : ℕ) :
    (rayTowerUnitsRayClass p 𝔣 hcop n).ker ≤
      (rayTowerUnitsRayClass p 𝔣 hcop (n + 1)).ker.map (rayTowerUnitsTower K p n) := by
  rw [ker_rayTowerUnitsRayClass, ker_rayTowerUnitsRayClass, Subgroup.map_map]
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu, by rw [MonoidHom.comp_apply, rayTowerUnitsTower_apply, finiteUnitsMap_unitsMap_mk]⟩

/-- **Exactness at `lim_n Cl_{pⁿ 𝔣}`.** For `𝔣` prime to `p`, the image of
`lim_n (𝓞 K ⧸ pⁿ)ˣ` in `lim_n Cl_{pⁿ 𝔣}` is the kernel of the map to `Cl_𝔣`. -/
theorem range_limMap_rayTowerUnitsTowerHom
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) :
    (rayTowerUnitsTowerHom p 𝔣 hcop).limMap.range = (rayTowerClassMap p 𝔣).ker := by
  ext x
  rw [GroupTower.Hom.mem_range_limMap_iff _ (ker_rayTowerUnitsRayClass_le_map p 𝔣 hcop),
    MonoidHom.mem_ker]
  simp only [rayTowerUnitsTowerHom_app, range_rayTowerUnitsRayClass, GroupTower.proj_apply,
    MonoidHom.mem_ker]
  exact ⟨fun h ↦ (rayTowerClassMap_apply p 𝔣 x 0).trans (h 0),
    fun h n ↦ (rayTowerClassMap_apply p 𝔣 x n).symm.trans h⟩

/-- **The image of the units in the Galois group of `K(p^∞ 𝔣)`.** For `𝔣` prime to `p`, the image
of `lim_n (𝓞 K ⧸ pⁿ)ˣ` in `Gal(K(p^∞ 𝔣)/K)` under the Artin isomorphism is the subgroup of
automorphisms trivial on the ray class field `K(𝔣)`. -/
theorem range_rayTowerArtinEquiv_comp_limMap_rayTowerUnitsTowerHom
    (hcop : IsCoprime (Ideal.span {(p : 𝓞 K)}) 𝔣.finitePart) :
    ((rayTowerArtinEquiv p 𝔣).toMonoidHom.comp (rayTowerUnitsTowerHom p 𝔣 hcop).limMap).range =
      (inclusion (rayClassField_le_rayTowerField_self p 𝔣)).restrictNormalHom.ker := by
  rw [MonoidHom.range_comp, range_limMap_rayTowerUnitsTowerHom]
  ext σ
  rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, ← MulEquiv.map_eq_one_iff
    (rayClassArtinEquiv 𝔣), ← restrictNormalHom_rayTowerArtinEquiv_self, MulEquiv.apply_symm_apply]

/-! ### The narrow modulus -/

/-- The finite part `𝓞 K` of the narrow modulus is coprime to every ideal. -/
theorem isCoprime_narrowModulus_finitePart (I : Ideal (𝓞 K)) :
    IsCoprime I (narrowModulus K).finitePart := by
  rw [narrowModulus_finitePart, ← Ideal.one_eq_top]
  exact isCoprime_one_right

/-- **The unit kernel of the narrow ray class tower of `p^∞`.** A compatible family of units modulo
`pⁿ` has trivial image in `lim_n Cl⁺_{pⁿ} ≃* Gal(K(p^∞ ∞)/K)` exactly when at every level it agrees
with the image of a totally positive unit of `𝓞 K`. -/
theorem mem_ker_limMap_rayTowerUnitsTowerHom_narrowModulus_iff
    {x : (rayTowerUnitsTower K p).lim} :
    x ∈ (rayTowerUnitsTowerHom p (narrowModulus K)
        (isCoprime_narrowModulus_finitePart _)).limMap.ker ↔
      ∀ n, ∃ u ∈ totallyPositiveIntegerUnits, (rayTowerIntegerUnitsHom K p u).val n = x.val n := by
  rw [mem_ker_limMap_rayTowerUnitsTowerHom_iff, unitsCongruenceSubgroup_narrowModulus]

end TauCeti.ClassFieldTheory
