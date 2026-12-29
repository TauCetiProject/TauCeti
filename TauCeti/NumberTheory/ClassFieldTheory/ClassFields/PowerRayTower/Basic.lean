/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import TauCeti.FieldTheory.Galois.DirectedComposita
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Tower
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The ray class field of modulus `p^∞ 𝔣` and its Galois group

Let `K` be a number field, `p` a nonzero natural number and `𝔣` a modulus of `K`. The ray class
fields `K(pⁿ 𝔣)` of the moduli `pⁿ 𝔣` (`TauCeti.ClassFieldTheory.rayTowerModulus`) increase with
`n`, and their union is the ray class field of modulus `p^∞ 𝔣`,
`K(p^∞ 𝔣) = ⋃ₙ K(pⁿ 𝔣)` (`TauCeti.ClassFieldTheory.rayTowerField`), an abelian extension of
`K`. For an imaginary quadratic field `K` and a prime `p` this is the
two-variable ray tower over `K` along which the Iwasawa theory of CM forms takes place, and its
Galois group is the CM ray group `Gal(K(p^∞ 𝔣)/K)`.

The Artin maps of the ray class fields `K(pⁿ 𝔣)` identify that Galois group with the inverse limit
`lim_n Cl_{pⁿ 𝔣}` of the ray class groups along the transition maps `classMap`
(`TauCeti.ClassFieldTheory.rayTowerArtinEquiv`): the restriction of the automorphism attached to a
compatible family `(xₙ)` to `K(pⁿ 𝔣)` is the Artin symbol of `xₙ`. For `𝔣 ∣ 𝔣'` the field
`K(p^∞ 𝔣)` lies in `K(p^∞ 𝔣')`, restriction `Gal(K(p^∞ 𝔣')/K) → Gal(K(p^∞ 𝔣)/K)` is surjective,
and under the Artin identifications it is the coordinatewise transition map of ray class groups.

## Main definitions

* `TauCeti.ClassFieldTheory.rayTowerModulus p 𝔣 n`: the modulus `pⁿ 𝔣`.
* `TauCeti.ClassFieldTheory.rayTowerField p 𝔣`: the ray class field `K(p^∞ 𝔣)`.
* `TauCeti.ClassFieldTheory.rayTowerClassGroupTower p 𝔣`: the tower of ray class groups
  `Cl_{pⁿ 𝔣}` along `classMap`, whose `TauCeti.GroupTower.lim` is the inverse limit
  `lim_n Cl_{pⁿ 𝔣}`.
* `TauCeti.ClassFieldTheory.rayTowerArtinEquiv p 𝔣`: the Artin isomorphism
  `lim_n Cl_{pⁿ 𝔣} ≃* Gal(K(p^∞ 𝔣)/K)`.
* `TauCeti.ClassFieldTheory.rayTowerClassGroupTowerHom h`: for `h : 𝔣 ∣ 𝔣'`, the morphism of
  towers given by `classMap` at every level, whose `TauCeti.GroupTower.Hom.limMap` is the
  transition map `lim_n Cl_{pⁿ 𝔣'} →* lim_n Cl_{pⁿ 𝔣}`.
* `TauCeti.ClassFieldTheory.rayTowerClassMap p 𝔣`: the map `lim_n Cl_{pⁿ 𝔣} →* Cl_𝔣`.

## Main results

* `TauCeti.ClassFieldTheory.mem_rayTowerField_iff`: `K(p^∞ 𝔣)` is the union of the `K(pⁿ 𝔣)`.
* `TauCeti.ClassFieldTheory.isAbelianGalois_rayTowerField`: `K(p^∞ 𝔣)` is abelian over `K`.
* `TauCeti.ClassFieldTheory.hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField`: the kernels
  of restriction to the `K(pⁿ 𝔣)` form a basis of neighbourhoods of the identity, so that the
  Krull topology of `Gal(K(p^∞ 𝔣)/K)` is the inverse-limit topology.
* `TauCeti.ClassFieldTheory.isOpen_ker_restrictNormalHom_rayTowerField`,
  `TauCeti.ClassFieldTheory.compactSpace_ker_restrictNormalHom_rayTowerField` and
  `TauCeti.ClassFieldTheory.antitone_ker_restrictNormalHom_rayTowerField`: these kernels are open,
  compact subgroups, decreasing in `n`.
* `TauCeti.ClassFieldTheory.restrictNormalHom_rayTowerArtinEquiv`: the restriction of
  `rayTowerArtinEquiv p 𝔣 x` to `K(pⁿ 𝔣)` is the Artin symbol of the `n`-th coordinate of `x`.
* `TauCeti.ClassFieldTheory.rayTowerClassMap_surjective` and
  `TauCeti.ClassFieldTheory.restrictNormalHom_rayTowerArtinEquiv_self`: the map
  `lim_n Cl_{pⁿ 𝔣} →* Cl_𝔣` is surjective, and under the Artin isomorphisms it is restriction from
  `K(p^∞ 𝔣)` to `K(𝔣)`.
* `TauCeti.ClassFieldTheory.restrictNormalHom_inclusion_rayTowerField_surjective` and
  `TauCeti.ClassFieldTheory.restrictNormalHom_inclusion_rayTowerArtinEquiv`: for `𝔣 ∣ 𝔣'`,
  restriction from `K(p^∞ 𝔣')` to `K(p^∞ 𝔣)` is surjective and is the transition map of the
  inverse limits of ray class groups.

## References

* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004), §15.1.
* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, Ann. of Math. 203 (2026), §2.1.1.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §6.
-/

public noncomputable section

open IntermediateField IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p]

/-! ### The moduli `pⁿ 𝔣` -/

/-- The modulus `pⁿ 𝔣` of `K`: the product of the modulus `(pⁿ)` with `𝔣`. -/
@[expose] def rayTowerModulus (𝔣 : Modulus K) (n : ℕ) : Modulus K :=
  Modulus.spanNat K (p ^ n) * 𝔣

theorem rayTowerModulus_def (𝔣 : Modulus K) (n : ℕ) :
    rayTowerModulus p 𝔣 n = Modulus.spanNat K (p ^ n) * 𝔣 :=
  (rfl)

/-- The modulus `p⁰ 𝔣` is `𝔣`. -/
@[simp]
theorem rayTowerModulus_zero (𝔣 : Modulus K) : rayTowerModulus p 𝔣 0 = 𝔣 := by
  simp [rayTowerModulus_def]

/-- The modulus `pⁿ⁺¹ 𝔣` is `(p) · pⁿ 𝔣`. -/
theorem rayTowerModulus_succ (𝔣 : Modulus K) (n : ℕ) :
    rayTowerModulus p 𝔣 (n + 1) = Modulus.spanNat K p * rayTowerModulus p 𝔣 n := by
  ext <;> simp [rayTowerModulus_def, pow_succ', ← Ideal.span_singleton_mul_span_singleton,
    mul_assoc]

/-- The modulus `pⁿ 𝔣` has the infinite part of `𝔣`. -/
@[simp]
theorem rayTowerModulus_infinitePart (𝔣 : Modulus K) (n : ℕ) :
    (rayTowerModulus p 𝔣 n).infinitePart = 𝔣.infinitePart := by
  rw [rayTowerModulus_def, Modulus.mul_infinitePart, Modulus.spanNat_infinitePart]
  -- The product of moduli forms this union with `Classical.decEq`, so we pass that instance.
  exact @Finset.empty_union _ (Classical.decEq _) 𝔣.infinitePart

/-- `𝔣` divides `pⁿ 𝔣`. -/
theorem dvd_rayTowerModulus (𝔣 : Modulus K) (n : ℕ) : 𝔣 ∣ rayTowerModulus p 𝔣 n :=
  Modulus.dvd_mul_left 𝔣 _

/-- The exponent of a finite place `v` in `pⁿ 𝔣` is `n` times its exponent in `(p)` plus its
exponent in `𝔣`. -/
theorem rayTowerModulus_exponent (𝔣 : Modulus K) (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) :
    (rayTowerModulus p 𝔣 n).exponent v = n * (Modulus.spanNat K p).exponent v + 𝔣.exponent v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rayTowerModulus_succ, Modulus.exponent_mul, ih]
    ring

/-- `pᵐ 𝔣` divides `pⁿ 𝔣` for `m ≤ n`. -/
theorem rayTowerModulus_dvd_rayTowerModulus (𝔣 : Modulus K) {m n : ℕ} (h : m ≤ n) :
    rayTowerModulus p 𝔣 m ∣ rayTowerModulus p 𝔣 n :=
  Modulus.mul_dvd_mul (Modulus.spanNat_dvd_spanNat_iff.mpr (pow_dvd_pow p h))
    (Modulus.dvd_refl 𝔣)

/-- `pⁿ 𝔣` divides `pⁿ 𝔣'` for `𝔣 ∣ 𝔣'`. -/
theorem rayTowerModulus_dvd_rayTowerModulus_of_dvd {𝔣 𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') (n : ℕ) :
    rayTowerModulus p 𝔣 n ∣ rayTowerModulus p 𝔣' n :=
  Modulus.mul_dvd_mul (Modulus.dvd_refl _) h

/-! ### The field `K(p^∞ 𝔣)` -/

/-- **The ray class field of modulus `p^∞ 𝔣`**: the union `K(p^∞ 𝔣) = ⋃ₙ K(pⁿ 𝔣)` of the ray class
fields of the moduli `pⁿ 𝔣` (`mem_rayTowerField_iff`), as an intermediate field of `Kˢ / K`. -/
def rayTowerField (𝔣 : Modulus K) : IntermediateField K (SeparableClosure K) :=
  ⨆ n, rayClassField (rayTowerModulus p 𝔣 n)

theorem rayTowerField_def (𝔣 : Modulus K) :
    rayTowerField p 𝔣 = ⨆ n, rayClassField (rayTowerModulus p 𝔣 n) :=
  (rfl)

variable (𝔣 : Modulus K)

/-- The ray class fields `K(pⁿ 𝔣)` increase with `n`. -/
theorem monotone_rayClassField_rayTowerModulus :
    Monotone fun n ↦ rayClassField (rayTowerModulus p 𝔣 n) := fun _ _ h ↦
  rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h)

/-- Each `K(pⁿ 𝔣)` lies in `K(p^∞ 𝔣)`. -/
theorem rayClassField_le_rayTowerField (n : ℕ) :
    rayClassField (rayTowerModulus p 𝔣 n) ≤ rayTowerField p 𝔣 :=
  le_iSup (fun n ↦ rayClassField (rayTowerModulus p 𝔣 n)) n

/-- The ray class field of `𝔣` lies in `K(p^∞ 𝔣)`. -/
theorem rayClassField_le_rayTowerField_self : rayClassField 𝔣 ≤ rayTowerField p 𝔣 := by
  simpa using rayClassField_le_rayTowerField p 𝔣 0

/-- `K(p^∞ 𝔣)` is contained in an intermediate field exactly when every `K(pⁿ 𝔣)` is. -/
theorem rayTowerField_le_iff {E : IntermediateField K (SeparableClosure K)} :
    rayTowerField p 𝔣 ≤ E ↔ ∀ n, rayClassField (rayTowerModulus p 𝔣 n) ≤ E :=
  iSup_le_iff

/-- **`K(p^∞ 𝔣)` is the union of the `K(pⁿ 𝔣)`**: an element lies in it exactly when it lies in
some `K(pⁿ 𝔣)`. -/
theorem mem_rayTowerField_iff {x : SeparableClosure K} :
    x ∈ rayTowerField p 𝔣 ↔ ∃ n, x ∈ rayClassField (rayTowerModulus p 𝔣 n) :=
  mem_iSup_of_directed (monotone_rayClassField_rayTowerModulus p 𝔣).directed_le

/-- `K(p^∞ 𝔣)` grows with `𝔣`: if `𝔣 ∣ 𝔣'`, then `K(p^∞ 𝔣) ≤ K(p^∞ 𝔣')`. -/
theorem rayTowerField_mono {𝔣 𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    rayTowerField p 𝔣 ≤ rayTowerField p 𝔣' :=
  (rayTowerField_le_iff p 𝔣).mpr fun n ↦
    (rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)).trans
      (rayClassField_le_rayTowerField p 𝔣' n)

/-- **`K(p^∞ 𝔣)` is an abelian extension of `K`**, as a compositum of abelian extensions. -/
instance isAbelianGalois_rayTowerField : IsAbelianGalois K (rayTowerField p 𝔣) :=
  isAbelianGalois_iSup _

/-- Two automorphisms of `K(p^∞ 𝔣)` agree once their restrictions to every `K(pⁿ 𝔣)` agree. -/
theorem algEquiv_ext_rayTowerField {σ τ : Gal(rayTowerField p 𝔣/K)}
    (h : ∀ n, (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom τ) :
    σ = τ :=
  restrictNormalHomISupPi_injective _ <| funext fun n ↦
    (restrictNormalHomISupPi_apply _ σ n).trans
      ((h n).trans (restrictNormalHomISupPi_apply _ τ n).symm)

open Topology in
/-- **The profinite topology of `Gal(K(p^∞ 𝔣)/K)` is the inverse-limit topology**: the kernels of
restriction to the ray class fields `K(pⁿ 𝔣)` form a basis of neighbourhoods of the identity in
the Krull topology. -/
theorem hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField :
    (𝓝 (1 : Gal(rayTowerField p 𝔣/K))).HasBasis (fun _ : ℕ ↦ True) fun n ↦
      ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom.ker :
        Set Gal(rayTowerField p 𝔣/K)) :=
  hasBasis_nhds_one_ker_restrictNormalHom_iSup
    (monotone_rayClassField_rayTowerModulus p 𝔣).directed_le

/-- The automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` form an open subgroup. -/
theorem isOpen_ker_restrictNormalHom_rayTowerField (m : ℕ) :
    IsOpen ((inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker :
      Set Gal(rayTowerField p 𝔣/K)) :=
  Subgroup.isOpen_of_mem_nhds _
    ((hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField p 𝔣).mem_of_mem trivial)

/-- The automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` form a compact group. -/
instance compactSpace_ker_restrictNormalHom_rayTowerField (m : ℕ) :
    CompactSpace (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker :=
  isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen _ (isOpen_ker_restrictNormalHom_rayTowerField p 𝔣 m)).isCompact

/-! ### The Artin isomorphism with the inverse limit of ray class groups -/

/-- **The tower of ray class groups** `Cl_𝔣 ← Cl_{p 𝔣} ← Cl_{p² 𝔣} ← ⋯` along the transition maps
`classMap`. Its limit `(rayTowerClassGroupTower p 𝔣).lim` is the inverse limit `lim_n Cl_{pⁿ 𝔣}`. -/
def rayTowerClassGroupTower : GroupTower fun n ↦ RayClassGroup (rayTowerModulus p 𝔣 n) :=
  fun n ↦ classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ)

@[simp]
theorem rayTowerClassGroupTower_apply (n : ℕ) (x : RayClassGroup (rayTowerModulus p 𝔣 (n + 1))) :
    rayTowerClassGroupTower p 𝔣 n x =
      classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 n.le_succ) x :=
  (rfl)

/-- The coordinates of an element of the inverse limit `lim_n Cl_{pⁿ 𝔣}` are compatible along every
`m ≤ n`, not only along consecutive indices. -/
theorem classMap_rayTowerClassGroupTower_lim (x : (rayTowerClassGroupTower p 𝔣).lim) {m n : ℕ}
    (h : m ≤ n) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h) (x.val n) = x.val m := by
  induction n, h using Nat.le_induction with
  | base => exact classMap_refl_apply _ _
  | succ n hmn ih =>
    rw [← ih, ← (rayTowerClassGroupTower p 𝔣).map_coe_succ n x, rayTowerClassGroupTower_apply,
      classMap_classMap]

/-- Restriction from `K(p^∞ 𝔣)` to the ray class fields `K(pⁿ 𝔣)`, read in the ray class groups
through the Artin isomorphisms, lands in the inverse limit. Its inverse is
`rayTowerArtinEquiv p 𝔣`. -/
private def toRayTowerClassGroupLimit :
    Gal(rayTowerField p 𝔣/K) →* (rayTowerClassGroupTower p 𝔣).lim :=
  (rayTowerClassGroupTower p 𝔣).lift
    (fun n ↦ ((rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).symm.toMonoidHom).comp
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom)
    fun n σ ↦ (rayClassArtinEquiv _).injective <| by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rayTowerClassGroupTower_apply]
      rw [← restrictNormalHom_inclusion_rayClassArtinEquiv]
      simp only [MulEquiv.apply_symm_apply, restrictNormalHom_inclusion_restrictNormalHom_inclusion]

private theorem rayClassArtinEquiv_toRayTowerClassGroupLimit (σ : Gal(rayTowerField p 𝔣/K))
    (n : ℕ) :
    rayClassArtinEquiv (rayTowerModulus p 𝔣 n) ((toRayTowerClassGroupLimit p 𝔣 σ).val n) =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ := by
  rw [toRayTowerClassGroupLimit, GroupTower.coe_lift_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

private theorem bijective_toRayTowerClassGroupLimit :
    Function.Bijective (toRayTowerClassGroupLimit p 𝔣) := by
  refine ⟨fun σ τ hστ ↦ algEquiv_ext_rayTowerField p 𝔣 fun n ↦ ?_, fun x ↦ ?_⟩
  · rw [← rayClassArtinEquiv_toRayTowerClassGroupLimit, hστ,
      rayClassArtinEquiv_toRayTowerClassGroupLimit]
  -- The Artin symbols of the coordinates of `x` are compatible automorphisms of the increasing
  -- family `K(pⁿ 𝔣)`, so they glue to an automorphism of the union.
  obtain ⟨σ, hσ⟩ := exists_restrictNormalHomISupPi_eq_of_monotone
    (monotone_rayClassField_rayTowerModulus p 𝔣)
    (σ := fun n ↦ rayClassArtinEquiv _ (x.val n)) fun m n h ↦ by
      rw [restrictNormalHom_inclusion_rayClassArtinEquiv
        (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h), classMap_rayTowerClassGroupTower_lim p 𝔣 x h]
  refine ⟨σ, Subtype.ext (funext fun n ↦ (rayClassArtinEquiv _).injective ?_)⟩
  exact (rayClassArtinEquiv_toRayTowerClassGroupLimit p 𝔣 σ n).trans
    ((restrictNormalHomISupPi_apply _ σ n).symm.trans (congrFun hσ n))

/-- **The Artin isomorphism of the ray class field of modulus `p^∞ 𝔣`**: the Artin maps of the ray
class fields `K(pⁿ 𝔣)` identify the inverse limit `lim_n Cl_{pⁿ 𝔣}` of the ray class groups with
`Gal(K(p^∞ 𝔣)/K)`. The automorphism attached to a compatible family `x` restricts on each
`K(pⁿ 𝔣)` to the Artin symbol of the `n`-th coordinate of `x`
(`restrictNormalHom_rayTowerArtinEquiv`). -/
def rayTowerArtinEquiv : (rayTowerClassGroupTower p 𝔣).lim ≃* Gal(rayTowerField p 𝔣/K) :=
  (MulEquiv.ofBijective _ (bijective_toRayTowerClassGroupLimit p 𝔣)).symm

private theorem toRayTowerClassGroupLimit_rayTowerArtinEquiv
    (x : (rayTowerClassGroupTower p 𝔣).lim) :
    toRayTowerClassGroupLimit p 𝔣 (rayTowerArtinEquiv p 𝔣 x) = x :=
  (MulEquiv.ofBijective _ (bijective_toRayTowerClassGroupLimit p 𝔣)).apply_symm_apply x

/-- **The Artin isomorphism on restrictions**: the restriction of `rayTowerArtinEquiv p 𝔣 x` to
`K(pⁿ 𝔣)` is `rayClassArtinEquiv (pⁿ 𝔣) xₙ`. -/
@[simp]
theorem restrictNormalHom_rayTowerArtinEquiv (x : (rayTowerClassGroupTower p 𝔣).lim) (n : ℕ) :
    (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom
        (rayTowerArtinEquiv p 𝔣 x) =
      rayClassArtinEquiv (rayTowerModulus p 𝔣 n) (x.val n) := by
  rw [← rayClassArtinEquiv_toRayTowerClassGroupLimit, toRayTowerClassGroupLimit_rayTowerArtinEquiv]

/-- The `n`-th coordinate of `(rayTowerArtinEquiv p 𝔣).symm σ` is the ray class whose Artin symbol
is the restriction of `σ` to `K(pⁿ 𝔣)`. -/
@[simp]
theorem rayTowerArtinEquiv_symm_apply (σ : Gal(rayTowerField p 𝔣/K)) (n : ℕ) :
    ((rayTowerArtinEquiv p 𝔣).symm σ).val n =
      (rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).symm
        ((inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ) := by
  rw [MulEquiv.eq_symm_apply, ← restrictNormalHom_rayTowerArtinEquiv, MulEquiv.apply_symm_apply]

variable {p 𝔣} in
/-- The projections `lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` are surjective. -/
theorem proj_rayTowerClassGroupTower_surjective (m : ℕ) :
    Function.Surjective ((rayTowerClassGroupTower p 𝔣).proj m) := by
  intro c
  obtain ⟨σ, hσ⟩ := AlgHom.restrictNormalHom_surjective
    (inclusion (rayClassField_le_rayTowerField p 𝔣 m)) (rayClassArtinEquiv _ c)
  refine ⟨(rayTowerArtinEquiv p 𝔣).symm σ, ?_⟩
  rw [GroupTower.proj_apply, rayTowerArtinEquiv_symm_apply, hσ, MulEquiv.symm_apply_apply]

/-- **The map `lim_n Cl_{pⁿ 𝔣} →* Cl_𝔣`**: the class of the coordinate at level `0`, read in
`Cl_𝔣`. By `classMap_val_rayTowerClassGroupTower_lim` it is the image of the coordinate at any
level. -/
def rayTowerClassMap : (rayTowerClassGroupTower p 𝔣).lim →* RayClassGroup 𝔣 :=
  (classMap (dvd_rayTowerModulus p 𝔣 0)).comp ((rayTowerClassGroupTower p 𝔣).proj 0)

/-- The image in `Cl_𝔣` of the coordinate at any level `n` of a compatible family is its image
under `rayTowerClassMap`. -/
@[simp]
theorem classMap_val_rayTowerClassGroupTower_lim (x : (rayTowerClassGroupTower p 𝔣).lim)
    (n : ℕ) :
    classMap (dvd_rayTowerModulus p 𝔣 n) (x.val n) = rayTowerClassMap p 𝔣 x := by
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
  rw [← classMap_val_rayTowerClassGroupTower_lim p 𝔣 x 0,
    ← restrictNormalHom_inclusion_rayClassArtinEquiv, ← restrictNormalHom_rayTowerArtinEquiv,
    restrictNormalHom_inclusion_restrictNormalHom_inclusion]

variable {p 𝔣} in
/-- **The Artin isomorphism on kernels.** Under `rayTowerArtinEquiv p 𝔣`, the kernel of the
projection `lim_n Cl_{pⁿ 𝔣} → Cl_{pᵐ 𝔣}` is the kernel of restriction from `K(p^∞ 𝔣)` to
`K(pᵐ 𝔣)`. -/
theorem map_ker_proj_rayTowerArtinEquiv (m : ℕ) :
    ((rayTowerClassGroupTower p 𝔣).proj m).ker.map (rayTowerArtinEquiv p 𝔣).toMonoidHom =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  ext σ
  rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, GroupTower.proj_apply,
    rayTowerArtinEquiv_symm_apply, MulEquiv.map_eq_one_iff]

/-- The subgroups of automorphisms of `K(p^∞ 𝔣)` trivial on `K(pᵐ 𝔣)` decrease with `m`. -/
theorem antitone_ker_restrictNormalHom_rayTowerField :
    Antitone fun m ↦ (inclusion (rayClassField_le_rayTowerField p 𝔣 m)).restrictNormalHom.ker := by
  intro m n hmn
  beta_reduce
  rw [← map_ker_proj_rayTowerArtinEquiv, ← map_ker_proj_rayTowerArtinEquiv]
  refine Subgroup.map_mono fun x hx ↦ ?_
  rw [MonoidHom.mem_ker, GroupTower.proj_apply] at hx ⊢
  rw [← classMap_rayTowerClassGroupTower_lim p 𝔣 x hmn, hx, map_one]

/-! ### Changing `𝔣` -/

variable {p 𝔣}

/-- **The morphism of towers of ray class groups** for `𝔣 ∣ 𝔣'`: the transition maps
`classMap : Cl_{pⁿ 𝔣'} →* Cl_{pⁿ 𝔣}` at every level. Its `GroupTower.Hom.limMap` is the transition
map `lim_n Cl_{pⁿ 𝔣'} →* lim_n Cl_{pⁿ 𝔣}` of the inverse limits. -/
def rayTowerClassGroupTowerHom {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    GroupTower.Hom (rayTowerClassGroupTower p 𝔣') (rayTowerClassGroupTower p 𝔣) where
  app n := classMap (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)
  comm n x := by simp

@[simp]
theorem rayTowerClassGroupTowerHom_app {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') (n : ℕ) :
    (rayTowerClassGroupTowerHom (p := p) h).app n =
      classMap (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n) :=
  (rfl)

/-- **Restriction between the fields `K(p^∞ 𝔣)` is surjective**: for `𝔣 ∣ 𝔣'`, every automorphism
of `K(p^∞ 𝔣)` is the restriction of one of `K(p^∞ 𝔣')`. -/
theorem restrictNormalHom_inclusion_rayTowerField_surjective {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    Function.Surjective (inclusion (rayTowerField_mono p h)).restrictNormalHom :=
  AlgHom.restrictNormalHom_surjective _

/-- **Restriction between the fields `K(p^∞ 𝔣)` is the transition map of ray class groups**: for
`𝔣 ∣ 𝔣'`, restricting `rayTowerArtinEquiv p 𝔣' x` to `K(p^∞ 𝔣)` gives the automorphism attached
to the image of `x` under the transition map `(rayTowerClassGroupTowerHom h).limMap`. -/
@[simp]
theorem restrictNormalHom_inclusion_rayTowerArtinEquiv {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣')
    (x : (rayTowerClassGroupTower p 𝔣').lim) :
    (inclusion (rayTowerField_mono p h)).restrictNormalHom (rayTowerArtinEquiv p 𝔣' x) =
      rayTowerArtinEquiv p 𝔣 ((rayTowerClassGroupTowerHom h).limMap x) := by
  refine algEquiv_ext_rayTowerField p 𝔣 fun n ↦ ?_
  -- Both sides restrict on `K(pⁿ 𝔣)` to the Artin symbol of `classMap xₙ`; on the left, restrict
  -- through `K(pⁿ 𝔣')`.
  have hn : rayClassField (rayTowerModulus p 𝔣 n) ≤ rayClassField (rayTowerModulus p 𝔣' n) :=
    rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)
  rw [restrictNormalHom_inclusion_restrictNormalHom_inclusion, restrictNormalHom_rayTowerArtinEquiv,
    GroupTower.Hom.coe_limMap_apply, rayTowerClassGroupTowerHom_app,
    ← restrictNormalHom_inclusion_rayClassArtinEquiv, ← restrictNormalHom_rayTowerArtinEquiv,
    restrictNormalHom_inclusion_restrictNormalHom_inclusion hn
      (rayClassField_le_rayTowerField p 𝔣' n)]

end TauCeti.ClassFieldTheory
