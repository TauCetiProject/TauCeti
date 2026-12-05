/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.DirectedComposita
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Tower
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
import TauCeti.FieldTheory.Galois.Abelian.Basic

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
* `TauCeti.ClassFieldTheory.rayTowerClassGroupLimit p 𝔣`: the inverse limit of the ray class
  groups `Cl_{pⁿ 𝔣}`, as the subgroup of compatible families in their product.
* `TauCeti.ClassFieldTheory.rayTowerArtinEquiv p 𝔣`: the Artin isomorphism
  `lim_n Cl_{pⁿ 𝔣} ≃* Gal(K(p^∞ 𝔣)/K)`.
* `TauCeti.ClassFieldTheory.rayTowerClassGroupLimitMap h`: for `h : 𝔣 ∣ 𝔣'`, the transition map
  `lim_n Cl_{pⁿ 𝔣'} →* lim_n Cl_{pⁿ 𝔣}`, compatible with identities and composition.

## Main results

* `TauCeti.ClassFieldTheory.mem_rayTowerField_iff`: `K(p^∞ 𝔣)` is the union of the `K(pⁿ 𝔣)`.
* `TauCeti.ClassFieldTheory.isAbelianGalois_rayTowerField`: `K(p^∞ 𝔣)` is abelian over `K`.
* `TauCeti.ClassFieldTheory.hasBasis_nhds_one_ker_restrictNormalHom_rayTowerField`: the kernels
  of restriction to the `K(pⁿ 𝔣)` form a basis of neighbourhoods of the identity, so that the
  Krull topology of `Gal(K(p^∞ 𝔣)/K)` is the inverse-limit topology.
* `TauCeti.ClassFieldTheory.restrictNormalHom_rayTowerArtinEquiv`: the restriction of
  `rayTowerArtinEquiv p 𝔣 x` to `K(pⁿ 𝔣)` is the Artin symbol of the `n`-th coordinate of `x`.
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

open IntermediateField NumberField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [NeZero p]

/-! ### The moduli `pⁿ 𝔣` -/

/-- The modulus `pⁿ 𝔣` of `K`: the product of the modulus `(pⁿ)` with `𝔣`. -/
def rayTowerModulus (𝔣 : Modulus K) (n : ℕ) : Modulus K :=
  Modulus.spanNat K (p ^ n) * 𝔣

theorem rayTowerModulus_def (𝔣 : Modulus K) (n : ℕ) :
    rayTowerModulus p 𝔣 n = Modulus.spanNat K (p ^ n) * 𝔣 :=
  (rfl)

/-- The modulus `p⁰ 𝔣` is `𝔣`. -/
@[simp]
theorem rayTowerModulus_zero (𝔣 : Modulus K) : rayTowerModulus p 𝔣 0 = 𝔣 := by
  simp [rayTowerModulus_def]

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
    x ∈ rayTowerField p 𝔣 ↔ ∃ n, x ∈ rayClassField (rayTowerModulus p 𝔣 n) := by
  rw [← SetLike.mem_coe, rayTowerField_def,
    coe_iSup_of_directed (monotone_rayClassField_rayTowerModulus p 𝔣).directed_le,
    Set.mem_iUnion]
  rfl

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
  hasBasis_nhds_one_ker_restrictNormalHomISupPi
    (monotone_rayClassField_rayTowerModulus p 𝔣).directed_le

/-! ### The Artin isomorphism with the inverse limit of ray class groups -/

/-- **The inverse limit `lim_n Cl_{pⁿ 𝔣}` of ray class groups**: the families `(xₙ)` of ray classes
modulo `pⁿ 𝔣` compatible under the transition maps, `classMap (xₙ) = xₘ` for `m ≤ n`, as a
subgroup of the product of the ray class groups. -/
def rayTowerClassGroupLimit : Subgroup (∀ n, RayClassGroup (rayTowerModulus p 𝔣 n)) where
  carrier := {x | ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h) (x n) = x m}
  mul_mem' hx hy m n h := by simp [hx h, hy h]
  one_mem' m n h := by simp
  inv_mem' hx m n h := by simp [hx h]

theorem mem_rayTowerClassGroupLimit_iff {x : ∀ n, RayClassGroup (rayTowerModulus p 𝔣 n)} :
    x ∈ rayTowerClassGroupLimit p 𝔣 ↔ ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
      classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h) (x n) = x m :=
  Iff.rfl

/-- The coordinates of an element of `rayTowerClassGroupLimit p 𝔣` are compatible. -/
theorem classMap_rayTowerClassGroupLimit (x : rayTowerClassGroupLimit p 𝔣) {m n : ℕ}
    (h : m ≤ n) :
    classMap (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h) (x.val n) = x.val m :=
  x.property h

/-- Restriction from `K(p^∞ 𝔣)` to the ray class fields `K(pⁿ 𝔣)`, read in the ray class groups
through the Artin isomorphisms, lands in the inverse limit. Its inverse is
`rayTowerArtinEquiv p 𝔣`. -/
private def toRayTowerClassGroupLimit :
    Gal(rayTowerField p 𝔣/K) →* rayTowerClassGroupLimit p 𝔣 :=
  MonoidHom.codRestrict
    (MonoidHom.pi fun n ↦ ((rayClassArtinEquiv (rayTowerModulus p 𝔣 n)).symm.toMonoidHom).comp
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom)
    _ fun σ m n h ↦ (rayClassArtinEquiv _).injective <| by
      rw [MonoidHom.pi_apply, MonoidHom.pi_apply, ← restrictNormalHom_inclusion_rayClassArtinEquiv,
        MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
        restrictNormalHom_inclusion_restrictNormalHom_inclusion]

private theorem rayClassArtinEquiv_toRayTowerClassGroupLimit (σ : Gal(rayTowerField p 𝔣/K))
    (n : ℕ) :
    rayClassArtinEquiv (rayTowerModulus p 𝔣 n) ((toRayTowerClassGroupLimit p 𝔣 σ).val n) =
      (inclusion (rayClassField_le_rayTowerField p 𝔣 n)).restrictNormalHom σ :=
  MulEquiv.apply_symm_apply _ _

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
        (rayTowerModulus_dvd_rayTowerModulus p 𝔣 h), classMap_rayTowerClassGroupLimit p 𝔣 x h]
  refine ⟨σ, Subtype.ext (funext fun n ↦ (rayClassArtinEquiv _).injective ?_)⟩
  exact (rayClassArtinEquiv_toRayTowerClassGroupLimit p 𝔣 σ n).trans
    ((restrictNormalHomISupPi_apply _ σ n).symm.trans (congrFun hσ n))

/-- **The Artin isomorphism of the ray class field of modulus `p^∞ 𝔣`**: the Artin maps of the ray
class fields `K(pⁿ 𝔣)` identify the inverse limit `lim_n Cl_{pⁿ 𝔣}` of the ray class groups with
`Gal(K(p^∞ 𝔣)/K)`. The automorphism attached to a compatible family `x` restricts on each
`K(pⁿ 𝔣)` to the Artin symbol of the `n`-th coordinate of `x`
(`restrictNormalHom_rayTowerArtinEquiv`). -/
def rayTowerArtinEquiv : rayTowerClassGroupLimit p 𝔣 ≃* Gal(rayTowerField p 𝔣/K) :=
  (MulEquiv.ofBijective _ (bijective_toRayTowerClassGroupLimit p 𝔣)).symm

private theorem toRayTowerClassGroupLimit_rayTowerArtinEquiv (x : rayTowerClassGroupLimit p 𝔣) :
    toRayTowerClassGroupLimit p 𝔣 (rayTowerArtinEquiv p 𝔣 x) = x :=
  (MulEquiv.ofBijective _ (bijective_toRayTowerClassGroupLimit p 𝔣)).apply_symm_apply x

/-- **The Artin isomorphism on restrictions**: the restriction of `rayTowerArtinEquiv p 𝔣 x` to
`K(pⁿ 𝔣)` is `rayClassArtinEquiv (pⁿ 𝔣) xₙ`. -/
@[simp]
theorem restrictNormalHom_rayTowerArtinEquiv (x : rayTowerClassGroupLimit p 𝔣) (n : ℕ) :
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

/-! ### Changing `𝔣` -/

variable {p 𝔣}

/-- **The transition map of the inverse limits of ray class groups**: for `𝔣 ∣ 𝔣'`, the map
`lim_n Cl_{pⁿ 𝔣'} →* lim_n Cl_{pⁿ 𝔣}` applying `classMap` coordinatewise. -/
def rayTowerClassGroupLimitMap {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    rayTowerClassGroupLimit p 𝔣' →* rayTowerClassGroupLimit p 𝔣 :=
  MonoidHom.codRestrict
    ((MonoidHom.pi fun n ↦ (classMap (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)).comp
      (Pi.evalMonoidHom _ n)).comp (rayTowerClassGroupLimit p 𝔣').subtype)
    _ fun x m n hmn ↦ by
      simp [← classMap_rayTowerClassGroupLimit p 𝔣' x hmn]

@[simp]
theorem rayTowerClassGroupLimitMap_apply {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣')
    (x : rayTowerClassGroupLimit p 𝔣') (n : ℕ) :
    (rayTowerClassGroupLimitMap h x).val n =
      classMap (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n) (x.val n) :=
  (rfl)

/-- The transition map of the inverse limits at `𝔣 ∣ 𝔣` is the identity. -/
@[simp]
theorem rayTowerClassGroupLimitMap_refl :
    rayTowerClassGroupLimitMap (p := p) (Modulus.dvd_refl 𝔣) = MonoidHom.id _ := by
  ext x n
  simp

/-- The transition maps of the inverse limits compose along `𝔣 ∣ 𝔣' ∣ 𝔣''`. -/
theorem rayTowerClassGroupLimitMap_comp_rayTowerClassGroupLimitMap {𝔣' 𝔣'' : Modulus K}
    (h₁ : 𝔣 ∣ 𝔣') (h₂ : 𝔣' ∣ 𝔣'') :
    (rayTowerClassGroupLimitMap (p := p) h₁).comp (rayTowerClassGroupLimitMap h₂) =
      rayTowerClassGroupLimitMap (Modulus.dvd_trans h₁ h₂) := by
  ext x n
  simp

/-- **Restriction between the fields `K(p^∞ 𝔣)` is surjective**: for `𝔣 ∣ 𝔣'`, every automorphism
of `K(p^∞ 𝔣)` is the restriction of one of `K(p^∞ 𝔣')`. -/
theorem restrictNormalHom_inclusion_rayTowerField_surjective {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣') :
    Function.Surjective (inclusion (rayTowerField_mono p h)).restrictNormalHom :=
  AlgHom.restrictNormalHom_surjective _

/-- **Restriction between the fields `K(p^∞ 𝔣)` is the transition map of ray class groups**: for
`𝔣 ∣ 𝔣'`, restricting `rayTowerArtinEquiv p 𝔣' x` to `K(p^∞ 𝔣)` gives the automorphism attached
to `rayTowerClassGroupLimitMap h x`. -/
theorem restrictNormalHom_inclusion_rayTowerArtinEquiv {𝔣' : Modulus K} (h : 𝔣 ∣ 𝔣')
    (x : rayTowerClassGroupLimit p 𝔣') :
    (inclusion (rayTowerField_mono p h)).restrictNormalHom (rayTowerArtinEquiv p 𝔣' x) =
      rayTowerArtinEquiv p 𝔣 (rayTowerClassGroupLimitMap h x) := by
  refine algEquiv_ext_rayTowerField p 𝔣 fun n ↦ ?_
  -- Both sides restrict on `K(pⁿ 𝔣)` to the Artin symbol of `classMap xₙ`; on the left, restrict
  -- through `K(pⁿ 𝔣')`.
  have hn : rayClassField (rayTowerModulus p 𝔣 n) ≤ rayClassField (rayTowerModulus p 𝔣' n) :=
    rayClassField_mono (rayTowerModulus_dvd_rayTowerModulus_of_dvd p h n)
  rw [restrictNormalHom_inclusion_restrictNormalHom_inclusion, restrictNormalHom_rayTowerArtinEquiv,
    rayTowerClassGroupLimitMap_apply, ← restrictNormalHom_inclusion_rayClassArtinEquiv,
    ← restrictNormalHom_rayTowerArtinEquiv, restrictNormalHom_inclusion_restrictNormalHom_inclusion
      hn (rayClassField_le_rayTowerField p 𝔣' n)]

end TauCeti.ClassFieldTheory
