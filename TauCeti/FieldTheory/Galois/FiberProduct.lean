/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.FieldTheory.Galois.Restriction
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-!
# Galois groups of composita as fibre products

Let `E/F` be a finite Galois extension and let `K₁`, `K₂` be normal subextensions. Restricting
automorphisms of `E` gives a homomorphism `Gal(E/F) → Gal(K₁/F) × Gal(K₂/F)`. This file
identifies its image: a pair `(σ₁, σ₂)` comes from an automorphism of `E` exactly when `σ₁` and
`σ₂` agree on the elements that `K₁` and `K₂` have in common inside `E`. Consequently the map
is surjective exactly when `K₁` and `K₂` meet only in `F`.

For two finite Galois intermediate fields `K` and `L`, Mathlib's
`IntermediateField.restrictNormalHomSupProd` embeds the automorphism group of the compositum
`K ⊔ L` into `Gal(K/F) × Gal(L/F)`. Its range consists of the pairs with equal restrictions to
`K ⊓ L`, so `Gal(K ⊔ L / F)` is the fibre product `Gal(K/F) ×_{Gal(K ⊓ L / F)} Gal(L/F)`. More
generally, inside any normal extension `E/F` (possibly infinite or inseparable), a pair of
automorphisms of two normal intermediate fields `K` and `L` lifts to `Gal(E/F)` if and only if its
restrictions to `K ⊓ L` agree.

Those restriction maps to `K ⊓ L` are named with `AlgHom.restrictNormalHom` from
`TauCeti.FieldTheory.Galois.Restriction`. For abstract `K₁` and `K₂` the intersection lies in `E`
rather than in either of them, and the restriction maps to it are
`AlgHom.restrictNormalHomOfLE`.

## Main definitions and results

* `AlgEquiv.mem_range_restrictNormalHom_prod_restrictNormalHom_iff`: a pair of automorphisms of
  two normal subextensions of a finite Galois extension extends to the whole extension iff it
  agrees on common elements.
* `AlgEquiv.mem_range_restrictNormalHom_prod_iff_restrictNormalHomOfLE_eq`: equivalently, the
  pair has equal restrictions to the intersection of the two subextensions, so the image is the
  fibre product over the Galois group of that intersection.
* `AlgEquiv.restrictNormalHom_prod_restrictNormalHom_surjective_iff`: the joint restriction map is
  surjective iff the two subextensions meet in `F`.
* `IntermediateField.mem_range_restrictNormalHomSupProd_iff`: the Galois group of a compositum of
  two finite Galois intermediate fields is the fibre product over their intersection.
* `IntermediateField.restrictNormalHomSupProd_bijective_of_inf_eq_bot`: when the two fields meet
  in `F`, it is the full product.
* `IntermediateField.fixingSubgroup_inf_of_normal_right`: inside any normal extension `E/F`, the
  fixing subgroup of `K ⊓ L` is `K.fixingSubgroup ⊔ L.fixingSubgroup` whenever `L/F` is normal.
* `IntermediateField.mem_range_restrictNormalHom_prod_restrictNormalHom_iff`: inside any normal
  extension `E/F`, a pair of automorphisms of two normal intermediate fields `K` and `L` extends to
  `Gal(E/F)` iff its restrictions to `K ⊓ L` agree.
* `InfiniteGalois.fixingSubgroup_injective`: in a Galois extension, possibly infinite, an
  intermediate field is determined by its fixing subgroup.
* `AlgHom.restrictNormalHom_fixingSubgroup_injective_iff`,
  `AlgHom.restrictNormalHom_fixingSubgroup_surjective_iff`: in a Galois extension `E/F`,
  restriction to a normal subfield `K` on the subgroup fixing `M` is injective iff `K ⊔ M = E`,
  and surjective iff `K ⊓ M = F`.
* `IntermediateField.fixingSubgroupRestrictEquiv`: for Galois intermediate fields `S` and `B`
  meeting in `F`, restriction identifies the subgroup of `Gal(S ⊔ B / F)` fixing `B` with
  `Gal(S/F)`.

## References

* S. Lang, *Algebra*, Chapter VI, §1.
-/

public section

open IntermediateField

namespace AlgEquiv

section FiberProduct

variable {F E K₁ K₂ : Type*} [Field F] [Field E] [Field K₁] [Field K₂]
  [Algebra F E] [Algebra F K₁] [Algebra F K₂] [Algebra K₁ E] [Algebra K₂ E]
  [IsScalarTower F K₁ E] [IsScalarTower F K₂ E] [Normal F K₁] [Normal F K₂]

/-- **Galois groups of composita as fibre products.** In a finite Galois extension `E/F` with
normal subextensions `K₁` and `K₂`, a pair `(σ₁, σ₂)` of automorphisms is the restriction of a
single automorphism of `E` if and only if `σ₁` and `σ₂` agree on the elements common to `K₁` and
`K₂` inside `E`. -/
theorem mem_range_restrictNormalHom_prod_restrictNormalHom_iff
    [FiniteDimensional F E] [IsGalois F E] (σ₁ : Gal(K₁/F)) (σ₂ : Gal(K₂/F)) :
    (σ₁, σ₂) ∈ ((restrictNormalHom (F := F) (K₁ := E) K₁).prod
        (restrictNormalHom (F := F) (K₁ := E) K₂)).range ↔
      ∀ x₁ x₂, algebraMap K₁ E x₁ = algebraMap K₂ E x₂ →
        algebraMap K₁ E (σ₁ x₁) = algebraMap K₂ E (σ₂ x₂) := by
  constructor
  · rintro ⟨g, hg⟩ x₁ x₂ hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hg
    simpa only [MonoidHom.prod_apply, restrictNormalHom, MonoidHom.mk'_apply,
      restrictNormal_commutes] using congrArg g hx
  intro h
  obtain ⟨a, rfl⟩ := restrictNormalHom_surjective (F := F) (K₁ := K₁) E σ₁
  obtain ⟨b, rfl⟩ := restrictNormalHom_surjective (F := F) (K₁ := K₂) E σ₂
  -- `a⁻¹ * b` fixes the common part of `K₁` and `K₂`, so it factors through the two kernels.
  have hab : a⁻¹ * b ∈ (restrictNormalHom (F := F) (K₁ := E) K₁).ker ⊔
      (restrictNormalHom (F := F) (K₁ := E) K₂).ker := by
    rw [ker_restrictNormalHom, ker_restrictNormalHom, ← fixingSubgroup_inf,
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    simp only [IntermediateField.mem_inf, AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom'] at hx
    obtain ⟨⟨x₁, rfl⟩, ⟨x₂, hx⟩⟩ := hx
    have hb : b (algebraMap K₂ E x₂) = a (algebraMap K₁ E x₁) := by
      simpa only [restrictNormalHom, MonoidHom.mk'_apply,
        restrictNormal_commutes] using (h _ _ hx.symm).symm
    calc (a⁻¹ * b) (algebraMap K₁ E x₁) = a⁻¹ (b (algebraMap K₂ E x₂)) := by
          rw [mul_apply, hx]
      _ = algebraMap K₁ E x₁ := by rw [hb, aut_inv, symm_apply_apply]
  obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 hab
  refine ⟨a * y, Prod.ext ?_ ?_⟩
  · simp [(MonoidHom.mem_ker).1 hy]
  · have hyz' : a * y = b * z⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, hyz, mul_inv_cancel_left]
    rw [hyz']
    simp [(MonoidHom.mem_ker).1 hz]

/-- The joint restriction map to two normal subextensions of a finite Galois extension is surjective
if and only if the two subextensions meet only in the base field. -/
theorem restrictNormalHom_prod_restrictNormalHom_surjective_iff
    [FiniteDimensional F E] [IsGalois F E] :
    Function.Surjective ((restrictNormalHom (F := F) (K₁ := E) K₁).prod
        (restrictNormalHom (F := F) (K₁ := E) K₂)) ↔
      (IsScalarTower.toAlgHom F K₁ E).fieldRange ⊓ (IsScalarTower.toAlgHom F K₂ E).fieldRange =
        ⊥ := by
  rw [← MonoidHom.range_eq_top]
  constructor
  · intro htop
    refine eq_bot_iff.2 ?_
    intro x hx
    simp only [IntermediateField.mem_inf, AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom'] at hx
    obtain ⟨⟨x₁, rfl⟩, ⟨x₂, hx⟩⟩ := hx
    -- The restriction of any `g` to `K₁` pairs with the identity of `K₂`, so `g` fixes the element.
    refine (IsGalois.mem_bot_iff_fixed _).2 fun g ↦ ?_
    have hg := (mem_range_restrictNormalHom_prod_restrictNormalHom_iff
      (restrictNormalHom (F := F) (K₁ := E) K₁ g) 1).1
        (htop ▸ Subgroup.mem_top _) x₁ x₂ hx.symm
    simpa only [restrictNormalHom, MonoidHom.mk'_apply,
      restrictNormal_commutes, one_apply, hx] using hg
  · intro hbot
    refine eq_top_iff.2 fun ⟨σ₁, σ₂⟩ _ ↦ ?_
    refine (mem_range_restrictNormalHom_prod_restrictNormalHom_iff σ₁ σ₂).2
      fun x₁ x₂ hx ↦ ?_
    have hmem : algebraMap K₁ E x₁ ∈ (⊥ : IntermediateField F E) :=
      hbot ▸ ⟨⟨x₁, rfl⟩, ⟨x₂, hx.symm⟩⟩
    obtain ⟨c, hc⟩ := mem_bot.1 hmem
    have h₁ : x₁ = algebraMap F K₁ c :=
      (algebraMap K₁ E).injective (by rw [← hc, IsScalarTower.algebraMap_apply F K₁ E])
    have h₂ : x₂ = algebraMap F K₂ c :=
      (algebraMap K₂ E).injective (by rw [← hx, ← hc, IsScalarTower.algebraMap_apply F K₂ E])
    rw [h₁, h₂, commutes, commutes, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]

/-- **Galois groups of composita as fibre products over the common part.** In a finite Galois
extension `E/F` with normal subextensions `K₁` and `K₂`, a pair `(σ₁, σ₂)` of automorphisms is
the restriction of a single automorphism of `E` if and only if `σ₁` and `σ₂` have the same
restriction to the intersection of `K₁` and `K₂` inside `E`. So the image of `Gal(E/F)` in
`Gal(K₁/F) × Gal(K₂/F)` is the fibre product over `Gal((K₁ ∩ K₂)/F)` of the two restriction maps
`AlgHom.restrictNormalHomOfLE`. -/
theorem mem_range_restrictNormalHom_prod_iff_restrictNormalHomOfLE_eq
    [FiniteDimensional F E] [IsGalois F E] (σ₁ : Gal(K₁/F)) (σ₂ : Gal(K₂/F)) :
    (σ₁, σ₂) ∈ ((restrictNormalHom (F := F) (K₁ := E) K₁).prod
        (restrictNormalHom (F := F) (K₁ := E) K₂)).range ↔
      (IsScalarTower.toAlgHom F K₁ E).restrictNormalHomOfLE
          (inf_le_left : _ ⊓ (IsScalarTower.toAlgHom F K₂ E).fieldRange ≤ _) σ₁ =
        (IsScalarTower.toAlgHom F K₂ E).restrictNormalHomOfLE
          (inf_le_right : (IsScalarTower.toAlgHom F K₁ E).fieldRange ⊓ _ ≤ _) σ₂ := by
  rw [mem_range_restrictNormalHom_prod_restrictNormalHom_iff]
  constructor
  · intro h
    ext z
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := z.property
    rw [AlgHom.coe_restrictNormalHomOfLE_apply _ _ _ hx₁,
      AlgHom.coe_restrictNormalHomOfLE_apply _ _ _ hx₂]
    exact h x₁ x₂ (hx₁.trans hx₂.symm)
  · intro h x₁ x₂ hx
    let z : ↥((IsScalarTower.toAlgHom F K₁ E).fieldRange ⊓
        (IsScalarTower.toAlgHom F K₂ E).fieldRange) :=
      ⟨algebraMap K₁ E x₁, ⟨x₁, rfl⟩, ⟨x₂, hx.symm⟩⟩
    have h₁ := AlgHom.coe_restrictNormalHomOfLE_apply _ inf_le_left σ₁ (y := z) rfl
    have h₂ := AlgHom.coe_restrictNormalHomOfLE_apply _ inf_le_right σ₂ (y := z) hx.symm
    rw [h] at h₁
    exact h₁.symm.trans h₂

end FiberProduct

end AlgEquiv

namespace IntermediateField

section Compositum

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (K L : IntermediateField F E)
  [IsGalois F K] [IsGalois F L] [FiniteDimensional F K] [FiniteDimensional F L]

/-- **The Galois group of a compositum is a fibre product.** For finite Galois intermediate fields
`K` and `L`, the image of `Gal(K ⊔ L / F)` in `Gal(K/F) × Gal(L/F)` under
`IntermediateField.restrictNormalHomSupProd` consists of the pairs whose restrictions to `K ⊓ L`
agree. Since `restrictNormalHomSupProd` is injective, `Gal(K ⊔ L / F)` is the fibre product
`Gal(K/F) ×_{Gal(K ⊓ L / F)} Gal(L/F)`. -/
theorem mem_range_restrictNormalHomSupProd_iff (σ : Gal(K/F))
    (τ : Gal(L/F)) :
    (σ, τ) ∈ (restrictNormalHomSupProd K L).range ↔
      (inclusion (inf_le_left : K ⊓ L ≤ K)).restrictNormalHom σ =
        (inclusion (inf_le_right : K ⊓ L ≤ L)).restrictNormalHom τ := by
  let : Algebra K ↑(K ⊔ L) := (inclusion le_sup_left).toAlgebra
  let : Algebra L ↑(K ⊔ L) := (inclusion le_sup_right).toAlgebra
  have : IsGalois F ↑(K ⊔ L) := ⟨⟩
  -- `restrictNormalHomSupProd K L` is the joint restriction map for the compositum `K ⊔ L`.
  refine (AlgEquiv.mem_range_restrictNormalHom_prod_restrictNormalHom_iff σ τ).trans ?_
  have key₁ (x : ↥(K ⊓ L)) :
      (((inclusion (inf_le_left : K ⊓ L ≤ K)).restrictNormalHom σ x : ↥(K ⊓ L)) : E) =
        (σ (inclusion inf_le_left x) : E) :=
    congrArg Subtype.val ((inclusion (inf_le_left : K ⊓ L ≤ K)).restrictNormalHom_commutes σ x)
  have key₂ (x : ↥(K ⊓ L)) :
      (((inclusion (inf_le_right : K ⊓ L ≤ L)).restrictNormalHom τ x : ↥(K ⊓ L)) : E) =
        (τ (inclusion inf_le_right x) : E) :=
    congrArg Subtype.val ((inclusion (inf_le_right : K ⊓ L ≤ L)).restrictNormalHom_commutes τ x)
  constructor
  · intro h
    ext x
    rw [key₁, key₂]
    exact congrArg Subtype.val (h _ _ rfl)
  · intro h x₁ x₂ hx
    have hx' : (x₁ : E) = x₂ := congrArg Subtype.val hx
    -- `x₁` and `x₂` are the same element of `K ⊓ L`, seen in `K` and in `L`.
    let m : ↥(K ⊓ L) := ⟨x₁, x₁.property, hx' ▸ x₂.property⟩
    have hm₂ : inclusion (inf_le_right : K ⊓ L ≤ L) m = x₂ := Subtype.ext hx'
    have hm := key₁ m
    rw [h, key₂, hm₂] at hm
    exact Subtype.ext hm.symm

/-- **Automorphisms of finite Galois fields meeting in `F` extend to the compositum.** If
`K ⊓ L = ⊥`, the restriction map `Gal(K ⊔ L / F) → Gal(K/F) × Gal(L/F)` is bijective. -/
theorem restrictNormalHomSupProd_bijective_of_inf_eq_bot (h : K ⊓ L = ⊥) :
    Function.Bijective (restrictNormalHomSupProd K L) := by
  refine ⟨restrictNormalHomSupProd_injective K L, fun ⟨σ, τ⟩ ↦ ?_⟩
  refine (mem_range_restrictNormalHomSupProd_iff K L σ τ).2 (AlgEquiv.ext fun x ↦ ?_)
  obtain ⟨c, hc⟩ := mem_bot.1 (show (x : E) ∈ (⊥ : IntermediateField F E) from h ▸ x.property)
  rw [show x = algebraMap F _ c from Subtype.ext hc.symm, AlgEquiv.commutes, AlgEquiv.commutes]

end Compositum

section NormalAmbient

open scoped Pointwise

/-- **The fixing subgroup of an intersection with a normal intermediate field.** In any normal
extension `E/F` (possibly infinite or inseparable), for intermediate fields `K` and `L` with `L/F`
normal, the automorphisms fixing `K ⊓ L` pointwise form the subgroup `K.fixingSubgroup ⊔
L.fixingSubgroup`. Unlike `IntermediateField.fixingSubgroup_inf`, neither finiteness nor
separability is assumed; normality of `L/F` makes the product of the two compact fixing subgroups a
closed subgroup of `Gal(E/F)`. -/
theorem fixingSubgroup_inf_of_normal_right
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Normal F E]
    (K L : IntermediateField F E) [Normal F L] :
    (K ⊓ L).fixingSubgroup = K.fixingSubgroup ⊔ L.fixingSubgroup := by
  have : T2Space Gal(E/F) := krullTopology_t2
  have hcl :
      IsClosed ((K.fixingSubgroup ⊔ L.fixingSubgroup : Subgroup Gal(E/F)) : Set Gal(E/F)) := by
    rw [Subgroup.mul_normal]
    exact ((fixingSubgroup_isClosed_of_isAlgebraic K).isCompact.mul
      (fixingSubgroup_isClosed_of_isAlgebraic L).isCompact).isClosed
  have hsep :
      (fixedField K.fixingSubgroup ⊓ fixedField L.fixingSubgroup) ⊓ separableClosure F E =
        (K ⊓ L) ⊓ separableClosure F E := by
    calc (fixedField K.fixingSubgroup ⊓ fixedField L.fixingSubgroup) ⊓ separableClosure F E
      _ = (fixedField (K ⊓ separableClosure F E).fixingSubgroup ⊓ separableClosure F E) ⊓
            (fixedField (L ⊓ separableClosure F E).fixingSubgroup ⊓ separableClosure F E) := by
            rw [fixingSubgroup_inf_separableClosure K, fixingSubgroup_inf_separableClosure L]
            ac_rfl
      _ = (K ⊓ separableClosure F E) ⊓ (L ⊓ separableClosure F E) := by
            rw [fixedField_fixingSubgroup_inf_separableClosure inf_le_right,
              fixedField_fixingSubgroup_inf_separableClosure inf_le_right]
      _ = (K ⊓ L) ⊓ separableClosure F E := by ac_rfl
  rw [← TauCeti.fixingSubgroup_fixedField hcl, Subgroup.fixedField_sup,
    ← fixingSubgroup_inf_separableClosure
      (fixedField K.fixingSubgroup ⊓ fixedField L.fixingSubgroup),
    hsep, fixingSubgroup_inf_separableClosure]

/-- **Joint restriction to two normal intermediate fields of a normal extension.** For any normal
extension `E/F` (possibly infinite or inseparable) and normal intermediate fields `K` and `L`
(possibly infinite-dimensional or inseparable over `F`), a pair `(σ, τ) ∈ Gal(K/F) × Gal(L/F)` is
the restriction of a single automorphism of `E/F` if and only if `σ` and `τ` have the same
restriction to `K ⊓ L`. -/
theorem mem_range_restrictNormalHom_prod_restrictNormalHom_iff
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Normal F E]
    (K L : IntermediateField F E) [Normal F K] [Normal F L]
    (σ : Gal(K/F)) (τ : Gal(L/F)) :
    (σ, τ) ∈ ((AlgEquiv.restrictNormalHom (K₁ := E) K).prod
        (AlgEquiv.restrictNormalHom (K₁ := E) L)).range ↔
      (inclusion (inf_le_left : K ⊓ L ≤ K)).restrictNormalHom σ =
        (inclusion (inf_le_right : K ⊓ L ≤ L)).restrictNormalHom τ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hg
    simp only [MonoidHom.prod_apply, restrictNormalHom_inclusion]
  · intro h
    obtain ⟨a, ha⟩ := AlgEquiv.restrictNormalHom_surjective E σ
    obtain ⟨b, hb⟩ := AlgEquiv.restrictNormalHom_surjective E τ
    have hab : a⁻¹ * b ∈ K.fixingSubgroup ⊔ L.fixingSubgroup := by
      rw [← fixingSubgroup_inf_of_normal_right, ← IntermediateField.restrictNormalHom_ker,
        MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      have ha' : AlgEquiv.restrictNormalHom ↥(K ⊓ L) a =
          (inclusion (inf_le_left : K ⊓ L ≤ K)).restrictNormalHom σ := by
        rw [← ha, restrictNormalHom_inclusion]
      have hb' : AlgEquiv.restrictNormalHom ↥(K ⊓ L) b =
          (inclusion (inf_le_right : K ⊓ L ≤ L)).restrictNormalHom τ := by
        rw [← hb, restrictNormalHom_inclusion]
      rw [ha', hb', h]
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 hab
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker] at hy hz
    refine ⟨a * y, Prod.ext ?_ ?_⟩
    · simp [hy, ha]
    · have hyz' : a * y = b * z⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, hyz, mul_inv_cancel_left]
      simp [hyz', hz, hb]

end NormalAmbient

end IntermediateField

namespace InfiniteGalois

/-- In a Galois extension `E/F`, possibly infinite, an intermediate field is determined by its
fixing subgroup. -/
theorem fixingSubgroup_injective {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E] :
    Function.Injective (IntermediateField.fixingSubgroup : IntermediateField F E → _) :=
  Function.LeftInverse.injective (g := IntermediateField.fixedField)
    fun L ↦ fixedField_fixingSubgroup L

end InfiniteGalois

namespace AlgHom

section FixingSubgroup

variable {F E K : Type*} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  (f : K →ₐ[F] E) [Normal F K] (M : IntermediateField F E)

/-- Restriction on the subgroup fixing `M` has trivial kernel precisely when `M` and the
embedded subfield generate the ambient Galois extension. -/
theorem restrictNormalHom_fixingSubgroup_injective_iff [IsGalois F E] :
    Function.Injective (f.restrictNormalHom.domRestrict M.fixingSubgroup) ↔
      f.fieldRange ⊔ M = ⊤ := by
  -- The kernel on `M.fixingSubgroup` is the subgroup fixing the compositum `f.fieldRange ⊔ M`.
  have hker : f.restrictNormalHom.ker ⊓ M.fixingSubgroup = (f.fieldRange ⊔ M).fixingSubgroup := by
    rw [f.ker_restrictNormalHom, fixingSubgroup_sup]
  rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot,
    disjoint_iff, hker, ← fixingSubgroup_top]
  -- By the Galois correspondence, it is trivial exactly when the compositum is `E`.
  exact InfiniteGalois.fixingSubgroup_injective.eq_iff

/-- Restriction on the subgroup fixing `M` is onto precisely when the embedded subfield meets
`M` only in the base field. -/
theorem restrictNormalHom_fixingSubgroup_surjective_iff [IsGalois F E] :
    Function.Surjective (f.restrictNormalHom.domRestrict M.fixingSubgroup) ↔
      f.fieldRange ⊓ M = ⊥ := by
  -- Since restriction is onto, the image of `M.fixingSubgroup` is everything exactly when
  -- `M.fixingSubgroup` and the kernel generate `Gal(E/F)`.
  have hrange : (f.restrictNormalHom.domRestrict M.fixingSubgroup).range = ⊤ ↔
      M.fixingSubgroup ⊔ f.restrictNormalHom.ker = ⊤ := by
    rw [MonoidHom.domRestrict_range,
      ← (Subgroup.comap_injective f.restrictNormalHom_surjective).eq_iff,
      Subgroup.comap_map_eq, Subgroup.comap_top]
  -- That join is the subgroup fixing `f.fieldRange ⊓ M`, since `f.fieldRange` is normal.
  have hsup : M.fixingSubgroup ⊔ f.restrictNormalHom.ker = (f.fieldRange ⊓ M).fixingSubgroup := by
    rw [f.ker_restrictNormalHom, inf_comm, IntermediateField.fixingSubgroup_inf_of_normal_right]
  rw [← MonoidHom.range_eq_top, hrange, hsup, ← fixingSubgroup_bot]
  -- By the Galois correspondence, it is everything exactly when the intersection is `F`.
  exact InfiniteGalois.fixingSubgroup_injective.eq_iff

end FixingSubgroup

end AlgHom

namespace IntermediateField

section FixingSubgroupRestrict

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {S B : IntermediateField F Ω}
  [IsGalois F S] [IsGalois F B]

/-- **Restriction on the subgroup fixing one factor of a compositum.** For Galois intermediate
fields `S` and `B` meeting only in `F`, restriction to `S` identifies the subgroup of
`Gal(S ⊔ B / F)` fixing `B` with `Gal(S/F)`. -/
noncomputable def fixingSubgroupRestrictEquiv (h : S ⊓ B = ⊥) :
    (B.restrict (le_sup_right : B ≤ S ⊔ B)).fixingSubgroup ≃* Gal(S/F) := by
  let f := inclusion (le_sup_left : S ≤ S ⊔ B)
  let B' := B.restrict (le_sup_right : B ≤ S ⊔ B)
  have hS : lift f.fieldRange = S := by
    rw [lift, AlgHom.map_fieldRange]
    exact fieldRange_val S
  refine MulEquiv.ofBijective (f.restrictNormalHom.domRestrict B'.fixingSubgroup) ⟨?_, ?_⟩
  · apply (f.restrictNormalHom_fixingSubgroup_injective_iff B').mpr
    exact lift_injective (S ⊔ B) (by rw [lift_sup, hS, lift_restrict, lift_top])
  · apply (f.restrictNormalHom_fixingSubgroup_surjective_iff B').mpr
    exact lift_injective (S ⊔ B) (by rw [lift_inf, hS, lift_restrict, lift_bot, h])

/-- `IntermediateField.fixingSubgroupRestrictEquiv` acts on `S` by restricting the given
automorphism. -/
@[simp] theorem inclusion_fixingSubgroupRestrictEquiv_apply (h : S ⊓ B = ⊥)
    (σ : (B.restrict (le_sup_right : B ≤ S ⊔ B)).fixingSubgroup) (x : S) :
    inclusion le_sup_left (fixingSubgroupRestrictEquiv h σ x) =
      (σ : Gal(↑(S ⊔ B)/F)) (inclusion le_sup_left x) :=
  (inclusion (le_sup_left : S ≤ S ⊔ B)).restrictNormalHom_commutes σ x

end FixingSubgroupRestrict

end IntermediateField
