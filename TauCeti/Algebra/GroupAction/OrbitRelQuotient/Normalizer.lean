/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Normalizer and normalizer-quotient actions on subgroup orbit spaces

For a subgroup `H` of a group `G` acting on `X`, the normalizer `N(H)` permutes the `H`-orbits by
translating representatives, and elements of `H` act trivially, so the action descends to the
normalizer quotient `N(H) / H`. This file records the normalizer and normalizer-quotient actions on
`MulAction.orbitRel.Quotient H X`, criteria for their transitivity and freeness, and the
identification of the `H`-orbit space with `N(H) / H` when `H` is normal and `G` acts freely and
transitively.

## Main declarations

* `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer` and
  `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_normalizerQuotientMk_inv_eq`: if the
  normalizer of `H` acts freely, equality of two translates by elements of `N(H)` in the
  `H`-orbit quotient is `g * k⁻¹ ∈ H`, equivalently equality of the corresponding inverse
  representatives in `N(H) / H`.
* `TauCeti.MulAction.normalizerOrbitRelQuotientPermHom`: the normalizer action on the
  quotient by `H`-orbits.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotientPermHom`: the descended action of
  `N(H) / H` on the quotient by `H`-orbits.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction`: the descended `MulAction` of
  `N(H) / H` on the quotient by `H`-orbits.
* `TauCeti.MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal`: in a free transitive
  action, the quotient by a normal subgroup is the normalizer quotient `N(H) / H`.
* `Subgroup.normalizerQuotient_isPretransitive_orbitRelQuotient`: if the normalizer
  acts transitively, then the descended `N(H) / H` action on the `H`-orbit quotient is
  transitive.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff` and
  `Subgroup.isCancelSMul_normalizerQuotient_orbitRelQuotient`: if the normalizer
  of `H` acts freely, then the descended `N(H) / H` action on the `H`-orbit quotient is free.
-/

public section

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- If the normalizer of `H` acts freely, two translates by elements of the normalizer have the
same `H`-orbit class exactly when `g * k⁻¹ ∈ H`. -/
lemma MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer
    (H : Subgroup G) [IsCancelSMul (Subgroup.normalizer (H : Set G)) X] (x : X)
    (g k : Subgroup.normalizer (H : Set G)) :
    (Quotient.mk'' ((g : G) • x) : MulAction.orbitRel.Quotient H X) =
        Quotient.mk'' ((k : G) • x) ↔
      (g : G) * (k : G)⁻¹ ∈ H := by
  have h := MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem
    (Subgroup.subgroupOf H (Subgroup.normalizer (H : Set G))) x g k
  rw [Quotient.eq'', MulAction.orbitRel_subgroupOf, inf_eq_left.mpr H.le_normalizer,
    Subgroup.mem_subgroupOf, ← Quotient.eq''] at h
  simpa [Subgroup.smul_def] using h

/-- In an action whose normalizer of `H` acts freely, equality of the `H`-orbit classes of two
translates by elements `g`, `k` of the normalizer is equality of the corresponding inverse
representatives in the normalizer quotient `N(H) / H`. No normality of `H` is needed. -/
lemma MulAction.orbitRelQuotient_smul_eq_smul_iff_normalizerQuotientMk_inv_eq
    (H : Subgroup G) [IsCancelSMul (Subgroup.normalizer (H : Set G)) X] (x : X)
    (g k : Subgroup.normalizer (H : Set G)) :
    (Quotient.mk'' ((g : G) • x) : MulAction.orbitRel.Quotient H X) =
        Quotient.mk'' ((k : G) • x) ↔
      Subgroup.normalizerQuotientMk H g⁻¹ = Subgroup.normalizerQuotientMk H k⁻¹ := by
  rw [MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer,
    Subgroup.normalizerQuotientMk_eq_iff_div_mem]
  have h := (Subgroup.mem_normalizer_iff.mp g⁻¹.property) ((k : G) * (g : G)⁻¹)
  simp only [div_eq_mul_inv, Subgroup.coe_inv, inv_inv, mul_assoc] at h ⊢
  rw [← inv_mem_iff, mul_inv_rev, inv_inv]
  simpa [mul_assoc] using h

private lemma normalizer_smul_mem_orbit (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) {x y : X} (hxy : x ∈ MulAction.orbit H y) :
    (g : G) • x ∈ MulAction.orbit H ((g : G) • y) := by
  rcases hxy with ⟨h, hh⟩
  refine ⟨⟨(g : G) * h * (g : G)⁻¹, ?_⟩, ?_⟩
  · exact ((Subgroup.mem_normalizer_iff.mp g.property) (h : G)).1 h.property
  · rw [← hh]
    simp [Subgroup.smul_def, mul_smul]

/-- A normalizer representative acts on the quotient by `H`-orbits. -/
def MulAction.normalizerOrbitRelQuotientMap (H : Subgroup G) (g : Subgroup.normalizer (H : Set G)) :
    MulAction.orbitRel.Quotient H X → MulAction.orbitRel.Quotient H X :=
  Quotient.map' (fun x : X => (g : G) • x) fun x y hxy => by
    rw [MulAction.orbitRel_apply] at hxy ⊢
    exact normalizer_smul_mem_orbit H g hxy

/-- The normalizer action on an orbit quotient sends a class to the class of its translate. -/
@[simp]
lemma MulAction.normalizerOrbitRelQuotientMap_apply (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) (x : X) :
    MulAction.normalizerOrbitRelQuotientMap H g
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G) • x) :=
  by simp [MulAction.normalizerOrbitRelQuotientMap]

/-- The normalizer representative `1` acts trivially on the orbit quotient. -/
@[simp]
lemma MulAction.normalizerOrbitRelQuotientMap_one (H : Subgroup G) :
    MulAction.normalizerOrbitRelQuotientMap (X := X) H 1 = id := by
  ext x
  refine Quotient.inductionOn x ?_
  intro x
  simp [MulAction.normalizerOrbitRelQuotientMap]

/-- Normalizer representatives act by composition on the orbit quotient. -/
@[simp]
lemma MulAction.normalizerOrbitRelQuotientMap_mul (H : Subgroup G)
    (g k : Subgroup.normalizer (H : Set G)) :
    MulAction.normalizerOrbitRelQuotientMap (X := X) H (g * k) =
      MulAction.normalizerOrbitRelQuotientMap H g ∘
        MulAction.normalizerOrbitRelQuotientMap H k := by
  ext x
  refine Quotient.inductionOn x ?_
  intro x
  simp [MulAction.normalizerOrbitRelQuotientMap, mul_smul]

/-- A normalizer representative acts on the orbit quotient by a permutation. -/
def MulAction.normalizerOrbitRelQuotientEquiv
    (H : Subgroup G) (g : Subgroup.normalizer (H : Set G)) :
    Equiv.Perm (MulAction.orbitRel.Quotient H X) where
  toFun := MulAction.normalizerOrbitRelQuotientMap H g
  invFun := MulAction.normalizerOrbitRelQuotientMap H g⁻¹
  left_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro x
    simp [MulAction.normalizerOrbitRelQuotientMap]
  right_inv := by
    intro x
    refine Quotient.inductionOn x ?_
    intro x
    simp [MulAction.normalizerOrbitRelQuotientMap]

/-- A normalizer representative permutes orbit classes by translating representatives. -/
@[simp]
lemma MulAction.normalizerOrbitRelQuotientEquiv_apply (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) (x : X) :
    MulAction.normalizerOrbitRelQuotientEquiv H g
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G) • x) :=
  by simp [MulAction.normalizerOrbitRelQuotientEquiv]

/-- The inverse of the permutation by `g` is the permutation by `g⁻¹`. This is not a simp lemma,
since `simp` evaluates the inverse by `MulAction.normalizerOrbitRelQuotientEquiv_symm_apply`. -/
lemma MulAction.normalizerOrbitRelQuotientEquiv_symm (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) :
    (MulAction.normalizerOrbitRelQuotientEquiv (X := X) H g).symm =
      MulAction.normalizerOrbitRelQuotientEquiv H g⁻¹ :=
  Equiv.ext <| Quotient.ind fun x ↦ by simp [MulAction.normalizerOrbitRelQuotientEquiv]

/-- The inverse normalizer permutation translates representatives by the inverse element. -/
@[simp]
lemma MulAction.normalizerOrbitRelQuotientEquiv_symm_apply (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) (x : X) :
    (MulAction.normalizerOrbitRelQuotientEquiv H g).symm
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G)⁻¹ • x) :=
  by simp [MulAction.normalizerOrbitRelQuotientEquiv]

/-- The normalizer action on the orbit quotient as a permutation representation. -/
def MulAction.normalizerOrbitRelQuotientPermHom (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) →*
      Equiv.Perm (MulAction.orbitRel.Quotient H X) where
  toFun := MulAction.normalizerOrbitRelQuotientEquiv H
  map_one' := by
    ext x
    refine Quotient.inductionOn x ?_
    intro x
    simp [MulAction.normalizerOrbitRelQuotientEquiv, MulAction.normalizerOrbitRelQuotientMap]
  map_mul' := by
    intro g k
    ext x
    refine Quotient.inductionOn x ?_
    intro x
    simp only [MulAction.normalizerOrbitRelQuotientEquiv_apply, Equiv.Perm.coe_mul,
      Function.comp_apply]
    have hgk : ((g * k : Subgroup.normalizer (H : Set G)) : G) = (g : G) * (k : G) :=
      rfl
    rw [hgk]
    rw [mul_smul]

/-- The normalizer permutation homomorphism sends representatives to their translates. -/
@[simp]
lemma MulAction.normalizerOrbitRelQuotientPermHom_apply (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) (x : X) :
    MulAction.normalizerOrbitRelQuotientPermHom (X := X) H g
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G) • x) :=
  by simp [MulAction.normalizerOrbitRelQuotientPermHom]

/-- Any normalizer representative whose underlying group element lies in `H` acts trivially
on the quotient by `H`-orbits. -/
lemma MulAction.normalizerOrbitRelQuotientPermHom_eq_one_of_mem
    (H : Subgroup G) (g : Subgroup.normalizer (H : Set G)) (hg : (g : G) ∈ H) :
    MulAction.normalizerOrbitRelQuotientPermHom (X := X) H g = 1 := by
  ext x
  refine Quotient.inductionOn x ?_
  intro x
  rw [MulAction.normalizerOrbitRelQuotientPermHom_apply]
  exact Quotient.sound' ⟨⟨(g : G), hg⟩, rfl⟩

/-- The action of the normalizer on an orbit quotient descends to `N(H) / H`. -/
def MulAction.normalizerQuotientOrbitRelQuotientPermHom (H : Subgroup G) :
    Subgroup.normalizerQuotient H →*
      Equiv.Perm (MulAction.orbitRel.Quotient H X) :=
  Subgroup.normalizerQuotientLift H (MulAction.normalizerOrbitRelQuotientPermHom (X := X) H)
    (MulAction.normalizerOrbitRelQuotientPermHom_eq_one_of_mem (X := X) H)

/-- The descended normalizer-quotient action sends a normalizer representative to the
corresponding translate on orbit classes. -/
@[simp]
lemma MulAction.normalizerQuotientOrbitRelQuotientPermHom_mk_apply (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) (x : X) :
    MulAction.normalizerQuotientOrbitRelQuotientPermHom (X := X) H
        (g : Subgroup.normalizerQuotient H)
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G) • x) :=
  by simp [MulAction.normalizerQuotientOrbitRelQuotientPermHom]

/-- The normalizer quotient `N(H) / H` acts on the quotient by `H`-orbits. -/
@[implicit_reducible]
def MulAction.normalizerQuotientOrbitRelQuotientMulAction (H : Subgroup G) :
    MulAction (Subgroup.normalizerQuotient H) (MulAction.orbitRel.Quotient H X) :=
  MulAction.compHom (MulAction.orbitRel.Quotient H X)
    (MulAction.normalizerQuotientOrbitRelQuotientPermHom (X := X) H)

/-- A normalizer-quotient representative acts on the orbit quotient by translating
representatives. -/
@[simp]
lemma MulAction.normalizerQuotientOrbitRelQuotient_smul_mk (H : Subgroup G)
    (g : Subgroup.normalizer (H : Set G)) (x : X) :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    (g : Subgroup.normalizerQuotient H) •
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G) • x) :=
  by
    -- The named action is the `compHom` action, whose smul applies the underlying
    -- permutation homomorphism to the point.
    change MulAction.normalizerQuotientOrbitRelQuotientPermHom (X := X) H
        (Subgroup.normalizerQuotientMk H g)
        (Quotient.mk'' x : MulAction.orbitRel.Quotient H X) =
      Quotient.mk'' ((g : G) • x)
    exact MulAction.normalizerQuotientOrbitRelQuotientPermHom_mk_apply (X := X) H g x

/-- In a free transitive action, quotienting by a normal subgroup `H` identifies the
`H`-orbit quotient with the normalizer quotient `N(H) / H`. The representative convention is
the same as Mathlib's `equivSubgroupOrbitsQuotientGroup`: the class of `g • x` corresponds to
the class of `g⁻¹`. -/
noncomputable def MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] (H : Subgroup G) [H.Normal] (x : X) :
    MulAction.orbitRel.Quotient H X ≃ Subgroup.normalizerQuotient H :=
  (MulAction.equivSubgroupOrbitsQuotientGroup x H).trans
    (Subgroup.normalizerQuotientEquivQuotientOfNormal H).toEquiv.symm

/-- The normal-subgroup orbit quotient equivalence, followed by the normalizer quotient's
normal-case comparison, is Mathlib's equivalence to `G ⧸ H`. -/
@[simp]
lemma
  MulAction.normalizerQuotientEquivQuotientOfNormal_orbitRelQuotientEquivNormalizerQuotientOfNormal
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] (H : Subgroup G) [H.Normal] (x₀ : X)
    (x : MulAction.orbitRel.Quotient H X) :
    Subgroup.normalizerQuotientEquivQuotientOfNormal H
        (MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x₀ x) =
      MulAction.equivSubgroupOrbitsQuotientGroup x₀ H x :=
  (Subgroup.normalizerQuotientEquivQuotientOfNormal H).toEquiv.apply_symm_apply
    (MulAction.equivSubgroupOrbitsQuotientGroup x₀ H x)

/-- The inverse normal-subgroup orbit-quotient equivalence sends a normalizer representative
to the orbit class of its inverse acting on the base point. -/
@[simp]
lemma MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_symm_mk
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] (H : Subgroup G) [H.Normal] (x : X)
    (g : Subgroup.normalizer (H : Set G)) :
    (MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x).symm
        (g : Subgroup.normalizerQuotient H) =
      (Quotient.mk'' ((g : G)⁻¹ • x) : MulAction.orbitRel.Quotient H X) := by
  -- The new equivalence is definitionally Mathlib's orbit-quotient equivalence transposed
  -- across the normal-subgroup comparison `N(H) / H ≃ G ⧸ H`.
  change (MulAction.equivSubgroupOrbitsQuotientGroup x H).symm
      (Subgroup.normalizerQuotientEquivQuotientOfNormal H
        (Subgroup.normalizerQuotientMk H g)) =
    (Quotient.mk'' ((g : G)⁻¹ • x) : MulAction.orbitRel.Quotient H X)
  rw [Subgroup.normalizerQuotientEquivQuotientOfNormal_mk]
  exact MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk H x (g : G)

/-- The normal-subgroup orbit-quotient equivalence sends the class of `g • x` to the
normalizer-quotient class of `g⁻¹`. -/
@[simp]
lemma MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_apply_smul
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] (H : Subgroup G) [H.Normal] (x : X) (g : G) :
    MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x
        (Quotient.mk'' (g • x) : MulAction.orbitRel.Quotient H X) =
      ((⟨g⁻¹, by simp [H.normalizer_eq_top]⟩ : Subgroup.normalizer (H : Set G)) :
        Subgroup.normalizerQuotient H) := by
  rw [← (MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x).eq_symm_apply]
  rw [MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_symm_mk]
  simp

/-- Under the normal-subgroup orbit-quotient equivalence, the descended normalizer-quotient
action is right multiplication by the inverse. -/
@[simp]
lemma MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_map_smul_eq_mul_inv
    [MulAction.IsPretransitive G X] [IsCancelSMul G X] (H : Subgroup G) [H.Normal] (x₀ : X)
    (a : Subgroup.normalizerQuotient H) (x : MulAction.orbitRel.Quotient H X) :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x₀ (a • x) =
      MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x₀ x * a⁻¹ := by
  let := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  refine Quotient.inductionOn x ?_
  intro x
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G x₀ x
  rw [← hk]
  rw [MulAction.normalizerQuotientOrbitRelQuotient_smul_mk, ← mul_smul,
    MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_apply_smul,
    MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_apply_smul]
  apply (Subgroup.normalizerQuotientEquivQuotientOfNormal H).injective
  simp [mul_inv_rev]

/-- Applying the inverse normal-subgroup orbit-quotient equivalence after right
multiplication by `a⁻¹` is the same as acting by `a` on the orbit quotient. -/
lemma MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_symm_mul_inv
    [MulAction.IsPretransitive G X] [IsCancelSMul G X]
    (H : Subgroup G) [H.Normal] (x₀ : X) (a y : Subgroup.normalizerQuotient H) :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    (MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x₀).symm (y * a⁻¹) =
      a • (MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x₀).symm y := by
  let := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  apply (MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal H x₀).injective
  rw [Equiv.apply_symm_apply,
    MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal_map_smul_eq_mul_inv,
    Equiv.apply_symm_apply]

/-- If the normalizer of `H` acts transitively on `X`, then the descended `N(H) / H` action on
the quotient by `H`-orbits is transitive. -/
theorem _root_.Subgroup.normalizerQuotient_isPretransitive_orbitRelQuotient (H : Subgroup G)
    [MulAction.IsPretransitive (Subgroup.normalizer (H : Set G)) X] :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    MulAction.IsPretransitive
      (Subgroup.normalizerQuotient H) (MulAction.orbitRel.Quotient H X) := by
  let := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  let φ : Subgroup.normalizer (H : Set G) → Subgroup.normalizerQuotient H :=
    Subgroup.normalizerQuotientMk H
  let f : X →ₑ[φ] MulAction.orbitRel.Quotient H X := {
    toFun := Quotient.mk''
    map_smul' g x := by
      exact (MulAction.normalizerQuotientOrbitRelQuotient_smul_mk (X := X) H g x).symm }
  exact MulAction.IsPretransitive.of_surjective_map
    (f := f) Quotient.mk''_surjective inferInstance

/-- If `H` is normal and `G` acts transitively on `X`, then the descended `N(H) / H` action
on the quotient by `H`-orbits is transitive. -/
theorem _root_.Subgroup.normalizerQuotient_isPretransitive_orbitRelQuotient_of_normal
    [MulAction.IsPretransitive G X] (H : Subgroup G) [H.Normal] :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    MulAction.IsPretransitive
      (Subgroup.normalizerQuotient H) (MulAction.orbitRel.Quotient H X) := by
  let : MulAction.IsPretransitive (Subgroup.normalizer (H : Set G)) X :=
    MulAction.IsPretransitive.mk fun x y => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
      refine ⟨⟨g, by simp [H.normalizer_eq_top]⟩, ?_⟩
      simpa using hg
  exact H.normalizerQuotient_isPretransitive_orbitRelQuotient (X := X)

/-- Equality after the descended `N(H) / H` action on an `H`-orbit quotient is equality of
normalizer-quotient elements, provided the normalizer of `H` acts freely. -/
@[simp]
lemma MulAction.normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff
    (H : Subgroup G) [IsCancelSMul (Subgroup.normalizer (H : Set G)) X]
    (a c : Subgroup.normalizerQuotient H)
    (x : MulAction.orbitRel.Quotient H X) :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    a • x = c • x ↔ a = c := by
  let := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective c
    refine Quotient.inductionOn x ?_ h
    intro x h
    rw [MulAction.normalizerQuotientOrbitRelQuotient_smul_mk,
      MulAction.normalizerQuotientOrbitRelQuotient_smul_mk] at h
    rw [← H.normalizerQuotientMk_apply, ← H.normalizerQuotientMk_apply,
      Subgroup.normalizerQuotientMk_eq_iff_div_mem]
    simpa [div_eq_mul_inv] using
      (MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer H x g k).mp h
  · intro h
    rw [h]

/-- If the normalizer of `H` acts freely on `X`, then the descended `N(H) / H` action on the
quotient of `X` by `H`-orbits is free. This packages
`normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff` as the cancellativity of the descended
action. -/
theorem _root_.Subgroup.isCancelSMul_normalizerQuotient_orbitRelQuotient
    (H : Subgroup G) [IsCancelSMul (Subgroup.normalizer (H : Set G)) X] :
    letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    IsCancelSMul (Subgroup.normalizerQuotient H) (MulAction.orbitRel.Quotient H X) :=
  letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  { right_cancel' := fun a c x h =>
      (MulAction.normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff H a c x).mp h }

end TauCeti
