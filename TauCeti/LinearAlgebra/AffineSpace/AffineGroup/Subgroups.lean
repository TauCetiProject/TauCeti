/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.GroupAction.SubMulAction
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv
import TauCeti.Algebra.Group.Subgroup.Conjugates
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.GroupAction.Regular.Stabilizer
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Index.Comap

/-!
# Subgroups of the affine group containing the translations

For a ring `K`, a `K`-module `V` and an affine space `P` over `V`, the group `P ≃ᵃ[K] P` of affine
automorphisms of `P` acts on `P` by evaluation (`AffineEquiv.applyMulAction`), and its linear part
`AffineEquiv.linearHom` is a surjective homomorphism onto `V ≃ₗ[K] V` whose kernel is the group of
translations, the range of `AffineEquiv.constVAddHom K P`. For a subgroup `H` of `V ≃ₗ[K] V`, the
preimage `H.comap AffineEquiv.linearHom` consists of the affine automorphisms with linear part in
`H`; it is the group written `V ⋊ H` when `P` is `V`, and is then
`AffineEquiv.semidirectSubgroup H ⊤` (`AffineEquiv.semidirectSubgroup_top`). This file describes
these preimages.

* They are exactly the subgroups of `P ≃ᵃ[K] P` containing every translation, and two of them are
  conjugate in `P ≃ᵃ[K] P` if and only if the two groups of linear automorphisms are conjugate in
  `V ≃ₗ[K] V`.
* The preimage of `H` is transitive on `P`, and taking linear parts identifies the stabilizer of a
  point `a` in it with `H`: the stabilizer consists of the maps `AffineEquiv.ofLinearEquiv e a a`
  with `e ∈ H`, which for `P = V` and `a = 0` are the maps `e.toAffineEquiv`. Like every subgroup
  of `P ≃ᵃ[K] P`, it acts faithfully on `P`, by `AffineEquiv.applyFaithfulSMul`.
* The preimage of `H` is `(k + 1)`-pretransitive on `P` if and only if `H` is `k`-pretransitive on
  the nonzero vectors of `V`, which form `SubMulAction.complFixedPoint H (0 : V) smul_zero`. For
  `k = 1`: it is 2-pretransitive if and only if any nonzero vector is carried to any other by an
  element of `H`.
* The preimage of `H` is preprimitive on `P` if and only if `⊥` and `⊤` are the only additive
  subgroups of `V` mapped into themselves by every element of `H`. The condition is on additive
  subgroups, not on `K`-submodules: for the field `K = V` with four elements and `H = ⊥`, the prime
  field is such an additive subgroup, and the group of translations is not preprimitive.

Transitivity and primitivity are Mathlib's `MulAction.IsMultiplyPretransitive` and
`MulAction.IsPreprimitive`, which ask for no minimum number of points.

## Main definitions

* `TauCeti.affineEquivComapLinearHomOrderIso`: the order isomorphism from the subgroups of
  `V ≃ₗ[K] V` to the subgroups of `P ≃ᵃ[K] P` containing the translations.
* `Subgroup.stabilizerComapLinearHomMulEquiv`: the isomorphism from the stabilizer of a point in
  `H.comap AffineEquiv.linearHom` to `H`.

## Main results

* `Subgroup.range_constVAddHom_le_comap_linearHom`, `Subgroup.comap_map_linearHom_eq_self`: the
  preimage of `H` contains the translations, and a subgroup containing the translations is the
  preimage of its group of linear parts.
* `Subgroup.exists_map_conj_comap_linearHom_eq_iff`: the criterion for conjugacy.
* `Subgroup.coe_map_subtype_stabilizer_comap_linearHom`,
  `Subgroup.coe_map_subtype_stabilizer_comap_linearHom_zero`: the elements of the stabilizer of a
  point.
* `Subgroup.isPretransitive_comap_linearHom`: the preimage of `H` is transitive.
* `Subgroup.isMultiplyPretransitive_succ_comap_linearHom_iff`,
  `Subgroup.isMultiplyPretransitive_two_comap_linearHom_iff`: the criteria for multiple
  transitivity.
* `Subgroup.isPreprimitive_comap_linearHom_iff`: the criterion for primitivity.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

open AffineEquiv MulAction

namespace Subgroup

variable {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- For a group `H` of linear automorphisms of a `K`-module `V` and an affine space `P` over `V`,
the affine automorphisms of `P` with linear part in `H` include every translation. -/
theorem range_constVAddHom_le_comap_linearHom (H : Subgroup (V ≃ₗ[K] V)) :
    (constVAddHom K P).range ≤ H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V) :=
  ker_linearHom K P ▸ linearHom.ker_le_comap H

/-- The order of the affine group with linear part in `H` is the product of the
orders of the translation group and `H`. -/
theorem natCard_comap_linearHom (H : Subgroup (V ≃ₗ[K] V)) :
    Nat.card (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) = Nat.card V * Nat.card H := by
  rw [natCard_comap_of_le_range _ _ (fun g _ ↦ linearHom_surjective K P g), ker_linearHom]
  congr 1
  exact (Nat.card_range_of_injective (constVAddHom_injective K P)).trans
    (Nat.card_congr Multiplicative.toAdd)

/-- A group `G` of affine automorphisms of `P` containing every translation consists of the affine
automorphisms whose linear part is the linear part of an element of `G`. -/
theorem comap_map_linearHom_eq_self {G : Subgroup (P ≃ᵃ[K] P)}
    (hG : (constVAddHom K P).range ≤ G) : (G.map linearHom).comap linearHom = G :=
  comap_map_eq_self (ker_linearHom K P ▸ hG)

/-- For groups `H` and `H'` of linear automorphisms of `V`, the groups of affine automorphisms of
`P` with linear part in `H` and in `H'` are conjugate if and only if `H` and `H'` are conjugate. -/
theorem exists_map_conj_comap_linearHom_eq_iff {H H' : Subgroup (V ≃ₗ[K] V)} :
    (∃ g : P ≃ᵃ[K] P, (H.comap linearHom).map (MulAut.conj g : (P ≃ᵃ[K] P) →* P ≃ᵃ[K] P) =
        H'.comap linearHom) ↔
      ∃ e : V ≃ₗ[K] V, H.map (MulAut.conj e : (V ≃ₗ[K] V) →* V ≃ₗ[K] V) = H' :=
  exists_map_conj_comap_eq_iff_of_surjective (linearHom_surjective K P) H H'

section Stabilizer

variable (H : Subgroup (V ≃ₗ[K] V)) (a : P)

/-- Taking linear parts is an isomorphism from the stabilizer of a point `a` in the group of affine
automorphisms of `P` with linear part in `H` onto `H`. Its inverse sends `e` to
`AffineEquiv.ofLinearEquiv e a a`, the affine automorphism with linear part `e` fixing `a`. For
the stabilizer in the whole group `P ≃ᵃ[K] P` this is `TauCeti.affineEquivStabilizerMulEquiv`. -/
def stabilizerComapLinearHomMulEquiv :
    stabilizer (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) a ≃* H where
  toFun g := linearHom.subgroupComap H g.val
  invFun e := ⟨⟨ofLinearEquiv e a a, by
      rw [mem_comap, linearHom_apply, linear_ofLinearEquiv]
      exact e.property⟩, by
    rw [mem_stabilizer_iff, mk_smul, AffineEquiv.smul_def, ofLinearEquiv_apply_self]⟩
  left_inv g := Subtype.ext <| Subtype.ext <| ofLinearEquiv_linear_eq_self_iff.mpr <| by
    simpa only [mem_stabilizer_iff, Subgroup.smul_def, AffineEquiv.smul_def] using g.property
  right_inv e := Subtype.ext (linear_ofLinearEquiv (e : V ≃ₗ[K] V) a a)
  map_mul' g h := map_mul (linearHom.subgroupComap H) g.val h.val

variable {H a}

/-- `Subgroup.stabilizerComapLinearHomMulEquiv` sends an affine automorphism fixing `a` to its
linear part. -/
@[simp]
theorem coe_stabilizerComapLinearHomMulEquiv_apply
    (g : stabilizer (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) a) :
    (stabilizerComapLinearHomMulEquiv H a g : V ≃ₗ[K] V) = (g.val : P ≃ᵃ[K] P).linear :=
  (rfl)

/-- The inverse of `Subgroup.stabilizerComapLinearHomMulEquiv` sends a linear automorphism `e` in
`H` to the affine automorphism `AffineEquiv.ofLinearEquiv e a a`. -/
@[simp]
theorem coe_stabilizerComapLinearHomMulEquiv_symm_apply (e : H) :
    (((stabilizerComapLinearHomMulEquiv H a).symm e).val : P ≃ᵃ[K] P) = ofLinearEquiv e a a :=
  (rfl)

variable (H a)

/-- The stabilizer of a point `a` in the group of affine automorphisms of `P` with linear part in
`H` consists of the maps `AffineEquiv.ofLinearEquiv e a a` for `e` in `H`. -/
theorem coe_map_subtype_stabilizer_comap_linearHom :
    ((stabilizer (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) a).map
        (H.comap linearHom).subtype : Set (P ≃ᵃ[K] P)) =
      (fun e : V ≃ₗ[K] V ↦ ofLinearEquiv e a a) '' H := by
  rw [← stabilizer_subgroupOf, subgroupOf_map_subtype, coe_inf,
    TauCeti.coe_stabilizer_affineEquiv, coe_comap, ← Set.image_preimage_eq_range_inter]
  refine congrArg _ (Set.ext fun e ↦ ?_)
  rw [Set.mem_preimage, Set.mem_preimage, linearHom_apply, linear_ofLinearEquiv]

/-- For a module `V` as an affine space over itself, the stabilizer of `0` in the group of affine
automorphisms with linear part in `H` consists of the elements of `H`, as affine maps: it is the
image of `H` under `LinearEquiv.toAffineEquiv`. -/
theorem coe_map_subtype_stabilizer_comap_linearHom_zero :
    ((stabilizer (H.comap (linearHom : (V ≃ᵃ[K] V) →* V ≃ₗ[K] V)) (0 : V)).map
        (H.comap (linearHom : (V ≃ᵃ[K] V) →* V ≃ₗ[K] V)).subtype : Set (V ≃ᵃ[K] V)) =
      LinearEquiv.toAffineEquiv '' H := by
  simp only [coe_map_subtype_stabilizer_comap_linearHom H (0 : V), ofLinearEquiv_zero_zero]

end Stabilizer

/-- For a group `H` of linear automorphisms of `V`, the affine automorphisms of `P` with linear
part in `H` are transitive on `P`, since they include the translations. -/
instance isPretransitive_comap_linearHom (H : Subgroup (V ≃ₗ[K] V)) :
    IsPretransitive (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) P :=
  .of_le H.range_constVAddHom_le_comap_linearHom

/-- The group of affine automorphisms of `P` with linear part in a group `H` of linear
automorphisms of `V` is `(k + 1)`-pretransitive on `P` (Mathlib's
`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points) if and only if
`H` is `k`-pretransitive on the nonzero vectors of `V`. -/
theorem isMultiplyPretransitive_succ_comap_linearHom_iff {H : Subgroup (V ≃ₗ[K] V)} (k : ℕ) :
    IsMultiplyPretransitive (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) P (k + 1) ↔
      IsMultiplyPretransitive H (SubMulAction.complFixedPoint H (0 : V) smul_zero) k := by
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  -- The stabilizer of `a` acts on the other points `x` as `H` acts on the nonzero vectors `x -ᵥ a`.
  let φ : SubMulAction.ofStabilizer (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) a ≃
      SubMulAction.complFixedPoint H (0 : V) smul_zero :=
    (Equiv.vaddConst a).symm.subtypeEquiv fun x ↦ by
      rw [SubMulAction.mem_ofStabilizer_iff, SubMulAction.mem_complFixedPoint,
        Equiv.coe_vaddConst_symm, vsub_ne_zero]
  let f : SubMulAction.ofStabilizer (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) a
      →ₑ[H.stabilizerComapLinearHomMulEquiv a]
      SubMulAction.complFixedPoint H (0 : V) smul_zero :=
    { toFun := φ
      map_smul' g x := Subtype.ext <| by
        have hg : (g.val : P ≃ᵃ[K] P) a = a := by
          simpa only [mem_stabilizer_iff, Subgroup.smul_def, AffineEquiv.smul_def] using g.property
        simp [φ, Subgroup.smul_def, apply_eq_linear_vsub_vadd _ a (x : P), hg] }
  exact SubMulAction.ofStabilizer.isMultiplyPretransitive.trans
    (IsPretransitive.of_embedding_congr (H.stabilizerComapLinearHomMulEquiv a).surjective
      (f := f) φ.bijective)

/-- The group of affine automorphisms of `P` with linear part in a group `H` of linear
automorphisms of `V` is 2-pretransitive on `P` (Mathlib's `MulAction.IsMultiplyPretransitive`,
which asks for no minimum number of points) if and only if any nonzero vector of `V` is carried to
any other by an element of `H`. -/
theorem isMultiplyPretransitive_two_comap_linearHom_iff {H : Subgroup (V ≃ₗ[K] V)} :
    IsMultiplyPretransitive (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) P 2 ↔
      ∀ v w : V, v ≠ 0 → w ≠ 0 → ∃ h ∈ H, h v = w := by
  rw [isMultiplyPretransitive_succ_comap_linearHom_iff 1, is_one_pretransitive_iff,
    SubMulAction.isPretransitive_iff]
  simp only [SubMulAction.mem_complFixedPoint, Subtype.exists, Subgroup.mk_smul,
    LinearEquiv.smul_def, exists_prop]

/-- The group of affine automorphisms of `P` with linear part in a group `H` of linear
automorphisms of `V` is preprimitive on `P` (Mathlib's `MulAction.IsPreprimitive`, which holds for
an action on at most one point) if and only if `⊥` and `⊤` are the only additive subgroups of `V`
that every element of `H` maps into themselves. -/
theorem isPreprimitive_comap_linearHom_iff {H : Subgroup (V ≃ₗ[K] V)} :
    IsPreprimitive (H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) P ↔
      ∀ W : AddSubgroup V, (∀ h ∈ H, ∀ w ∈ W, h w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  obtain ⟨a⟩ := AddTorsor.nonempty (G := V) (P := P)
  have hT := H.range_constVAddHom_le_comap_linearHom (P := P)
  -- The translations are a regular normal subgroup `N` of the preimage of `H`, a copy of `V`.
  have := Subgroup.isPretransitive_subgroupOf (X := P) hT
  let e : Multiplicative V ≃* (constVAddHom K P).range.subgroupOf (H.comap linearHom) :=
    (MonoidHom.ofInjective (constVAddHom_injective K P)).trans
      (Subgroup.subgroupOfEquivOfLe hT).symm
  have he (v : V) : ((e (.ofAdd v)).val : P ≃ᵃ[K] P) = constVAdd K P v := by
    simp [e, MonoidHom.ofInjective_apply]
  -- Conjugation by `g` acts on the translations as the linear part of `g` acts on `V`.
  have hconj (g : H.comap (linearHom : (P ≃ᵃ[K] P) →* V ≃ₗ[K] V)) (v : V) :
      MulAut.conjNormal g (e (.ofAdd v)) = e (.ofAdd ((g : P ≃ᵃ[K] P).linear v)) :=
    Subtype.ext <| Subtype.ext <| by simp [he]
  -- Additive subgroups of `V` correspond to subgroups of `N`.
  let E : AddSubgroup V ≃o Subgroup ((constVAddHom K P).range.subgroupOf (H.comap linearHom)) :=
    AddSubgroup.toSubgroup.trans e.mapSubgroup
  have hmem (W : AddSubgroup V) (v : V) : e (.ofAdd v) ∈ E W ↔ v ∈ W := by
    simp [E]
  refine (Subgroup.isPreprimitive_iff_of_regular_normal _ a).trans <| E.surjective.forall.trans <|
    forall_congr' fun W ↦ imp_congr ⟨fun h g hg w hw ↦ ?_, fun h g _ m hm ↦ ?_⟩
      (by rw [_root_.map_eq_bot_iff, _root_.map_eq_top_iff])
  · have hw' := h ((H.stabilizerComapLinearHomMulEquiv a).symm ⟨g, hg⟩).val
      ((H.stabilizerComapLinearHomMulEquiv a).symm ⟨g, hg⟩).property _ ((hmem W w).mpr hw)
    rwa [hconj, hmem, coe_stabilizerComapLinearHomMulEquiv_symm_apply, linear_ofLinearEquiv]
      at hw'
  · obtain ⟨v, rfl⟩ := e.surjective m
    rw [← ofAdd_toAdd v] at hm ⊢
    rw [hconj, hmem]
    exact h _ g.property _ ((hmem W _).mp hm)

end Subgroup

namespace TauCeti

variable {K V P : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddTorsor V P]

variable (K P) in
/-- The groups of linear automorphisms of `V` correspond to the groups of affine automorphisms of
an affine space `P` over `V` that contain every translation: a group `H` of linear automorphisms
goes to the group of affine automorphisms with linear part in `H`, and a group `G` containing the
translations goes back to the group of linear parts of its elements. This is the correspondence
`MonoidHom.subgroupComapOrderIsoOfSurjective` for the linear part `AffineEquiv.linearHom`, whose
kernel is the group of translations. -/
def affineEquivComapLinearHomOrderIso :
    Subgroup (V ≃ₗ[K] V) ≃o Set.Ici (constVAddHom K P).range :=
  (linearHom.subgroupComapOrderIsoOfSurjective (linearHom_surjective K P)).trans
    (Set.orderIsoOfEq _ _ (congrArg Set.Ici (ker_linearHom K P)))

/-- The correspondence `TauCeti.affineEquivComapLinearHomOrderIso` sends a group `H` of linear
automorphisms to the group of affine automorphisms with linear part in `H`. -/
@[simp]
theorem coe_affineEquivComapLinearHomOrderIso_apply (H : Subgroup (V ≃ₗ[K] V)) :
    (affineEquivComapLinearHomOrderIso K P H : Subgroup (P ≃ᵃ[K] P)) = H.comap linearHom := by
  simp [affineEquivComapLinearHomOrderIso]

/-- The inverse of the correspondence `TauCeti.affineEquivComapLinearHomOrderIso` sends a group
`G` of affine automorphisms containing the translations to the group of linear parts of its
elements. -/
@[simp]
theorem affineEquivComapLinearHomOrderIso_symm_apply (G : Set.Ici (constVAddHom K P).range) :
    (affineEquivComapLinearHomOrderIso K P).symm G = G.val.map linearHom :=
  (OrderIso.symm_apply_eq _).mpr <| Subtype.ext <| by
    rw [coe_affineEquivComapLinearHomOrderIso_apply,
      Subgroup.comap_map_linearHom_eq_self G.property]

end TauCeti
