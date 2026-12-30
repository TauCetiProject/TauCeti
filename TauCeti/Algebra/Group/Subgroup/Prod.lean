/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Lattice and map operations on products of subgroups

For subgroups `H ≤ G` and `K ≤ G'`, the direct product `H.prod K ≤ G × G'` commutes with binary
infima and suprema, and `H₁.prod H₂ = K₁.prod K₂` holds componentwise. Mapping along the factor
inclusions `MonoidHom.inl` and `MonoidHom.inr` produces `H.prod ⊥` and `⊥.prod K`, while pulling
back along the inclusions or pushing forward along `MonoidHom.fst` and `MonoidHom.snd` recovers
the factors. The ranges of the factor inclusions are `⊤.prod ⊥` and `⊥.prod ⊤`, the kernels of the
opposite projections. The components of `Subgroup.prodEquiv` are the components of the pair.
The kernel of the first coordinate of a product equivalence is equivalent to the second factor.
A product equivalence that maps a subgroup `S` onto `T.prod U` restricts to an equivalence of `S`
with `T × U` (`MulEquiv.subgroupEquivProd`).
For a subgroup `H ≤ G × G'`, the kernel of the second projection on `H` is the subgroup of those
`g : G` with `(g, 1) ∈ H` (`Subgroup.kerSndEquiv`).
All statements carry `@[to_additive]` for additive subgroups.
-/

public section

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

/-- Mapping a subgroup along the left factor inclusion gives its product with `⊥`. -/
@[to_additive /-- Mapping an additive subgroup along the left factor inclusion gives its product
with `⊥`. -/]
theorem map_inl (H : Subgroup G) : H.map (MonoidHom.inl G G') = H.prod ⊥ :=
  toSubmonoid_injective (Submonoid.map_inl H.toSubmonoid)

/-- Mapping a subgroup along the right factor inclusion gives its product with `⊥`. -/
@[to_additive /-- Mapping an additive subgroup along the right factor inclusion gives its product
with `⊥`. -/]
theorem map_inr (K : Subgroup G') : K.map (MonoidHom.inr G G') = (⊥ : Subgroup G).prod K :=
  toSubmonoid_injective (Submonoid.map_inr K.toSubmonoid)

/-- Pulling back a product subgroup along the left inclusion recovers its first factor. -/
@[to_additive (attr := simp) prod_comap_inl /-- Pulling back a product of additive subgroups along
the left inclusion recovers its first factor. -/]
theorem prod_comap_inl (H : Subgroup G) (K : Subgroup G') :
    (H.prod K).comap (MonoidHom.inl G G') = H := by
  ext x
  simp [mem_prod]

/-- Pulling back a product subgroup along the right inclusion recovers its second factor. -/
@[to_additive (attr := simp) prod_comap_inr /-- Pulling back a product of additive subgroups along
the right inclusion recovers its second factor. -/]
theorem prod_comap_inr (H : Subgroup G) (K : Subgroup G') :
    (H.prod K).comap (MonoidHom.inr G G') = K := by
  ext y
  simp [mem_prod]

/-- Pushing a product subgroup forward along the first projection recovers its first factor. -/
@[to_additive (attr := simp) prod_map_fst /-- Pushing a product of additive subgroups forward along
the first projection recovers its first factor. -/]
theorem prod_map_fst (H : Subgroup G) (K : Subgroup G') :
    (H.prod K).map (MonoidHom.fst G G') = H := by
  ext x
  simp [mem_prod, (⟨1, K.one_mem⟩ : ∃ y, y ∈ K)]

/-- Pushing a product subgroup forward along the second projection recovers its second factor. -/
@[to_additive (attr := simp) prod_map_snd /-- Pushing a product of additive subgroups forward along
the second projection recovers its second factor. -/]
theorem prod_map_snd (H : Subgroup G) (K : Subgroup G') :
    (H.prod K).map (MonoidHom.snd G G') = K := by
  ext y
  simp [mem_prod, (⟨1, H.one_mem⟩ : ∃ x, x ∈ H)]

/-- Two product subgroups are equal if and only if their respective factors are equal. -/
@[to_additive (attr := simp) prod_eq_prod_iff /-- Two products of additive subgroups are equal if
and only if their respective factors are equal. -/]
theorem prod_eq_prod_iff {H₁ K₁ : Subgroup G} {H₂ K₂ : Subgroup G'} :
    H₁.prod H₂ = K₁.prod K₂ ↔ H₁ = K₁ ∧ H₂ = K₂ := by
  constructor
  · intro h
    exact ⟨by simpa only [prod_comap_inl] using congrArg (comap (MonoidHom.inl G G')) h,
      by simpa only [prod_comap_inr] using congrArg (comap (MonoidHom.inr G G')) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The intersection of two product subgroups is the product of their intersections. -/
@[to_additive (attr := simp) prod_inf_prod /-- The intersection of two products of additive
subgroups is the product of their intersections. -/]
theorem prod_inf_prod (H₁ K₁ : Subgroup G) (H₂ K₂ : Subgroup G') :
    (H₁.prod H₂) ⊓ (K₁.prod K₂) = (H₁ ⊓ K₁).prod (H₂ ⊓ K₂) := by
  ext x
  simp [mem_prod, and_and_and_comm]

/-- A product subgroup is the join of its two coordinate factors `H.prod ⊥` and `⊥.prod K`. -/
@[to_additive prod_bot_sup_bot_prod /-- A product of additive subgroups is the join of its two
coordinate factors `H.prod ⊥` and `⊥.prod K`. -/]
theorem prod_bot_sup_bot_prod (H : Subgroup G) (K : Subgroup G') :
    (H.prod (⊥ : Subgroup G')) ⊔ ((⊥ : Subgroup G).prod K) = H.prod K := by
  refine le_antisymm (sup_le (prod_mono le_rfl bot_le) (prod_mono bot_le le_rfl)) fun p hp => ?_
  rw [← Prod.fst_mul_snd p]
  exact mul_mem_sup ⟨hp.1, rfl⟩ ⟨rfl, hp.2⟩

/-- The join of two product subgroups is the product of their joins. -/
@[to_additive (attr := simp) prod_sup_prod /-- The join of two products of additive subgroups is the
product of their joins. -/]
theorem prod_sup_prod (H₁ K₁ : Subgroup G) (H₂ K₂ : Subgroup G') :
    (H₁.prod H₂) ⊔ (K₁.prod K₂) = (H₁ ⊔ K₁).prod (H₂ ⊔ K₂) := by
  rw [← prod_bot_sup_bot_prod H₁ H₂, ← prod_bot_sup_bot_prod K₁ K₂,
    ← prod_bot_sup_bot_prod (H₁ ⊔ K₁) (H₂ ⊔ K₂)]
  simp only [← map_inl, ← map_inr, map_sup]
  ac_rfl

/-- The first component of `Subgroup.prodEquiv` is the first component of the pair. -/
@[to_additive (attr := simp) /-- The first component of `AddSubgroup.prodEquiv`. -/]
theorem prodEquiv_apply_fst (H : Subgroup G) (K : Subgroup G') (p : H.prod K) :
    (H.prodEquiv K p).1 = ⟨(p : G × G').1, (mem_prod.mp p.property).1⟩ :=
  -- `prodEquiv` is built from `Equiv.Set.prod`, which splits the pair into its components.
  (rfl)

/-- The second component of `Subgroup.prodEquiv` is the second component of the pair. -/
@[to_additive (attr := simp) /-- The second component of `AddSubgroup.prodEquiv`. -/]
theorem prodEquiv_apply_snd (H : Subgroup G) (K : Subgroup G') (p : H.prod K) :
    (H.prodEquiv K p).2 = ⟨(p : G × G').2, (mem_prod.mp p.property).2⟩ :=
  -- By definition, as in `prodEquiv_apply_fst`.
  (rfl)

/-- The inverse of `Subgroup.prodEquiv` sends a pair of elements of the two subgroups to the pair of
the underlying elements. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.prodEquiv` sends a pair of elements of
the two additive subgroups to the pair of the underlying elements. -/]
theorem coe_prodEquiv_symm_apply (H : Subgroup G) (K : Subgroup G') (p : H × K) :
    ((H.prodEquiv K).symm p : G × G') = (↑p.1, ↑p.2) :=
  -- By definition, as in `prodEquiv_apply_fst`.
  (rfl)

section KerSnd

variable {H : Subgroup (G × G')} {L : Subgroup G} {f : H →* G'}

/-- **The kernel of the second projection on a subgroup** `H ≤ G × G'` is the subgroup `L` of those
`g` with `(g, 1) ∈ H`, by `(g, 1) ↦ g`. The projection is any homomorphism `f` with the values of
the second projection, so that the equivalence applies to named projections. -/
@[to_additive /-- **The kernel of the second projection on an additive subgroup** `H ≤ G × G'` is
the additive subgroup `L` of those `g` with `(g, 0) ∈ H`, by `(g, 0) ↦ g`. The projection is any
homomorphism `f` with the values of the second projection, so that the equivalence applies to named
projections. -/]
def kerSndEquiv (hf : ∀ p, f p = (p : G × G').2) (hL : ∀ g, (g, 1) ∈ H ↔ g ∈ L) : f.ker ≃* L where
  toFun p := ⟨((p : H) : G × G').1, (hL _).mp <| by
    rw [← (hf p).symm.trans (MonoidHom.mem_ker.mp p.property)]
    exact (p : H).property⟩
  invFun g := ⟨⟨(g, 1), (hL g).mpr g.property⟩, MonoidHom.mem_ker.mpr (hf _)⟩
  left_inv p := Subtype.ext <| Subtype.ext <|
    Prod.ext rfl ((hf p).symm.trans (MonoidHom.mem_ker.mp p.property)).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- `Subgroup.kerSndEquiv` sends an element of the kernel to its first component. -/
@[to_additive (attr := simp) /-- `AddSubgroup.kerSndEquiv` sends an element of the kernel to its
first component. -/]
theorem coe_kerSndEquiv_apply (hf : ∀ p, f p = (p : G × G').2) (hL : ∀ g, (g, 1) ∈ H ↔ g ∈ L)
    (p : f.ker) : (kerSndEquiv hf hL p : G) = ((p : H) : G × G').1 :=
  (rfl)

/-- The inverse of `Subgroup.kerSndEquiv` sends `g` to `(g, 1)`. -/
@[to_additive (attr := simp) /-- The inverse of `AddSubgroup.kerSndEquiv` sends `g` to `(g, 0)`. -/]
theorem coe_kerSndEquiv_symm_apply (hf : ∀ p, f p = (p : G × G').2)
    (hL : ∀ g, (g, 1) ∈ H ↔ g ∈ L) (g : L) :
    (((kerSndEquiv hf hL).symm g : H) : G × G') = ((g : G), 1) :=
  (rfl)

end KerSnd

end Subgroup

namespace MonoidHom

variable {G G' : Type*} [Group G] [Group G']

/-- The range of the left factor inclusion is the product subgroup `⊤.prod ⊥`, the kernel of the
second projection (`MonoidHom.ker_snd`). -/
@[to_additive /-- The range of the left factor inclusion is the product of additive subgroups
`⊤.prod ⊥`, the kernel of the second projection (`AddMonoidHom.ker_snd`). -/]
theorem range_inl : (inl G G').range = (⊤ : Subgroup G).prod ⊥ := by
  rw [range_eq_map, Subgroup.map_inl]

/-- The range of the right factor inclusion is the product subgroup `⊥.prod ⊤`, the kernel of the
first projection (`MonoidHom.ker_fst`). -/
@[to_additive /-- The range of the right factor inclusion is the product of additive subgroups
`⊥.prod ⊤`, the kernel of the first projection (`AddMonoidHom.ker_fst`). -/]
theorem range_inr : (inr G G').range = (⊥ : Subgroup G).prod ⊤ := by
  rw [range_eq_map, Subgroup.map_inr]

end MonoidHom

namespace MulEquiv

variable {G A B : Type*} [Group G] [Group A] [Group B]

/-- The kernel of the first coordinate of a product equivalence is the second factor. -/
@[to_additive /-- The kernel of the first coordinate of an additive product equivalence is the
second factor. -/]
def kerFstEquivSnd (e : G ≃* A × B) {f : G →* A}
    (hf : f = (MonoidHom.fst A B).comp (e : G →* A × B)) : f.ker ≃* B :=
  (subgroupCongr (congrArg MonoidHom.ker hf)).trans
    ((e.subgroupMap ((MonoidHom.fst A B).comp (e : G →* A × B)).ker).trans
      ((subgroupCongr (by
        rw [MonoidHom.ker_comp_mulEquiv, Subgroup.map_map,
          toMonoidHom_comp_toMonoidHom_symm, Subgroup.map_id, MonoidHom.ker_fst])).trans
        (((⊥ : Subgroup A).prodEquiv (⊤ : Subgroup B)).trans
          (uniqueProd.trans Subgroup.topEquiv))))

@[to_additive (attr := simp)]
theorem kerFstEquivSnd_apply (e : G ≃* A × B) {f : G →* A}
    (hf : f = (MonoidHom.fst A B).comp (e : G →* A × B)) (x : f.ker) :
    e.kerFstEquivSnd hf x = (e x).2 := by
  simp only [kerFstEquivSnd, trans_apply, Subgroup.topEquiv_apply, uniqueProd_apply,
    Subgroup.prodEquiv_apply_snd, subgroupCongr_apply, coe_subgroupMap_apply]

@[to_additive (attr := simp)]
theorem coe_kerFstEquivSnd_symm_apply (e : G ≃* A × B) {f : G →* A}
    (hf : f = (MonoidHom.fst A B).comp (e : G →* A × B)) (b : B) :
    ((e.kerFstEquivSnd hf).symm b : G) = e.symm (1, b) := by
  apply e.injective
  rw [apply_symm_apply]
  refine Prod.ext ?_ ?_
  · simpa only [hf, MonoidHom.comp_apply, MonoidHom.fst_apply, ← toMonoidHom_eq_coe,
      coe_toMonoidHom] using
      MonoidHom.mem_ker.mp ((e.kerFstEquivSnd hf).symm b).property
  · rw [← kerFstEquivSnd_apply e hf, apply_symm_apply]

section SubgroupEquivProd

variable (e : G ≃* A × B) {S : Subgroup G} {T : Subgroup A} {U : Subgroup B}
  (h : S.map (e : G →* A × B) = T.prod U)

/-- If a product equivalence `e : G ≃* A × B` maps a subgroup `S` onto `T.prod U`, then it restricts
to an equivalence of `S` with `T × U`. -/
@[to_additive /-- If an additive product equivalence `e : G ≃+ A × B` maps an additive subgroup `S`
onto `T.prod U`, then it restricts to an equivalence of `S` with `T × U`. -/]
def subgroupEquivProd : S ≃* T × U :=
  (e.subgroupMap S).trans ((subgroupCongr h).trans (T.prodEquiv U))

@[to_additive (attr := simp)]
theorem coe_subgroupEquivProd_apply_fst (x : S) : ((e.subgroupEquivProd h x).1 : A) = (e x).1 := by
  simp only [subgroupEquivProd, trans_apply, Subgroup.prodEquiv_apply_fst, subgroupCongr_apply,
    coe_subgroupMap_apply]

@[to_additive (attr := simp)]
theorem coe_subgroupEquivProd_apply_snd (x : S) : ((e.subgroupEquivProd h x).2 : B) = (e x).2 := by
  simp only [subgroupEquivProd, trans_apply, Subgroup.prodEquiv_apply_snd, subgroupCongr_apply,
    coe_subgroupMap_apply]

@[to_additive (attr := simp)]
theorem coe_subgroupEquivProd_symm_apply (y : T × U) :
    ((e.subgroupEquivProd h).symm y : G) = e.symm (↑y.1, ↑y.2) := by
  rw [subgroupEquivProd, eq_symm_apply, ← coe_subgroupMap_apply, symm_trans_apply,
    apply_symm_apply, symm_trans_apply, subgroupCongr_symm_apply,
    Subgroup.coe_prodEquiv_symm_apply]

end SubgroupEquivProd

end MulEquiv
