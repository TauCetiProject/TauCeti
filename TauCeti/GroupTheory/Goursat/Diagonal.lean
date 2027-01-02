/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Graph
public import Mathlib.GroupTheory.Goursat
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Subgroups of a square that contain the diagonal

Let `G` be a group. A subgroup `H` of `G × G` that contains the diagonal is determined by the
normal subgroup `N = {a | (a, 1) ∈ H}` of `G`, which is Mathlib's `Subgroup.goursatFst H`: a pair
`(g, h)` lies in `H` exactly when `g * h⁻¹ ∈ N`. Conversely, every normal subgroup `N` gives the
subgroup of the pairs with equal images in `G ⧸ N`. These two constructions are inverse
isomorphisms of ordered sets.

The subgroup for `N` is the semidirect product of `N` and `G`, where `G` acts on `N` by
conjugation. The isomorphism sends `(g, h)` to `(g * h⁻¹, h)`.

## Main definitions

* `Subgroup.diagonalOrderIsoNormal`: subgroups of `G × G` that contain the diagonal correspond to
  normal subgroups of `G`.
* `Subgroup.eqLocusMkMulEquivSemidirectProduct`: the pairs with equal images in `G ⧸ N` form a
  group isomorphic to `N ⋊ G`.
* `Subgroup.mulEquivGoursatFstSemidirectProduct`: a subgroup `H` that contains the diagonal is
  isomorphic to `H.goursatFst ⋊ G`.

## Main results

* `Subgroup.mem_iff_mul_inv_mem_goursatFst`: membership in a subgroup that contains the diagonal.
* `Subgroup.mem_eqLocus_mk_iff`: membership in the subgroup of the pairs with equal images in
  `G ⧸ N`.
* `Subgroup.normal_goursatFst_of_diagonal`: the normal subgroup of a subgroup that contains the
  diagonal.
* `Subgroup.eqLocus_mk_goursatFst`: a subgroup `H` that contains the diagonal consists of the pairs
  with equal images in `G ⧸ H.goursatFst`.
* `Subgroup.mem_normalizer_graph_id_iff`: a pair `(a, b)` normalizes the diagonal exactly when
  `a * b⁻¹` is central.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- Let `H` be a subgroup of `G × G` that contains the diagonal. Then `(g, h)` lies in `H` exactly
when `(g * h⁻¹, 1)` lies in `H`. -/
theorem mem_iff_mul_inv_mem_goursatFst {H : Subgroup (G × G)} (hH : ∀ g : G, (g, g) ∈ H)
    {g h : G} : (g, h) ∈ H ↔ g * h⁻¹ ∈ H.goursatFst := by
  simpa [mem_goursatFst] using H.mul_mem_cancel_right (y := (g * h⁻¹, 1)) (hH h)

/-- If a subgroup `H` of `G × G` contains the diagonal, then `{a | (a, 1) ∈ H}` is a normal
subgroup of `G`. -/
theorem normal_goursatFst_of_diagonal {H : Subgroup (G × G)} (hH : ∀ g : G, (g, g) ∈ H) :
    H.goursatFst.Normal :=
  normal_goursatFst fun g ↦ ⟨⟨(g, g), hH g⟩, rfl⟩

/-- A pair `(a, b)` normalizes the diagonal of `G × G`, which is the graph of the identity, exactly
when `a * b⁻¹` is central in `G`. -/
theorem mem_normalizer_graph_id_iff {p : G × G} :
    p ∈ normalizer ((MonoidHom.id G).graph : Set (G × G)) ↔ p.1 * p.2⁻¹ ∈ center G := by
  have key (g h : G) : p.1 * g * p.1⁻¹ = p.2 * h * p.2⁻¹ ↔
      p.2⁻¹ * p.1 * g = h * (p.2⁻¹ * p.1) := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc p.2⁻¹, inv_mul_eq_iff_eq_mul]
    simp only [mul_assoc]
  rw [(inferInstance : (center G).Normal).mem_comm_iff, mem_normalizer_iff, mem_center_iff]
  simp only [MonoidHom.mem_graph, MonoidHom.id_apply, Prod.forall, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv, key]
  refine ⟨fun h g ↦ ((h g g).1 rfl).symm, fun h a b ↦ ?_⟩
  rw [← h a, mul_left_inj]

/-- A pair has equal images in `G ⧸ N` exactly when `g * h⁻¹ ∈ N`. Not `@[simp]`:
`MonoidHom.mem_eqLocus` already rewrites the left-hand side to `(g : G ⧸ N) = h`. -/
theorem mem_eqLocus_mk_iff (N : Subgroup G) [N.Normal] {g h : G} :
    (g, h) ∈ ((QuotientGroup.mk' N).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' N).comp (MonoidHom.snd G G)) ↔ g * h⁻¹ ∈ N := by
  rw [← div_eq_mul_inv]
  exact QuotientGroup.eq_iff_div_mem

/-- A subgroup `H` of `G × G` that contains the diagonal consists of the pairs with equal images in
`G ⧸ H.goursatFst`. -/
theorem eqLocus_mk_goursatFst {H : Subgroup (G × G)} (hH : ∀ g : G, (g, g) ∈ H) :
    have := normal_goursatFst_of_diagonal hH
    ((QuotientGroup.mk' H.goursatFst).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' H.goursatFst).comp (MonoidHom.snd G G)) = H := by
  have := normal_goursatFst_of_diagonal hH
  ext ⟨g, h⟩
  rw [mem_iff_mul_inv_mem_goursatFst hH, mem_eqLocus_mk_iff]

/-- The subgroups of `G × G` that contain the diagonal correspond to the normal subgroups of `G`.
The subgroup `H` corresponds to `{a | (a, 1) ∈ H}`, and the normal subgroup `N` corresponds to the
pairs with equal images in `G ⧸ N`. -/
def diagonalOrderIsoNormal :
    {H : Subgroup (G × G) // ∀ g : G, (g, g) ∈ H} ≃o {N : Subgroup G // N.Normal} where
  toFun H := ⟨H.val.goursatFst, normal_goursatFst_of_diagonal H.property⟩
  invFun N :=
    have := N.property
    ⟨((QuotientGroup.mk' N.val).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' N.val).comp (MonoidHom.snd G G)), fun _ ↦ rfl⟩
  left_inv H := Subtype.ext (eqLocus_mk_goursatFst H.property)
  right_inv N := by
    have := N.property
    refine Subtype.ext (Subgroup.ext fun a ↦ ?_)
    rw [mem_goursatFst, mem_eqLocus_mk_iff]
    simp
  map_rel_iff' {H K} := by
    refine ⟨fun hle ⟨g, h⟩ hx ↦ ?_, fun hle a ha ↦ mem_goursatFst.2 (hle (mem_goursatFst.1 ha))⟩
    exact (mem_iff_mul_inv_mem_goursatFst K.property).2
      (hle ((mem_iff_mul_inv_mem_goursatFst H.property).1 hx))

/-- The normal subgroup of `H` is `{a | (a, 1) ∈ H}`. -/
@[simp]
theorem coe_diagonalOrderIsoNormal_apply (H : {H : Subgroup (G × G) // ∀ g : G, (g, g) ∈ H}) :
    (diagonalOrderIsoNormal H : Subgroup G) = H.val.goursatFst :=
  (rfl)

/-- A pair lies in the subgroup of `N` exactly when `g * h⁻¹ ∈ N`. -/
@[simp]
theorem mem_diagonalOrderIsoNormal_symm_apply (N : {N : Subgroup G // N.Normal}) {g h : G} :
    (g, h) ∈ (diagonalOrderIsoNormal.symm N : Subgroup (G × G)) ↔ g * h⁻¹ ∈ N.val :=
  have := N.property
  mem_eqLocus_mk_iff N.val

/-- The pairs with equal images in `G ⧸ N` form a group isomorphic to the semidirect product of `N`
and `G` for the conjugation action. The pair `(g, h)` corresponds to `(g * h⁻¹, h)`. -/
def eqLocusMkMulEquivSemidirectProduct (N : Subgroup G) [N.Normal] :
    ((QuotientGroup.mk' N).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' N).comp (MonoidHom.snd G G)) ≃* N ⋊[MulAut.conjNormal] G where
  toFun p := ⟨⟨p.val.1 * p.val.2⁻¹, (mem_eqLocus_mk_iff N).1 p.property⟩, p.val.2⟩
  invFun x := ⟨(x.left * x.right, x.right), (mem_eqLocus_mk_iff N).2 (by simp)⟩
  left_inv p := by simp
  right_inv x := by simp
  map_mul' p q := by
    ext <;> simp [mul_assoc]

/-- The component in `N` of the image of `(g, h)` is `g * h⁻¹`. -/
@[simp]
theorem coe_eqLocusMkMulEquivSemidirectProduct_apply_left (N : Subgroup G) [N.Normal]
    (p : ((QuotientGroup.mk' N).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' N).comp (MonoidHom.snd G G))) :
    ((eqLocusMkMulEquivSemidirectProduct N p).left : G) = p.val.1 * p.val.2⁻¹ :=
  (rfl)

/-- The component in `G` of the image of `(g, h)` is `h`. -/
@[simp]
theorem eqLocusMkMulEquivSemidirectProduct_apply_right (N : Subgroup G) [N.Normal]
    (p : ((QuotientGroup.mk' N).comp (MonoidHom.fst G G)).eqLocus
      ((QuotientGroup.mk' N).comp (MonoidHom.snd G G))) :
    (eqLocusMkMulEquivSemidirectProduct N p).right = p.val.2 :=
  (rfl)

/-- The inverse isomorphism sends `(a, h)` to the pair `(a * h, h)`. -/
@[simp]
theorem coe_eqLocusMkMulEquivSemidirectProduct_symm_apply (N : Subgroup G) [N.Normal]
    (x : N ⋊[MulAut.conjNormal] G) :
    ((eqLocusMkMulEquivSemidirectProduct N).symm x : G × G) = (x.left * x.right, x.right) :=
  (rfl)

/-- A subgroup `H` of `G × G` that contains the diagonal is isomorphic to the semidirect product of
`H.goursatFst` and `G` for the conjugation action. The pair `(g, h)` corresponds to
`(g * h⁻¹, h)`. -/
def mulEquivGoursatFstSemidirectProduct {H : Subgroup (G × G)} (hH : ∀ g : G, (g, g) ∈ H) :
    have := normal_goursatFst_of_diagonal hH
    H ≃* H.goursatFst ⋊[MulAut.conjNormal] G :=
  have := normal_goursatFst_of_diagonal hH
  (MulEquiv.subgroupCongr (eqLocus_mk_goursatFst hH).symm).trans
    (eqLocusMkMulEquivSemidirectProduct H.goursatFst)

/-- The component in `H.goursatFst` of the image of `(g, h)` is `g * h⁻¹`. -/
@[simp]
theorem coe_mulEquivGoursatFstSemidirectProduct_apply_left {H : Subgroup (G × G)}
    (hH : ∀ g : G, (g, g) ∈ H) (p : H) :
    ((mulEquivGoursatFstSemidirectProduct hH p).left : G) = p.val.1 * p.val.2⁻¹ :=
  (rfl)

/-- The component in `G` of the image of `(g, h)` is `h`. -/
@[simp]
theorem mulEquivGoursatFstSemidirectProduct_apply_right {H : Subgroup (G × G)}
    (hH : ∀ g : G, (g, g) ∈ H) (p : H) :
    (mulEquivGoursatFstSemidirectProduct hH p).right = p.val.2 :=
  (rfl)

/-- The inverse isomorphism sends `(a, h)` to the pair `(a * h, h)`. -/
@[simp]
theorem coe_mulEquivGoursatFstSemidirectProduct_symm_apply {H : Subgroup (G × G)}
    (hH : ∀ g : G, (g, g) ∈ H) :
    have := normal_goursatFst_of_diagonal hH
    ∀ x : H.goursatFst ⋊[MulAut.conjNormal] G,
      ((mulEquivGoursatFstSemidirectProduct hH).symm x : G × G) = (x.left * x.right, x.right) :=
  fun _ ↦ (rfl)

end Subgroup
