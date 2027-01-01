/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.GroupTheory.TitsSystem.Comap

/-!
# The affine Tits system of `GL_ι` for a finite linear order `ι`

Let `K` be a field with a surjective valuation `v : K → ℤᵐ⁰`, let `ι` be a finite linear order, and
let `I` be the Iwahori subgroup of `GL_ι(K)`, of the integral matrices that are invertible and upper
triangular modulo the maximal ideal. The affine Tits system `Valuation.glAffineTitsSystem` is stated
for the index type `Fin (n + 1)`. This file transports it to `ι` along the isomorphism of linear
orders, and finds elements of the normalizer of `I` with determinants of every order.

## Main definitions

* `Matrix.GeneralLinearGroup.reindexKerKottwitzHom`: reindexing on the matrices whose determinant
  has order zero.
* `Valuation.glAffineTitsSystemOfLinearOrder`: the affine Tits system of `GL_ι(K)`. The subgroup `B`
  is the Iwahori subgroup (`Valuation.glAffineTitsSystemOfLinearOrder_subgroupB`), and `N` consists
  of the monomial matrices (`Valuation.mem_glAffineTitsSystemOfLinearOrder_subgroupN_iff`).

## Main results

* `Valuation.map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupB`,
  `Valuation.map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupN`: reindexing along
  an isomorphism `ι ≃o Fin (n + 1)` carries the affine Tits system of `GL_ι(K)` to the one of
  `GL_(n+1)(K)`. So the Weyl group and the simple reflections are those of
  `Valuation.glAffineTitsSystem`.
* `Valuation.exists_mem_normalizer_map_iwahori_ord_det_eq`: the normalizer of the Iwahori subgroup
  contains matrices with determinants of every order.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §2.
-/

public section

open Matrix TauCeti TauCeti.GeneralLinear
open scoped WithZero

variable {K ι κ : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

section Reindex

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)

/-- Reindexing along a bijection `e : ι ≃ κ`, as an isomorphism between the kernels of the Kottwitz
homomorphisms, the groups of the matrices whose determinant has order zero. -/
def Matrix.GeneralLinearGroup.reindexKerKottwitzHom :
    (kottwitzHom (ι := ι) v).ker ≃* (kottwitzHom (ι := κ) v).ker :=
  TauCeti.Subgroup.congrOfMapEq (e.reindexGL K) <| by
    ext g
    obtain ⟨g, rfl⟩ := (e.reindexGL K).surjective g
    rw [Equiv.mem_map_reindexGL_iff, Equiv.reindexGL_symm_apply_reindexGL, mem_ker_kottwitzHom_iff,
      mem_ker_kottwitzHom_iff, ← val_det_apply, ← val_det_apply, Equiv.det_reindexGL]

@[simp]
theorem Matrix.GeneralLinearGroup.coe_reindexKerKottwitzHom_apply
    (g : (kottwitzHom (ι := ι) v).ker) :
    (reindexKerKottwitzHom v e g : GL κ K) = e.reindexGL K g :=
  TauCeti.Subgroup.coe_congrOfMapEq_apply _ _ g

@[simp]
theorem Matrix.GeneralLinearGroup.coe_reindexKerKottwitzHom_symm_apply
    (g : (kottwitzHom (ι := κ) v).ker) :
    ((reindexKerKottwitzHom v e).symm g : GL ι K) = e.symm.reindexGL K g := by
  rw [← Equiv.reindexGL_symm]
  exact TauCeti.Subgroup.coe_congrOfMapEq_symm_apply _ _ g

end Reindex

namespace Valuation

open GeneralLinearGroup

variable [Fintype ι] [LinearOrder ι]

local notation "I[" v ", " ι "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori ι (Valuation.valuationSubring v))

local notation "G₁[" v ", " ι "]" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := ι) v)

variable (ι) in
/-- A nonempty finite linear order is `Fin (n + 1)`, where `n + 1` is its cardinality. -/
private noncomputable def orderIsoFin [Nonempty ι] : ι ≃o Fin (Fintype.card ι - 1 + 1) :=
  (Fintype.orderIsoFinOfCardEq ι (Nat.succ_pred Fintype.card_ne_zero).symm).symm

section TitsSystem

variable (hv : Function.Surjective v)

variable (ι) in
open scoped Classical in
/-- **The affine Tits system of `GL_ι(K)`** for a finite linear order `ι`, in the group of the
matrices whose determinant has order zero. The subgroup `B` is the Iwahori subgroup and `N` consists
of the monomial matrices. It is the pullback of `Valuation.glAffineTitsSystem` along the isomorphism
of `ι` with some `Fin (n + 1)`. For empty `ι` the group is trivial, and so is the Tits system. -/
noncomputable def glAffineTitsSystemOfLinearOrder : TitsSystem G₁[v, ι] :=
  if h : Nonempty ι then
    (v.glAffineTitsSystem hv _).comap (reindexKerKottwitzHom v (orderIsoFin ι).toEquiv).toMonoidHom
      (TitsSystem.exists_mul_eq_of_surjective _ (MulEquiv.surjective _))
  else
    have := not_nonempty_iff.1 h
    .ofSubsingleton _

/-- The subgroup `B` of the affine Tits system is the Iwahori subgroup. -/
@[simp]
theorem glAffineTitsSystemOfLinearOrder_subgroupB :
    (v.glAffineTitsSystemOfLinearOrder ι hv).subgroupB = I[v, ι].subgroupOf G₁[v, ι] := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact Subsingleton.elim _ _
  | inr h =>
    ext g
    rw [glAffineTitsSystemOfLinearOrder, dite_eq_left h, TitsSystem.comap_subgroupB,
      glAffineTitsSystem_subgroupB, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, coe_reindexKerKottwitzHom_apply]
    exact reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff _ _

/-- The subgroup `N` of the affine Tits system consists of the monomial matrices: for some
permutation `σ` the entry at `(i, j)` vanishes unless `i = σ j`. -/
theorem mem_glAffineTitsSystemOfLinearOrder_subgroupN_iff {g : G₁[v, ι]} :
    g ∈ (v.glAffineTitsSystemOfLinearOrder ι hv).subgroupN ↔
      ∃ σ : Equiv.Perm ι, ∀ i j, i ≠ σ j → (g : GL ι K) i j = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact iff_of_true (Subsingleton.elim 1 g ▸ one_mem _) ⟨1, fun i ↦ isEmptyElim i⟩
  | inr h =>
    rw [glAffineTitsSystemOfLinearOrder, dite_eq_left h, TitsSystem.comap_subgroupN,
      glAffineTitsSystem_subgroupN, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      MulEquiv.coe_toMonoidHom, coe_reindexKerKottwitzHom_apply, reindexGL_mem_monomialGL_iff]

variable {n : ℕ} (e : ι ≃o Fin (n + 1))

/-- Reindexing along `ι ≃o Fin (n + 1)` carries the subgroup `B` of the affine Tits system of
`GL_ι(K)` onto the one of the affine Tits system of `GL_(n+1)(K)`. -/
theorem map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupB :
    (v.glAffineTitsSystemOfLinearOrder ι hv).subgroupB.map
        (reindexKerKottwitzHom v e.toEquiv : _ →* _) =
      (v.glAffineTitsSystem hv n).subgroupB := by
  ext g
  obtain ⟨g, rfl⟩ := (reindexKerKottwitzHom v e.toEquiv).surjective g
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
    glAffineTitsSystemOfLinearOrder_subgroupB, glAffineTitsSystem_subgroupB,
    Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, coe_reindexKerKottwitzHom_apply]
  exact (reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff _ _).symm

/-- Reindexing along `ι ≃o Fin (n + 1)` carries the subgroup `N` of the affine Tits system of
`GL_ι(K)` onto the one of the affine Tits system of `GL_(n+1)(K)`. With
`Valuation.map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupB` this identifies the
Weyl groups, by `TauCeti.TitsSystem.weylEquiv`, and the simple reflections, by
`TauCeti.TitsSystem.weylEquiv_mem_simple_iff`. -/
theorem map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupN :
    (v.glAffineTitsSystemOfLinearOrder ι hv).subgroupN.map
        (reindexKerKottwitzHom v e.toEquiv : _ →* _) =
      (v.glAffineTitsSystem hv n).subgroupN := by
  ext g
  obtain ⟨g, rfl⟩ := (reindexKerKottwitzHom v e.toEquiv).surjective g
  rw [← MulEquiv.toMonoidHom_eq_coe, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
    mem_glAffineTitsSystemOfLinearOrder_subgroupN_iff, glAffineTitsSystem_subgroupN,
    Subgroup.mem_subgroupOf, coe_reindexKerKottwitzHom_apply, reindexGL_mem_monomialGL_iff]

end TitsSystem

variable (ι) in
/-- **The normalizer of the Iwahori subgroup meets every Kottwitz class**: if `ι` is nonempty, then
for every integer `k` some matrix in the normalizer of the Iwahori subgroup of `GL_ι(K)` has a
determinant of order `k`. -/
theorem exists_mem_normalizer_map_iwahori_ord_det_eq [Nonempty ι] (hv : Function.Surjective v)
    (k : ℤ) : ∃ w ∈ Subgroup.normalizer (I[v, ι] : Set (GL ι K)), v.ord w.val.det = k := by
  classical
  -- Take a power of a monomial matrix for the rotation of the base alcove, which has length zero.
  obtain ⟨g, hg⟩ := monomialToIwahoriWeyl_surjective v hv (alcoveRotation (Fintype.card ι - 1))
  have hmem := v.mem_normalizer_map_iwahori_of_iwahoriWeylLength_eq_zero.{0} (g := g)
    (by rw [hg]; exact iwahoriWeylLength_alcoveRotation)
  have hk : v.ord (g ^ (-k)).val.val.det = k := by
    rw [← toAdd_kottwitzHom_apply, SubgroupClass.coe_zpow, map_zpow, toAdd_zpow,
      toAdd_kottwitzHom_apply, ← neg_neg (v.ord _), ← sum_toAdd_monomialToIwahoriWeyl_left, hg]
    simp [alcoveRotation_left_apply]
  let e := (orderIsoFin ι).symm
  refine ⟨e.toEquiv.reindexGL K (g ^ (-k)).val, Subgroup.mem_normalizer_iff.2 fun x ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (e.toEquiv.reindexGL K).surjective x
    rw [← map_mul, ← _root_.map_inv, ← map_mul,
      reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff,
      reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff]
    exact Subgroup.mem_normalizer_iff.1 (zpow_mem hmem _) x
  · rw [← val_det_apply, Equiv.det_reindexGL, val_det_apply, hk]

end Valuation
