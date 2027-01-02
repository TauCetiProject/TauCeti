/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.TitsSystem
import TauCeti.Data.Fintype.Sort
import TauCeti.GroupTheory.TitsSystem.Comap

/-!
# The affine Tits system of `GL_ι` for a finite linear order `ι`

Let `K` be a field with a surjective valuation `v : K → ℤᵐ⁰`, let `ι` be a finite linear order, and
let `I` be the Iwahori subgroup of `GL_ι(K)`, of the integral matrices that are invertible and upper
triangular modulo the maximal ideal. The affine Tits system `Valuation.glAffineTitsSystem` is stated
for the index type `Fin (n + 1)`. This file transports it to `ι` along the isomorphism of linear
orders.

## Main definitions

* `Valuation.glAffineTitsSystemOfLinearOrder`: the affine Tits system of `GL_ι(K)`. The subgroup `B`
  is the Iwahori subgroup (`Valuation.glAffineTitsSystemOfLinearOrder_subgroupB`), and `N` consists
  of the monomial matrices (`Valuation.mem_glAffineTitsSystemOfLinearOrder_subgroupN_iff`).

## Main results

* `Valuation.map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupB`,
  `Valuation.map_reindexKerKottwitzHom_glAffineTitsSystemOfLinearOrder_subgroupN`: reindexing along
  an isomorphism `ι ≃o Fin (n + 1)` carries the affine Tits system of `GL_ι(K)` to the one of
  `GL_(n+1)(K)`. So the Weyl group and the simple reflections are those of
  `Valuation.glAffineTitsSystem`.
* `Valuation.glAffineTitsSystemOfLinearOrder_of_isEmpty`: for empty `ι` it is the trivial Tits
  system.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §2.
-/

public section

open Matrix TauCeti TauCeti.GeneralLinear
open scoped WithZero

variable {K ι : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

namespace Valuation

open GeneralLinearGroup

variable [Fintype ι] [LinearOrder ι]

local notation "I[" v ", " ι "]" => Subgroup.map
  (GeneralLinearGroup.map (algebraMap (Valuation.valuationSubring v) K))
  (iwahori ι (Valuation.valuationSubring v))

local notation "G₁[" v ", " ι "]" => MonoidHom.ker (GeneralLinearGroup.kottwitzHom (ι := ι) v)

section TitsSystem

variable (hv : Function.Surjective v)

variable (ι) in
open scoped Classical in
/-- **The affine Tits system of `GL_ι(K)`** for a finite linear order `ι`, in the group of the
matrices whose determinant has order zero. The subgroup `B` is the Iwahori subgroup and `N` consists
of the monomial matrices. It is the pullback of `Valuation.glAffineTitsSystem` along the isomorphism
of `ι` with some `Fin (n + 1)`. For empty `ι` the group is trivial, and this is its trivial Tits
system. -/
noncomputable def glAffineTitsSystemOfLinearOrder : TitsSystem G₁[v, ι] :=
  if _ : Nonempty ι then
    (v.glAffineTitsSystem hv _).comap
      (reindexKerKottwitzHom v (Fintype.orderIsoFinSucc ι).toEquiv).toMonoidHom
      (TitsSystem.exists_mul_eq_of_surjective _ (MulEquiv.surjective _))
  else
    .trivial _

/-- For empty `ι` the affine Tits system is the trivial Tits system. -/
@[simp]
theorem glAffineTitsSystemOfLinearOrder_of_isEmpty [IsEmpty ι] :
    v.glAffineTitsSystemOfLinearOrder ι hv = .trivial _ := by
  rw [glAffineTitsSystemOfLinearOrder, dite_eq_right (not_nonempty_iff.2 ‹_›)]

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
    exact OrderIso.reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff _ _

/-- The subgroup `N` of the affine Tits system consists of the monomial matrices: for some
permutation `σ` the entry at `(i, j)` vanishes unless `i = σ j`. -/
@[simp]
theorem mem_glAffineTitsSystemOfLinearOrder_subgroupN_iff {g : G₁[v, ι]} :
    g ∈ (v.glAffineTitsSystemOfLinearOrder ι hv).subgroupN ↔
      ∃ σ : Equiv.Perm ι, ∀ i j, i ≠ σ j → (g : GL ι K) i j = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact iff_of_true (Subsingleton.elim 1 g ▸ one_mem _) ⟨1, fun i ↦ isEmptyElim i⟩
  | inr h =>
    rw [glAffineTitsSystemOfLinearOrder, dite_eq_left h, TitsSystem.comap_subgroupN,
      glAffineTitsSystem_subgroupN, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      MulEquiv.coe_toMonoidHom, coe_reindexKerKottwitzHom_apply, Equiv.reindexGL_mem_monomialGL_iff]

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
  exact (OrderIso.reindexGL_mem_map_upperTriangularCongruenceSubgroup_iff _ _).symm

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
    Subgroup.mem_subgroupOf, coe_reindexKerKottwitzHom_apply, Equiv.reindexGL_mem_monomialGL_iff]

end TitsSystem

end Valuation
