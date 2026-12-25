/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Product equivalences for submodules

Mathlib's `Submodule.prodEquivOfIsCompl` identifies `p × q` with `E` when `q` is a complement of
`p`. This file records that it carries the horizontal subspace of `p × q`, the kernel of the second
projection, onto `p`, and that in finite dimension every subspace is carried onto the horizontal
subspace of a product `P × Q` of the complementary dimensions. It also conjugates the product of the
restrictions of an endomorphism preserving `p` and `q` to that endomorphism. Disjoint submodules
also admit a product equivalence onto their supremum.

## Main results

* `Submodule.prodEquivSupOfDisjoint`: addition identifies the product with the supremum.

* `Submodule.map_ker_snd_prodEquivOfIsCompl`: the splitting carries the kernel of the second
  projection onto `p`.
* `Submodule.conj_prodEquivOfIsCompl_prodMap_restrict`: an endomorphism preserving two
  complementary submodules is conjugate to the product of its restrictions.
* `Submodule.exists_linearEquiv_map_eq_ker_snd`: a subspace of a finite-dimensional space is the
  preimage of the horizontal subspace `P × {0}` under a linear equivalence onto `P × Q`, as soon
  as `P` has its dimension and `P × Q` that of the space.
* `Submodule.exists_isCompl_of_linearEquiv_prod_quotient`: if a finite-dimensional module `M` is
  isomorphic to `U × (M ⧸ U)` by any isomorphism, then `U` has a complement.

## References

* T. Miyata, *Note on direct summands of modules*, J. Math. Kyoto Univ. 7 (1967), 65–69, for the
  splitting result in the case of finitely generated modules over a Noetherian algebra.
-/

public section

namespace Submodule

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- The splitting of `E` along a complement of `p` carries the kernel of the second projection of
`p × q` onto `p`. -/
theorem map_ker_snd_prodEquivOfIsCompl (p q : Submodule R E) (h : IsCompl p q) :
    (LinearMap.ker (LinearMap.snd R p q)).map (prodEquivOfIsCompl p q h).toLinearMap = p := by
  ext v
  simp

/-- An endomorphism `f` preserving two complementary submodules `p` and `q` is the conjugate by
`p.prodEquivOfIsCompl q h` of the product of its restrictions to `p` and `q`. -/
theorem conj_prodEquivOfIsCompl_prodMap_restrict {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] {p q : Submodule S M} (h : IsCompl p q) {f : Module.End S M}
    (hp : p ∈ f.invtSubmodule) (hq : q ∈ f.invtSubmodule) :
    (p.prodEquivOfIsCompl q h).conj ((f.restrict hp).prodMap (f.restrict hq)) = f := by
  rw [← conj_symm_prodEquivOfIsCompl_eq_prodMap_restrict h hp hq, LinearEquiv.conj_conj_symm]

/-- A subspace `p` of a finite-dimensional space `V` is carried onto the horizontal subspace
`P × {0}`, the kernel of the second projection, by some linear equivalence `V ≃ P × Q`, as soon as
`P` has the dimension of `p` and `P × Q` that of `V`. -/
theorem exists_linearEquiv_map_eq_ker_snd {K V P Q : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup P] [Module K P] [FiniteDimensional K P]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q] (p : Submodule K V)
    (hp : Module.finrank K p = Module.finrank K P)
    (hPQ : Module.finrank K P + Module.finrank K Q = Module.finrank K V) :
    ∃ L : V ≃ₗ[K] P × Q, p.map L.toLinearMap = LinearMap.ker (LinearMap.snd K P Q) := by
  obtain ⟨q, hq⟩ := p.exists_isCompl
  have hq' : Module.finrank K q = Module.finrank K Q := by
    have := Submodule.finrank_add_eq_of_isCompl hq
    omega
  let eP := LinearEquiv.ofFinrankEq p P hp
  let eQ := LinearEquiv.ofFinrankEq q Q hq'
  refine ⟨(prodEquivOfIsCompl p q hq).symm.trans (eP.prodCongr eQ), ?_⟩
  rw [LinearEquiv.coe_trans, Submodule.map_comp,
    (Submodule.map_symm_eq_iff _).2 (map_ker_snd_prodEquivOfIsCompl p q hq)]
  ext ⟨a, b⟩
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.snd_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨x, y, rfl, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨eP.symm a, 0, rfl, by simp, by simp⟩

/-- Addition identifies the product of disjoint submodules with their supremum. -/
noncomputable def prodEquivSupOfDisjoint (p q : Submodule R E) (h : Disjoint p q) :
    (p × q) ≃ₗ[R] ↥(p ⊔ q) :=
  (LinearEquiv.ofInjective (p.subtype.coprod q.subtype)
    (by rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range] <;> simp [h])).trans
      (LinearEquiv.ofEq _ _ (sup_eq_range p q).symm)

/-- The product-to-supremum equivalence acts by addition in the ambient module. -/
@[simp]
theorem coe_prodEquivSupOfDisjoint_apply (p q : Submodule R E) (h : Disjoint p q)
    (x : p × q) : (p.prodEquivSupOfDisjoint q h x : E) = (x.1 : E) + (x.2 : E) := by
  rfl

/-- In the ambient module, the product equivalence is the sum of the two inclusions. -/
@[simp]
theorem subtype_comp_prodEquivSupOfDisjoint (p q : Submodule R E) (h : Disjoint p q) :
    (p ⊔ q).subtype.comp (p.prodEquivSupOfDisjoint q h).toLinearMap =
      p.subtype.coprod q.subtype := by
  ext x <;> simp

/-- An element included from the left summand decomposes as that element and zero. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_apply_inclusion_left (p q : Submodule R E) (h : Disjoint p q)
    (x : p) :
    (p.prodEquivSupOfDisjoint q h).symm (inclusion le_sup_left x) = (x, 0) := by
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff]
  simp

/-- An element included from the right summand decomposes as zero and that element. -/
@[simp]
theorem prodEquivSupOfDisjoint_symm_apply_inclusion_right (p q : Submodule R E) (h : Disjoint p q)
    (y : q) :
    (p.prodEquivSupOfDisjoint q h).symm (inclusion le_sup_right y) = (0, y) := by
  rw [LinearEquiv.symm_apply_eq, Subtype.ext_iff]
  simp

/-- A submodule `U` of a finite-dimensional module `M` has a complement as soon as `M` is
isomorphic to `U × (M ⧸ U)`. The isomorphism need not be compatible with the inclusion of `U` and
the projection to `M ⧸ U`. -/
theorem exists_isCompl_of_linearEquiv_prod_quotient (k : Type*) {A M : Type*} [Field k]
    [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [FiniteDimensional k M] (U : Submodule A M) (e : M ≃ₗ[A] U × (M ⧸ U)) :
    ∃ C : Submodule A M, IsCompl U C := by
  -- Counting dimensions, every endomorphism of `M ⧸ U` lifts to a map `M ⧸ U → M`.
  let Q := M ⧸ U
  have : Module.Finite k Q := .quotient k U
  have : Module.Finite k U := .of_injective (U.subtype.restrictScalars k) U.subtype_injective
  let i : (Q →ₗ[A] U) →ₗ[k] (Q →ₗ[A] M) := LinearMap.compRight k U.subtype
  let p : (Q →ₗ[A] M) →ₗ[k] (Q →ₗ[A] Q) := LinearMap.compRight k U.mkQ
  have hex : Function.Exact i p :=
    (LinearMap.exact_subtype_mkQ U).compRight_of_injective (T := k) Q U.subtype_injective
  have h1 : Module.finrank k ((Q →ₗ[A] U) × (Q →ₗ[A] Q)) = Module.finrank k (Q →ₗ[A] M) :=
    ((LinearMap.prodEquiv k).trans (LinearEquiv.homCongrRight k (S := Q) e.symm)).finrank_eq
  rw [Module.finrank_prod, i.finrank_eq_finrank_range_add_finrank_range_of_exact p hex] at h1
  have htop : LinearMap.range p = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by have := i.finrank_range_le; omega))
  obtain ⟨s, hs⟩ := LinearMap.range_eq_top.mp htop LinearMap.id
  have hs' : Function.LeftInverse U.mkQ s := fun q ↦ by
    simpa only [p, LinearMap.compRight_apply, LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hs q
  have hc := (LinearMap.isCompl_range_ker_of_leftInverse (f := s) (g := U.mkQ) hs').symm
  rw [Submodule.ker_mkQ] at hc
  exact ⟨LinearMap.range s, hc⟩

end Submodule
