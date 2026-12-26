/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Ungraded
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Balanced tensor products of modules graded by `G`-sets

Let `A` be an algebra graded by a group `G`. A right module `M` over `A` may be graded by a right
`G`-set `S`, and a left module `N` by a left `G`-set `T`, with `|m * a| = |m| · |a|` and
`|a * n| = |a| · |n|`. In the tensor product `M ⊗_A N` the elements `m * a ⊗ n` and `m ⊗ a * n`
agree, so the degree of `m ⊗ n` is only defined in the balanced product `S ×_G T`, the quotient of
`S × T` by `(s · g, t) ∼ (s, g · t)`. These gradings occur in bordered Floer theory, where the
modules over the algebra of a surface are graded by sets with an action of a nonabelian group.

This file defines the graded parts of `M ⊗_A N`: the part of degree `u ∈ S ×_G T` is spanned by the
`m ⊗ n` with `m` of degree `s`, `n` of degree `t` and `⟦s, t⟧ = u`. The right action on `S` is
written through inverses, `s · g = g⁻¹ • s`, so that `S ×_G T` is `TauCeti.BalancedProduct G S T`.
The gradings are families of submodules, and nothing further is assumed about them.

For modules graded by the integers, the total grading is `TauCeti.BalancedTensorProduct.grading`.

## Main definitions

* `TauCeti.BalancedTensorProduct.gradedPart`: the graded parts of `M ⊗_A N`.

## Main results

* `TauCeti.BalancedTensorProduct.gradedPart_le_iff`: a submodule contains a graded part when it
  contains its homogeneous pure tensors.
* `TauCeti.BalancedTensorProduct.iSup_gradedPart`: the graded parts span `M ⊗_A N` when those of `M`
  and of `N` span `M` and `N`.
* `TauCeti.BalancedTensorProduct.ungradedDifferential_mem_gradedPart`: if the differentials of `M`
  and of `N` have central degree `l`, so has the differential of `M ⊗_A N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (tensor products of modules graded by `G`-sets).
-/

public section

namespace TauCeti.BalancedTensorProduct

variable {R A M N : Type*} [CommRing R] [Semiring A] [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module A N] {G : Type*} [Group G] {S T : Type*} [MulAction G S]
  [MulAction G T]

variable (A) in
/-- The part **of degree `u ∈ S ×_G T`** of the balanced tensor product `M ⊗_A N` of modules graded
by the `G`-sets `S` and `T`: the span of the `m ⊗ n` with `m` of degree `s`, `n` of degree `t` and
`⟦s, t⟧ = u`. -/
def gradedPart (Mg : S → Submodule R M) (Ng : T → Submodule R N) (u : BalancedProduct G S T) :
    Submodule R (BalancedTensorProduct R A M N) :=
  ⨆ p : {p : S × T // BalancedProduct.mk G p.1 p.2 = u},
    Submodule.map₂ (mk R A) (Mg p.val.1) (Ng p.val.2)

variable {Mg : S → Submodule R M} {Ng : T → Submodule R N}

/-- A submodule contains the part of degree `u` exactly when it contains the pure tensors of
homogeneous elements whose degrees have class `u`. -/
theorem gradedPart_le_iff {u : BalancedProduct G S T}
    {W : Submodule R (BalancedTensorProduct R A M N)} :
    gradedPart A Mg Ng u ≤ W ↔ ∀ (s : S) (t : T) (m : M) (n : N), BalancedProduct.mk G s t = u →
      m ∈ Mg s → n ∈ Ng t → tmul R A m n ∈ W := by
  simp only [gradedPart, iSup_le_iff, Submodule.map₂_le, Subtype.forall, Prod.forall, mk_apply]
  exact ⟨fun h s t m n hu hm hn ↦ h s t hu m hm n hn, fun h s t hu m hm n hn ↦ h s t m n hu hm hn⟩

/-- The degree of a pure tensor of homogeneous elements. -/
theorem tmul_mem_gradedPart {s : S} {t : T} {m : M} {n : N} (hm : m ∈ Mg s) (hn : n ∈ Ng t) :
    tmul R A m n ∈ gradedPart A Mg Ng (BalancedProduct.mk G s t) :=
  gradedPart_le_iff.1 le_rfl s t m n rfl hm hn

variable (A) in
/-- When the graded parts of `M` and of `N` span them, those of `M ⊗_A N` span it. -/
theorem iSup_gradedPart (hM : ⨆ s, Mg s = ⊤) (hN : ⨆ t, Ng t = ⊤) :
    ⨆ u : BalancedProduct G S T, gradedPart A Mg Ng u = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z ↦ ?_
  induction z using induction_on with
  | ht m n =>
    have h : Submodule.map₂ (mk R A) (⨆ s, Mg s) (⨆ t, Ng t) ≤
        ⨆ u : BalancedProduct G S T, gradedPart A Mg Ng u := by
      rw [Submodule.map₂_iSup_left]
      refine iSup_le fun s ↦ ?_
      rw [Submodule.map₂_iSup_right]
      refine iSup_le fun t ↦ Submodule.map₂_le.2 fun m hm n hn ↦ ?_
      rw [mk_apply]
      exact Submodule.mem_iSup_of_mem _ (tmul_mem_gradedPart hm hn)
    rw [← mk_apply]
    exact h (Submodule.apply_mem_map₂ (mk R A) (hM ▸ Submodule.mem_top) (hN ▸ Submodule.mem_top))
  | ha z z' hz hz' => exact add_mem hz hz'

section Differential

open MulOpposite

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N] {d : A →ₗ[R] A} {dM : M →ₗ[R] M}
  {dN : N →ₗ[R] N} {Mg : S → Submodule R M} {Ng : T → Submodule R N}

/-- **The tensor differential of graded modules.** If the differentials of a right module `M` and of
a left module `N` have central degree `l`, that is `dM (Mg s) ⊆ Mg (l⁻¹ • s)` and
`dN (Ng t) ⊆ Ng (l • t)`, so has the differential `dM ⊗ 1 + 1 ⊗ dN` of `M ⊗_A N`. -/
theorem ungradedDifferential_mem_gradedPart
    (hM : ∀ (a : A) (m : M), dM (op a • m) = op a • dM m + op (d a) • m)
    (hN : ∀ (a : A) (n : N), dN (a • n) = d a • n + a • dN n) {l : Subgroup.center G}
    (hdM : ∀ {s : S} {m : M}, m ∈ Mg s → dM m ∈ Mg ((l : G)⁻¹ • s))
    (hdN : ∀ {t : T} {n : N}, n ∈ Ng t → dN n ∈ Ng ((l : G) • t)) {u : BalancedProduct G S T}
    {z : BalancedTensorProduct R A M N} (hz : z ∈ gradedPart A Mg Ng u) :
    ungradedDifferential hM hN z ∈ gradedPart A Mg Ng (l • u) := by
  refine (gradedPart_le_iff (W := (gradedPart A Mg Ng (l • u)).comap
    (ungradedDifferential hM hN))).2 (fun s t m n hu hm hn ↦ ?_) hz
  rw [Submodule.mem_comap, ungradedDifferential_tmul, ← hu, BalancedProduct.center_smul_mk]
  refine add_mem ?_ (tmul_mem_gradedPart hm (hdN hn))
  rw [BalancedProduct.mk_smul_right]
  exact tmul_mem_gradedPart (hdM hm) hn

end Differential

end TauCeti.BalancedTensorProduct
