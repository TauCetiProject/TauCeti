/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Grading.BalancedProduct
public import TauCeti.LowDimTopology.Bordered.BalancedTensor
public import TauCeti.LowDimTopology.Bordered.Grading.Basic

/-!
# The induced module of a graded type `D` structure and its tensor products

Let `A` be a differential algebra graded by a group `G`, with a differential of central degree `l`
(`λ⁻¹` in the bordered algebras of Lipshitz, Ozsváth and Thurston), and let `N` be a type `D`
structure over `A` whose generators are graded by a left `G`-set `T` through `gr : X → T`. The
induced differential left module `A ⊠ N` is then graded by `T`, with `a ⊗ x` of degree
`|a| · gr x`: this file defines its graded parts and shows that its differential has degree `l`.

For a right module `M` graded by a `G`-set `S`, the tensor product `M ⊗_A (A ⊠ N)` is graded by the
balanced product `S ×_G T` (`TauCeti.BalancedTensorProduct.gradedPart`), as is the box tensor
product `M ⊠ N` (`TauCeti.boxGradedPart`). The identification
`TauCeti.TypeDStructure.balancedTensorEquiv` of the two, `m ⊗ (a ⊗ x) ↦ m * a ⊗ x`, preserves
degrees and reflects them.

## Main definitions

* `TauCeti.TypeDStructure.inducedGradedPart`: the graded parts of `A ⊠ N`.

## Main results

* `TauCeti.TypeDStructure.smul_mem_inducedGradedPart`,
  `TauCeti.TypeDStructure.iSup_inducedGradedPart`: the left action of `A` on `A ⊠ N` is graded, and
  the graded parts span `A ⊠ N` when those of `A` span `A`.
* `TauCeti.TypeDStructure.inducedDifferential_mem_inducedGradedPart`: the differential of `A ⊠ N`
  has degree `l`.
* `TauCeti.BalancedTensorProduct.ungradedDifferential_mem_gradedPart`: the differential of a tensor
  product of graded differential modules has degree `l`.
* `TauCeti.TypeDStructure.balancedTensorEquiv_mem_boxGradedPart_iff`: the identification
  `M ⊗_A (A ⊠ N) ≃ M ⊠ N` matches the graded parts.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of type `D` structures and of their tensor products by `G`-sets).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {S T : Type*} [MulAction G S] [MulAction G T]

/-- **The tensor differential of graded modules.** If the differentials of a right module `M` and of
a left module `N` have central degree `l`, that is `dM (Mg s) ⊆ Mg (l⁻¹ • s)` and
`dN (Ng t) ⊆ Ng (l • t)`, so has the differential `dM ⊗ 1 + 1 ⊗ dN` of `M ⊗_A N`. -/
theorem BalancedTensorProduct.ungradedDifferential_mem_gradedPart {M N : Type*} [AddCommGroup M]
    [Module R M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N] {d : A →ₗ[R] A}
    {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
    (hM : ∀ (a : A) (m : M), dM (op a • m) = op a • dM m + op (d a) • m)
    (hN : ∀ (a : A) (n : N), dN (a • n) = d a • n + a • dN n)
    {Mg : S → Submodule R M} {Ng : T → Submodule R N} {l : Subgroup.center G}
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

namespace TypeDStructure

variable {d : A →ₗ[R] A} {K : Type*} {ι : K → A} {X : Type*} [Fintype X]
  {N : TypeDStructure d ι X}

/-! ### The graded induced module -/

variable (N Ag) in
/-- The part **of degree `t`** of the induced module `A ⊠ N` of a type `D` structure whose
generators are graded by `gr : X → T`: the row vectors `ψ`, standing for `∑ x, ψ x ⊗ x`, such that
each `ψ x` is a sum of elements of degrees `g` with `g • gr x = t`. -/
def inducedGradedPart (gr : X → T) (t : T) : Submodule R N.inducedModule :=
  (boxGradedPartAlong Ag (· • ·) gr t).comap (N.inducedModule.subtype.restrictScalars R)

/-- An element of `A ⊠ N` has degree `t` exactly when its entry at each generator `x` is a sum of
elements of degrees `g` with `g • gr x = t`. -/
@[simp]
theorem mem_inducedGradedPart_iff {gr : X → T} {t : T} {ψ : N.inducedModule} :
    ψ ∈ N.inducedGradedPart Ag gr t ↔
      ∀ x, (ψ : X → A) x ∈ ⨆ g : {g : G // g • gr x = t}, Ag g := by
  rw [inducedGradedPart, Submodule.mem_comap, mem_boxGradedPartAlong_iff,
    LinearMap.restrictScalars_apply, Submodule.subtype_apply]

/-- The generator `1 ⊗ x` has the degree of `x` when the idempotents have degree `1`. -/
theorem generator_mem_inducedGradedPart [DecidableEq X] (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι : ∀ k, ι k ∈ Ag 1) (gr : X → T) (x : X) :
    N.generator hidem x ∈ N.inducedGradedPart Ag gr (gr x) := by
  refine mem_inducedGradedPart_iff.2 fun y ↦ ?_
  rw [coe_generator]
  rcases eq_or_ne y x with rfl | hy
  · rw [Pi.single_eq_same]
    exact Submodule.mem_iSup_of_mem ⟨1, one_smul G _⟩ (hι _)
  · rw [Pi.single_eq_of_ne hy]
    exact zero_mem _

/-- **The left action of `A` on `A ⊠ N` is graded**: an element of `A` of degree `g` carries the
part of degree `t` to the part of degree `g • t`. -/
theorem smul_mem_inducedGradedPart
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h)) {gr : X → T} {g : G}
    {t : T} {a : A} {ψ : N.inducedModule} (ha : a ∈ Ag g) (hψ : ψ ∈ N.inducedGradedPart Ag gr t) :
    a • ψ ∈ N.inducedGradedPart Ag gr (g • t) := by
  refine mem_inducedGradedPart_iff.2 fun x ↦ ?_
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine Submodule.iSup_induction _ (motive := fun b ↦ a * b ∈ _)
    (mem_inducedGradedPart_iff.1 hψ x) ?_ (by rw [mul_zero]; exact zero_mem _)
    fun b b' hb hb' ↦ by rw [mul_add]; exact add_mem hb hb'
  rintro ⟨h, rfl⟩ b hb
  exact Submodule.mem_iSup_of_mem ⟨g * h, mul_smul g h _⟩ (hA ha hb)

/-- When the graded parts of `A` span it and the idempotents have degree `1`, the graded parts of
`A ⊠ N` span it. -/
theorem iSup_inducedGradedPart (hAg : ⨆ g, Ag g = ⊤)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hidem : ∀ k, IsIdempotentElem (ι k)) (hι : ∀ k, ι k ∈ Ag 1) (gr : X → T) :
    ⨆ t, N.inducedGradedPart Ag gr t = ⊤ := by
  classical
  refine Submodule.eq_top_iff'.2 fun ψ ↦ ?_
  rw [← sum_smul_generator hidem ψ]
  refine sum_mem fun x _ ↦ ?_
  have hx : (ψ : X → A) x ∈ ⨆ g, Ag g := hAg ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := fun a ↦ a • N.generator hidem x ∈ _) hx
    (fun g a ha ↦ ?_) (by rw [zero_smul]; exact zero_mem _)
    fun a a' ha ha' ↦ by rw [add_smul]; exact add_mem ha ha'
  exact Submodule.mem_iSup_of_mem _
    (smul_mem_inducedGradedPart hA ha (generator_mem_inducedGradedPart hidem hι gr x))

omit [Fintype X] in
/-- The part of degree `t` of the row vectors with values in `A`, along the action of `G` on `T`, is
their part of degree `⟦1, t⟧ ∈ G ×_G T` for the grading of `A` as a right module over itself. -/
private theorem boxGradedPart_inv_mk_one (gr : X → T) (t : T) :
    boxGradedPart (fun g : G ↦ Ag g⁻¹) gr (BalancedProduct.mk G 1 t) =
      boxGradedPartAlong Ag (· • ·) gr t := by
  ext φ
  rw [mem_boxGradedPart_iff, mem_boxGradedPartAlong_iff]
  refine forall_congr' fun x ↦ ?_
  have h (g : G) : BalancedProduct.mk G g (gr x) = BalancedProduct.mk G 1 t ↔ g⁻¹ • gr x = t := by
    rw [BalancedProduct.mk_eq_mk_iff]
    constructor
    · rintro ⟨h, hg, ht⟩
      rw [smul_eq_mul, mul_one] at hg
      rw [← ht, ← hg, inv_smul_smul]
    · exact fun ht ↦ ⟨g, by simp, by rw [← ht, smul_inv_smul]⟩
  have : ⨆ g : {g : G // BalancedProduct.mk G g (gr x) = BalancedProduct.mk G 1 t}, Ag (g.val)⁻¹ =
      ⨆ g : {g : G // g • gr x = t}, Ag g :=
    Equiv.iSup_congr ((Equiv.inv G).subtypeEquiv fun g ↦ h g) fun _ ↦ rfl
  rw [this]

/-- **The differential of the induced module `A ⊠ N` has degree `l`** when the differential of `A`
and the structure map of `N` have central degree `l`. -/
theorem inducedDifferential_mem_inducedGradedPart (hd : IsUngradedDGAlgebra d)
    (hι : ∀ k, d (ι k) = 0)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    {l : Subgroup.center G} (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l) {t : T} {ψ : N.inducedModule}
    (hψ : ψ ∈ N.inducedGradedPart Ag gr t) :
    N.inducedDifferential hd hι ψ ∈ N.inducedGradedPart Ag gr ((l : G) • t) := by
  have hψ' : (ψ : X → A) ∈ boxGradedPart (fun g : G ↦ Ag g⁻¹) gr (BalancedProduct.mk G 1 t) := by
    rw [boxGradedPart_inv_mk_one]
    exact mem_boxGradedPartAlong_iff.2 (mem_inducedGradedPart_iff.1 hψ)
  have h := boxDifferential_self_mem_boxGradedPart (Ag := Ag) hA hdl hN hψ'
  rw [BalancedProduct.center_smul_mk, boxGradedPart_inv_mk_one] at h
  refine mem_inducedGradedPart_iff.2 ?_
  rw [coe_inducedDifferential_apply]
  exact mem_boxGradedPartAlong_iff.1 h

/-! ### Tensor products with the graded induced module -/

variable {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]
  [IsScalarTower R Aᵐᵒᵖ M] {Mg : S → Submodule R M}

/-- **The identification `M ⊗_A (A ⊠ N) ≃ M ⊠ N` matches the graded parts.** Let the right action of
`A` on `M` be graded and let the idempotents have degree `1`. Then an element of `M ⊗_A (A ⊠ N)` has
degree `u ∈ S ×_G T` exactly when the corresponding row vector does. -/
theorem balancedTensorEquiv_mem_boxGradedPart_iff (hidem : ∀ k, IsIdempotentElem (ι k))
    (hι : ∀ k, ι k ∈ Ag 1)
    (hM : ∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s))
    {gr : X → T} {u : BalancedProduct G S T} {z : BalancedTensorProduct R A M N.inducedModule} :
    (balancedTensorEquiv N M hidem z : X → M) ∈ boxGradedPart Mg gr u ↔
      z ∈ BalancedTensorProduct.gradedPart A Mg (N.inducedGradedPart Ag gr) u := by
  classical
  constructor
  · intro h
    rw [← (balancedTensorEquiv N M hidem).symm_apply_apply z, balancedTensorEquiv_symm_apply]
    refine sum_mem fun x _ ↦ ?_
    -- The entry at `x` is a sum of elements of degrees `s` with `⟦s, gr x⟧ = u`.
    refine Submodule.iSup_induction _ (motive := fun m ↦ BalancedTensorProduct.tmul R A m
      (N.generator hidem x) ∈ BalancedTensorProduct.gradedPart A Mg (N.inducedGradedPart Ag gr) u)
      (mem_boxGradedPart_iff.1 h x) ?_ ?_ fun m m' hm hm' ↦ ?_
    · rintro ⟨s, rfl⟩ m hm
      exact BalancedTensorProduct.tmul_mem_gradedPart hm
        (generator_mem_inducedGradedPart hidem hι gr x)
    · rw [BalancedTensorProduct.zero_tmul]
      exact zero_mem _
    · rw [BalancedTensorProduct.add_tmul]
      exact add_mem hm hm'
  · refine fun hz ↦ (BalancedTensorProduct.gradedPart_le_iff (W := (boxGradedPart Mg gr u).comap
      ((N.boxTensor M).subtype ∘ₗ (balancedTensorEquiv N M hidem).toLinearMap))).2
      (fun s t m ψ hu hm hψ ↦ ?_) hz
    rw [Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.subtype_apply, coe_balancedTensorEquiv_tmul, mem_boxGradedPart_iff]
    intro x
    refine Submodule.iSup_induction _ (motive := fun a ↦ op a • m ∈ _)
      (mem_inducedGradedPart_iff.1 hψ x) ?_ (by rw [op_zero, zero_smul]; exact zero_mem _)
      fun a a' ha ha' ↦ by rw [op_add, add_smul]; exact add_mem ha ha'
    rintro ⟨g, rfl⟩ a ha
    exact Submodule.mem_iSup_of_mem ⟨g⁻¹ • s, by rw [BalancedProduct.mk_smul_left, inv_inv, hu]⟩
      (hM hm ha)

end TypeDStructure

end TauCeti
