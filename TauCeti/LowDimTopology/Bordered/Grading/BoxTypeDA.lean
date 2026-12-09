/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic
public import TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA
public import TauCeti.Topology.Covering.BalancedProduct.Biset
import TauCeti.Algebra.Group.Action.Pow

/-!
# Gradings of box tensor products with type `DA` bimodules

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by nonabelian groups with
distinguished central elements, type `A` modules by sets with a right action of the grading group,
and type `DA` bimodules `^B P_A` by sets with a left action of the grading group `G_B` of `B` and a
right action of the grading group `G_A` of `A`. This file shows that the box tensor products with a
graded type `DA` bimodule `P` are graded: the `A∞` module `M ⊠ P` of a graded `A∞` right module
`M` over `B` (`TauCeti.TypeDAStructure.typeABoxModule`), and the type `DA` bimodule `P ⊠ Q` of
`P` with a graded type `DA` bimodule `Q = ^A Q_C` (`TauCeti.TypeDAStructure.boxTypeDA`). Together
with the gradings of `M ⊠ N` and `P ⊠ N` for type `D` structures `N`
(`TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic`,
`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic`), these grade the pairings of bordered
invariants along any chain of type `DA` bimodules.

The conventions are those of `TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic` for `M` and of
`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic` for `P` and `Q`: the module `M` is graded by
`Mg : S → Submodule R M` over a left `G_B`-set `S`, on which the right action is written through
inverses, `s · h = h⁻¹ • s`; the generators of `P` are graded by `gr : Y → U` into a set with a left
`G_B` action and a right `G_A` action written as a left action of `G_Aᵐᵒᵖ`, `u · g = op g • u`;
and the differentials of `M` and `P` have the same degree `l_B` (`λ⁻¹` in the bordered algebras).

* **Block matrices.** The operations of both box tensor products feed to the first factor the
  coefficient matrices of the type `DA` bimodule on the right on consecutive blocks of the inputs,
  the entries of the block matrix `TauCeti.TypeDAStructure.blockMatrix`. For homogeneous inputs of
  degrees `gᵢ`, the entry from `x` to `x' ≥ x` has degree `l_B^{1-(x'-x)}` from its source grading
  moved on the right by the product of the degrees of the block
  (`TauCeti.TypeDAStructure.IsGraded.blockMatrix_mem_homogeneousMatrices`).
* **`M ⊠ P`.** The row vectors `ψ : Y → M` of `M ⊠ P` are graded along a map `π : S → U → V` into a
  left `G_A`-set `V` (`TauCeti.boxGradedPartAlong`): `ψ` has degree `v` when each `ψ y` is a sum of
  elements of the `Mg s` with `π s (gr y) = v`. Let `π` be balanced, `π (h • s) u = π s (h⁻¹ • u)`,
  equivariant for the right actions of `G_A`, `π s (u · g) = g⁻¹ • π s u`, and identify the
  central elements, `π s (l_B • u) = l_A⁻¹ • π s u`. Then `M ⊠ P` is graded with differentials of
  degree `l_A` (`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`): along a cut of `a₁, …, aₙ`
  into `k` blocks, the blocks contribute `l_B^{k-n}` and the operation `m_{k+1}` of `M` contributes
  `l_B^{1-k}`, which `π` turns into the degree `l_A^{1-n}` of `m_{n+1}`. In particular, when the
  actions on `U` commute and `l_B • u = u · l_A`, `M ⊠ P` is graded by the balanced product
  `S ×_{G_B} U`, on which `G_A` acts through `U` in the inverse convention
  (`TauCeti.TypeDAStructure.IsGraded.typeABoxModule_balancedProduct`). For the identity bimodule,
  `M ⊠ [I]` is graded as `M`, entrywise
  (`TauCeti.TypeDAStructure.isGraded_typeABoxModule_identity`).
* **Associativity.** With these gradings, `(M ⊠ P) ⊠ N` is graded by `(S ×_{G_B} U) ×_{G_A} T`
  and `M ⊠ (P ⊠ N)` by `S ×_{G_B} (U ×_{G_A} T)`, where `T` grades `N`. A row vector of the first
  has degree `w` exactly when the corresponding row vector of the second has the degree
  corresponding to `w` under the associator of the balanced products
  (`TauCeti.mem_boxGradedPart_boxGradedPart_iff`, `TauCeti.BalancedProduct.bisetProductAssoc`), and
  the associator matches the degree shifts `l_A` and `l_B` of the two differentials
  (`TauCeti.BalancedProduct.bisetProductAssoc_center_smul`).
* **`P ⊠ Q`.** Let `Q` be graded by `grQ : Z → W` with differentials of degree `l_A`, and let
  `π : U → W → V` into a set with a left `G_B` action and a right `G_C` action be balanced,
  `π (u · g) w = π u (g • w)`, equivariant for both actions, and identify the central elements,
  `π u (l_A • w) = l_B • π u w`, where the action of `l_B` on `V` commutes with that of `G_C`.
  Then `P ⊠ Q` is graded by `(y, z) ↦ π (gr y) (grQ z)` with differentials of degree `l_B`
  (`TauCeti.TypeDAStructure.IsGraded.boxTypeDA`): along a cut into `k` blocks, the blocks of `Q`
  contribute `l_A^{k-n}` and the operation `δ¹_{k+1}` of `P` contributes `l_B^{1-k}`. In
  particular `P ⊠ Q` is graded by the balanced product `U ×_{G_A} W` (`TauCeti.BisetProduct`),
  a set with a left `G_B` action and a right `G_C` action
  (`TauCeti.TypeDAStructure.IsGraded.boxTypeDA_bisetProduct`), and for three bimodules the
  gradings of `(P ⊠ Q) ⊠ Q'` and `P ⊠ (Q ⊠ Q')` correspond under the associator of the balanced
  products (`TauCeti.BisetProduct.assoc_mk_mk`). For the
  identity bimodule, `[I] ⊠ Q` is graded as `Q`
  (`TauCeti.TypeDAStructure.isGraded_boxTypeDA_identity`).

Neither statement needs a boundedness hypothesis beyond the one that defines the box tensor
product.

## Main results

* `TauCeti.TypeDAStructure.IsGraded.blockMatrix_mem_homogeneousMatrices`: the degrees of the
  entries of the block matrix.
* `TauCeti.TypeDAStructure.IsGraded.typeABoxModule`: the box tensor product `M ⊠ P` of a graded
  `A∞` module with a graded type `DA` bimodule is a graded `A∞` module.
* `TauCeti.TypeDAStructure.IsGraded.typeABoxModule_balancedProduct`: it is graded by the balanced
  product of the grading sets.
* `TauCeti.mem_boxGradedPart_boxGradedPart_iff`: the gradings of `(M ⊠ P) ⊠ N` and `M ⊠ (P ⊠ N)`
  correspond under the associator.
* `TauCeti.TypeDAStructure.IsGraded.boxTypeDA`: the box tensor product `P ⊠ Q` of graded type `DA`
  bimodules is a graded type `DA` bimodule.
* `TauCeti.TypeDAStructure.IsGraded.boxTypeDA_bisetProduct`: it is graded by the balanced product
  of the grading sets.
* `TauCeti.TypeDAStructure.isGraded_typeABoxModule_identity` and
  `TauCeti.TypeDAStructure.isGraded_boxTypeDA_identity`: the gradings of `M ⊠ [I]` and `[I] ⊠ Q`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of `A∞` modules and type `DA` bimodules by sets with group actions, and of their box
  tensor products by balanced products of the grading sets).
-/

public section

open MulOpposite

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {K : Type*} {ιB : K → B} {Y : Type*} [Fintype Y]
  {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {lB : GB}

/-- **The degrees of the entries of the block matrix.** For inputs `aᵢ` of degrees `gᵢ`, the entry
from `x` to `x' ≥ x` of the block matrix of a graded type `DA` bimodule, the coefficient matrix
`δ_{x'-x}(a_{x+1}, …, a_{x'})` of the block between `x` and `x'`, has degree `l_B^{1-(x'-x)}` from
the source grading moved on the right by the product `g_{x+1} ⋯ g_{x'}` of the degrees of the
block. -/
theorem IsGraded.blockMatrix_mem_homogeneousMatrices (hP : P.IsGraded Ag Bg gr lB) {n : ℕ}
    {g : Fin n → GA} {a : Fin n → A} (ha : ∀ i, a i ∈ Ag (g i)) {x x' : Fin (n + 1)}
    (h : (x : ℕ) ≤ x') :
    P.blockMatrix a x x' ∈ homogeneousMatrices Bg
      (fun y ↦ op (List.ofFn fun l : Fin ((x' : ℕ) - x) ↦
        g ⟨x + l, by have := x'.isLt; have := l.isLt; omega⟩).prod • gr y) gr
      (lB ^ (1 - (((x' : ℕ) - x : ℕ) : ℤ))) := by
  rw [P.blockMatrix_apply_of_le a h]
  exact hP.coeff_mem fun l ↦ ha _

/-- **Multilinear expressions in the entries of the block matrix along a cut.** Let `P` be graded
and the inputs `aᵢ` homogeneous of degrees `gᵢ`. Along a nondecreasing path `x 0 ≤ ⋯ ≤ x k` and a
path `y 0, …, y k` of generators, a multilinear map `f` sends the entries of the block matrix from
`(x t, y t)` to `(x (t + 1), y (t + 1))` into a submodule `p` as soon as it sends there every
family of homogeneous elements `bₜ ∈ Bg hₜ` of the degrees allowed by the blocks,
`hₜ • gr (y (t + 1)) = l_B^{1-(x (t + 1) - x t)} • gr (y t) · Gₜ` with `Gₜ` the product of the
degrees of the block between `x t` and `x (t + 1)`. -/
theorem IsGraded.apply_blockMatrix_mem (hP : P.IsGraded Ag Bg gr lB) {n k : ℕ} {g : Fin n → GA}
    {a : Fin n → A} (ha : ∀ i, a i ∈ Ag (g i)) {N : Type*} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ B) N) {p : Submodule R N}
    {x : Fin (k + 1) → Fin (n + 1)} (hx : ∀ t : Fin k, x t.castSucc ≤ x t.succ)
    (y : Fin (k + 1) → Y)
    (hf : ∀ (h : Fin k → GB) (b : Fin k → B), (∀ t, h t • gr (y t.succ) =
      lB ^ (1 - ((x t.succ : ℤ) - x t.castSucc)) • op (List.ofFn fun l : Fin ((x t.succ : ℕ) -
        x t.castSucc) ↦ g ⟨x t.castSucc + l, by have := (x t.succ).isLt; have := l.isLt; omega⟩
          ).prod • gr (y t.castSucc)) → (∀ t, b t ∈ Bg (h t)) → f b ∈ p) :
    f (fun t ↦ P.blockMatrix a (x t.castSucc) (x t.succ) (y t.castSucc) (y t.succ)) ∈ p := by
  refine f.map_mem_of_mem_homogeneousMatrices
    (fun t ↦ hP.blockMatrix_mem_homogeneousMatrices ha (hx t)) y fun h b hh ↦ hf h b fun t ↦ ?_
  rw [hh t, Nat.cast_sub (hx t)]

section Along

variable {S V : Type*} [MulAction GB S] [MulAction GA V] {lA : Subgroup.center GA}
  {π : S → U → V}

variable [DecidableEq Y] {M : Type*} [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule dB M} {Mg : S → Submodule R M}

/-- **The box tensor product `M ⊠ P` of graded structures is graded.** Let `M` be an `A∞` right
module over `B` graded by `Mg` over a `G_B`-set `S`, and `P` a type `DA` bimodule `^B P_A` graded by
`gr : Y → U`, both with differentials of degree `l_B`. Let `π : S → U → V` into a left `G_A`-set be
balanced, `π (h • s) u = π s (h⁻¹ • u)`, equivariant for the right actions of `G_A`,
`π s (op g • u) = g⁻¹ • π s u`, and identify the central element `l_A` with `l_B`,
`π s (l_B • u) = l_A⁻¹ • π s u`. Then the `A∞` module `M ⊠ P` over `A` is graded, with
differentials of degree `l_A`, by the row vectors of each degree along `π`. -/
theorem IsGraded.typeABoxModule [CharP R 2] (hP : P.IsGraded Ag Bg gr lB)
    (hMm : Mm.IsGraded Bg Mg lB) (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hπB : ∀ (h : GB) s u, π (h • s) u = π s (h⁻¹ • u))
    (hπA : ∀ (g : GA) s u, π s (op g • u) = g⁻¹ • π s u)
    (hπl : ∀ s u, π s (lB • u) = (lA : GA)⁻¹ • π s u) :
    (P.typeABoxModule Mm hM).IsGraded Ag (boxGradedPartAlong Mg π gr) lA := by
  obtain ⟨L, hL⟩ := id hM
  rw [UngradedAInfinityRightModule.isGraded_iff]
  intro n g a v ψ ha hψ
  rw [typeABoxModule_act, P.typeABoxAct_apply Mm hL]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun x _ ↦ ?_
  split_ifs with hx
  swap
  · exact zero_mem _
  -- Only the nondecreasing paths, which cut `a₁, …, aₙ` into blocks, contribute.
  by_cases hmono : Monotone x
  swap
  · rw [P.apply_blockMatrix_eq_zero_of_not_monotone a ((Mm.matrix Y).act k) hmono,
      LinearMap.zero_apply]
    exact zero_mem _
  have hstep (t : Fin k) : x t.castSucc ≤ x t.succ := Fin.monotone_iff_le_succ.mp hmono t
  rw [mem_boxGradedPartAlong_iff]
  intro z
  rw [UngradedAInfinityRightModule.matrix_act, UngradedAInfinityRightModule.matrixAct_apply]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  split_ifs with hz
  swap
  · exact zero_mem _
  refine Submodule.iSup_induction _ (motive := fun m ↦ Mm.act k _ m ∈ _)
    (mem_boxGradedPartAlong_iff.mp hψ (y 0)) ?_
    (by rw [map_zero]; exact zero_mem _) fun m m' hm hm' ↦ by rw [map_add]; exact add_mem hm hm'
  rintro ⟨s, hs⟩ m hm
  -- By multilinearity it suffices to treat homogeneous entries of the degrees allowed by the
  -- blocks.
  refine hP.apply_blockMatrix_mem ha ((LinearMap.applyₗ m).compMultilinearMap (Mm.act k)) hstep y
    fun h b hh hb ↦ Submodule.mem_iSup_of_mem ⟨_, ?_⟩ (hMm.act_mem hb hm)
  -- Along the cut the blocks contribute `l_B^{k-n}`, which `π` turns into `l_A^{n-k}`, and the
  -- product of their degrees is that of the `gᵢ`.
  have hpath : π ((List.ofFn h).prod⁻¹ • lB ^ ((k : ℤ) - 1) • s) (gr z) =
      ((List.ofFn g).prod⁻¹ * (lA : GA) ^ ((n : ℤ) - k)) •
        π (lB ^ ((k : ℤ) - 1) • s) (gr (y 0)) := by
    have := apply_inv_prod_ofFn_smul (fun g ↦ (Subgroup.mem_center_iff.mp lA.property g).symm)
      hπB hπA hπl h _ (fun t ↦ (x t : ℤ)) (fun t ↦ gr (y t)) hh (lB ^ ((k : ℤ) - 1) • s)
    rw [List.prod_ofFn_prod_ofFn_blocks g x hstep hx.1 hx.2, hx.1, hx.2, hz] at this
    -- The cut runs from `0` to `n`, so it has length `n`.
    have hlen : ((Fin.last n : ℕ) : ℤ) - ((0 : Fin (n + 1)) : ℕ) = n := by
      simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, sub_zero]
    rwa [hlen] at this
  -- The operation `m_{k+1}` contributes `l_B^{1-k}`, which `π` turns into `l_A^{k-1}`.
  have hop : π (lB ^ ((k : ℤ) - 1) • s) (gr (y 0)) = (lA : GA) ^ ((k : ℤ) - 1) • v := by
    rw [apply_zpow_smul_left hπB hπl, hs]
  rw [hpath, hop, smul_smul, mul_assoc, ← zpow_add, sub_add_sub_cancel, smul_smul]

/-- **The box tensor product `M ⊠ P` is graded by the balanced product of the grading sets.** Let
`M` be an `A∞` right module over `B` graded by `Mg` over a `G_B`-set `S`, and `P = ^B P_A` graded
by `gr : Y → U`, both with differentials of degree `l_B`, where the actions of `G_B` and `G_A` on
`U` commute and `u · l_A = l_B • u`. Then the `A∞` module `M ⊠ P` over `A` is graded, with
differentials of degree `l_A`, by the row vectors of each degree in the balanced product
`S ×_{G_B} U`, on which `G_A` acts through `U` in the inverse convention of type `A` gradings,
`g • ⟦s, u⟧ = ⟦s, u · g⁻¹⟧`. -/
theorem IsGraded.typeABoxModule_balancedProduct [CharP R 2] [SMulCommClass GB GAᵐᵒᵖ U]
    (hP : P.IsGraded Ag Bg gr lB) (hMm : Mm.IsGraded Bg Mg lB)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) (hl : ∀ u : U, op (lA : GA) • u = lB • u) :
    (P.typeABoxModule Mm hM).IsGraded Ag (boxGradedPart (G := GB) Mg gr) lA := by
  rw [← boxGradedPartAlong_mk]
  exact hP.typeABoxModule hMm hM BalancedProduct.mk_smul_left BalancedProduct.mk_op_smul
    fun s u ↦ by rw [← hl, BalancedProduct.mk_op_smul]

end Along

/-! ### The box tensor product of two type `DA` bimodules -/

section BoxTypeDA

variable {C : Type*} [Ring C] [Algebra R C] {GC : Type*} [Group GC] {Cg : GC → Submodule R C}
  {dC : C →ₗ[R] C} {KA : Type*} {ιA : KA → A} {Z : Type*} [Fintype Z] [DecidableEq Z]
  {Q : TypeDAStructure dC dA ιA Z} {W : Type*} [MulAction GA W] [MulAction GCᵐᵒᵖ W] {grQ : Z → W}
  {V : Type*} [MulAction GB V] [MulAction GCᵐᵒᵖ V] {lA : GA} {π : U → W → V}

variable [DecidableEq Y] [CharP R 2]

/-- **The box tensor product `P ⊠ Q` of graded type `DA` bimodules is graded.** Let `P = ^B P_A`
be graded by `gr : Y → U` with differentials of degree `l_B`, and `Q = ^A Q_C` by `grQ : Z → W`
with differentials of degree `l_A`. Let `π : U → W → V` into a set with a left `G_B` action and a
right `G_C` action be balanced, `π (u · g) w = π u (g • w)`, equivariant for both actions, and
identify `l_A` with `l_B`, `π u (l_A • w) = l_B • π u w`, where the action of `l_B` on `V` commutes
with the right action of `G_C`; for instance the quotient map to the balanced product
`U ×_{G_A} W` when the actions on `U` and on `W` commute and `u · l_A = l_B • u`
(`TauCeti.TypeDAStructure.IsGraded.boxTypeDA_bisetProduct`). Then `P ⊠ Q` is
graded by `(y, z) ↦ π (gr y) (grQ z)` with differentials of degree `l_B`. -/
theorem IsGraded.boxTypeDA (hP : P.IsGraded Ag Bg gr lB)
    (hQ : Q.IsGraded Cg Ag grQ lA) (hdB : IsUngradedDGAlgebra dB)
    (hPK : ∃ K, ∀ k, K ≤ k → P.coeff k = 0)
    (hπA : ∀ (g : GA) u w, π (op g • u) w = π u (g • w))
    (hπB : ∀ (h : GB) u w, π (h • u) w = h • π u w)
    (hπC : ∀ (c : GC) u w, π u (op c • w) = op c • π u w)
    (hπl : ∀ u w, π u (lA • w) = lB • π u w)
    (hlC : ∀ (c : GC) (v : V), lB • op c • v = op c • lB • v) :
    (P.boxTypeDA Q hdB hPK).IsGraded Cg Bg (fun p ↦ π (gr p.1) (grQ p.2)) lB := by
  obtain ⟨L, hL⟩ := id hPK
  rw [isGraded_iff]
  intro n g c hc
  rw [mem_homogeneousMatrices_iff]
  intro p q
  rw [boxTypeDA_coeff, P.boxTypeDACoeff_eq_sum Q hdB hL]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun x _ ↦
    Submodule.sum_mem _ fun w _ ↦ ?_
  split_ifs with hx
  swap
  · exact zero_mem _
  -- Only the nondecreasing paths, which cut `c₁, …, cₙ` into blocks, contribute.
  by_cases hmono : Monotone x
  swap
  · have h0 := Q.apply_blockMatrix_eq_zero_of_not_monotone c
      ((Matrix.entryLinearMap R B p.1 q.1).compMultilinearMap ((P.coeff k).compLinearMap
        fun t ↦ Matrix.entryLinearMap R A (w t.castSucc) (w t.succ))) hmono
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      Matrix.entryLinearMap_apply] at h0
    rw [h0]
    exact zero_mem _
  have hstep (t : Fin k) : x t.castSucc ≤ x t.succ := Fin.monotone_iff_le_succ.mp hmono t
  -- By multilinearity it suffices to treat homogeneous entries of the degrees allowed by the
  -- blocks.
  refine hQ.apply_blockMatrix_mem hc ((Matrix.entryLinearMap R B p.1 q.1).compMultilinearMap
    (P.coeff k)) hstep w fun h b hh hb ↦ ?_
  refine Submodule.iSup_induction _ (motive := (· ∈ _))
    (mem_homogeneousMatrices_iff.mp (hP.coeff_mem hb) p.1 q.1) ?_ (zero_mem _) fun _ _ ↦ add_mem
  rintro ⟨β, hβ⟩ b' hb'
  refine Submodule.mem_iSup_of_mem ⟨β, ?_⟩ hb'
  -- Along the cut the blocks of `Q` contribute `l_A^{k-n}`, which `π` turns into `l_B^{k-n}`, and
  -- the product of their degrees is that of the `gᵢ`.
  have hpath : π (gr p.1) ((List.ofFn h).prod • grQ q.2) =
      lB ^ ((k : ℤ) - n) • op (List.ofFn g).prod • π (gr p.1) (grQ p.2) := by
    have := apply_prod_ofFn_smul hπA hπC hπl hlC h _ (fun t ↦ (x t : ℤ)) (fun t ↦ grQ (w t)) hh
      (gr p.1)
    rw [List.prod_ofFn_prod_ofFn_blocks g x hstep hx.1 hx.2.1, hx.1, hx.2.1, hx.2.2.1,
      hx.2.2.2] at this
    -- The cut runs from `0` to `n`, so it has length `n`.
    have hlen : ((Fin.last n : ℕ) : ℤ) - ((0 : Fin (n + 1)) : ℕ) = n := by
      simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, sub_zero]
    rwa [hlen] at this
  -- The operation `δ¹_{k+1}` of `P` contributes `l_B^{1-k}`.
  rw [← hπB, hβ, hπB, hπA, hpath, smul_smul, ← zpow_add, sub_add_sub_cancel]

/-- **The box tensor product `P ⊠ Q` is graded by the balanced product of the grading sets.** Let
`P = ^B P_A` be graded by `gr : Y → U` with differentials of degree `l_B`, and `Q = ^A Q_C` by
`grQ : Z → W` with differentials of degree `l_A`, where the left and right actions on `U` commute,
as do those on `W`, and `u · l_A = l_B • u`. Then `P ⊠ Q` is graded by `(y, z) ↦ ⟦gr y, grQ z⟧`
in the balanced product `U ×_{G_A} W`, with its left `G_B` action and right `G_C` action, and
differentials of degree `l_B`. -/
theorem IsGraded.boxTypeDA_bisetProduct [SMulCommClass GB GAᵐᵒᵖ U] [SMulCommClass GA GCᵐᵒᵖ W]
    (hP : P.IsGraded Ag Bg gr lB) (hQ : Q.IsGraded Cg Ag grQ lA) (hdB : IsUngradedDGAlgebra dB)
    (hPK : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) (hl : ∀ u : U, op lA • u = lB • u) :
    (P.boxTypeDA Q hdB hPK).IsGraded Cg Bg (fun p ↦ BisetProduct.mk GA (gr p.1) (grQ p.2)) lB :=
  hP.boxTypeDA hQ hdB hPK BisetProduct.mk_op_smul
    (fun h u w ↦ (BisetProduct.smul_mk h u w).symm)
    (fun c u w ↦ (BisetProduct.op_smul_mk (op c) u w).symm)
    (fun u ↦ BisetProduct.mk_smul_of_op_smul_eq (hl u))
    fun c v ↦ smul_comm lB (op c) v

end BoxTypeDA

/-! ### The identity bimodule -/

section Identity

variable {G : Type*} [Group G] {Ag : G → Submodule R A} {d : A →ₗ[R] A} {ι : K → A} [Fintype K]
  [DecidableEq K] [CharP R 2] {M : Type*} [AddCommGroup M] [Module R M] {S : Type*}
  [MulAction G S] {Mg : S → Submodule R M} {Mm : UngradedAInfinityRightModule d M}

/-- **The grading of `M ⊠ [I]`.** Let `A` be graded by `Ag`, with `Ag g * Ag h ⊆ Ag (g * h)` and
idempotents of degree `1`, and let `M` be a graded `A∞` module over `A` with differentials of
central degree `l`. Then `M ⊠ [I]` is graded as `M`, entrywise: its row vectors of degree `s` are
those whose entries all have degree `s`. The map `π s u = u⁻¹ • s` from `S` and the regular
`G`-biset `G` grading `[I]` is balanced, equivariant and identifies `l` with itself. -/
theorem isGraded_typeABoxModule_identity (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0)
    (hιι : ∀ s, ι s * ι s = ι s) (hsum : ∑ s, ι s = 1)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hι1 : ∀ s, ι s ∈ Ag 1) {l : Subgroup.center G} (hMm : Mm.IsGraded Ag Mg l)
    (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0) :
    ((identity ι hd hι hιι hsum).typeABoxModule Mm hM).IsGraded Ag
      (fun s ↦ Submodule.pi Set.univ fun _ ↦ Mg s) l := by
  have h := (isGraded_identity hd hι hιι hsum hA hι1 (l : G)).typeABoxModule hMm hM
    (π := fun s (u : G) ↦ u⁻¹ • s) (lA := l)
    (fun h s u ↦ by rw [smul_eq_mul, mul_inv_rev, inv_inv, mul_smul])
    (fun g s u ↦ by rw [op_smul_eq_mul, mul_inv_rev, mul_smul])
    fun s u ↦ by
      rw [smul_eq_mul, mul_inv_rev, Subgroup.mem_center_iff.mp (inv_mem l.property) u⁻¹,
        mul_smul]
  convert h using 2 with s
  -- Along `π`, the label of an entry of degree `s` at a generator of degree `1` is `s` itself.
  have hsup : (⨆ s' : {s' : S // (1 : G)⁻¹ • s' = s}, Mg s') = Mg s :=
    le_antisymm (iSup_le fun s' ↦ (congrArg Mg (by simpa using s'.property)).le)
      (le_iSup_of_le ⟨s, by rw [inv_one, one_smul]⟩ le_rfl)
  ext ψ
  simp only [Submodule.mem_pi, Set.mem_univ, true_implies, mem_boxGradedPartAlong_iff, hsup]

/-- **The grading of `[I] ⊠ Q`.** Let `A` be graded by `Ag`, with `Ag g * Ag h ⊆ Ag (g * h)` and
idempotents of degree `1`, and let `Q = ^A Q_C` be graded by `grQ : Z → W` with differentials of
central degree `l`, where the actions of `G` and `G_C` on `W` commute. Then `[I] ⊠ Q` is graded as
`Q`, by `(s, z) ↦ grQ z`. The action map `π u w = u • w` from the regular `G`-biset `G` grading
`[I]` is balanced, equivariant and identifies `l` with itself. -/
theorem isGraded_boxTypeDA_identity {C : Type*} [Ring C] [Algebra R C] {GC : Type*} [Group GC]
    {Cg : GC → Submodule R C} {dC : C →ₗ[R] C} {KA : Type*} {ιA : KA → A} {Z : Type*}
    [Fintype Z] [DecidableEq Z] {Q : TypeDAStructure dC d ιA Z} {W : Type*} [MulAction G W]
    [MulAction GCᵐᵒᵖ W] [SMulCommClass G GCᵐᵒᵖ W] {grQ : Z → W} {l : Subgroup.center G}
    (hd : IsUngradedDGAlgebra d) (hι : ∀ s, d (ι s) = 0) (hιι : ∀ s, ι s * ι s = ι s)
    (hsum : ∑ s, ι s = 1) (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hι1 : ∀ s, ι s ∈ Ag 1) (hQ : Q.IsGraded Cg Ag grQ l) :
    ((identity ι hd hι hιι hsum).boxTypeDA Q hd
      ⟨2, fun _ hk ↦ identity_coeff_eq_zero hd hι hιι hsum (by omega)⟩).IsGraded Cg Ag
      (fun p ↦ grQ p.2) l := by
  simpa using (isGraded_identity hd hι hιι hsum hA hι1 (l : G)).boxTypeDA hQ hd _
    (π := fun (u : G) (w : W) ↦ u • w) (fun g u w ↦ by rw [op_smul_eq_mul, mul_smul])
    (fun h u w ↦ by rw [smul_eq_mul, mul_smul]) (fun c u w ↦ smul_comm u (op c) w)
    (fun u w ↦ by rw [smul_smul, smul_smul, Subgroup.mem_center_iff.mp l.property u])
    fun c v ↦ smul_comm (l : G) (op c) v

end Identity

end TypeDAStructure

/-! ### Associativity of the gradings -/

section Assoc

variable {R : Type*} [CommSemiring R] {GA GB : Type*} [Group GA] [Group GB] {S U T : Type*}
  [MulAction GB S] [MulAction GB U] [MulAction GAᵐᵒᵖ U] [SMulCommClass GB GAᵐᵒᵖ U]
  [MulAction GA T] {M : Type*} [AddCommMonoid M] [Module R M] {Mg : S → Submodule R M}
  {X Y : Type*} [Finite Y]

/-- **The gradings of `(M ⊠ P) ⊠ N` and `M ⊠ (P ⊠ N)` agree.** Let `M` be graded by `Mg` over a
`G_B`-set `S`, the generators `Y` of a bimodule `P = ^B P_A` by `gr : Y → U` into a
`(G_B, G_A)`-biset, and the generators `X` of a type `D` structure (or a bimodule) `N` over `A` by
`grN : X → T` into a `G_A`-set. Grade `M ⊠ P` by the balanced product `S ×_{G_B} U`
(`TauCeti.TypeDAStructure.IsGraded.typeABoxModule_balancedProduct`), so that `(M ⊠ P) ⊠ N` is graded
by `(S ×_{G_B} U) ×_{G_A} T`, and grade `P ⊠ N` by the biset composition `U ×_{G_A} T`, so that
`M ⊠ (P ⊠ N)` is graded by `S ×_{G_B} (U ×_{G_A} T)`. Then a row vector of `(M ⊠ P) ⊠ N` has
degree `w` exactly when the corresponding row vector of `M ⊠ (P ⊠ N)`, over the generators
`Y × X`, has the degree corresponding to `w` under the associator of the balanced products. This
is the identification of row vectors under which the associativity
`TauCeti.TypeDAStructure.typeABoxDifferential_typeABoxModule` holds. -/
theorem mem_boxGradedPart_boxGradedPart_iff {gr : Y → U} {grN : X → T}
    {w : BalancedProduct GA (BalancedProduct GB S U) T} {φ : X → Y → M} :
    φ ∈ boxGradedPart (boxGradedPart Mg gr) grN w ↔
      (fun p : Y × X ↦ φ p.2 p.1) ∈
        boxGradedPart Mg (fun p ↦ BisetProduct.mk GA (gr p.1) (grN p.2))
          (BalancedProduct.bisetProductAssoc GB S GA U T w) := by
  simp only [mem_boxGradedPart_iff, mem_iSup_boxGradedPart_iff, Prod.forall]
  rw [forall_comm]
  refine forall₂_congr fun y x ↦ ?_
  -- The associator matches the conditions on the degrees of the entries.
  have h : (fun s ↦ BalancedProduct.mk GA (BalancedProduct.mk GB s (gr y)) (grN x) = w) =
      fun s ↦ BalancedProduct.mk GB s (BisetProduct.mk GA (gr y) (grN x)) =
        BalancedProduct.bisetProductAssoc GB S GA U T w := by
    funext s
    rw [← BalancedProduct.bisetProductAssoc_mk_mk, Equiv.apply_eq_iff_eq]
  rw [h]

end Assoc

end TauCeti
