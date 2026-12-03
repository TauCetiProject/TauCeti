/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeA
public import TauCeti.LowDimTopology.Bordered.Grading.TypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDA
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Multilinear.Span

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
(`TauCeti.LowDimTopology.Bordered.Grading.TypeA`, `TauCeti.LowDimTopology.Bordered.Grading.TypeDA`),
these grade the pairings of bordered invariants along any chain of type `DA` bimodules.

The conventions are those of `TauCeti.LowDimTopology.Bordered.Grading.TypeA` for `M` and of
`TauCeti.LowDimTopology.Bordered.Grading.TypeDA` for `P` and `Q`: the module `M` is graded by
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
  central elements, `π s (l_B • u) = l_A⁻¹ • π s u`; for instance the quotient map to the balanced
  product `S ×_{G_B} U` when the actions on `U` commute and `l_B • u = u · l_A`. Then `M ⊠ P` is
  graded with differentials of degree `l_A` (`TauCeti.TypeDAStructure.IsGraded.typeABoxModule`):
  along a cut of `a₁, …, aₙ` into `k` blocks, the blocks contribute `l_B^{k-n}` and the operation
  `m_{k+1}` of `M` contributes `l_B^{1-k}`, which `π` turns into the degree `l_A^{1-n}` of
  `m_{n+1}`. For the identity bimodule, `M ⊠ [I]` is graded as `M`, entrywise
  (`TauCeti.TypeDAStructure.isGraded_typeABoxModule_identity`).
* **`P ⊠ Q`.** Let `Q` be graded by `grQ : Z → W` with differentials of degree `l_A`, and let
  `π : U → W → V` into a set with a left `G_B` action and a right `G_C` action be balanced,
  `π (u · g) w = π u (g • w)`, equivariant for both actions, and identify the central elements,
  `π u (l_A • w) = l_B • π u w`, where the action of `l_B` on `V` commutes with that of `G_C`.
  Then `P ⊠ Q` is graded by `(y, z) ↦ π (gr y) (grQ z)` with differentials of degree `l_B`
  (`TauCeti.TypeDAStructure.IsGraded.boxTypeDA`): along a cut into `k` blocks, the blocks of `Q`
  contribute `l_A^{k-n}` and the operation `δ¹_{k+1}` of `P` contributes `l_B^{1-k}`. For the
  identity bimodule, `[I] ⊠ Q` is graded as `Q`
  (`TauCeti.TypeDAStructure.isGraded_boxTypeDA_identity`).

Neither statement needs a boundedness hypothesis beyond the one that defines the box tensor
product.

## Main results

* `TauCeti.TypeDAStructure.IsGraded.blockMatrix_mem_homogeneousMatrices`: the degrees of the
  entries of the block matrix.
* `TauCeti.TypeDAStructure.IsGraded.typeABoxModule`: the box tensor product `M ⊠ P` of a graded
  `A∞` module with a graded type `DA` bimodule is a graded `A∞` module.
* `TauCeti.TypeDAStructure.IsGraded.boxTypeDA`: the box tensor product `P ⊠ Q` of graded type `DA`
  bimodules is a graded type `DA` bimodule.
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
  let D (t : Fin k) : Set B := ⋃ h : {h : GB // h • gr (y t.succ) =
    lB ^ (1 - ((x t.succ : ℤ) - x t.castSucc)) • op (List.ofFn fun l : Fin ((x t.succ : ℕ) -
      x t.castSucc) ↦ g ⟨x t.castSucc + l, by have := (x t.succ).isLt; have := l.isLt; omega⟩
        ).prod • gr (y t.castSucc)}, (Bg h : Set B)
  have hspan (t : Fin k) : P.blockMatrix a (x t.castSucc) (x t.succ) (y t.castSucc) (y t.succ) ∈
      Submodule.span R (D t) := by
    rw [← Submodule.iSup_eq_span, ← Nat.cast_sub (hx t)]
    exact mem_homogeneousMatrices_iff.mp (hP.blockMatrix_mem_homogeneousMatrices ha (hx t)) _ _
  refine Submodule.span_le.mpr ?_ (f.map_mem_span_image_pi D hspan)
  rintro _ ⟨b, hb, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, D, Set.mem_iUnion, SetLike.mem_coe] at hb
  choose h hh using hb
  exact hf (fun t ↦ h t) b (fun t ↦ (h t).property) hh

section Along

variable {S V : Type*} [MulAction GB S] [MulAction GA V] {lA : Subgroup.center GA}
  {π : S → U → V}

/-- **Degrees along a path of generators.** Let `π` be balanced, equivariant for the right actions
of `G_A`, and identify `l_B` with `l_A⁻¹`. Along a path `u 0, …, u k` whose step `t` is carried back
by `h t` to `l_B^{1-(e (t+1) - e t)} • u t · G t`, moving the label `s` by the product
`h 0 ⋯ h (k-1)` on the right multiplies the value of `π` at the endpoint by
`(G 0 ⋯ G (k-1))⁻¹ l_A^{e k - e 0 - k}`. -/
private theorem apply_inv_prod_ofFn_smul
    (hπB : ∀ (h : GB) s u, π (h • s) u = π s (h⁻¹ • u))
    (hπA : ∀ (g : GA) s u, π s (op g • u) = g⁻¹ • π s u)
    (hπl : ∀ s u, π s (lB • u) = (lA : GA)⁻¹ • π s u) :
    ∀ {k : ℕ} (h : Fin k → GB) (G : Fin k → GA) (e : Fin (k + 1) → ℤ) (u : Fin (k + 1) → U),
      (∀ t, h t • u t.succ = lB ^ (1 - (e t.succ - e t.castSucc)) • op (G t) • u t.castSucc) →
      ∀ s, π ((List.ofFn h).prod⁻¹ • s) (u (Fin.last k)) =
        ((List.ofFn G).prod⁻¹ * (lA : GA) ^ (e (Fin.last k) - e 0 - k)) • π s (u 0)
  | 0, h, G, e, u, _, s => by simp
  | k + 1, h, G, e, u, hu, s => by
    have ih := apply_inv_prod_ofFn_smul hπB hπA hπl (fun t ↦ h t.succ) (fun t ↦ G t.succ)
      (fun t ↦ e t.succ) (fun t ↦ u t.succ)
      (fun t ↦ by simpa only [Fin.succ_castSucc] using hu t.succ) ((h 0)⁻¹ • s)
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at ih
    -- The first step: `h 0` carries `u 1` back to `l_B^{1-(e 1 - e 0)} • u 0 · G 0`.
    have h0 : π ((h 0)⁻¹ • s) (u 1) =
        ((lA : GA) ^ (-(1 - (e 1 - e 0))) * (G 0)⁻¹) • π s (u 0) := by
      have hu0 := hu 0
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hu0
      rw [hπB, inv_inv, hu0, apply_zpow_smul (hπl s), inv_zpow', hπA, smul_smul]
    rw [List.ofFn_succ (f := h), List.prod_cons, mul_inv_rev, mul_smul, ih, h0, smul_smul,
      List.ofFn_succ (f := G), List.prod_cons, mul_inv_rev]
    -- The central powers of `l_A` collect past `(G 0)⁻¹`.
    have hc (z : ℤ) (x : GA) : (lA : GA) ^ z * x = x * (lA : GA) ^ z :=
      (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ lA.property z) x).symm
    rw [hc (-(1 - (e 1 - e 0))), ← mul_assoc, mul_assoc _ ((lA : GA) ^ _), hc]
    congr 1
    rw [mul_assoc, mul_assoc, mul_assoc, ← zpow_add]
    congr 3
    push_cast
    ring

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
  -- Along the cut the blocks contribute `l_B^{k-n}` and the operation `m_{k+1}` contributes
  -- `l_B^{1-k}`; `π` turns these into `l_A^{n-1}`.
  have hpath := apply_inv_prod_ofFn_smul hπB hπA hπl h _ (fun t ↦ (x t : ℤ)) (fun t ↦ gr (y t)) hh
    (lB ^ ((k : ℤ) - 1) • s)
  rw [← hz, hpath, hπB, ← zpow_neg, apply_zpow_smul (hπl s), inv_zpow', hs, smul_smul, neg_neg,
    List.prod_ofFn_prod_ofFn_blocks g x hstep hx.1 hx.2, hx.1, hx.2, Fin.val_last, Fin.val_zero,
    mul_assoc, ← zpow_add, smul_smul]
  congr 3
  push_cast
  ring

end Along

/-! ### The box tensor product of two type `DA` bimodules -/

section BoxTypeDA

variable {C : Type*} [Ring C] [Algebra R C] {GC : Type*} [Group GC] {Cg : GC → Submodule R C}
  {dC : C →ₗ[R] C} {KA : Type*} {ιA : KA → A} {Z : Type*} [Fintype Z] [DecidableEq Z]
  {Q : TypeDAStructure dC dA ιA Z} {W : Type*} [MulAction GA W] [MulAction GCᵐᵒᵖ W] {grQ : Z → W}
  {V : Type*} [MulAction GB V] [MulAction GCᵐᵒᵖ V] {lA : GA} {π : U → W → V}

omit [MulAction GB U] in
/-- **Degrees along a path of generators of the second factor.** Let `π` be balanced, equivariant
for the right actions of `G_C`, and identify `l_A` with `l_B`, whose action commutes with the right
action of `G_C`. Along a path `w 0, …, w k` whose step `t` is carried back by `h t` to
`l_A^{1-(e (t+1) - e t)} • w t · G t`, moving the endpoint by the product `h 0 ⋯ h (k-1)` multiplies
the value of `π` by `l_B^{k-(e k - e 0)}` on the left and by `G 0 ⋯ G (k-1)` on the right. -/
private theorem apply_prod_ofFn_smul
    (hπA : ∀ (g : GA) u w, π (op g • u) w = π u (g • w))
    (hπC : ∀ (c : GC) u w, π u (op c • w) = op c • π u w)
    (hπl : ∀ u w, π u (lA • w) = lB • π u w)
    (hlC : ∀ (c : GC) (v : V), lB • op c • v = op c • lB • v) :
    ∀ {k : ℕ} (h : Fin k → GA) (G : Fin k → GC) (e : Fin (k + 1) → ℤ) (w : Fin (k + 1) → W),
      (∀ t, h t • w t.succ = lA ^ (1 - (e t.succ - e t.castSucc)) • op (G t) • w t.castSucc) →
      ∀ u, π u ((List.ofFn h).prod • w (Fin.last k)) =
        lB ^ ((k : ℤ) - (e (Fin.last k) - e 0)) • op (List.ofFn G).prod • π u (w 0)
  | 0, h, G, e, w, _, u => by simp
  | k + 1, h, G, e, w, hw, u => by
    have ih := apply_prod_ofFn_smul hπA hπC hπl hlC (fun t ↦ h t.succ) (fun t ↦ G t.succ)
      (fun t ↦ e t.succ) (fun t ↦ w t.succ)
      (fun t ↦ by simpa only [Fin.succ_castSucc] using hw t.succ) (op (h 0) • u)
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at ih
    -- The first step: `h 0` carries `w 1` back to `l_A^{1-(e 1 - e 0)} • w 0 · G 0`.
    have h0 : π (op (h 0) • u) (w 1) = lB ^ (1 - (e 1 - e 0)) • op (G 0) • π u (w 0) := by
      have hw0 := hw 0
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at hw0
      rw [hπA, hw0, apply_zpow_smul (hπl u), hπC]
    have hcomm (z : ℤ) (c : GC) (v : V) : op c • lB ^ z • v = lB ^ z • op c • v :=
      apply_zpow_smul (f := (op c • ·)) (fun v ↦ (hlC c v).symm) z v
    rw [List.ofFn_succ (f := h), List.prod_cons, mul_smul, ← hπA, ih, h0, hcomm, smul_smul,
      smul_smul, ← zpow_add, List.ofFn_succ (f := G), List.prod_cons, op_mul]
    congr 2
    push_cast
    ring

variable [DecidableEq Y] [CharP R 2]

/-- **The box tensor product `P ⊠ Q` of graded type `DA` bimodules is graded.** Let `P = ^B P_A`
be graded by `gr : Y → U` with differentials of degree `l_B`, and `Q = ^A Q_C` by `grQ : Z → W`
with differentials of degree `l_A`. Let `π : U → W → V` into a set with a left `G_B` action and a
right `G_C` action be balanced, `π (u · g) w = π u (g • w)`, equivariant for both actions, and
identify `l_A` with `l_B`, `π u (l_A • w) = l_B • π u w`, where the action of `l_B` on `V` commutes
with the right action of `G_C`; for instance the quotient map to the balanced product
`U ×_{G_A} W` when the actions on `U` and on `W` commute and `u · l_A = l_B • u`. Then `P ⊠ Q` is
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
  · obtain ⟨t, ht⟩ : ∃ t : Fin k, x t.succ < x t.castSucc := by
      by_contra! h
      exact hmono (Fin.monotone_iff_le_succ.mpr h)
    rw [(P.coeff k).map_coord_zero t (by rw [Q.blockMatrix_apply_of_lt c ht, Matrix.zero_apply]),
      Matrix.zero_apply]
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
  -- The operation `δ¹_{k+1}` of `P` contributes `l_B^{1-k}` and the blocks of `Q` contribute
  -- `l_A^{k-n}`, which `π` turns into `l_B^{k-n}`.
  have hpath := apply_prod_ofFn_smul hπA hπC hπl hlC h _ (fun t ↦ (x t : ℤ)) (fun t ↦ grQ (w t)) hh
    (gr p.1)
  rw [← hπB, hβ, ← hx.2.2.2, hπB, hπA, hpath, smul_smul, ← zpow_add,
    List.prod_ofFn_prod_ofFn_blocks g x hstep hx.1 hx.2.1, hx.1, hx.2.1, hx.2.2.1, Fin.val_last,
    Fin.val_zero]
  congr 2
  push_cast
  ring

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

end TauCeti
