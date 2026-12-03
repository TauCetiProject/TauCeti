/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.Basic
public import TauCeti.LowDimTopology.Bordered.Grading.TypeDA
public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.TypeDD
public import TauCeti.LowDimTopology.Bordered.TypeDD
public import TauCeti.RingTheory.TensorProduct.Grading
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Gradings of type `DD` structures

A type `DD` structure over differential algebras `(A, d_A)` and `(B, d_B)` is a type `D` structure
over `A ⊗ B` with the differential `d_A ⊗ 1 + 1 ⊗ d_B` (`TauCeti.TypeDDStructure`). Following
Lipshitz, Ozsváth and Thurston, when `A` is graded by a group `G_A` with a central element `l_A`
and `B` by a group `G_B` with a central element `l_B`, each differential shifting degrees by its
central element, `A ⊗ B` is graded by `G_A ×_λ G_B`, the quotient of `G_A × G_B` identifying
`(l_A, 1)` with `(1, l_B)`. In that grading `d_A ⊗ 1 + 1 ⊗ d_B` has the single central degree
`(l_A, 1)`, so the graded type `D` theory of `TauCeti.LowDimTopology.Bordered.Grading.Basic` applies
to type `DD` structures: a type `DD` structure is graded by a set `U` with an action of
`G_A × G_B`, and its structure map, morphisms and box tensor products are graded as for any type
`D` structure, over the parts `TauCeti.tensorGradedPart Ag Bg l_A l_B` of `A ⊗ B` and with the
central element `(l_A, 1)` (`TauCeti.mul_mem_tensorGradedPart`,
`TauCeti.ungradedTensorDifferential_mem_tensorGradedPart`, `Set.center_prod`).

This file grades the **exterior tensor product** `N ⊗ N'` of a type `D` structure `N` over `A` and
a type `D` structure `N'` over `B` (`TauCeti.TypeDStructure.tensorProduct`), with coefficient
matrix `δ ⊗ 1 + 1 ⊗ δ'`. If `N` is graded by a `G_A`-set `T` with structure map of degree `l_A` and
`N'` by a `G_B`-set `T'` with structure map of degree `l_B`, then `N ⊗ N'` is graded by any
`G_A × G_B`-set `U` receiving a map `π : T → T' → U` with
`π (g • t) (h • t') = (g, h) • π t t'`, with structure map of degree `(l_A, 1)`
(`TauCeti.TypeDStructure.tensorProductCoeff_mem_homogeneousMatrices`). The term `δ ⊗ 1` has degree
`(l_A, 1)` and the term `1 ⊗ δ'` has degree `(1, l_B)`; these agree because the parts of `A ⊗ B`
do not distinguish them (`TauCeti.homogeneousMatrices_tensorGradedPart_mul_left_eq`). The grading
set `U` need not identify `(l_A, 1)` with `(1, l_B)`: for the regular sets `T = G_A` and
`T' = G_B`, the pairing `π = Prod.mk` into the regular set `G_A × G_B` qualifies. Kronecker
products `F ⊗ G` of homogeneous morphisms have the product degree
(`TauCeti.kroneckerTMul_mem_homogeneousMatrices`).

It also grades the **box tensor product** `P ⊠ N` of a type `DA` bimodule `^B P_A` with a type
`DD` structure `N` over `A` and `C` (`TauCeti.TypeDAStructure.boxTensorTypeDD`), which is the box
tensor product of `N`, as a type `D` structure over `A ⊗ C`, with the extension `P ⊗ [I_C]` of `P`
by the identity bimodule of `C` (`TauCeti.TypeDAStructure.rTensor`).

* **The extension `P ⊗ [I_C]`.** Let `P` be graded by a set `U` with a left action of `G_B` and a
  right action of `G_A`, with differentials of degree `l`, where `u · l_A = l • u`
  (`TauCeti.TypeDAStructure.IsGraded`). Its operations on pure tensors are
  `δ¹(y ⊗ w, a₁ ⊗ c₁, …, aₙ ⊗ cₙ) = ∑ δ¹(y, a₁, …, aₙ) ⊗ ιC w * c₁ ⋯ cₙ * ιC w'`, so the `C` factor
  has the product of the degrees of the `cᵢ`. Hence `P ⊗ [I_C]` is graded, over the gradings of
  `A ⊗ C` and `B ⊗ C` by `G_A × G_C` and `G_B × G_C` identifying `(l_A, 1)` with `(1, l_C)` and
  `(l, 1)` with `(1, l_C)`, with differentials of degree `(l, 1)`, by any set `U'` with a left
  action of `G_B × G_C` and a right action of `G_A × G_C` receiving an equivariant map
  `ρ : U → U'` on whose image the two actions of `G_C` agree
  (`TauCeti.TypeDAStructure.IsGraded.rTensor`). An input of degree `g` in `A ⊗ C` is a sum of
  pure tensors of degrees `(l_A ^ m, l_C ^ (-m)) g`; for inputs of the degrees
  `(l_A ^ mᵢ, l_C ^ (-mᵢ)) gᵢ` the output degree is moved by `(l, l_C⁻¹) ^ (m₀ + ⋯ + mₙ₋₁)`,
  which the grading of `B ⊗ C` does not see. For the identity bimodule of `A`, graded by `G_A`,
  the map `g ↦ (g, 1)` into the regular `G_A × G_C`-biset qualifies
  (`TauCeti.TypeDAStructure.isGraded_rTensor_identity`).
* **The box tensor product `P ⊠ N`.** If `N` has structure map of degree `(l_A, 1)` for a grading
  by a `G_A × G_C`-set `T_N`, the grading of `P ⊗ [I_C]` and the theorem
  `TauCeti.TypeDAStructure.IsGraded.boxCoeff_mem_homogeneousMatrices` for type `D` structures over
  `A ⊗ C` grade `P ⊠ N` by `y ⊗ x ↦ π (gr (y, w)) (grN x)`, with structure map of degree `(l, 1)`,
  for any balanced equivariant map `π : U' → T_N → V` into a `G_B × G_C`-set identifying `(l_A, 1)`
  with `(l, 1)` (`TauCeti.TypeDAStructure.IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices`).
  So `P ⊠ N` is a graded type `DD` structure over `B` and `C`; `[I] ⊠ N` is graded as `N`
  (`TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff_mem_homogeneousMatrices`).

The hypotheses are those satisfied by the matched algebras `A(Z)` of pointed matched circles,
graded by their strand grading groups with central element `λ⁻¹`
(`TauCeti.StrandsAlgebra.mul_mem_matchedGradedPart`,
`TauCeti.StrandsAlgebra.matchedDifferential_mem_matchedGradedPart`,
`TauCeti.StrandGradingGroup.lambda_mem_center`), over whose tensor products the type `DD`
bimodules of bordered Heegaard Floer homology are type `D` structures.

## Main results

* `TauCeti.TypeDStructure.tensorProductCoeff_mem_homogeneousMatrices`: the exterior tensor product
  of graded type `D` structures is a graded type `DD` structure, with structure map of degree
  `(l_A, 1)`.
* `TauCeti.TypeDAStructure.IsGraded.rTensor`: the extension `P ⊗ [I_C]` of a graded type `DA`
  bimodule is graded.
* `TauCeti.TypeDAStructure.IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices`: the box tensor
  product `P ⊠ N` of a graded type `DA` bimodule with a graded type `DD` structure is a graded type
  `DD` structure, with structure map of degree `(l, 1)`.
* `TauCeti.TypeDAStructure.isGraded_rTensor_identity`,
  `TauCeti.TypeDAStructure.boxTensorTypeDD_identity_coeff_mem_homogeneousMatrices`: the gradings of
  `[I_A] ⊗ [I_C]` and of `[I] ⊠ N`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type `DD` structures), §2.3 (box tensor products of bimodules) and §2.5 (gradings of bimodules
  by `G_1 ×_λ G_2`-sets).
-/

public section

open MulOpposite
open scoped TensorProduct Kronecker

namespace TauCeti

namespace TypeDStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S S' : Type*} {ιA : S → A} {ιB : S' → B}
  {GA GB : Type*} [Group GA] [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B}
  {lA : GA} {lB : GB} {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X']
  {T T' U : Type*} [MulAction GA T] [MulAction GB T'] [MulAction (GA × GB) U]

/-- **The exterior tensor product of graded type `D` structures is graded.** Let the structure map
of `N` have degree `l_A` for a grading `gr` by a `G_A`-set, the structure map of `N'` degree `l_B`
for a grading `gr'` by a `G_B`-set, and the idempotents have degree `1`. For a map
`π : T → T' → U` into a `G_A × G_B`-set with `π (g • t) (h • t') = (g, h) • π t t'`, the
coefficient matrix `δ ⊗ 1 + 1 ⊗ δ'` of `N ⊗ N'` is homogeneous of degree `(l_A, 1)` for the
grading `(x, x') ↦ π (gr x) (gr' x')`, over the parts of `A ⊗ B` identifying `(l_A, 1)` with
`(1, l_B)`. -/
theorem tensorProductCoeff_mem_homogeneousMatrices {N : TypeDStructure dA ιA X}
    {N' : TypeDStructure dB ιB X'} (hιA : ∀ s, ιA s ∈ Ag 1) (hιB : ∀ s', ιB s' ∈ Bg 1)
    {gr : X → T} {gr' : X' → T'} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr lA)
    (hN' : N'.coeff ∈ homogeneousMatrices Bg gr' gr' lB) {π : T → T' → U}
    (hπ : ∀ (g : GA) (h : GB) (t : T) (t' : T'), π (g • t) (h • t') = (g, h) • π t t') :
    tensorProductCoeff N N' ∈ homogeneousMatrices (tensorGradedPart Ag Bg lA lB)
      (fun p ↦ π (gr p.1) (gr' p.2)) (fun p ↦ π (gr p.1) (gr' p.2)) (lA, 1) := by
  have h₁ := kroneckerTMul_mem_homogeneousMatrices (lA := lA) (lB := lB) hπ hN
    (idMorphism_mem_homogeneousMatrices N' hιB gr')
  have h₂ := kroneckerTMul_mem_homogeneousMatrices (lA := lA) (lB := lB) hπ
    (idMorphism_mem_homogeneousMatrices N hιA gr) hN'
  -- The term `1 ⊗ δ'` has degree `(1, l_B)`, which the parts of `A ⊗ B` identify with `(l_A, 1)`.
  have h := homogeneousMatrices_tensorGradedPart_mul_left_eq (Ag := Ag) (Bg := Bg) (lA := lA)
    (lB := lB) (fun p : X × X' ↦ π (gr p.1) (gr' p.2)) (fun p : X × X' ↦ π (gr p.1) (gr' p.2)) 1
  rw [mul_one, mul_one] at h
  rw [tensorProductCoeff_def, h]
  exact add_mem (h ▸ h₁) h₂

end TypeDStructure

namespace TypeDAStructure

/-! ### The extension `P ⊗ [I_C]` -/

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring C]
  [Algebra R C] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C} {S W : Type*} {ιB : S → B}
  {ιC : W → C} [Fintype W] [CharP R 2] {Y : Type*} [Fintype Y]
  {GA GB GC : Type*} [Group GA] [Group GB] [Group GC] {Ag : GA → Submodule R A}
  {Bg : GB → Submodule R B} {Cg : GC → Submodule R C} {lA : GA} {lC : GC}
  {U : Type*} [MulAction GB U] [MulAction GAᵐᵒᵖ U]
  {U' : Type*} [MulAction (GB × GC) U'] [MulAction (GA × GC)ᵐᵒᵖ U']
  {hC : IsUngradedDGAlgebra dC} {hι : ∀ w, dC (ιC w) = 0} {hιι : ∀ w, ιC w * ιC w = ιC w}
  {hsum : ∑ w, ιC w = 1}

/-- **The degree of an output of `P ⊗ [I_C]`.** For inputs of the degrees
`(l_A ^ mᵢ gᵢ, l_C ^ (-mᵢ) kᵢ)`, the coefficient of `P ⊗ [I_C]` from `y ⊗ w` to `y' ⊗ w'` is a sum
of pure tensors `b ⊗ c` with `h • gr y' = l^{1-n} • gr y · (l_A ^ N g₀ ⋯ gₙ₋₁)` for the degree `h`
of `b` and `c` of degree `l_C ^ (-N) k₀ ⋯ kₙ₋₁`, where `N = m₀ + ⋯ + mₙ₋₁`. Moving that degree by
`(l, l_C⁻¹) ^ (-N)` gives a degree allowed by the grading `(y, w) ↦ ρ (gr y)`. -/
private theorem smul_rho_eq {GA GB GC U U' : Type*} [Group GA] [Group GB] [Group GC]
    [MulAction GB U] [MulAction GAᵐᵒᵖ U] [MulAction (GB × GC) U'] [MulAction (GA × GC)ᵐᵒᵖ U']
    {lA : GA} {l : GB} (hlA : lA ∈ Subgroup.center GA) (hl : ∀ u : U, op lA • u = l • u)
    {ρ : U → U'} (hρB : ∀ (h : GB) (u : U), ρ (h • u) = (h, (1 : GC)) • ρ u)
    (hρA : ∀ (g : GA) (u : U), ρ (op g • u) = op (g, (1 : GC)) • ρ u)
    (hρC : ∀ (k : GC) (u : U), op ((1 : GA), k) • ρ u = ((1 : GB), k) • ρ u)
    (lC : GC) (N n : ℤ) (h : GB) (G : GA) (K : GC) {u u' : U}
    (hh : h • u' = l ^ n • op (lA ^ N * G) • u) :
    (l ^ (-N) * h, lC ^ (-(-N)) * (lC ^ (-N) * K)) • ρ u' =
      ((l, 1) : GB × GC) ^ n • op ((G, K) : GA × GC) • ρ u := by
  -- `op l_A` and `l` act on `U` by the same permutation, so do their powers.
  have hperm : MulAction.toPermHom GAᵐᵒᵖ U (op lA ^ N) = MulAction.toPermHom GB U (l ^ N) := by
    rw [map_zpow, map_zpow]
    exact congrArg (· ^ N) (Equiv.ext hl)
  have hG : op (lA ^ N * G) • u = l ^ N • op G • u := by
    rw [← (Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hlA N) G), op_mul, mul_smul, op_zpow]
    exact DFunLike.congr_fun hperm _
  have hpow : ((l, 1) : GB × GC) ^ n = (l ^ n, 1) := by
    ext <;> simp
  calc (l ^ (-N) * h, lC ^ (-(-N)) * (lC ^ (-N) * K)) • ρ u'
      = (l ^ (-N), K) • ρ (h • u') := by
        rw [hρB, smul_smul, Prod.mk_mul_mk, mul_one, neg_neg, ← mul_assoc, ← zpow_add,
          add_neg_cancel, zpow_zero, one_mul]
    _ = (l ^ (-N) * l ^ n * l ^ N, K) • ρ (op G • u) := by
        rw [hh, hG, hρB, hρB, smul_smul, smul_smul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one,
          mul_one, mul_assoc]
    _ = ((l, 1) : GB × GC) ^ n • op ((G, K) : GA × GC) • ρ u := by
        rw [show ((G, K) : GA × GC) = (G, 1) * (1, K) by simp, op_mul, mul_smul, ← hρA, hρC,
          smul_smul, hpow, Prod.mk_mul_mk, mul_one, one_mul]
        congr 2
        group

/-- In a multiplicatively graded algebra `C` whose idempotents `ιC w` have degree `1` and sum to
`1`, the product `ιC w * c₀ ⋯ cₙ₋₁ * ιC w'` of elements `cᵢ` of degrees `kᵢ` has degree
`k₀ ⋯ kₙ₋₁`. -/
private theorem mul_prod_ofFn_mul_mem {R C GC W : Type*} [CommSemiring R] [Semiring C]
    [Module R C] [Group GC] [Fintype W] {Cg : GC → Submodule R C} {ιC : W → C}
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hsum : ∑ w, ιC w = 1) {n : ℕ} {k : Fin n → GC} {c : Fin n → C}
    (hc : ∀ i, c i ∈ Cg (k i)) (w w' : W) :
    ιC w * (List.ofFn c).prod * ιC w' ∈ Cg (List.ofFn k).prod := by
  -- `Cg` is a graded monoid for the additive form of `G_C`.
  let _ : SetLike.GradedMonoid fun k : Additive GC ↦ Cg k.toMul :=
    { one_mem := hsum ▸ Submodule.sum_mem _ fun w _ ↦ hιC w
      mul_mem := fun _ _ _ _ ha hb ↦ hCg ha hb }
  have hprod := SetLike.list_prod_ofFn_mem_graded (A := fun k : Additive GC ↦ Cg k.toMul)
    (fun i ↦ Additive.ofMul (k i)) c hc
  simp only [toMul_list_sum, List.map_ofFn, Function.comp_def, toMul_ofMul] at hprod
  have h := hCg (hCg (hιC w) hprod) (hιC w')
  rwa [one_mul, mul_one] at h

/-- **The extension `P ⊗ [I_C]` of a graded type `DA` bimodule is graded.** Let `P` be a type `DA`
bimodule graded by `gr : Y → U` with differentials of degree `l`, where `op l_A • u = l • u` for
the degree `l_A` of the differential of `A`, and let `C` be graded by `Cg` multiplicatively, with
idempotents of degree `1`. Let `ρ : U → U'` map into a set with a left action of `G_B × G_C` and
a right action of `G_A × G_C`, equivariant for the embeddings `h ↦ (h, 1)` and `g ↦ (g, 1)`, whose
image the two actions of `G_C` move in the same way. Then `P ⊗ [I_C]` is graded by
`(y, w) ↦ ρ (gr y)` over the gradings of `A ⊗ C` and `B ⊗ C` in which `(l_A, 1)` is identified
with `(1, l_C)` and `(l, 1)` with `(1, l_C)` (`TauCeti.tensorGradedPart`), with differentials of
degree `(l, 1)`: on pure tensors `δ¹(y ⊗ w, a₁ ⊗ c₁, …, aₙ ⊗ cₙ)` is `δ¹(y, a₁, …, aₙ)` tensored
with `ιC w * c₁ ⋯ cₙ * ιC w'`, of degree the product of the degrees of the `cᵢ`. -/
theorem IsGraded.rTensor {P : TypeDAStructure dA dB ιB Y} {gr : Y → U} {l : GB}
    (hP : P.IsGraded Ag Bg gr l)
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hlA : lA ∈ Subgroup.center GA) (hlC : lC ∈ Subgroup.center GC)
    (hl : ∀ u : U, op lA • u = l • u) {ρ : U → U'}
    (hρB : ∀ (h : GB) (u : U), ρ (h • u) = (h, (1 : GC)) • ρ u)
    (hρA : ∀ (g : GA) (u : U), ρ (op g • u) = op (g, (1 : GC)) • ρ u)
    (hρC : ∀ (k : GC) (u : U), op ((1 : GA), k) • ρ u = ((1 : GB), k) • ρ u) :
    (P.rTensor ιC hC hι hιι hsum).IsGraded (tensorGradedPart Ag Cg lA lC)
      (tensorGradedPart Bg Cg l lC) (fun p ↦ ρ (gr p.1)) ((l, 1) : GB × GC) := by
  refine isGraded_iff.mpr fun n g a ha ↦ ?_
  -- The parts of `A ⊗ C` are spanned by pure tensors of homogeneous elements; by multilinearity
  -- it suffices to treat inputs which are such pure tensors.
  let D (i : Fin n) : Set (A ⊗[R] C) := {x | ∃ (m : ℤ) (a' : A) (c' : C),
    a' ∈ Ag (lA ^ m * (g i).1) ∧ c' ∈ Cg (lC ^ (-m) * (g i).2) ∧ a' ⊗ₜ[R] c' = x}
  have hspan (i : Fin n) : a i ∈ Submodule.span R (D i) :=
    (tensorGradedPart_le_iff (p := Submodule.span R (D i))).2
      (fun m a' ha' c' hc' ↦ Submodule.subset_span ⟨m, a', c', ha', hc', rfl⟩) (ha i)
  refine Submodule.span_le.mpr ?_
    (((P.rTensor ιC hC hι hιι hsum).coeff n).map_mem_span_image_pi D hspan)
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, D, Set.mem_ofPred_eq] at hx
  choose m a' c' ha' hc' hx using hx
  obtain rfl : x = fun i ↦ a' i ⊗ₜ[R] c' i := funext fun i ↦ (hx i).symm
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  rw [rTensor_coeff_tmul_apply]
  -- The `B` factor has the degree allowed by the grading of `P`, for the inputs `a'ᵢ` of degrees
  -- `l_A ^ mᵢ gᵢ`; the `C` factor has the product of the degrees `l_C ^ (-mᵢ) kᵢ` of the `c'ᵢ`.
  have hb := mem_homogeneousMatrices_iff.mp
    (hP.coeff_mem (g := fun i ↦ lA ^ m i * (g i).1) ha') p.1 q.1
  have hc := mul_prod_ofFn_mul_mem hCg hιC hsum hc' p.2 q.2
  rw [show (fun i ↦ lC ^ (-m i) * (g i).2) = fun i ↦ lC ^ ((-m) i) * (g i).2 from rfl,
    List.prod_ofFn_zpow_mul (fun i ↦ Subgroup.mem_center_iff.mp hlC _)] at hc
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hc
  refine Submodule.iSup_induction _ (motive := fun b ↦ b ⊗ₜ[R] _ ∈ _) hb ?_
    (by rw [TensorProduct.zero_tmul]; exact zero_mem _)
    fun _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul]; exact add_mem h₁ h₂
  rintro ⟨h, hh⟩ b hb
  rw [List.prod_ofFn_zpow_mul (fun i ↦ Subgroup.mem_center_iff.mp hlA _)] at hh
  have hprod : (List.ofFn g).prod =
      ((List.ofFn fun i ↦ (g i).1).prod, (List.ofFn fun i ↦ (g i).2).prod) := by
    ext
    · simp [Prod.fst_list_prod, List.map_ofFn, Function.comp_def]
    · simp [Prod.snd_list_prod, List.map_ofFn, Function.comp_def]
  -- The degree of `b ⊗ c` is moved by `(l, l_C⁻¹) ^ (-N)` to the allowed one.
  refine Submodule.mem_iSup_of_mem ⟨_, hprod ▸ smul_rho_eq hlA hl hρB hρA hρC lC _ _ h _ _ hh⟩
    (by rw [tensorGradedPart_zpow_mul_zpow_neg_mul]; exact tmul_mem_tensorGradedPart hb hc)

section Identity

variable {T : Type*} [Fintype T] {ιA : T → A}

/-- **The grading of `[I_A] ⊗ [I_C]`.** Let `A` and `C` be graded multiplicatively by `Ag` and `Cg`,
with idempotents of degree `1`, and let the degree `l_A` of the differential of `A` be central.
The extension of the identity bimodule of `A`, graded by `G_A` as in
`TauCeti.TypeDAStructure.isGraded_identity`, is graded by the regular `G_A × G_C`-biset
`G_A × G_C`, every generator in degree `1`. This is `TauCeti.TypeDAStructure.IsGraded.rTensor` for
`ρ g = (g, 1)`. -/
theorem isGraded_rTensor_identity (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0)
    (hιAι : ∀ t, ιA t * ιA t = ιA t) (hsumA : ∑ t, ιA t = 1)
    (hAg : ∀ {g h : GA} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hιAg : ∀ t, ιA t ∈ Ag 1)
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hlA : lA ∈ Subgroup.center GA) (hlC : lC ∈ Subgroup.center GC) :
    ((identity ιA hdA hιA hιAι hsumA).rTensor ιC hC hι hιι hsum).IsGraded
      (tensorGradedPart Ag Cg lA lC) (tensorGradedPart Ag Cg lA lC)
      (fun _ ↦ (1 : GA × GC)) ((lA, 1) : GA × GC) := by
  simpa [Prod.mk_one_one] using
    (isGraded_identity hdA hιA hιAι hsumA hAg hιAg lA).rTensor hCg hιC hlA hlC
    (fun u ↦ by rw [op_smul_eq_mul, smul_eq_mul, Subgroup.mem_center_iff.mp hlA u])
    (ρ := fun g ↦ ((g, 1) : GA × GC)) (fun h u ↦ by simp) (fun g u ↦ by simp)
    fun k u ↦ by simp

end Identity

/-! ### The box tensor product with a type `DD` structure -/

section BoxTensorTypeDD

variable [DecidableEq W] {T : Type*} [DecidableEq T] {ιA : T → A} {idemA : Y → T}
  {X : Type*} [Fintype X] [DecidableEq X] {TN : Type*} [MulAction (GA × GC) TN]
  {V : Type*} [MulAction (GB × GC) V]

/-- **The box tensor product `P ⊠ N` with a type `DD` structure is graded.** Let `P ⊗ [I_C]` be
graded by `gr : Y × W → U'` over the gradings of `A ⊗ C` and `B ⊗ C` identifying `(l_A, 1)` with
`(1, l_C)` and `(l, 1)` with `(1, l_C)`, with differentials of degree `(l, 1)`, as given by
`TauCeti.TypeDAStructure.IsGraded.rTensor` when `P` is graded. Let the type `DD` structure `N` over
`A` and `C` have structure map of degree `(l_A, 1)` for a grading `grN : X → T_N` by a
`G_A × G_C`-set, with `l_A` central. Let `π : U' → T_N → V` into a `G_B × G_C`-set be balanced,
`π (u · g) t = π u (g • t)`, equivariant, `π (h • u) t = h • π u t`, and identify `(l_A, 1)` with
`(l, 1)`. Then the structure map of `P ⊠ N` has degree `(l, 1)` for the grading
`y ⊗ x ↦ π (gr (y, w)) (grN x)`, where `w` is the idempotent of `C` of `x`: `P ⊠ N` is a graded
type `DD` structure over `B` and `C`. -/
theorem IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices {P : TypeDAStructure dA dB ιB Y}
    {gr : Y × W → U'} {l : GB}
    (hP : (P.rTensor ιC hC hι hιι hsum).IsGraded (tensorGradedPart Ag Cg lA lC)
      (tensorGradedPart Bg Cg l lC) gr ((l, 1) : GB × GC))
    (hlA : lA ∈ Subgroup.center GA) {N : TypeDDStructure dA dC ιA ιC X} {grN : X → TN}
    (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Cg lA lC) grN grN
      ((lA, 1) : GA × GC)) {π : U' → TN → V}
    (hπA : ∀ (g : GA × GC) u t, π (op g • u) t = π u (g • t))
    (hπB : ∀ (h : GB × GC) u t, π (h • u) t = h • π u t)
    (hπl : ∀ u t, π u (((lA, 1) : GA × GC) • t) = ((l, 1) : GB × GC) • π u t)
    (hPI : P.IsRightIdemCompatible ιA idemA) (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hdB : IsUngradedDGAlgebra dB) (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTensorTypeDD N hPI hιA hdB hC hι hιι hsum hιo h).coeff ∈
      homogeneousMatrices (tensorGradedPart Bg Cg l lC)
        (fun p ↦ π (gr (p.val.1, (N.idem p.val.2).2)) (grN p.val.2))
        (fun p ↦ π (gr (p.val.1, (N.idem p.val.2).2)) (grN p.val.2)) ((l, 1) : GB × GC) := by
  have hbox := mem_homogeneousMatrices_iff.mp
    (hP.boxCoeff_mem_homogeneousMatrices (lA := ⟨(lA, 1), Subgroup.mem_center_iff.mpr fun g ↦
      Prod.ext (Subgroup.mem_center_iff.mp hlA g.1) (by simp)⟩) hN hπA hπB hπl)
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  have hpq := hbox ((p.val.1, (N.idem p.val.2).2), p.val.2) ((q.val.1, (N.idem q.val.2).2), q.val.2)
  rw [boxTensorTypeDD_coeff]
  exact hpq

/-- **The grading of `[I] ⊠ N`.** If the structure map of the type `DD` structure `N` over `A` and
`C` has degree `(l_A, 1)` for a grading `grN` of its generators by a `G_A × G_C`-set, then so does
the structure map of `[I] ⊠ N` for the grading `(idem x).1 ⊗ x ↦ grN x`. This is
`TauCeti.TypeDAStructure.IsGraded.boxTensorTypeDD_coeff_mem_homogeneousMatrices` for the grading
of `[I_A] ⊗ [I_C]` of `TauCeti.TypeDAStructure.isGraded_rTensor_identity` and the action map
`(G_A × G_C) × T_N → T_N`. -/
theorem boxTensorTypeDD_identity_coeff_mem_homogeneousMatrices [Fintype T]
    (hdA : IsUngradedDGAlgebra dA) (hιA : ∀ t, dA (ιA t) = 0) (hιAι : ∀ t, ιA t * ιA t = ιA t)
    (hsumA : ∑ t, ιA t = 1) (hιAo : ∀ s t, s ≠ t → ιA s * ιA t = 0)
    (hAg : ∀ {g h : GA} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    (hιAg : ∀ t, ιA t ∈ Ag 1)
    (hCg : ∀ {g h : GC} {c c' : C}, c ∈ Cg g → c' ∈ Cg h → c * c' ∈ Cg (g * h))
    (hιC : ∀ w, ιC w ∈ Cg 1) (hlA : lA ∈ Subgroup.center GA) (hlC : lC ∈ Subgroup.center GC)
    (hιo : ∀ u v, u ≠ v → ιC u * ιC v = 0) {N : TypeDDStructure dA dC ιA ιC X} {grN : X → TN}
    (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Cg lA lC) grN grN
      ((lA, 1) : GA × GC)) :
    ((identity ιA hdA hιA hιAι hsumA).boxTensorTypeDD N
        (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hC hι hιι hsum hιo
        (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))).coeff ∈
      homogeneousMatrices (tensorGradedPart Ag Cg lA lC) (fun p ↦ grN p.val.2)
        (fun p ↦ grN p.val.2) ((lA, 1) : GA × GC) := by
  have hcen : ((lA, 1) : GA × GC) ∈ Subgroup.center (GA × GC) :=
    Subgroup.mem_center_iff.mpr fun g ↦ Prod.ext (Subgroup.mem_center_iff.mp hlA g.1) (by simp)
  simpa using (isGraded_rTensor_identity (hC := hC) (hι := hι) (hιι := hιι) (hsum := hsum) hdA
    hιA hιAι hsumA hAg hιAg hCg hιC hlA hlC).boxTensorTypeDD_coeff_mem_homogeneousMatrices hlA hN
    (π := fun u t ↦ u • t) (fun g u t ↦ by rw [op_smul_eq_mul, mul_smul])
    (fun h u t ↦ by rw [smul_eq_mul, mul_smul])
    (fun u t ↦ by rw [smul_smul, smul_smul, Subgroup.mem_center_iff.mp hcen u])
    (isRightIdemCompatible_identity hdA hιA hιAι hsumA) hιAo hdA hιo
    (Or.inr (exists_forall_ge_identity_coeff_eq_zero hdA hιA hιAι hsumA))

end BoxTensorTypeDD

end TypeDAStructure

end TauCeti
