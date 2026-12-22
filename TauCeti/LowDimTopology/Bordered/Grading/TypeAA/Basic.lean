/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Data.List.ProdOfFn

/-!
# Gradings of type `AA` bimodules and of their box tensor products with type `D` structures

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by nonabelian groups with
distinguished central elements, and a type `AA` bimodule `_B M_A`
(`TauCeti.UngradedAInfinityBimodule`) is graded by a set carrying an action of the grading group
`G_B` of `B` and a right action of the grading group `G_A` of `A`. This file grades type `AA`
bimodules, their morphisms and homotopies, and shows that the box tensor product `M ⊠ N` with a
graded type `D` structure `N` over `A` (`TauCeti.TypeDStructure.typeAABoxModule`) is a graded type
`A` module over `Bᵐᵒᵖ`. It extends the gradings of the box tensor products of type `A` modules
(`TauCeti.LowDimTopology.Bordered.Grading.TypeA.Basic`) and type `DA` bimodules
(`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic`) with type `D` structures.

The conventions are those of type `A` modules: the algebras are graded by families of submodules
`Ag : G_A → Submodule R A` and `Bg : G_B → Submodule R B`, the module `M` by
`Mg : S → Submodule R M`, and `l` is the degree of the differentials (`λ⁻¹` in the bordered
algebras). Both actions on `S` are written through inverses: the right action of `G_A` is
`s · g = g⁻¹ • s`, as for type `A` modules over `A`, and the action of `G_B` is that of
`G_Bᵐᵒᵖ`, `h · s = (op h)⁻¹ • s`, as for type `A` modules over `Bᵐᵒᵖ`. Since the two groups act
through different types, `S` can carry both actions when `G_A = G_B`.

* **Graded type `AA` bimodules.** A bimodule is graded
  (`TauCeti.UngradedAInfinityBimodule.IsGraded`) when its operation `m_{i,1,j}` has degree
  `λ^{i+j-1} = l^{1-i-j}`. So `m_{0,1,0}` has degree `l` and `m_{1,1,0}` and `m_{0,1,1}` are
  graded actions; forgetting the left action gives a graded type `A` module
  (`TauCeti.UngradedAInfinityBimodule.IsGraded.toRightModule`).
* **Homogeneous morphisms and homotopies.** A morphism `f` of graded bimodules is homogeneous of
  degree `c` (`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous`) when `f_{i,1,j}` has degree
  `c λ^{i+j}`, and a homotopy between such morphisms is homogeneous
  (`TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous`) when `h_{i,1,j}` has degree
  `c λ^{i+j+1}`. Strict morphisms of graded bimodules, in particular identities, are homogeneous
  of degree `1`. When the two actions on `S` commute and `l` and `c'` are central, the composite
  of morphisms homogeneous of degrees `c` and `c'` is homogeneous of degree `c c'`
  (`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.comp`).
* **Box tensor products.** Let `N` be a type `D` structure over `A` with generators graded by a
  left `G_A`-set `T` and structure map of central degree `l_A`, the degree of the differentials of
  `M`. The row vectors `φ : X → M` of `M ⊠ N` are graded along a map `π : S → T → V` into a
  `G_Bᵐᵒᵖ`-set (`TauCeti.boxGradedPartAlong`). Let `π` be balanced,
  `π (g • s) t = π s (g⁻¹ • t)`, equivariant for `G_Bᵐᵒᵖ`, and turn `l_A` into `l_B⁻¹`,
  `π s (l_A • t) = l_B⁻¹ • π s t`; when the actions of `G_A` and `G_Bᵐᵒᵖ` on `S` commute and
  `l_A` acts on `S` as `l_B`, the quotient map to the balanced product `S ×_{G_A} T` is such a
  map. Then the operation `m_{i+1}(b₁, …, bᵢ, ·)` of `M ⊠ N` has degree `h₁ ⋯ hᵢ λ_B^{i-1}` for
  left inputs of degrees `hₖ` (`TauCeti.TypeDStructure.typeAABoxAct_mem_boxGradedPartAlong`):
  along a path of `k` coefficients of `N`, the degrees multiply to `l_A^k`, and `m_{i,1,k}` has
  degree `l_A^{1-i-k}`. So `M ⊠ N` is a graded `A∞` module over `Bᵐᵒᵖ`
  (`TauCeti.UngradedAInfinityBimodule.IsGraded.typeAABoxModule`), and so is the box tensor
  product `M ⊗_I N` over the idempotents of a strictly unital bimodule
  (`TauCeti.UngradedAInfinityBimodule.IsGraded.typeAABoxTensorModule`). The morphisms and
  homotopies of box tensor products induced by homogeneous morphisms and homotopies of bimodules
  are homogeneous (`TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.typeAABoxModuleHom`,
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.typeAABoxModuleHomotopy`). No
  boundedness is needed beyond the one that defines the box tensor product: an infinite sum is `0`
  by the convention of `TauCeti.UngradedAInfinityBimodule.twistedLeftAct`.

## Main definitions

* `TauCeti.UngradedAInfinityBimodule.IsGraded`: a type `AA` bimodule graded by a set with actions
  of `G_Bᵐᵒᵖ` and `G_A`, with `m_{i,1,j}` of degree `λ^{i+j-1}`.
* `TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous`: a morphism of graded bimodules
  homogeneous of degree `c`, with `f_{i,1,j}` of degree `c λ^{i+j}`.
* `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous`: a homotopy with `h_{i,1,j}` of
  degree `c λ^{i+j+1}`.

## Main results

* `TauCeti.UngradedAInfinityBimodule.IsGraded.toRightModule`: the underlying type `A` module of a
  graded bimodule is graded.
* `TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.comp`: composites of homogeneous morphisms
  are homogeneous.
* `TauCeti.UngradedAInfinityBimodule.IsGraded.matrixAct_mem_boxGradedPartAlong`: the operations
  of the matrix bimodule along homogeneous matrices.
* `TauCeti.TypeDStructure.typeAABoxAct_mem_boxGradedPartAlong`: the operations of `M ⊠ N` are
  homogeneous.
* `TauCeti.UngradedAInfinityBimodule.IsGraded.typeAABoxModule` and
  `TauCeti.UngradedAInfinityBimodule.IsGraded.typeAABoxTensorModule`: `M ⊠ N` and `M ⊗_I N` are
  graded `A∞` modules over `Bᵐᵒᵖ`.
* `TauCeti.UngradedAInfinityBimoduleHom.IsHomogeneous.typeAABoxModuleHom` and
  `TauCeti.UngradedAInfinityBimoduleHom.Homotopy.IsHomogeneous.typeAABoxModuleHomotopy`: the
  induced morphisms and homotopies of box tensor products are homogeneous.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings of `A∞` bimodules by sets with commuting group actions, and of their box tensor
  products by balanced products of the grading sets).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {GA GB : Type*} [Group GA]
  [Group GB] {Ag : GA → Submodule R A} {Bg : GB → Submodule R B} {S : Type*} [MulAction GA S]
  [MulAction GBᵐᵒᵖ S] {Mg : S → Submodule R M}

/-! ### Graded type `AA` bimodules -/

namespace UngradedAInfinityBimodule

/-- A type `AA` bimodule `_B M_A` is **graded** by `Mg : S → Submodule R M`, over the gradings
`Bg` of `B` and `Ag` of `A`, with central degree `l` of the differentials (`λ⁻¹` in the bordered
algebras), when its operation `m_{i,1,j}` has degree `λ^{i+j-1} = l^{1-i-j}`: for left inputs
`bₖ` of degrees `hₖ`, `m` of degree `s` and right inputs `aₖ` of degrees `gₖ`,
`m_{i,1,j}(b₁, …, bᵢ, m, a₁, …, aⱼ)` has degree `h₁ ⋯ hᵢ · s · l^{1-i-j} g₁ ⋯ gⱼ`. Both actions on
`S` are written as for type `A` modules, through inverses: the right action of `G_A` is
`s · g = g⁻¹ • s`, and the left action of `G_B` is that of `G_Bᵐᵒᵖ`, `h · s = (op h)⁻¹ • s`. -/
def IsGraded (Mm : UngradedAInfinityBimodule dB dA M) (Bg : GB → Submodule R B)
    (Ag : GA → Submodule R A) (Mg : S → Submodule R M) (l : GA) : Prop :=
  ∀ (i j : ℕ) (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S) (m : M),
    (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → m ∈ Mg s →
      Mm.act i j b a m ∈
        Mg ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (((i + j : ℕ) : ℤ) - 1) • s)

variable {Mm : UngradedAInfinityBimodule dB dA M} {l : GA}

/-- The definition of a graded type `AA` bimodule, unfolded. -/
theorem isGraded_iff : Mm.IsGraded Bg Ag Mg l ↔
    ∀ (i j : ℕ) (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S)
      (m : M), (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → m ∈ Mg s →
        Mm.act i j b a m ∈
          Mg ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (((i + j : ℕ) : ℤ) - 1) • s) :=
  Iff.rfl

namespace IsGraded

/-- The operation `m_{i,1,j}` of a graded type `AA` bimodule has degree `l^{1-i-j}`. -/
theorem act_mem (hMm : Mm.IsGraded Bg Ag Mg l) {i j : ℕ} {h : Fin i → GB} {g : Fin j → GA}
    {b : Fin i → B} {a : Fin j → A} {s : S} {m : M} (hb : ∀ k, b k ∈ Bg (h k))
    (ha : ∀ k, a k ∈ Ag (g k)) (hm : m ∈ Mg s) :
    Mm.act i j b a m ∈
      Mg ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (((i + j : ℕ) : ℤ) - 1) • s) :=
  hMm i j h g b a s m hb ha hm

/-- The differential `m_{0,1,0}` of a graded type `AA` bimodule has degree `l`. -/
theorem act_zero_zero_mem (hMm : Mm.IsGraded Bg Ag Mg l) (b : Fin 0 → B) (a : Fin 0 → A) {s : S}
    {m : M} (hm : m ∈ Mg s) : Mm.act 0 0 b a m ∈ Mg (l⁻¹ • s) := by
  simpa using hMm.act_mem (h := Fin.elim0) (g := Fin.elim0) (fun k ↦ k.elim0) (fun k ↦ k.elim0) hm

/-- The operation `m_{1,1,0}` of a graded type `AA` bimodule is a graded left action. -/
theorem act_one_zero_mem (hMm : Mm.IsGraded Bg Ag Mg l) {b : Fin 1 → B} {h : GB}
    (hb : b 0 ∈ Bg h) (a : Fin 0 → A) {s : S} {m : M} (hm : m ∈ Mg s) :
    Mm.act 1 0 b a m ∈ Mg ((op h)⁻¹ • s) := by
  simpa using hMm.act_mem (i := 1) (h := fun _ ↦ h) (g := Fin.elim0)
    (fun k ↦ by rwa [Subsingleton.elim k 0]) (fun k ↦ k.elim0) hm

/-- The operation `m_{0,1,1}` of a graded type `AA` bimodule is a graded right action. -/
theorem act_zero_one_mem (hMm : Mm.IsGraded Bg Ag Mg l) (b : Fin 0 → B) {a : Fin 1 → A} {g : GA}
    (ha : a 0 ∈ Ag g) {s : S} {m : M} (hm : m ∈ Mg s) : Mm.act 0 1 b a m ∈ Mg (g⁻¹ • s) := by
  simpa using hMm.act_mem (j := 1) (h := Fin.elim0) (g := fun _ ↦ g) (fun k ↦ k.elim0)
    (fun k ↦ by rwa [Subsingleton.elim k 0]) hm

/-- **Forgetting the left action of a graded bimodule.** The underlying right module of a graded
type `AA` bimodule is a graded type `A` module, with differentials of the same degree. -/
theorem toRightModule (hMm : Mm.IsGraded Bg Ag Mg l) : Mm.toRightModule.IsGraded Ag Mg l :=
  UngradedAInfinityRightModule.isGraded_iff.2 fun n g a s m ha hm ↦ by
    simpa using hMm.act_mem (h := Fin.elim0) (b := Fin.elim0) (fun k ↦ k.elim0) ha hm

end IsGraded

end UngradedAInfinityBimodule

/-! ### Homogeneous morphisms and homotopies of graded type `AA` bimodules -/

namespace UngradedAInfinityBimoduleHom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mg' : S → Submodule R M'}
  {Mm : UngradedAInfinityBimodule dB dA M} {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- A morphism `f` of type `AA` bimodules graded over the same set, with differentials of central
degree `l` (`λ⁻¹` in the bordered algebras), is **homogeneous of degree `c`** when its component
`f_{i,1,j}` has degree `c λ^{i+j} = c l^{-i-j}`: for left inputs `bₖ` of degrees `hₖ`, `m` of
degree `s` and right inputs `aₖ` of degrees `gₖ`, `f_{i,1,j}(b₁, …, bᵢ, m, a₁, …, aⱼ)` has degree
`h₁ ⋯ hᵢ · s · c l^{-i-j} g₁ ⋯ gⱼ`, with the actions on `S` written as in
`TauCeti.UngradedAInfinityBimodule.IsGraded`. So `f_{0,1,0}` has degree `c`. -/
def IsHomogeneous (f : UngradedAInfinityBimoduleHom Mm Mm') (Bg : GB → Submodule R B)
    (Ag : GA → Submodule R A) (Mg : S → Submodule R M) (Mg' : S → Submodule R M') (l c : GA) :
    Prop :=
  ∀ (i j : ℕ) (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S) (m : M),
    (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → m ∈ Mg s →
      f.map i j b a m ∈ Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (i + j) •
        c⁻¹ • s)

/-- The definition of a homogeneous morphism, unfolded. -/
theorem isHomogeneous_iff {f : UngradedAInfinityBimoduleHom Mm Mm'} {l c : GA} :
    f.IsHomogeneous Bg Ag Mg Mg' l c ↔
      ∀ (i j : ℕ) (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S)
        (m : M), (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → m ∈ Mg s →
          f.map i j b a m ∈ Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (i + j) •
            c⁻¹ • s) :=
  Iff.rfl

/-- The component `f_{i,1,j}` of a morphism homogeneous of degree `c` has degree `c l^{-i-j}`. -/
theorem IsHomogeneous.map_mem {f : UngradedAInfinityBimoduleHom Mm Mm'} {l c : GA}
    (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) {i j : ℕ} {h : Fin i → GB} {g : Fin j → GA}
    {b : Fin i → B} {a : Fin j → A} {s : S} {m : M} (hb : ∀ k, b k ∈ Bg (h k))
    (ha : ∀ k, a k ∈ Ag (g k)) (hm : m ∈ Mg s) :
    f.map i j b a m ∈
      Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (i + j) • c⁻¹ • s) :=
  hf i j h g b a s m hb ha hm

/-- **Strict morphisms of graded bimodules.** Over a ring of characteristic two, a linear map
preserving the gradings and commuting with the operations is a morphism homogeneous of degree
`1`. -/
theorem isHomogeneous_ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ i j b a m, L (Mm.act i j b a m) = Mm'.act i j b a (L m))
    (hLg : ∀ {s : S} {m : M}, m ∈ Mg s → L m ∈ Mg' s) (l : GA) :
    (ofLinearMap Mm Mm' L hL).IsHomogeneous Bg Ag Mg Mg' l 1 := by
  intro i j h g b a s m hb ha hm
  match i, j with
  | 0, 0 => simpa using hLg hm
  | i + 1, j =>
    rw [ofLinearMap_map_add_one]
    exact zero_mem _
  | 0, j + 1 =>
    rw [ofLinearMap_map_zero_add_one]
    exact zero_mem _

/-- The identity morphism of a graded bimodule is homogeneous of degree `1`. -/
theorem isHomogeneous_id [CharP R 2] (l : GA) : (id Mm).IsHomogeneous Bg Ag Mg Mg l 1 := by
  rw [id_eq_ofLinearMap]
  exact isHomogeneous_ofLinearMap LinearMap.id (fun _ _ _ _ _ ↦ rfl) _root_.id l

/-- **Composites of homogeneous morphisms.** Over a ring of characteristic two, when the actions
of `G_Bᵐᵒᵖ` and `G_A` on `S` commute and `l` and `c'` are central, the composite of morphisms
homogeneous of degrees `c` and `c'` is homogeneous of degree `c c'`: the term
`f'_{p,1,j-q}(b₁, …, b_p, f_{i-p,1,q}(b_{p+1}, …, bᵢ, m, a₁, …, a_q), a_{q+1}, …, aⱼ)` of
`(f' ∘ f)_{i,1,j}` has degree
`h₁ ⋯ hᵢ · s · (c l^{-(i-p)-q} g₁ ⋯ g_q) (c' l^{-p-(j-q)} g_{q+1} ⋯ gⱼ)
= h₁ ⋯ hᵢ · s · c c' l^{-i-j} g₁ ⋯ gⱼ`. -/
theorem IsHomogeneous.comp [CharP R 2] [SMulCommClass GBᵐᵒᵖ GA S] {M'' : Type*}
    [AddCommGroup M''] [Module R M''] {Mg'' : S → Submodule R M''}
    {Mm'' : UngradedAInfinityBimodule dB dA M''} {f : UngradedAInfinityBimoduleHom Mm Mm'}
    {f' : UngradedAInfinityBimoduleHom Mm' Mm''} {c : GA} {l c' : Subgroup.center GA}
    (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) (hf' : f'.IsHomogeneous Bg Ag Mg' Mg'' l c') :
    (f'.comp f).IsHomogeneous Bg Ag Mg Mg'' l (c * c') := by
  intro i j h g b a s m hb ha hm
  rw [comp_map_apply, ungradedBimoduleComp_def]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦ ?_
  have hp : (p : ℕ) ≤ i := Nat.lt_succ_iff.mp p.isLt
  have hq : (q : ℕ) ≤ j := Nat.lt_succ_iff.mp q.isLt
  have hm' := hf'.map_mem (h := fun k : Fin p ↦ h ⟨k, by omega⟩)
    (g := fun k : Fin (j - q) ↦ g ⟨q + k, by omega⟩) (fun _ ↦ hb _) (fun _ ↦ ha _)
    (hf.map_mem (h := fun k : Fin (i - p) ↦ h ⟨p + k, by omega⟩)
      (g := fun k : Fin q ↦ g ⟨k, by omega⟩) (fun _ ↦ hb _) (fun _ ↦ ha _) hm)
  convert hm' using 2
  rw [← List.prod_ofFn_mul_prod_ofFn hp h, ← List.prod_ofFn_mul_prod_ofFn hq g]
  generalize (List.ofFn fun k : Fin p ↦ h ⟨k, _⟩).prod = H₁
  generalize (List.ofFn fun k : Fin (i - p) ↦ h ⟨p + k, _⟩).prod = H₂
  generalize (List.ofFn fun k : Fin q ↦ g ⟨k, _⟩).prod = G₁
  generalize (List.ofFn fun k : Fin (j - q) ↦ g ⟨q + k, _⟩).prod = G₂
  -- The left degrees `H₂` of `f` commute with the right degrees of `f'`, and the central factor
  -- `l ^ (p + (j - q)) c'⁻¹` of `f'` moves past the right degrees `G₁` of `f`.
  have hz : G₁⁻¹ * ((l ^ (p + (j - q)) * c'⁻¹ : Subgroup.center GA) : GA) =
      ((l ^ (p + (j - q)) * c'⁻¹ : Subgroup.center GA) : GA) * G₁⁻¹ :=
    Subgroup.mem_center_iff.mp (l ^ (p + (j - q)) * c'⁻¹).property G₁⁻¹
  have hw : (l ^ (i + j) * c'⁻¹ : Subgroup.center GA) =
      l ^ (p + (j - q)) * c'⁻¹ * l ^ (i - p + q) := by
    rw [show i + j = p + (j - q) + (i - p + q) by omega, pow_add]
    ac_rfl
  have hw' := congrArg (fun z : Subgroup.center GA ↦ (z : GA)) hw
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at hz hw'
  simp only [← mul_smul, op_mul, mul_inv_rev]
  rw [← smul_comm (op H₂)⁻¹, ← mul_smul (op H₁)⁻¹, ← mul_smul]
  congr 2
  calc G₂⁻¹ * G₁⁻¹ * ((l : GA) ^ (i + j) * ((c' : GA)⁻¹ * c⁻¹))
      = G₂⁻¹ * (G₁⁻¹ * ((l : GA) ^ (p + (j - q)) * (c' : GA)⁻¹)) *
          ((l : GA) ^ (i - p + q) * c⁻¹) := by
        rw [← mul_assoc _ _ c⁻¹, hw']
        simp only [mul_assoc]
    _ = G₂⁻¹ * ((l : GA) ^ (p + (j - q)) * (c' : GA)⁻¹) *
          (G₁⁻¹ * ((l : GA) ^ (i - p + q) * c⁻¹)) := by
        rw [hz]
        simp only [mul_assoc]

/-- **Forgetting the left action of a homogeneous morphism.** The morphism of the underlying right
modules of a morphism of graded bimodules homogeneous of degree `c` is homogeneous of degree
`c`. -/
theorem IsHomogeneous.toRightModuleHom {f : UngradedAInfinityBimoduleHom Mm Mm'} {l c : GA}
    (hf : f.IsHomogeneous Bg Ag Mg Mg' l c) : f.toRightModuleHom.IsHomogeneous Ag Mg Mg' l c :=
  UngradedAInfinityRightModuleHom.isHomogeneous_iff.2 fun n g a s m ha hm ↦ by
    simpa using hf.map_mem (h := Fin.elim0) (b := Fin.elim0) (fun k ↦ k.elim0) ha hm

/-- A homotopy `H` between two morphisms of graded type `AA` bimodules homogeneous of degree `c`
is **homogeneous** when its component `h_{i,1,j}` has degree `c λ^{i+j+1} = c l^{-i-j-1}`,
one `l` below the components of the morphisms. This is the degree that the homotopy relation
requires. -/
def Homotopy.IsHomogeneous {f f' : UngradedAInfinityBimoduleHom Mm Mm'} (H : Homotopy f f')
    (Bg : GB → Submodule R B) (Ag : GA → Submodule R A) (Mg : S → Submodule R M)
    (Mg' : S → Submodule R M') (l c : GA) : Prop :=
  ∀ (i j : ℕ) (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S) (m : M),
    (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → m ∈ Mg s →
      H.map i j b a m ∈ Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ •
        l ^ (i + j + 1) • c⁻¹ • s)

/-- The definition of a homogeneous homotopy, unfolded. -/
theorem Homotopy.isHomogeneous_iff {f f' : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : Homotopy f f'} {l c : GA} :
    H.IsHomogeneous Bg Ag Mg Mg' l c ↔
      ∀ (i j : ℕ) (h : Fin i → GB) (g : Fin j → GA) (b : Fin i → B) (a : Fin j → A) (s : S)
        (m : M), (∀ k, b k ∈ Bg (h k)) → (∀ k, a k ∈ Ag (g k)) → m ∈ Mg s →
          H.map i j b a m ∈ Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ •
            l ^ (i + j + 1) • c⁻¹ • s) :=
  Iff.rfl

/-- The component `h_{i,1,j}` of a homogeneous homotopy between morphisms of degree `c` has
degree `c l^{-i-j-1}`. -/
theorem Homotopy.IsHomogeneous.map_mem {f f' : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : Homotopy f f'} {l c : GA} (hH : H.IsHomogeneous Bg Ag Mg Mg' l c) {i j : ℕ}
    {h : Fin i → GB} {g : Fin j → GA} {b : Fin i → B} {a : Fin j → A} {s : S} {m : M}
    (hb : ∀ k, b k ∈ Bg (h k)) (ha : ∀ k, a k ∈ Ag (g k)) (hm : m ∈ Mg s) :
    H.map i j b a m ∈
      Mg' ((op (List.ofFn h).prod)⁻¹ • (List.ofFn g).prod⁻¹ • l ^ (i + j + 1) • c⁻¹ • s) :=
  hH i j h g b a s m hb ha hm

/-- The homotopy of the underlying right modules of a homogeneous homotopy of graded bimodules is
homogeneous. -/
theorem Homotopy.IsHomogeneous.toRightModuleHomotopy {f f' : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : Homotopy f f'} {l c : GA} (hH : H.IsHomogeneous Bg Ag Mg Mg' l c) :
    H.toRightModuleHomotopy.IsHomogeneous Ag Mg Mg' l c :=
  UngradedAInfinityRightModuleHom.Homotopy.isHomogeneous_iff.2 fun n g a s m ha hm ↦ by
    simpa using hH.map_mem (h := Fin.elim0) (b := Fin.elim0) (fun k ↦ k.elim0) ha hm

end UngradedAInfinityBimoduleHom

/-! ### Gradings of box tensor products -/

section Box

variable {T V : Type*} [MulAction GA T] [MulAction GBᵐᵒᵖ V] {π : S → T → V} {X : Type*}
  [Fintype X] [DecidableEq X]

/-- Along the paths of matrices `F₁, …, Fₙ` homogeneous of degree `l_A`, a multilinear map whose
values have degree `hB · s · k l_A^{-n} g₁ ⋯ gₙ` carries a row vector of degree `v` along `π` to
entries of degree `hB • kB • v` along `π`, where `kB` is the image of `k` under `π`. -/
private theorem sum_ite_mem_iSup {M' : Type*} [AddCommGroup M'] [Module R M']
    {Mg' : S → Submodule R M'} {n : ℕ}
    {Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (M →ₗ[R] M')}
    {lA : Subgroup.center GA} {k : GA} {hB kB : GBᵐᵒᵖ}
    (hΦ : ∀ (g : Fin n → GA) (a : Fin n → A) (s : S) (m : M), (∀ j, a j ∈ Ag (g j)) →
      m ∈ Mg s → Φ a m ∈ Mg' (hB • (List.ofFn g).prod⁻¹ • (lA : GA) ^ n • k • s))
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπk : ∀ s t, π (k • s) t = kB • π s t)
    {gr : X → T} {F : Fin n → Matrix X X A}
    (hF : ∀ j, F j ∈ homogeneousMatrices Ag gr gr (lA : GA)) {v : V} {φ : X → M}
    (hφ : φ ∈ boxGradedPartAlong Mg π gr v) (z : X) :
    (∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        Φ (fun j ↦ F j (x j.castSucc) (x j.succ)) (φ (x 0)) else 0) ∈
      ⨆ s : {s : S // π s (gr z) = hB • kB • v}, Mg' s :=
  sum_ite_mem_iSup_of_homogeneousMatrices hΦ hF (fun g x s hg hs ↦ by
    -- Along the path the degrees of the entries multiply to `l_A^n`.
    have hpath : (List.ofFn g).prod • gr (x (Fin.last n)) = (lA : GA) ^ n • gr (x 0) :=
      prod_ofFn_smul_eq_pow_smul (a := fun j ↦ gr (x j))
        (fun j ↦ Subgroup.mem_center_iff.mp lA.property (g j)) hg
    rw [hπB, hπA, inv_inv, hpath, hπA, inv_smul_smul, hπk, hs]) hφ z

namespace UngradedAInfinityBimodule

variable {Mm : UngradedAInfinityBimodule dB dA M}

/-- **The operations of the matrix bimodule along homogeneous matrices.** Let `M` be a graded type
`AA` bimodule with differentials of central degree `l_A`, and let `F₁, …, Fₙ` be matrices
homogeneous of degree `l_A`. Let `π : S → T → V` into a `G_Bᵐᵒᵖ`-set be balanced,
`π (g • s) t = π s (g⁻¹ • t)`, equivariant for `G_Bᵐᵒᵖ`, and turn `l_A` into `l_B⁻¹`,
`π s (l_A • t) = l_B⁻¹ • π s t`. Then, for left inputs `bₖ` of degrees `hₖ`,
`m_{i,1,n}(b₁, …, bᵢ, ·, F₁, …, Fₙ)` maps row vectors of degree `v` along `π` to row vectors of
degree `h₁ ⋯ hᵢ · v · l_B^{1-i}`: the operation has degree `l_A^{1-i-n}` and the matrices
contribute `l_A^n`. -/
theorem IsGraded.matrixAct_mem_boxGradedPartAlong {lA : Subgroup.center GA} {lB : GBᵐᵒᵖ}
    (hMm : Mm.IsGraded Bg Ag Mg lA) (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t) {gr : X → T} {i n : ℕ} {h : Fin i → GB}
    {b : Fin i → B} (hb : ∀ k, b k ∈ Bg (h k)) {F : Fin n → Matrix X X A}
    (hF : ∀ j, F j ∈ homogeneousMatrices Ag gr gr (lA : GA)) {v : V} {φ : X → M}
    (hφ : φ ∈ boxGradedPartAlong Mg π gr v) :
    Mm.matrixAct X i n b F φ ∈
      boxGradedPartAlong Mg π gr ((op (List.ofFn h).prod)⁻¹ • lB ^ ((i : ℤ) - 1) • v) := by
  rw [mem_boxGradedPartAlong_iff]
  intro z
  rw [matrixAct_apply]
  refine sum_ite_mem_iSup (k := (lA : GA) ^ ((i : ℤ) - 1)) (fun g a s m ha hm ↦ ?_) hπA hπB
    (apply_zpow_smul_left hπA hπl _) hF hφ z
  -- The operation has degree `l_A^{1-i-n} = l_A^{-n} l_A^{1-i}`.
  convert hMm.act_mem hb ha hm using 4
  rw [← zpow_natCast, smul_smul, ← zpow_add]
  congr 2
  push_cast
  ring

end UngradedAInfinityBimodule

namespace TypeDStructure

variable {K : Type*} {ι : K → A} {Mm : UngradedAInfinityBimodule dB dA M}

/-- **The operations of `M ⊠ N` are homogeneous.** Let `M` be a graded type `AA` bimodule and
`N` a type `D` structure whose structure map has degree `l_A`, the degree of the differentials of
`M`, and let `π : S → T → V` be as in
`TauCeti.UngradedAInfinityBimodule.IsGraded.matrixAct_mem_boxGradedPartAlong`. Then, for left
inputs `bₖ` of degrees `hₖ`, the operation
`m_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (m_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))` maps row vectors of
degree `v` along `π` to row vectors of degree `h₁ ⋯ hᵢ · v · l_B^{1-i}`. No boundedness is needed:
an infinite sum is `0` by the convention of `TauCeti.UngradedAInfinityBimodule.twistedLeftAct`. -/
theorem typeAABoxAct_mem_boxGradedPartAlong {lA : Subgroup.center GA} {lB : GBᵐᵒᵖ}
    (hMm : Mm.IsGraded Bg Ag Mg lA) {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t) {i : ℕ} {h : Fin i → GB} {b : Fin i → B}
    (hb : ∀ k, b k ∈ Bg (h k)) {v : V} {φ : X → M} (hφ : φ ∈ boxGradedPartAlong Mg π gr v) :
    N.typeAABoxAct Mm i b φ ∈
      boxGradedPartAlong Mg π gr ((op (List.ofFn h).prod)⁻¹ • lB ^ ((i : ℤ) - 1) • v) := by
  rw [typeAABoxAct_def, UngradedAInfinityBimodule.twistedLeftAct_def]
  refine finsum_induction
    (fun P : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ B) ((X → M) →ₗ[R] X → M) ↦
      P b φ ∈ boxGradedPartAlong Mg π gr ((op (List.ofFn h).prod)⁻¹ • lB ^ ((i : ℤ) - 1) • v))
    (by simp) (fun P P' hP hP' ↦ by simpa using add_mem hP hP') fun n ↦ ?_
  simp only [ungradedBimoduleLeftFamily_apply, UngradedAInfinityBimodule.matrix_act]
  exact hMm.matrixAct_mem_boxGradedPartAlong hπA hπB hπl hb (fun _ ↦ hN) hφ

section Hom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mg' : S → Submodule R M'}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- **Maps induced by homogeneous morphisms of graded type `AA` bimodules.** Let the structure map
of `N` have central degree `l_A`, let the morphism `f` of graded bimodules be homogeneous of
degree `c`, and let `π` be as in
`TauCeti.UngradedAInfinityBimodule.IsGraded.matrixAct_mem_boxGradedPartAlong`, turning moreover
`c` into `c_B⁻¹`. Then, for left inputs `bₖ` of degrees `hₖ`, the component
`f_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (f_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))` of the induced morphism
from `M ⊠ N` to `M' ⊠ N` maps row vectors of degree `v` along `π` to row vectors of degree
`h₁ ⋯ hᵢ · v · c_B l_B^{-i}`. Only the components of `f` enter, so no grading of the operations of
`M` and `M'` is needed. -/
theorem typeAABoxMap_mem_boxGradedPartAlong {lA : Subgroup.center GA} {c : GA} {lB cB : GBᵐᵒᵖ}
    {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : f.IsHomogeneous Bg Ag Mg Mg' lA c)
    {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t)
    (hπc : ∀ s t, π s (c • t) = cB⁻¹ • π s t) {i : ℕ} {h : Fin i → GB} {b : Fin i → B}
    (hb : ∀ k, b k ∈ Bg (h k)) {v : V} {φ : X → M} (hφ : φ ∈ boxGradedPartAlong Mg π gr v) :
    N.typeAABoxMap f i b φ ∈
      boxGradedPartAlong Mg' π gr ((op (List.ofFn h).prod)⁻¹ • lB ^ i • cB⁻¹ • v) := by
  rw [typeAABoxMap_def, UngradedAInfinityBimoduleHom.twistedLeftMap_def, ← mul_smul (lB ^ i)]
  refine finsum_induction
    (fun P : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ B) ((X → M) →ₗ[R] X → M') ↦
      P b φ ∈ boxGradedPartAlong Mg' π gr ((op (List.ofFn h).prod)⁻¹ • (lB ^ i * cB⁻¹) • v))
    (by simp) (fun P P' hP hP' ↦ by simpa using add_mem hP hP') fun n ↦ ?_
  simp only [ungradedBimoduleLeftFamily_apply]
  rw [mem_boxGradedPartAlong_iff]
  intro z
  rw [UngradedAInfinityBimoduleHom.matrix_map_apply]
  refine sum_ite_mem_iSup (k := (lA : GA) ^ i * c⁻¹) (fun g a s m ha hm ↦ ?_) hπA hπB
    (apply_pow_mul_inv_smul_left hπA hπl hπc i) (fun _ ↦ hN) hφ z
  -- The component has degree `c l_A^{-i-n} = l_A^{-n} (c l_A^{-i})`.
  convert hf.map_mem hb ha hm using 4
  rw [add_comm i n, pow_add, mul_smul, mul_smul]

/-- **Homotopies induced by homogeneous homotopies of graded type `AA` bimodules.** Let the
structure map of `N` have central degree `l_A`, let `H` be a homogeneous homotopy between two
morphisms of graded bimodules homogeneous of degree `c`, and let `π` be as in
`TauCeti.TypeDStructure.typeAABoxMap_mem_boxGradedPartAlong`. Then, for left inputs `bₖ` of
degrees `hₖ`, the component
`h_{i+1}(b₁, …, bᵢ, m ⊗ x) = ∑_k (h_{i,1,k} ⊗ 1)(b₁, …, bᵢ, m ⊗ δ^k (x))` of the induced homotopy
maps row vectors of degree `v` along `π` to row vectors of degree `h₁ ⋯ hᵢ · v · c_B l_B^{-i-1}`,
one `l_B` below the components of the induced morphisms. -/
theorem typeAABoxHomotopyMap_mem_boxGradedPartAlong {lA : Subgroup.center GA} {c : GA}
    {lB cB : GBᵐᵒᵖ} {f f' : UngradedAInfinityBimoduleHom Mm Mm'}
    {H : UngradedAInfinityBimoduleHom.Homotopy f f'} (hH : H.IsHomogeneous Bg Ag Mg Mg' lA c)
    {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t)
    (hπc : ∀ s t, π s (c • t) = cB⁻¹ • π s t) {i : ℕ} {h : Fin i → GB} {b : Fin i → B}
    (hb : ∀ k, b k ∈ Bg (h k)) {v : V} {φ : X → M} (hφ : φ ∈ boxGradedPartAlong Mg π gr v) :
    N.typeAABoxHomotopyMap H i b φ ∈
      boxGradedPartAlong Mg' π gr ((op (List.ofFn h).prod)⁻¹ • lB ^ (i + 1) • cB⁻¹ • v) := by
  rw [typeAABoxHomotopyMap_def, UngradedAInfinityBimoduleHom.Homotopy.twistedLeftMap_def,
    ← mul_smul (lB ^ (i + 1))]
  refine finsum_induction
    (fun P : MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ B) ((X → M) →ₗ[R] X → M') ↦
      P b φ ∈ boxGradedPartAlong Mg' π gr ((op (List.ofFn h).prod)⁻¹ • (lB ^ (i + 1) * cB⁻¹) • v))
    (by simp) (fun P P' hP hP' ↦ by simpa using add_mem hP hP') fun n ↦ ?_
  simp only [ungradedBimoduleLeftFamily_apply]
  rw [mem_boxGradedPartAlong_iff]
  intro z
  rw [UngradedAInfinityBimoduleHom.Homotopy.matrix_map_apply]
  refine sum_ite_mem_iSup (k := (lA : GA) ^ (i + 1) * c⁻¹) (fun g a s m ha hm ↦ ?_) hπA
    hπB (apply_pow_mul_inv_smul_left hπA hπl hπc (i + 1)) (fun _ ↦ hN) hφ z
  -- The component has degree `c l_A^{-i-n-1} = l_A^{-n} (c l_A^{-i-1})`.
  convert hH.map_mem hb ha hm using 4
  rw [show i + n + 1 = n + (i + 1) by omega, pow_add _ n (i + 1), mul_smul, mul_smul]

end Hom

end TypeDStructure

namespace UngradedAInfinityBimodule

variable {K : Type*} {ι : K → A} {Mm : UngradedAInfinityBimodule dB dA M}

/-- **The box tensor product of a graded type `AA` bimodule with a graded type `D` structure is a
graded type `A` module.** Let `M` be a type `AA` bimodule `_B M_A` graded over `G_B` and `G_A` with
differentials of central degree `l_A`, and `N` a type `D` structure over `A` whose structure map
has degree `l_A`, with `N` bounded or the operations of `M` vanishing from some number of right
inputs on. Grade `Bᵐᵒᵖ` by `Bg'` over `G_Bᵐᵒᵖ`, finer than the grading of `B`: `unop` maps
`Bg' g` into `Bg (unop g)`. Let `π : S → T → V` into a `G_Bᵐᵒᵖ`-set be balanced,
`π (g • s) t = π s (g⁻¹ • t)`, equivariant for `G_Bᵐᵒᵖ`, and turn `l_A` into `l_B⁻¹`,
`π s (l_A • t) = l_B⁻¹ • π s t`. Then the `A∞` module `M ⊠ N` over `Bᵐᵒᵖ` is graded, with
differentials of degree `l_B`, by the row vectors of each degree along `π`. When the actions of
`G_A` and `G_Bᵐᵒᵖ` on `S` commute and `l_A` acts on `S` as `l_B`, the quotient map to the balanced
product `S ×_{G_A} T` is such a map. -/
theorem IsGraded.typeAABoxModule {lA : Subgroup.center GA} {lB : GBᵐᵒᵖ}
    (hMm : Mm.IsGraded Bg Ag Mg lA) {Bg' : GBᵐᵒᵖ → Submodule R Bᵐᵒᵖ}
    (hBg : ∀ {g : GBᵐᵒᵖ} {c : Bᵐᵒᵖ}, c ∈ Bg' g → unop c ∈ Bg (unop g))
    {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t) :
    (N.typeAABoxModule Mm h).IsGraded Bg' (boxGradedPartAlong Mg π gr) lB := by
  refine UngradedAInfinityRightModule.isGraded_iff.2 fun n g c v φ hc hφ ↦ ?_
  rw [TypeDStructure.typeAABoxModule_act]
  have := TypeDStructure.typeAABoxAct_mem_boxGradedPartAlong hMm hN hπA hπB hπl
    (h := fun l ↦ unop (g (Fin.rev l))) (fun l ↦ hBg (hc _)) hφ
  rwa [List.op_prod_ofFn_unop_rev] at this

/-- **The box tensor product over the idempotents is graded.** For a strictly unital graded type
`AA` bimodule over a ring of characteristic two, whose idempotents of `A` are cycles, the box
tensor product `M ⊗_I N` over the idempotents is a graded `A∞` module over `Bᵐᵒᵖ`, with the
gradings of `M ⊠ N` (`TauCeti.UngradedAInfinityBimodule.IsGraded.typeAABoxModule`) restricted to
it. -/
theorem IsGraded.typeAABoxTensorModule [CharP R 2] {lA : Subgroup.center GA} {lB : GBᵐᵒᵖ}
    (hMm : Mm.IsGraded Bg Ag Mg lA) {Bg' : GBᵐᵒᵖ → Submodule R Bᵐᵒᵖ}
    (hBg : ∀ {g : GBᵐᵒᵖ} {c : Bᵐᵒᵖ}, c ∈ Bg' g → unop c ∈ Bg (unop g))
    {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) {K' : Type*} {ιB : K' → B}
    (hu : Mm.IsStrictlyUnital ιB ι) (hι : ∀ k, dA (ι k) = 0)
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t) :
    (N.typeAABoxTensorModule Mm h hu hι).IsGraded Bg'
      (fun v ↦ (boxGradedPartAlong Mg π gr v).comap (Submodule.subtype _)) lB := by
  refine UngradedAInfinityRightModule.isGraded_iff.2 fun n g c v φ hc hφ ↦ ?_
  rw [Submodule.mem_comap, Submodule.coe_subtype,
    TypeDStructure.coe_typeAABoxTensorModule_act_apply, ← TypeDStructure.typeAABoxModule_act N Mm h]
  exact UngradedAInfinityRightModule.isGraded_iff.1
    (hMm.typeAABoxModule hBg hN h hπA hπB hπl) n g c v φ hc hφ

end UngradedAInfinityBimodule

namespace UngradedAInfinityBimoduleHom

variable {K : Type*} {ι : K → A} {Mm : UngradedAInfinityBimodule dB dA M} {M' : Type*}
  [AddCommGroup M'] [Module R M'] {Mg' : S → Submodule R M'}
  {Mm' : UngradedAInfinityBimodule dB dA M'}

/-- **Morphisms induced by homogeneous morphisms of graded bimodules are homogeneous.** Under the
hypotheses of `TauCeti.TypeDStructure.typeAABoxMap_mem_boxGradedPartAlong`, the morphism of
`A∞` modules over `Bᵐᵒᵖ` from `M ⊠ N` to `M' ⊠ N` induced by a morphism `f` of type `AA`
bimodules homogeneous of degree `c` is homogeneous of degree `c_B`, for the gradings of
`TauCeti.UngradedAInfinityBimodule.IsGraded.typeAABoxModule`. -/
theorem IsHomogeneous.typeAABoxModuleHom {lA : Subgroup.center GA} {c : GA} {lB cB : GBᵐᵒᵖ}
    {f : UngradedAInfinityBimoduleHom Mm Mm'} (hf : f.IsHomogeneous Bg Ag Mg Mg' lA c)
    {Bg' : GBᵐᵒᵖ → Submodule R Bᵐᵒᵖ}
    (hBg : ∀ {g : GBᵐᵒᵖ} {c : Bᵐᵒᵖ}, c ∈ Bg' g → unop c ∈ Bg (unop g))
    {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hfb : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t)
    (hπc : ∀ s t, π s (c • t) = cB⁻¹ • π s t) :
    (N.typeAABoxModuleHom f h h' hfb).IsHomogeneous Bg' (boxGradedPartAlong Mg π gr)
      (boxGradedPartAlong Mg' π gr) lB cB := by
  refine UngradedAInfinityRightModuleHom.isHomogeneous_iff.2 fun n g c' v φ hc hφ ↦ ?_
  rw [TypeDStructure.typeAABoxModuleHom_map]
  have := TypeDStructure.typeAABoxMap_mem_boxGradedPartAlong hf hN hπA hπB hπl hπc
    (h := fun l ↦ unop (g (Fin.rev l))) (fun l ↦ hBg (hc _)) hφ
  rwa [List.op_prod_ofFn_unop_rev] at this

/-- **Homotopies induced by homogeneous homotopies of graded bimodules are homogeneous.** Under
the hypotheses of `TauCeti.TypeDStructure.typeAABoxHomotopyMap_mem_boxGradedPartAlong`, the
homotopy over `Bᵐᵒᵖ` between the morphisms from `M ⊠ N` to `M' ⊠ N` induced by a homogeneous
homotopy `H` between morphisms of degree `c` is homogeneous, between morphisms of degree `c_B`. -/
theorem Homotopy.IsHomogeneous.typeAABoxModuleHomotopy {lA : Subgroup.center GA} {c : GA}
    {lB cB : GBᵐᵒᵖ} {f f' : UngradedAInfinityBimoduleHom Mm Mm'} {H : Homotopy f f'}
    (hH : H.IsHomogeneous Bg Ag Mg Mg' lA c) {Bg' : GBᵐᵒᵖ → Submodule R Bᵐᵒᵖ}
    (hBg : ∀ {g : GBᵐᵒᵖ} {c : Bᵐᵒᵖ}, c ∈ Bg' g → unop c ∈ Bg (unop g))
    {N : TypeDStructure dA ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr (lA : GA))
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm'.act i n = 0)
    (hfb : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f.map i n = 0)
    (hfb' : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → f'.map i n = 0)
    (hHb : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → H.map i n = 0)
    (hπA : ∀ (g : GA) s t, π (g • s) t = π s (g⁻¹ • t))
    (hπB : ∀ (h : GBᵐᵒᵖ) s t, π (h • s) t = h • π s t)
    (hπl : ∀ s t, π s ((lA : GA) • t) = lB⁻¹ • π s t)
    (hπc : ∀ s t, π s (c • t) = cB⁻¹ • π s t) :
    (N.typeAABoxModuleHomotopy H h h' hfb hfb' hHb).IsHomogeneous Bg'
      (boxGradedPartAlong Mg π gr) (boxGradedPartAlong Mg' π gr) lB cB := by
  refine UngradedAInfinityRightModuleHom.Homotopy.isHomogeneous_iff.2
    fun n g c' v φ hc hφ ↦ ?_
  rw [TypeDStructure.typeAABoxModuleHomotopy_map]
  have := TypeDStructure.typeAABoxHomotopyMap_mem_boxGradedPartAlong hH hN hπA hπB hπl hπc
    (h := fun l ↦ unop (g (Fin.rev l))) (fun l ↦ hBg (hc _)) hφ
  rwa [List.op_prod_ofFn_unop_rev] at this

end UngradedAInfinityBimoduleHom

end Box

end TauCeti
