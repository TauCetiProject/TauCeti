/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.LowDimTopology.Bordered.Grading.Basic
public import TauCeti.LowDimTopology.Bordered.TypeA.Homotopy
public import TauCeti.LowDimTopology.Bordered.TypeA.TypeDD
public import TauCeti.RingTheory.TensorProduct.Grading
import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# Gradings of type `A` modules and of their box tensor products

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by a nonabelian group `G` with
a distinguished central element `λ`, and their modules are graded by `G`-sets. This file grades
the `A∞` right modules of `TauCeti.LowDimTopology.Bordered.TypeA.Basic`, the type `A` modules, and
shows that their box tensor products with graded type `D` structures are graded by the balanced
product of the two grading sets, with differential of degree `λ⁻¹`, and that their box tensor
products with graded type `DD` structures are graded type `D` structures. It extends the gradings of
`TauCeti.LowDimTopology.Bordered.Grading.Basic`, which treat differential modules, to modules with
higher operations.

As there, the algebra `A` is graded by a family of submodules `Ag : G → Submodule R A`, a module
`M` by a family `Mg : S → Submodule R M` over a `G`-set `S` on which the right action is written
through inverses, `s · g = g⁻¹ • s`, and the central element `l` is the degree of the
differentials, `λ⁻¹` in the bordered algebras.

* **Graded `A∞` modules.** An `A∞` right module is graded
  (`TauCeti.UngradedAInfinityRightModule.IsGraded`) when its operation `m_{n+1}` has degree
  `λ^{n-1} = l^{1-n}`: for `m` of degree `s` and `aᵢ` of degree `gᵢ`,
  `m_{n+1}(m, a₁, …, aₙ)` has degree `s · l^{1-n} g₁ ⋯ gₙ`. So `m₁` has degree `l` and `m₂`
  is the graded right action. A differential module is graded in this sense exactly when its
  differential has degree `l` and its action is graded
  (`TauCeti.IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff`); in particular
  a graded differential algebra is a graded `A∞` module over itself
  (`TauCeti.IsUngradedDGAlgebra.isGraded_toUngradedAInfinityRightModule`).
* **Box tensor products.** The operations of the matrix module of a graded `A∞` module along
  matrices homogeneous of degree `l` raise the degree in the balanced product `S ×_G T` by `l`,
  whatever their arity: the `n` coefficients contribute `l^n` and the operation `l^{1-n}`
  (`TauCeti.UngradedAInfinityRightModule.IsGraded.matrixAct_mem_boxGradedPart`). Hence the box
  tensor differential `∂ (m ⊗ x) = ∑_k (m_{k+1} ⊗ 1) (m ⊗ δ^k (x))` has degree `l`
  (`TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart`). No boundedness hypothesis
  is needed, since an infinite sum is `0` by the convention of
  `TauCeti.UngradedAInfinityRightModule.twistedDifferential`. A morphism of type `D` structures
  homogeneous of central degree `c` induces a map of box tensor products of degree `c`
  (`TauCeti.TypeDStructure.typeABoxMap_mem_boxGradedPart`). For morphisms of degrees `c` and
  `c'`, the construction `TauCeti.TypeDStructure.typeABoxCompHomotopy` has degree `l⁻¹ c c'`
  (`TauCeti.TypeDStructure.typeABoxCompHomotopy_mem_boxGradedPart`), one `l` below the degree of
  the composite. Over a ring of characteristic two, for homomorphisms and a bounded module or
  bounded type `D` structures, it is the homotopy comparing the composite of the induced maps with
  the map of the composite morphism, and this degree is the one its homotopy equation requires.
* **Morphisms and homotopies of type `A` modules.** A morphism `f` of `A∞` modules graded over the
  same `G`-set is homogeneous of degree `c`
  (`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous`) when `f_{n+1}` has degree
  `c λ^n = c l^{-n}`, so that `f₁` has degree `c`. Strict morphisms of graded modules, in
  particular identities, are homogeneous of degree `1`, sums of morphisms of degree `c` have
  degree `c`, and composites of morphisms of degrees `c` and `c'` have degree `c c'`
  (`TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.comp`). A homotopy between morphisms of
  degree `c` is homogeneous (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous`)
  when `h_{n+1}` has degree `l⁻¹ c λ^n`, the degree the relation `∂ h = f + f'` requires. Along a
  type `D` structure whose structure map has degree `l`, the induced map
  `T_f (m ⊗ x) = ∑_k (f_{k+1} ⊗ 1) (m ⊗ δ^k (x))` of box tensor products then has degree `c`
  (`TauCeti.TypeDStructure.typeABoxMapOfHom_mem_boxGradedPart`), and the induced homotopy `T_H`
  has degree `l⁻¹ c` (`TauCeti.TypeDStructure.typeABoxHomotopy_mem_boxGradedPart`). These are
  the graded refinements of the functoriality and homotopy invariance of the box tensor product
  in the type `A` module (`TauCeti.LowDimTopology.Bordered.TypeA.Invariance`): a homotopy
  equivalence of graded type `A` modules by homogeneous morphisms and homotopies of degree `1`
  induces maps of box tensor products of degree `1` and homotopies of degree `l⁻¹`. Since only the
  components of `f` and `h` enter `T_f` and `T_H`, neither statement needs the operations of the
  modules to be graded.
* **Box tensor products with type `DD` structures.** Let `B` be a second differential algebra,
  graded by `Bg` over a group `G_B` with differential of central degree `l_B`, and write `l_A` for
  the degree `l` of the differentials of `M`. The box tensor product `M ⊠ N` with a type `DD`
  structure `N` over `A` and `B` is realized through the `A∞` module `B ⊗ M` over `A ⊗ B`
  (`TauCeti.UngradedAInfinityRightModule.lTensor`). A map
  `ρ : S → G_B → W` into a `G × G_B`-set, equivariant, `ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h`,
  and with `ρ (l_A • s) (h * l_B) = ρ s h`, grades `B ⊗ M`: the pure tensor `b ⊗ m` has degree
  `ρ s h` for `b` of degree `h` and `m` of degree `s` (`TauCeti.lTensorGradedPart`). With these
  parts `B ⊗ M` is graded over the grading of `A ⊗ B` identifying `(l_A, 1)` with `(1, l_B)`
  (`TauCeti.tensorGradedPart`), with differentials of degree `(l_A, 1)`
  (`TauCeti.UngradedAInfinityRightModule.IsGraded.lTensor`). An input of degree `g` is a sum of
  pure tensors of degrees `(l_A ^ m, l_B ^ (-m)) g`, which move the output degree by a power of
  `(l_A, l_B⁻¹)`, and the term `d_B b ⊗ m` of `m₁` moves it by `(1, l_B)` instead of `(l_A, 1)`; the
  second hypothesis on `ρ` makes both invisible. If `M` has a basis `(e_x)` adapted to the
  idempotents, with `e_x` of degree `gr_M x`, and the structure map of `N` has degree `(l_A, 1)` for
  a grading `gr_N` by a `G × G_B`-set `T`, then the structure map of the type `D` structure
  `M ⊠ N` over `B` (`TauCeti.TypeDStructure.typeABoxTypeD`) has degree `l_B` for the grading
  `e_x ⊗ y ↦ π (ρ (gr_M x) 1) (gr_N y)`. Here `W` also carries a left `G_B`-action with
  `ρ s (k * h) = k • ρ s h`, as `k • [s, h] = [s, k h]` on `(S × G_B)/⟨(l_A, l_B⁻¹)⟩`, and
  `π : W → T → V` into a `G_B`-set is balanced for `G × G_B` and `G_B`-equivariant in `W`, as the
  projection to the balanced product `W ×_{G × G_B} T`
  (`TauCeti.TypeDStructure.typeABoxTypeD_coeff_mem_homogeneousMatrices`). Taking the action on `V`
  from `T` instead would make it trivial on the commutators of `G_B`, among them `λ_B` for the
  bordered grading groups.

## Main definitions

* `TauCeti.UngradedAInfinityRightModule.IsGraded`: an `A∞` right module graded by a `G`-set,
  with `m_{n+1}` of degree `λ^{n-1}`.
* `TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous`: a morphism of graded `A∞` modules
  homogeneous of degree `c`, with `f_{n+1}` of degree `c λ^n`.
* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.IsHomogeneous`: a homotopy with `h_{n+1}` of
  degree `l⁻¹ c λ^n`.
* `TauCeti.lTensorGradedPart`: the grading of `B ⊗ M` induced by gradings of `B` and `M`.

## Main results

* `TauCeti.IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff`: the gradings of
  a differential module as an `A∞` module.
* `TauCeti.UngradedAInfinityRightModule.IsGraded.matrixAct_mem_boxGradedPart`: the operations of
  the matrix module along homogeneous matrices.
* `TauCeti.TypeDStructure.typeABoxDifferential_mem_boxGradedPart`: the box tensor differential
  of a graded `A∞` module with a graded type `D` structure is homogeneous of degree `l`.
* `TauCeti.TypeDStructure.typeABoxMap_mem_boxGradedPart` and
  `TauCeti.TypeDStructure.typeABoxCompHomotopy_mem_boxGradedPart`: the induced maps and the
  composition homotopies are homogeneous.
* `TauCeti.UngradedAInfinityRightModuleHom.isHomogeneous_id`,
  `TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.add` and
  `TauCeti.UngradedAInfinityRightModuleHom.IsHomogeneous.comp`: identities, sums and composites of
  homogeneous morphisms.
* `TauCeti.TypeDStructure.typeABoxMapOfHom_mem_boxGradedPart` and
  `TauCeti.TypeDStructure.typeABoxHomotopy_mem_boxGradedPart`: homogeneous morphisms and
  homotopies of type `A` modules induce homogeneous maps and homotopies of box tensor products.
* `TauCeti.UngradedAInfinityRightModule.IsGraded.lTensor`: the `A∞` module `B ⊗ M` over `A ⊗ B`
  is graded.
* `TauCeti.basis_repr_mem_of_mem_lTensorGradedPart`: the coordinates of homogeneous elements of
  `B ⊗ M` in a homogeneous basis of `M`.
* `TauCeti.TypeDStructure.typeABoxTypeD_coeff_mem_homogeneousMatrices`: the box tensor product of
  a graded type `A` module with a graded type `DD` structure is a graded type `D` structure.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.5
  (gradings of `A∞` modules by `G`-sets, with `m_{n+1}` of degree `λ^{n-1}`, and of the box
  tensor product by the balanced product of the grading sets).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of modules with type `DD` bimodules) and §2.5 (gradings of bimodules by
  `G_1 ×_λ G_2`-sets).
-/

public section

open MulOpposite
open scoped TensorProduct

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {M : Type*} [AddCommGroup M] [Module R M] {S : Type*} [MulAction G S]
  {Mg : S → Submodule R M} {d : A →ₗ[R] A}

/-! ### Graded `A∞` modules -/

namespace UngradedAInfinityRightModule

/-- An `A∞` right module is **graded** by `Mg : S → Submodule R M` over the grading `Ag` of the
algebra, with central degree `l` of the differentials (`λ⁻¹` in the bordered algebras), when its
operation `m_{n+1}` has degree `λ^{n-1} = l^{1-n}`: for `m` of degree `s` and inputs `aᵢ` of
degrees `gᵢ`, `m_{n+1}(m, a₁, …, aₙ)` has degree `s · l^{1-n} g₁ ⋯ gₙ`, where the right action is
`s · g = g⁻¹ • s`. -/
def IsGraded (Mm : UngradedAInfinityRightModule d M) (Ag : G → Submodule R A)
    (Mg : S → Submodule R M) (l : G) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
    m ∈ Mg s → Mm.act n a m ∈ Mg ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s)

variable {Mm : UngradedAInfinityRightModule d M} {l : G}

/-- The definition of a graded `A∞` module, unfolded. -/
theorem isGraded_iff : Mm.IsGraded Ag Mg l ↔
    ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
      m ∈ Mg s → Mm.act n a m ∈ Mg ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s) :=
  Iff.rfl

namespace IsGraded

/-- The operation `m_{n+1}` of a graded `A∞` module has degree `l^{1-n}`. -/
theorem act_mem (hMm : Mm.IsGraded Ag Mg l) {n : ℕ} {g : Fin n → G} {a : Fin n → A} {s : S}
    {m : M} (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg s) :
    Mm.act n a m ∈ Mg ((List.ofFn g).prod⁻¹ • l ^ ((n : ℤ) - 1) • s) :=
  hMm n g a s m ha hm

/-- The differential `m₁` of a graded `A∞` module has degree `l`. -/
theorem act_zero_mem (hMm : Mm.IsGraded Ag Mg l) (a : Fin 0 → A) {s : S} {m : M}
    (hm : m ∈ Mg s) : Mm.act 0 a m ∈ Mg (l⁻¹ • s) := by
  simpa using hMm.act_mem (g := Fin.elim0) (fun i ↦ i.elim0) hm

/-- The operation `m₂` of a graded `A∞` module is a graded right action. -/
theorem act_one_mem (hMm : Mm.IsGraded Ag Mg l) {a : Fin 1 → A} {g : G} (ha : a 0 ∈ Ag g)
    {s : S} {m : M} (hm : m ∈ Mg s) : Mm.act 1 a m ∈ Mg (g⁻¹ • s) := by
  simpa using hMm.act_mem (n := 1) (g := fun _ ↦ g) (fun i ↦ by rwa [Subsingleton.elim i 0]) hm

end IsGraded

end UngradedAInfinityRightModule

/-! ### Gradings concentrated in one degree -/

variable (R) in
/-- The grading of the module `R`, free on one generator, concentrated in degree `s₀`: its part of
degree `s₀` is all of `R`, and its other parts are zero. This grades a type `A` module with one
generator in degree `s₀`. -/
def concentratedGradedPart (s₀ s : S) : Submodule R R :=
  ⨆ _ : s = s₀, ⊤

@[simp]
theorem concentratedGradedPart_self (s₀ : S) : concentratedGradedPart R s₀ s₀ = ⊤ :=
  iSup_pos rfl

theorem concentratedGradedPart_of_ne {s₀ s : S} (h : s ≠ s₀) :
    concentratedGradedPart R s₀ s = ⊥ :=
  iSup_neg h

@[simp]
theorem mem_concentratedGradedPart_iff {s₀ s : S} {r : R} :
    r ∈ concentratedGradedPart R s₀ s ↔ s = s₀ ∨ r = 0 := by
  by_cases h : s = s₀
  · simp [h]
  · simp [concentratedGradedPart_of_ne h, h]

/-- In a box tensor product with a module graded in the single degree `s₀`, the generator `x`
of the type `D` structure, standing for `1 ⊗ x`, has the degree `⟦s₀, gr x⟧`. -/
theorem single_mem_boxGradedPart_concentratedGradedPart {T : Type*} [MulAction G T]
    {X : Type*} [DecidableEq X] (gr : X → T) (s₀ : S) (x : X) (r : R) :
    Pi.single x r ∈ boxGradedPart (concentratedGradedPart R s₀) gr (BalancedProduct.mk G s₀ (gr x))
      := by
  refine mem_boxGradedPart_iff.2 fun y ↦ ?_
  by_cases h : y = x
  · subst h
    exact Submodule.mem_iSup_of_mem ⟨s₀, rfl⟩ (by simp)
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

namespace IsUngradedDGRightModule

variable [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {dM : M →ₗ[R] M} {l : G}

/-- **The gradings of a differential module as an `A∞` module.** A differential right module,
viewed as an `A∞` module, is graded with differentials of degree `l` exactly when its right action
is graded, `Mg s * Ag g ⊆ Mg (g⁻¹ • s)`, and its differential has degree `l`,
`dM (Mg s) ⊆ Mg (l⁻¹ • s)`: these are the hypotheses on differential modules in
`TauCeti.TypeDStructure.boxDifferential_mem_boxGradedPart`. -/
theorem isGraded_toUngradedAInfinityRightModule_iff [CharP R 2]
    (hM : IsUngradedDGRightModule d dM) :
    hM.toUngradedAInfinityRightModule.IsGraded Ag Mg l ↔
      (∀ {s : S} {g : G} {m : M} {a : A}, m ∈ Mg s → a ∈ Ag g → op a • m ∈ Mg (g⁻¹ • s)) ∧
        ∀ {s : S} {m : M}, m ∈ Mg s → dM m ∈ Mg (l⁻¹ • s) := by
  refine ⟨fun h ↦ ⟨fun {s g m a} hm ha ↦ ?_, fun {s m} hm ↦ ?_⟩, fun ⟨hact, hdM⟩ ↦ ?_⟩
  · simpa using h.act_one_mem (a := fun _ ↦ a) ha hm
  · simpa using h.act_zero_mem Fin.elim0 hm
  · intro n g a s m ha hm
    match n with
    | 0 => simpa using hdM hm
    | 1 => simpa using hact hm (ha 0)
    | n + 2 =>
      rw [toUngradedAInfinityRightModule_act_add_two]
      exact zero_mem _

end IsUngradedDGRightModule

/-- **A graded differential algebra is a graded type `A` module over itself.** Let `A` be graded by
`Ag`, with `Ag g * Ag h ⊆ Ag (g * h)`, and let its differential have central degree `l`. Then `A`,
as an `A∞` right module over itself, is graded over the regular `G`-set by `Mg s = Ag s⁻¹`, with
differentials of degree `l`. -/
theorem IsUngradedDGAlgebra.isGraded_toUngradedAInfinityRightModule [CharP R 2]
    (hd : IsUngradedDGAlgebra d)
    (hA : ∀ {g h : G} {a b : A}, a ∈ Ag g → b ∈ Ag h → a * b ∈ Ag (g * h))
    {l : Subgroup.center G} (hdl : ∀ {g : G} {a : A}, a ∈ Ag g → d a ∈ Ag (l * g)) :
    hd.isUngradedDGRightModule.toUngradedAInfinityRightModule.IsGraded Ag (fun s : G ↦ Ag s⁻¹)
      l := by
  refine (IsUngradedDGRightModule.isGraded_toUngradedAInfinityRightModule_iff _).2
    ⟨fun {s g m a} hm ha ↦ ?_, fun {s m} hm ↦ ?_⟩
  · rw [op_smul_eq_mul, smul_eq_mul, mul_inv_rev, inv_inv]
    exact hA hm ha
  · rw [smul_eq_mul, mul_inv_rev, inv_inv, Subgroup.mem_center_iff.mp l.property s⁻¹]
    exact hdl hm

/-! ### Homogeneous morphisms and homotopies of graded `A∞` modules -/

namespace UngradedAInfinityRightModuleHom

variable {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']
  {Mg' : S → Submodule R M'} {Mg'' : S → Submodule R M''} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}

/-- A morphism `f` of `A∞` modules graded over the same `G`-set, with differentials of central
degree `l` (`λ⁻¹` in the bordered algebras), is **homogeneous of degree `c`** when its component
`f_{n+1}` has degree `c λ^n = c l^{-n}`: for `m` of degree `s` and inputs `aᵢ` of degrees `gᵢ`,
`f_{n+1}(m, a₁, …, aₙ)` has degree `s · c l^{-n} g₁ ⋯ gₙ`, where the right action is
`s · g = g⁻¹ • s`. So `f₁` has degree `c`, and a homomorphism of graded modules is homogeneous
of degree `1`. -/
def IsHomogeneous (f : UngradedAInfinityRightModuleHom Mm Mm') (Ag : G → Submodule R A)
    (Mg : S → Submodule R M) (Mg' : S → Submodule R M') (l c : G) : Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
    m ∈ Mg s → f.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ n • c⁻¹ • s)

/-- The definition of a homogeneous morphism, unfolded. -/
theorem isHomogeneous_iff {f : UngradedAInfinityRightModuleHom Mm Mm'} {l c : G} :
    f.IsHomogeneous Ag Mg Mg' l c ↔
      ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
        m ∈ Mg s → f.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ n • c⁻¹ • s) :=
  Iff.rfl

/-- The component `f_{n+1}` of a morphism homogeneous of degree `c` has degree `c l^{-n}`. -/
theorem IsHomogeneous.map_mem {f : UngradedAInfinityRightModuleHom Mm Mm'} {l c : G}
    (hf : f.IsHomogeneous Ag Mg Mg' l c) {n : ℕ} {g : Fin n → G} {a : Fin n → A} {s : S} {m : M}
    (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg s) :
    f.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ n • c⁻¹ • s) :=
  hf n g a s m ha hm

/-- The sum of two morphisms homogeneous of degree `c` is homogeneous of degree `c`. -/
theorem IsHomogeneous.add {f f' : UngradedAInfinityRightModuleHom Mm Mm'} {l c : G}
    (hf : f.IsHomogeneous Ag Mg Mg' l c) (hf' : f'.IsHomogeneous Ag Mg Mg' l c) :
    (f + f').IsHomogeneous Ag Mg Mg' l c := fun n g a s m ha hm ↦ by
  rw [add_map, add_apply, LinearMap.add_apply]
  exact add_mem (hf.map_mem ha hm) (hf'.map_mem ha hm)

/-- **Strict morphisms of graded modules.** Over a ring of characteristic two, a linear map
preserving the gradings and commuting with the operations is a morphism homogeneous of degree
`1`. -/
theorem isHomogeneous_ofLinearMap [CharP R 2] (L : M →ₗ[R] M')
    (hL : ∀ n a m, L (Mm.act n a m) = Mm'.act n a (L m))
    (hLg : ∀ {s : S} {m : M}, m ∈ Mg s → L m ∈ Mg' s) (l : G) :
    (ofLinearMap Mm Mm' L hL).IsHomogeneous Ag Mg Mg' l 1 := by
  intro n g a s m ha hm
  match n with
  | 0 => simpa using hLg hm
  | n + 1 =>
    rw [ofLinearMap_map_add_one]
    exact zero_mem _

/-- The identity morphism of a graded module is homogeneous of degree `1`. -/
theorem isHomogeneous_id [CharP R 2] (l : G) : (id Mm).IsHomogeneous Ag Mg Mg l 1 := by
  rw [id_eq_ofLinearMap]
  exact isHomogeneous_ofLinearMap LinearMap.id (fun _ _ _ ↦ rfl) _root_.id l

/-- The degree bookkeeping of a composite: the central factors `l ^ j c'⁻¹` of the second
morphism move past the degree `P` of the inputs of the first. -/
private theorem inv_mul_pow_mul_inv_eq (P Q c : G) (l c' : Subgroup.center G) (i j : ℕ) :
    (P * Q)⁻¹ * ((l : G) ^ (i + j) * (c * c')⁻¹) =
      Q⁻¹ * ((l : G) ^ j * ((c' : G)⁻¹ * (P⁻¹ * ((l : G) ^ i * c⁻¹)))) := by
  have hz : ((l ^ j * c'⁻¹ : Subgroup.center G) : G) * P⁻¹ =
      P⁻¹ * ((l ^ j * c'⁻¹ : Subgroup.center G) : G) :=
    (Subgroup.mem_center_iff.mp (l ^ j * c'⁻¹).property P⁻¹).symm
  have hzw : (l ^ (i + j) * c'⁻¹ : Subgroup.center G) = l ^ j * c'⁻¹ * l ^ i := by
    rw [pow_add]
    ac_rfl
  have hzw' := congrArg (fun z : Subgroup.center G ↦ (z : G)) hzw
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow] at hz hzw'
  calc (P * Q)⁻¹ * ((l : G) ^ (i + j) * (c * c')⁻¹)
      = Q⁻¹ * P⁻¹ * ((l : G) ^ (i + j) * (c' : G)⁻¹ * c⁻¹) := by
        simp only [mul_inv_rev, mul_assoc]
    _ = Q⁻¹ * (P⁻¹ * ((l : G) ^ j * (c' : G)⁻¹)) * ((l : G) ^ i * c⁻¹) := by
        rw [hzw']
        simp only [mul_assoc]
    _ = Q⁻¹ * ((l : G) ^ j * ((c' : G)⁻¹ * (P⁻¹ * ((l : G) ^ i * c⁻¹)))) := by
        rw [← hz]
        simp only [mul_assoc]

/-- **Composites of homogeneous morphisms.** Over a ring of characteristic two, for central `l`
and `c'`, the composite of morphisms homogeneous of degrees `c` and `c'` is homogeneous of degree
`c c'`: the component `(f' ∘ f)_{n+1}` is a sum of terms
`f'_{j+1}(f_{i+1}(m, a₁, …, aᵢ), aᵢ₊₁, …, aₙ)` of degree `s · (c l^{-i} g₁ ⋯ gᵢ)
(c' l^{-j} gᵢ₊₁ ⋯ gₙ) = s · c c' l^{-n} g₁ ⋯ gₙ`. -/
theorem IsHomogeneous.comp [CharP R 2] {f : UngradedAInfinityRightModuleHom Mm Mm'}
    {f' : UngradedAInfinityRightModuleHom Mm' Mm''} {c : G} {l c' : Subgroup.center G}
    (hf : f.IsHomogeneous Ag Mg Mg' l c) (hf' : f'.IsHomogeneous Ag Mg' Mg'' l c') :
    (f'.comp f).IsHomogeneous Ag Mg Mg'' l (c * c') := by
  intro n g a s m ha hm
  rw [comp_map_apply]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  have h := hf'.map_mem (g := fun i : Fin (n - k) ↦ g ⟨k + i, by have := i.isLt; omega⟩)
    (fun i ↦ ha _) (hf.map_mem (g := fun i : Fin k ↦ g ⟨i, by have := i.isLt; omega⟩)
      (fun i ↦ ha _) hm)
  convert h using 2
  have hn : (k : ℕ) + (n - k) = n := by have := k.isLt; omega
  have hpow : (l : G) ^ n = (l : G) ^ ((k : ℕ) + (n - k)) := by rw [hn]
  simp only [← mul_smul]
  rw [← List.prod_ofFn_mul_prod_ofFn (k := k) (by omega) g, hpow, inv_mul_pow_mul_inv_eq]

/-- A homotopy `H` between two morphisms homogeneous of degree `c` is **homogeneous** when its
component `h_{n+1}` has degree `l⁻¹ c λ^n = l⁻¹ c l^{-n}`, one `l` below the components of the
morphisms: for `m` of degree `s` and inputs `aᵢ` of degrees `gᵢ`, `h_{n+1}(m, a₁, …, aₙ)` has
degree `s · l⁻¹ c l^{-n} g₁ ⋯ gₙ`. This is the degree that the homotopy relation `∂ h = f + f'`
requires. -/
def Homotopy.IsHomogeneous {f f' : UngradedAInfinityRightModuleHom Mm Mm'} (H : Homotopy f f')
    (Ag : G → Submodule R A) (Mg : S → Submodule R M) (Mg' : S → Submodule R M') (l c : G) :
    Prop :=
  ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
    m ∈ Mg s → H.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ (n + 1) • c⁻¹ • s)

/-- The definition of a homogeneous homotopy, unfolded. -/
theorem Homotopy.isHomogeneous_iff {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f f'} {l c : G} :
    H.IsHomogeneous Ag Mg Mg' l c ↔
      ∀ (n : ℕ) (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
        m ∈ Mg s → H.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ (n + 1) • c⁻¹ • s) :=
  Iff.rfl

/-- The component `h_{n+1}` of a homogeneous homotopy between morphisms of degree `c` has degree
`l⁻¹ c l^{-n}`. -/
theorem Homotopy.IsHomogeneous.map_mem {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : Homotopy f f'} {l c : G} (hH : H.IsHomogeneous Ag Mg Mg' l c) {n : ℕ} {g : Fin n → G}
    {a : Fin n → A} {s : S} {m : M} (ha : ∀ i, a i ∈ Ag (g i)) (hm : m ∈ Mg s) :
    H.map n a m ∈ Mg' ((List.ofFn g).prod⁻¹ • l ^ (n + 1) • c⁻¹ • s) :=
  hH n g a s m ha hm

end UngradedAInfinityRightModuleHom

/-! ### Gradings of box tensor products -/

namespace UngradedAInfinityRightModule

variable {T : Type*} [MulAction G T] {X : Type*}

variable [Fintype X] [DecidableEq X] {Mm : UngradedAInfinityRightModule d M}

/-- Along the paths of matrices `F₁, …, Fₙ` homogeneous of degree `l`, a multilinear map whose
values shift degrees by `l^n k⁻¹` on the left carries a row vector of degree `u` to entries of
degree `k • u`. -/
private theorem sum_ite_mem_boxGradedPart {M' : Type*} [AddCommGroup M'] [Module R M']
    {Mg' : S → Submodule R M'} {n : ℕ}
    {Φ : MultilinearMap (RingHom.id R) (fun _ : Fin n ↦ A) (M →ₗ[R] M')}
    {l k : Subgroup.center G}
    (hΦ : ∀ (g : Fin n → G) (a : Fin n → A) (s : S) (m : M), (∀ i, a i ∈ Ag (g i)) →
      m ∈ Mg s → Φ a m ∈ Mg' ((List.ofFn g).prod⁻¹ • (l : G) ^ n • (k : G)⁻¹ • s))
    {gr : X → T} {F : Fin n → Matrix X X A} (hF : ∀ i, F i ∈ homogeneousMatrices Ag gr gr l)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) (z : X) :
    (∑ x : Fin (n + 1) → X, if x (Fin.last n) = z then
        Φ (fun i ↦ F i (x i.castSucc) (x i.succ)) (φ (x 0)) else 0) ∈
      ⨆ s : {s : S // BalancedProduct.mk G s (gr z) = k • u}, Mg' s := by
  rw [mem_boxGradedPart_iff] at hφ
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  split_ifs with hz
  swap
  · exact zero_mem _
  refine Submodule.iSup_induction _
    (motive := fun m ↦ Φ (fun i ↦ F i (x i.castSucc) (x i.succ)) m ∈ _) (hφ (x 0)) ?_
    (by rw [map_zero]; exact zero_mem _) fun m m' hm hm' ↦ by rw [map_add]; exact add_mem hm hm'
  rintro ⟨s, hs⟩ m hm
  -- The entries along the path are sums of homogeneous elements; by multilinearity it suffices to
  -- treat homogeneous entries.
  refine ((LinearMap.applyₗ m).compMultilinearMap Φ).map_mem_of_mem_homogeneousMatrices hF x
    fun g a hg ha ↦ Submodule.mem_iSup_of_mem ⟨_, ?_⟩ (hΦ g a s m ha hm)
  rw [← hz, BalancedProduct.mk_inv_prod_ofFn_pow_mul_inv_smul l k g (fun j ↦ gr (x j)) hg, hs]

/-- **The operations of the matrix module along homogeneous matrices.** Let `M` be a graded `A∞`
module with differentials of central degree `l`, and let `F₁, …, Fₙ` be matrices homogeneous of
degree `l`. Then `m_{n+1}(φ, F₁, …, Fₙ)` maps row vectors of degree `u ∈ S ×_G T` to row vectors
of degree `l • u`: the operation has degree `l^{1-n}` and the matrices contribute `l^n`. -/
theorem IsGraded.matrixAct_mem_boxGradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l) {gr : X → T} {n : ℕ} {F : Fin n → Matrix X X A}
    (hF : ∀ i, F i ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) : Mm.matrixAct X n F φ ∈ boxGradedPart Mg gr (l • u) := by
  rw [mem_boxGradedPart_iff]
  intro z
  rw [matrixAct_apply]
  refine sum_ite_mem_boxGradedPart (k := l) (fun g a s m ha hm ↦ ?_) hF hφ z
  -- The operation has degree `l^{1-n} = l^n l⁻¹`.
  convert hMm.act_mem ha hm using 3
  rw [← mul_smul, zpow_sub_one, zpow_natCast]

/-- **The twisted differential of the matrix module along a homogeneous matrix.** For a graded
`A∞` module with differentials of central degree `l` and a matrix `C` homogeneous of degree `l`,
the twisted differential `∑ₙ m_{n+1}(·, C, …, C)` of the matrix module maps row vectors of degree
`u` to row vectors of degree `l • u`. No boundedness is needed: an infinite sum is `0` by the
convention of `TauCeti.UngradedAInfinityRightModule.twistedDifferential`. -/
theorem IsGraded.twistedDifferential_matrix_mem_boxGradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l) {gr : X → T} {C : Matrix X X A}
    (hC : C ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) :
    (Mm.matrix X).twistedDifferential C φ ∈ boxGradedPart Mg gr (l • u) := by
  rw [twistedDifferential_def]
  refine finsum_induction (fun P : (X → M) →ₗ[R] X → M ↦ P φ ∈ boxGradedPart Mg gr (l • u))
    (zero_mem _) (fun P P' hP hP' ↦ add_mem hP hP') fun n ↦ ?_
  rw [matrix_act]
  exact hMm.matrixAct_mem_boxGradedPart (fun _ ↦ hC) hφ

end UngradedAInfinityRightModule

namespace TypeDStructure

variable {K : Type*} {ι : K → A} {T : Type*} [MulAction G T] {X X' X'' : Type*} [Fintype X]
  [DecidableEq X] [Fintype X'] [DecidableEq X'] {Mm : UngradedAInfinityRightModule d M}

/-- **The box tensor differential of a graded `A∞` module is homogeneous.** Let `M` be graded
with differentials of central degree `l`, and let the structure map of `N` have degree `l`. Then
the box tensor differential `∂ (m ⊗ x) = ∑_k (m_{k+1} ⊗ 1) (m ⊗ δ^k (x))` maps row vectors of
degree `u ∈ S ×_G T` to row vectors of degree `l • u`. -/
theorem typeABoxDifferential_mem_boxGradedPart {l : Subgroup.center G}
    (hMm : Mm.IsGraded Ag Mg l) {N : TypeDStructure d ι X} {gr : X → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l) {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) :
    N.typeABoxDifferential Mm φ ∈ boxGradedPart Mg gr (l • u) := by
  rw [typeABoxDifferential_def]
  exact hMm.twistedDifferential_matrix_mem_boxGradedPart hN hφ

/-- **Induced maps of graded box tensor products.** Let `M` be a graded `A∞` module with
differentials of central degree `l`, let the structure maps of `N` and `N'` have degree `l`, and
let the morphism `F` from `N` to `N'` be homogeneous of central degree `c`. Then the induced map
`T_F` from `M ⊠ N` to `M ⊠ N'` maps row vectors of degree `u` to row vectors of degree `c • u`;
homomorphisms of degree `1` induce graded maps. -/
theorem typeABoxMap_mem_boxGradedPart {l : Subgroup.center G} (hMm : Mm.IsGraded Ag Mg l)
    {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {gr : X → T} {gr' : X' → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    (hN' : N'.coeff ∈ homogeneousMatrices Ag gr' gr' l) {c : Subgroup.center G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) {u : BalancedProduct G S T}
    {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) :
    typeABoxMap N N' Mm F φ ∈ boxGradedPart Mg gr' (c • u) := by
  -- Translating the grading of `X'` by `k = l c⁻¹` makes `fromBlocks δ F 0 δ'` homogeneous of
  -- degree `l`, so the induced map is a component of a homogeneous box tensor differential.
  set k : Subgroup.center G := l * c⁻¹
  have hF' : F ∈ homogeneousMatrices Ag gr (fun y ↦ (k : G) • gr' y) l := by
    simpa [k] using (mem_homogeneousMatrices_smul_right_iff k.property).2 hF
  have hC : Matrix.fromBlocks N.coeff F 0 N'.coeff ∈
      homogeneousMatrices Ag (Sum.elim gr fun y ↦ (k : G) • gr' y)
        (Sum.elim gr fun y ↦ (k : G) • gr' y) l :=
    fromBlocks_mem_homogeneousMatrices_iff.2
      ⟨hN, hF', zero_mem _, (mem_homogeneousMatrices_smul_smul_iff k.property).2 hN'⟩
  rw [mem_boxGradedPart_iff]
  intro z
  rw [typeABoxMap_apply]
  have hk : k⁻¹ * l = c := by simp [k]
  rw [← hk, mul_smul]
  exact mem_iSup_mk_smul_iff.mp
    (hMm.twistedDifferential_matrix_mem_boxGradedPart hC
      (sumElim_zero_mem_boxGradedPart hφ) |> mem_boxGradedPart_iff.mp <| Sum.inr z)

/-- **The composition homotopies of graded box tensor products.** Let `M` be a graded `A∞` module
with differentials of central degree `l`, let the structure maps of `N`, `N'` and `N''` have
degree `l`, and let the morphisms `F` from `N` to `N'` and `G'` from `N'` to `N''` be homogeneous
of central degrees `c` and `c'`. Then `K = TauCeti.TypeDStructure.typeABoxCompHomotopy` maps row
vectors of degree `u` to row vectors of degree `(l⁻¹ * c * c') • u`, one `l` below the degree of
the composite. Over a ring of characteristic two, when `F` and `G'` are homomorphisms and `M`, or
`N`, `N'` and `N''`, are bounded, `K` satisfies `T_{G'} ∘ T_F + T_{F G'} = ∂'' ∘ K + K ∘ ∂`
(`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_act_eq_zero` and
`TauCeti.TypeDStructure.typeABoxMap_typeABoxMap_add_typeABoxMap_mul_of_lt`), so this is the degree
that equation requires. -/
theorem typeABoxCompHomotopy_mem_boxGradedPart [Fintype X''] [DecidableEq X'']
    {l : Subgroup.center G} (hMm : Mm.IsGraded Ag Mg l) {N : TypeDStructure d ι X}
    {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''} {gr : X → T} {gr' : X' → T}
    {gr'' : X'' → T}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    (hN' : N'.coeff ∈ homogeneousMatrices Ag gr' gr' l)
    (hN'' : N''.coeff ∈ homogeneousMatrices Ag gr'' gr'' l) {c c' : Subgroup.center G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) {G' : Matrix X' X'' A}
    (hG' : G' ∈ homogeneousMatrices Ag gr' gr'' c') {u : BalancedProduct G S T} {φ : X → M}
    (hφ : φ ∈ boxGradedPart Mg gr u) :
    typeABoxCompHomotopy N N' N'' Mm F G' φ ∈ boxGradedPart Mg gr'' ((l⁻¹ * c * c') • u) := by
  -- Translating the gradings of `X'` by `k = l c⁻¹` and of `X''` by `k' = l c'⁻¹ k` makes the
  -- block matrix with diagonal `δ, δ', δ''` and off-diagonal blocks `F`, `G'` homogeneous of
  -- degree `l`.
  set k : Subgroup.center G := l * c⁻¹
  set k' : Subgroup.center G := l * c'⁻¹ * k
  have hF' : F ∈ homogeneousMatrices Ag gr (fun y ↦ (k : G) • gr' y) l := by
    simpa [k] using (mem_homogeneousMatrices_smul_right_iff k.property).2 hF
  have hG'' : G' ∈ homogeneousMatrices Ag (fun y ↦ (k : G) • gr' y)
      (fun z ↦ (k' : G) • gr'' z) l := by
    have h := (mem_homogeneousMatrices_smul_right_iff (l * c'⁻¹ : Subgroup.center G).property
      (gr' := fun z ↦ (k : G) • gr'' z)).2 ((mem_homogeneousMatrices_smul_smul_iff k.property).2
          hG')
    simpa [k', mul_smul] using h
  have hC : Matrix.fromBlocks N.coeff (Matrix.fromCols F 0) 0
      (Matrix.fromBlocks N'.coeff G' 0 N''.coeff) ∈
      homogeneousMatrices Ag
        (Sum.elim gr (Sum.elim (fun y ↦ (k : G) • gr' y) fun z ↦ (k' : G) • gr'' z))
        (Sum.elim gr (Sum.elim (fun y ↦ (k : G) • gr' y) fun z ↦ (k' : G) • gr'' z)) l :=
    fromBlocks_mem_homogeneousMatrices_iff.2 ⟨hN,
      fromCols_mem_homogeneousMatrices_iff.2 ⟨hF', zero_mem _⟩, zero_mem _,
      fromBlocks_mem_homogeneousMatrices_iff.2 ⟨(mem_homogeneousMatrices_smul_smul_iff k.property).2
          hN',
        hG'', zero_mem _, (mem_homogeneousMatrices_smul_smul_iff k'.property).2 hN''⟩⟩
  rw [mem_boxGradedPart_iff]
  intro z
  rw [typeABoxCompHomotopy_apply]
  have hk : k'⁻¹ * l = l⁻¹ * c * c' := by
    have hcomm (a b : Subgroup.center G) : a * b = b * a :=
      Subtype.ext (Subgroup.mem_center_iff.mp b.property a)
    rw [← hcomm c l⁻¹]
    simp only [k', k]
    group
  rw [← hk, mul_smul]
  exact mem_iSup_mk_smul_iff.mp
    (hMm.twistedDifferential_matrix_mem_boxGradedPart hC
      (sumElim_zero_mem_boxGradedPart hφ) |> mem_boxGradedPart_iff.mp <| Sum.inr (Sum.inr z))

/-! ### Maps and homotopies induced by homogeneous morphisms of type `A` modules -/

section ModuleHom

variable {M' : Type*} [AddCommGroup M'] [Module R M'] {Mg' : S → Submodule R M'}
  {Mm' : UngradedAInfinityRightModule d M'}

/-- **Maps induced by homogeneous morphisms of graded type `A` modules.** Let the structure map of
`N` have central degree `l`, and let the morphism `f` of graded `A∞` modules be homogeneous of
central degree `c`. Then the induced map `T_f (m ⊗ x) = ∑_k (f_{k+1} ⊗ 1) (m ⊗ δ^k (x))` from
`M ⊠ N` to `M' ⊠ N` maps row vectors of degree `u` to row vectors of degree `c • u`; homomorphisms
of degree `1` induce graded maps. Only the components of `f` enter `T_f`, so no grading of the
operations of `M` and `M'` is needed, and no boundedness, since an infinite sum is `0` by the
convention of `TauCeti.UngradedAInfinityRightModule.twistedDifferential`. -/
theorem typeABoxMapOfHom_mem_boxGradedPart {l c : Subgroup.center G}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} (hf : f.IsHomogeneous Ag Mg Mg' l c)
    {N : TypeDStructure d ι X} {gr : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) :
    N.typeABoxMapOfHom f φ ∈ boxGradedPart Mg' gr (c • u) := by
  rw [mem_boxGradedPart_iff]
  intro z
  rw [typeABoxMapOfHom_apply, typeABoxDifferential_def,
    UngradedAInfinityRightModule.twistedDifferential_def]
  refine finsum_induction (fun P : (X → M × M') →ₗ[R] X → M × M' ↦
      (P (fun x ↦ (φ x, 0)) z).2 ∈ ⨆ s : {s : S // BalancedProduct.mk G s (gr z) = c • u}, Mg' s)
    ?_ (fun P P' hP hP' ↦ ?_) fun n ↦ ?_
  · simp
  · simpa using add_mem hP hP'
  -- Only the component of `f` survives on row vectors with values in `M`.
  rw [UngradedAInfinityRightModule.matrix_act,
    UngradedAInfinityRightModuleHom.snd_matrixAct_cone_apply_inl]
  exact UngradedAInfinityRightModule.sum_ite_mem_boxGradedPart
    (fun g a s m ha hm ↦ hf.map_mem ha hm) (fun _ ↦ hN) hφ z

/-- **Homotopies induced by homogeneous homotopies of graded type `A` modules.** Over a ring of
characteristic two, let the structure map of `N` have central degree `l`, and let `H` be a
homogeneous homotopy between two morphisms of graded `A∞` modules homogeneous of central degree
`c`. Then the induced homotopy `T_H (m ⊗ x) = ∑_k (h_{k+1} ⊗ 1) (m ⊗ δ^k (x))` maps row vectors of
degree `u` to row vectors of degree `(l⁻¹ * c) • u`, one `l` below the degree of the maps it
relates. This is the degree that the homotopy equation
`T_f + T_{f'} = ∂' ∘ T_H + T_H ∘ ∂` requires
(`TauCeti.TypeDStructure.typeABoxMapOfHom_add_typeABoxMapOfHom_of_isBounded`). -/
theorem typeABoxHomotopy_mem_boxGradedPart [CharP R 2] {l c : Subgroup.center G}
    {f f' : UngradedAInfinityRightModuleHom Mm Mm'}
    {H : UngradedAInfinityRightModuleHom.Homotopy f f'} (hH : H.IsHomogeneous Ag Mg Mg' l c)
    {N : TypeDStructure d ι X} {gr : X → T} (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l)
    {u : BalancedProduct G S T} {φ : X → M} (hφ : φ ∈ boxGradedPart Mg gr u) :
    N.typeABoxHomotopy H φ ∈ boxGradedPart Mg' gr ((l⁻¹ * c) • u) := by
  -- `T_H` is the second component of the map induced by `(id, h)`, into `M × M'` graded through
  -- its second factor.
  have hT := typeABoxMapOfHom_mem_boxGradedPart
    (Mg' := fun s ↦ (Mg' s).comap (LinearMap.snd R M M')) (f := H.toConeHom) (l := l)
    (c := l⁻¹ * c) (fun n g a s m ha hm ↦ ?_) hN hφ
  · rw [mem_boxGradedPart_iff] at hT ⊢
    intro z
    have h := Submodule.mem_map_of_mem (f := LinearMap.snd R M M') (hT z)
    rw [Submodule.map_iSup] at h
    rw [typeABoxHomotopy_apply]
    exact iSup_mono (fun s ↦ Submodule.map_comap_le _ _) h
  · rw [Submodule.mem_comap, UngradedAInfinityRightModuleHom.Homotopy.toConeHom_map_apply,
      LinearMap.snd_apply]
    convert hH.map_mem ha hm using 2
    have hcl : (c : G)⁻¹ * l = l * (c : G)⁻¹ := Subgroup.mem_center_iff.mp l.property _
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv, hcl, pow_succ]
    simp only [mul_smul]

end ModuleHom

end TypeDStructure

/-! ### The box tensor product with a type `DD` structure -/

section LTensor

variable {B : Type*} [Ring B] [Algebra R B] {GB : Type*} {Bg : GB → Submodule R B} {W : Type*}

/-- The part of degree `w` of the grading of `B ⊗ M` induced by a map `ρ : S → G_B → W` into a
`G × G_B`-set: the span of the pure tensors `b ⊗ m` with `b ∈ Bg h`, `m ∈ Mg s` and
`ρ s h = w`. -/
def lTensorGradedPart (Bg : GB → Submodule R B) (Mg : S → Submodule R M) (ρ : S → GB → W)
    (w : W) : Submodule R (B ⊗[R] M) :=
  ⨆ p : {p : S × GB // ρ p.1 p.2 = w},
    Submodule.map₂ (TensorProduct.mk R B M) (Bg p.val.2) (Mg p.val.1)

/-- A pure tensor `b ⊗ m` with `b ∈ Bg h` and `m ∈ Mg s` has degree `ρ s h`. -/
theorem tmul_mem_lTensorGradedPart {ρ : S → GB → W} {s : S} {h : GB} {b : B} {m : M}
    (hb : b ∈ Bg h) (hm : m ∈ Mg s) : b ⊗ₜ[R] m ∈ lTensorGradedPart Bg Mg ρ (ρ s h) :=
  Submodule.mem_iSup_of_mem ⟨(s, h), rfl⟩ (Submodule.apply_mem_map₂ _ hb hm)

/-- A submodule contains the part of degree `w` exactly when it contains the pure tensors spanning
it. -/
theorem lTensorGradedPart_le_iff {ρ : S → GB → W} {w : W} {p : Submodule R (B ⊗[R] M)} :
    lTensorGradedPart Bg Mg ρ w ≤ p ↔
      ∀ s h, ρ s h = w → ∀ b ∈ Bg h, ∀ m ∈ Mg s, b ⊗ₜ[R] m ∈ p := by
  simp only [lTensorGradedPart, iSup_le_iff, Submodule.map₂_le, TensorProduct.mk_apply,
    Subtype.forall, Prod.forall]

/-- **Coordinates of homogeneous elements of `B ⊗ M`.** Let `M` have a basis `(e_x)` and be graded
by the spans of the basis vectors of each degree, `e_x` having degree `gr_M x`. Then the
coordinate at `e_x`, in the basis `1 ⊗ e_x` of `B ⊗ M` over `B`, of an element of degree `w` lies
in the sum of the parts `Bg h` with `ρ (gr_M x) h = w`. -/
theorem basis_repr_mem_of_mem_lTensorGradedPart {X : Type*} {bM : Module.Basis X R M}
    {grM : X → S} {ρ : S → GB → W} {w : W} {y : B ⊗[R] M}
    (hy : y ∈ lTensorGradedPart Bg (fun s ↦ Submodule.span R (bM '' (grM ⁻¹' {s}))) ρ w)
    (x : X) :
    (Algebra.TensorProduct.basis B bM).repr y x ∈ ⨆ h : {h : GB // ρ (grM x) h = w}, Bg h := by
  refine Submodule.mem_comap.mp ((lTensorGradedPart_le_iff (p := Submodule.comap
    (((Algebra.TensorProduct.basis B bM).coord x).restrictScalars R) _)).2
    (fun s h hsh b hb m hm ↦ ?_) hy)
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, Module.Basis.coord_apply,
    Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
    smul_eq_mul]
  by_cases hs : grM x = s
  · subst hs
    refine Submodule.mem_iSup_of_mem ⟨h, hsh⟩ ?_
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hb
  · -- The coordinates of `m` vanish away from the basis vectors of degree `s`.
    rw [Finsupp.notMem_support_iff.mp fun hmem ↦ hs ((bM.mem_span_image.mp hm) hmem), map_zero,
      mul_zero]
    exact zero_mem _

variable [Group GB] [MulAction (G × GB) W]

/-- In a multiplicatively graded algebra, `b₀ * b₁ ⋯ bₙ` has degree `h * k₁ ⋯ kₙ` for `b₀` of
degree `h` and `bᵢ` of degree `kᵢ`. -/
private theorem mul_prod_ofFn_mem
    (hBg : ∀ {g h : GB} {b b' : B}, b ∈ Bg g → b' ∈ Bg h → b * b' ∈ Bg (g * h)) {n : ℕ}
    {k : Fin n → GB} {b : Fin n → B} (hb : ∀ i, b i ∈ Bg (k i)) {h : GB} {b₀ : B}
    (hb₀ : b₀ ∈ Bg h) : b₀ * (List.ofFn b).prod ∈ Bg (h * (List.ofFn k).prod) := by
  induction n generalizing h b₀ with
  | zero => simpa using hb₀
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    exact ih (fun i ↦ hb i.succ) (hBg hb₀ (hb 0))

/-- If `ρ` is equivariant and `ρ (l_A • s) (h * l_B) = ρ s h`, the powers of `(l_A, l_B⁻¹)` fix
the values of `ρ`. -/
private theorem smul_eq_of_mem_zpowers {lA : G} {lB : GB} {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) {z : G × GB}
    (hz : z ∈ Subgroup.zpowers ((lA, lB⁻¹) : G × GB)) (s : S) (h : GB) : z • ρ s h = ρ s h := by
  have h₁ : ((lA, lB⁻¹) : G × GB) ∈ MulAction.stabilizer (G × GB) (ρ s h) := by
    rw [MulAction.mem_stabilizer_iff, ← hρ, inv_inv, hρl]
  exact (Subgroup.zpowers_le.mpr h₁) hz

/-- The product of the degrees `(l_A ^ mᵢ gᵢ, l_B ^ (-mᵢ) kᵢ)` is the product of the `(gᵢ, kᵢ)`
times a power of the central element `(l_A, l_B⁻¹)`. -/
private theorem exists_mem_zpowers_prod_eq {lA : G} {lB : GB} (hlA : lA ∈ Subgroup.center G)
    (hlB : lB ∈ Subgroup.center GB) {n : ℕ} (g : Fin n → G × GB) (m : Fin n → ℤ) :
    ∃ z ∈ Subgroup.zpowers ((lA, lB⁻¹) : G × GB),
      ((List.ofFn fun i ↦ lA ^ m i * (g i).1).prod,
        (List.ofFn fun i ↦ lB ^ (-m i) * (g i).2).prod) = z * (List.ofFn g).prod := by
  have hc : ((lA, lB⁻¹) : G × GB) ∈ Subgroup.center (G × GB) := by
    rw [Subgroup.center_prod]
    exact ⟨hlA, (Subgroup.center GB).inv_mem hlB⟩
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz, hprod⟩ := ih (fun i ↦ g i.succ) (fun i ↦ m i.succ)
    have hzc := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hc) hz) (g 0)
    refine ⟨(lA, lB⁻¹) ^ m 0 * z, mul_mem (Subgroup.zpow_mem_zpowers _ _) hz, ?_⟩
    simp only [List.ofFn_succ, List.prod_cons]
    calc (_, _) = ((lA, lB⁻¹) ^ m 0 * g 0) *
          ((List.ofFn fun i : Fin n ↦ lA ^ m i.succ * (g i.succ).1).prod,
            (List.ofFn fun i : Fin n ↦ lB ^ (-m i.succ) * (g i.succ).2).prod) := by
          ext <;> simp [mul_assoc, inv_zpow']
      _ = _ := by rw [hprod, mul_assoc, ← mul_assoc (g 0), hzc, mul_assoc, mul_assoc]

/-- **The `A∞` module `B ⊗ M` over `A ⊗ B` is graded.** Let `M` be graded by `Mg` over a `G`-set
`S`, with differentials of central degree `l_A`, and let `B` be graded multiplicatively by `Bg`,
with differential of central degree `l_B`. Let `ρ : S → G_B → W` map into a `G × G_B`-set,
equivariantly, `ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h`, and with `ρ (l_A • s) (h * l_B) = ρ s h`.
Then `B ⊗ M` (`TauCeti.UngradedAInfinityRightModule.lTensor`) is graded by the parts
`TauCeti.lTensorGradedPart Bg Mg ρ`, the pure tensor `b ⊗ m` having degree `ρ s h` for `b` of
degree `h` and `m` of degree `s`, over the grading of `A ⊗ B` in which `(l_A, 1)` and `(1, l_B)`
are identified (`TauCeti.tensorGradedPart`), with differentials of degree `(l_A, 1)`. -/
theorem UngradedAInfinityRightModule.IsGraded.lTensor [CharP R 2]
    {Mm : UngradedAInfinityRightModule d M} {lA : G} (hMm : Mm.IsGraded Ag Mg lA)
    {dB : B →ₗ[R] B} (hB : IsUngradedDGAlgebra dB)
    (hBg : ∀ {g h : GB} {b b' : B}, b ∈ Bg g → b' ∈ Bg h → b * b' ∈ Bg (g * h)) {lB : GB}
    (hdB : ∀ {h : GB} {b : B}, b ∈ Bg h → dB b ∈ Bg (lB * h)) (hlA : lA ∈ Subgroup.center G)
    (hlB : lB ∈ Subgroup.center GB) {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) :
    (Mm.lTensor hB).IsGraded (tensorGradedPart Ag Bg lA lB) (lTensorGradedPart Bg Mg ρ)
      ((lA, 1) : G × GB) := by
  intro n g a w x ha hx
  -- It suffices to treat a pure tensor `b₀ ⊗ m₀` spanning the part of degree `w`.
  refine Submodule.mem_comap.mp ((lTensorGradedPart_le_iff
    (p := Submodule.comap ((Mm.lTensor hB).act n a) _)).2 (fun s h hsh b₀ hb₀ m₀ hm₀ ↦ ?_) hx)
  subst hsh
  rw [Submodule.mem_comap]
  -- The parts of `A ⊗ B` are spanned by pure tensors of homogeneous elements; by multilinearity it
  -- suffices to treat inputs which are such pure tensors.
  let D (i : Fin n) : Set (A ⊗[R] B) := {y | ∃ (m : ℤ) (a' : A) (b' : B),
    a' ∈ Ag (lA ^ m * (g i).1) ∧ b' ∈ Bg (lB ^ (-m) * (g i).2) ∧ a' ⊗ₜ[R] b' = y}
  have hspan (i : Fin n) : a i ∈ Submodule.span R (D i) :=
    (tensorGradedPart_le_iff (p := Submodule.span R (D i))).2
      (fun m a' ha' b' hb' ↦ Submodule.subset_span ⟨m, a', b', ha', hb', rfl⟩) (ha i)
  refine Submodule.span_le.mpr ?_ (((LinearMap.applyₗ (b₀ ⊗ₜ[R] m₀)).compMultilinearMap
    ((Mm.lTensor hB).act n)).map_mem_span_image_pi D hspan)
  rintro _ ⟨y, hy, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies, D, Set.mem_ofPred_eq] at hy
  choose e a' b' ha' hb' hy using hy
  obtain rfl : y = fun i ↦ a' i ⊗ₜ[R] b' i := funext fun i ↦ (hy i).symm
  rw [SetLike.mem_coe, LinearMap.compMultilinearMap_apply, LinearMap.applyₗ_apply_apply,
    lTensor_act_tmul_tmul]
  refine add_mem ?_ ?_
  · -- The degrees of the factors multiply to the allowed degree up to a power of
    -- `(l_A, l_B⁻¹)`, which fixes the values of `ρ`.
    obtain ⟨z, hz, hprod⟩ := exists_mem_zpowers_prod_eq hlA hlB g e
    have hzc := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr (by
      rw [Subgroup.center_prod]; exact ⟨hlA, (Subgroup.center GB).inv_mem hlB⟩)) (inv_mem hz))
    convert tmul_mem_lTensorGradedPart (ρ := ρ) (mul_prod_ofFn_mem hBg hb' hb₀)
      (hMm.act_mem ha' hm₀) using 2
    set Pa := (List.ofFn fun i ↦ lA ^ e i * (g i).1).prod
    set Pb := (List.ofFn fun i ↦ lB ^ (-e i) * (g i).2).prod
    have key : ((Pa⁻¹ * lA ^ ((n : ℤ) - 1), Pb⁻¹) : G × GB) =
        (List.ofFn g).prod⁻¹ * ((lA, 1) : G × GB) ^ ((n : ℤ) - 1) * z⁻¹ := by
      calc _ = ((Pa, Pb) : G × GB)⁻¹ * ((lA, 1) : G × GB) ^ ((n : ℤ) - 1) := by
            ext <;> simp [Prod.pow_mk]
        _ = _ := by rw [hprod, mul_inv_rev, mul_assoc, mul_assoc, hzc]
    rw [smul_smul, smul_smul, ← inv_inv Pb, hρ, key, mul_smul _ z⁻¹,
      smul_eq_of_mem_zpowers hρ hρl (inv_mem hz)]
  · split_ifs with hn
    · subst hn
      -- `m₁(b₀ ⊗ m₀)` also has the term `d_B b₀ ⊗ m₀`, of degree `ρ s (l_B h)`.
      convert tmul_mem_lTensorGradedPart (ρ := ρ) (hdB hb₀) hm₀ using 2
      have h₁ : ρ s (lB * h) = ((lA⁻¹, 1) : G × GB) • ρ s h := by
        rw [← Subgroup.mem_center_iff.mp hlB h, ← hρ, inv_one, mul_one, ← hρl (lA⁻¹ • s) h,
          smul_inv_smul]
      rw [h₁]
      simp
    · exact zero_mem _

end LTensor

namespace TypeDStructure

section LTensorBasis

variable {B : Type*} [Ring B] [Algebra R B] {GB : Type*} [Group GB] {Bg : GB → Submodule R B}
  {W : Type*} [MulAction (G × GB) W] [CharP R 2] {dB : B →ₗ[R] B} {K K' : Type*}
  [DecidableEq K] {ιA : K → A} {ιB : K' → B} {Y : Type*} [Fintype Y] [DecidableEq Y]
  {N : TypeDDStructure d dB ιA ιB Y} {X : Type*} [Fintype X] [DecidableEq X] {σ : X → K}
  {bM : Module.Basis X R M} {Mm : UngradedAInfinityRightModule d M}
  (hB : IsUngradedDGAlgebra dB) (hMu : Mm.IsStrictlyUnital ιA)
  (hbd : N.IsBounded ∨ ∃ K, ∀ n, K ≤ n → Mm.act n = 0) (hιA : ∀ s, d (ιA s) = 0)
  (hidemB : ∀ t, IsIdempotentElem (ιB t)) (hιB : ∀ t, dB (ιB t) = 0)
  (hbM : ∀ x s, Mm.act 1 (fun _ => ιA s) (bM x) = if σ x = s then bM x else 0)

/-- **The box tensor product `M ⊠ N` of a graded type `A` module with a graded type `DD` structure
is a graded type `D` structure.** Let `M` have a basis `(e_x)` adapted to the idempotents, with
`e_x` of degree `gr_M x` in a `G`-set `S`, and let `M` be graded by the spans of these basis
vectors, with differentials of central degree `l_A`. Let `B` be graded multiplicatively by `Bg`,
with differential of central degree `l_B` and idempotents of degree `1`, and let the structure map
of the type `DD` structure `N` over `A` and `B` have degree `(l_A, 1)` for a grading `gr_N` of its
generators by a `G × G_B`-set `T`, over the grading of `A ⊗ B` identifying `(l_A, 1)` with
`(1, l_B)`. Let `ρ : S → G_B → W` be as in
`TauCeti.UngradedAInfinityRightModule.IsGraded.lTensor`, and equivariant for a left `G_B`-action on
`W`, `ρ s (k * h) = k • ρ s h`. Let `π : W → T → V` into a `G_B`-set be balanced,
`π (k • w) t = π w (k⁻¹ • t)`, and `G_B`-equivariant in `W`, `π (k • w) t = k • π w t`. Then the
structure map of `M ⊠ N` (`TauCeti.TypeDStructure.typeABoxTypeD`) has degree `l_B` for the grading
`e_x ⊗ y ↦ π (ρ (gr_M x) 1) (gr_N y)` of its generators. -/
theorem typeABoxTypeD_coeff_mem_homogeneousMatrices {grM : X → S} {lA : G}
    (hMm : Mm.IsGraded Ag (fun s ↦ Submodule.span R (bM '' (grM ⁻¹' {s}))) lA)
    (hBg : ∀ {g h : GB} {b b' : B}, b ∈ Bg g → b' ∈ Bg h → b * b' ∈ Bg (g * h)) {lB : GB}
    (hdB : ∀ {h : GB} {b : B}, b ∈ Bg h → dB b ∈ Bg (lB * h)) (hlA : lA ∈ Subgroup.center G)
    (hlB : lB ∈ Subgroup.center GB) (hιBg : ∀ t, ιB t ∈ Bg 1) {ρ : S → GB → W}
    (hρ : ∀ (g : G) (k : GB) s h, ρ (g • s) (h * k⁻¹) = (g, k) • ρ s h)
    (hρl : ∀ s h, ρ (lA • s) (h * lB) = ρ s h) [MulAction GB W]
    (hρB : ∀ (k : GB) s h, ρ s (k * h) = k • ρ s h) {T : Type*} [MulAction (G × GB) T]
    {grN : Y → T}
    (hN : N.coeff ∈ homogeneousMatrices (tensorGradedPart Ag Bg lA lB) grN grN
      ((lA, 1) : G × GB))
    {V : Type*} [MulAction GB V] {π : W → T → V}
    (hπ : ∀ (k : G × GB) w t, π (k • w) t = π w (k⁻¹ • t))
    (hπB : ∀ (k : GB) w t, π (k • w) t = k • π w t) :
    (N.typeABoxTypeD hB hMu hbd hιA hidemB hιB hbM).coeff ∈ homogeneousMatrices Bg
      (fun p ↦ π (ρ (grM p.val.1) 1) (grN p.val.2))
      (fun p ↦ π (ρ (grM p.val.1) 1) (grN p.val.2)) lB := by
  set Mg : S → Submodule R M := fun s ↦ Submodule.span R (bM '' (grM ⁻¹' {s}))
  have hcen : ((lA, 1) : G × GB) ∈ Subgroup.center (G × GB) := by
    rw [Subgroup.center_prod]
    exact ⟨hlA, one_mem _⟩
  refine mem_homogeneousMatrices_iff.mpr fun p q ↦ ?_
  rw [typeABoxTypeD_coeff]
  -- The generator `ιB t ⊗ e_x ⊗ y` has degree `⟦ρ (gr_M x) 1, gr_N y⟧`.
  have hφ : Pi.single p.val.2 (ιB (N.idem p.val.2).2 ⊗ₜ[R] bM p.val.1) ∈
      boxGradedPart (lTensorGradedPart Bg Mg ρ) grN
        (BalancedProduct.mk (G × GB) (ρ (grM p.val.1) 1) (grN p.val.2)) := by
    refine mem_boxGradedPart_iff.2 fun y ↦ ?_
    by_cases hy : y = p.val.2
    · subst hy
      rw [Pi.single_eq_same]
      exact Submodule.mem_iSup_of_mem ⟨ρ (grM p.val.1) 1, rfl⟩
        (tmul_mem_lTensorGradedPart (hιBg _) (Submodule.subset_span ⟨p.val.1, rfl, rfl⟩))
    · rw [Pi.single_eq_of_ne hy]
      exact zero_mem _
  have hD := typeABoxDifferential_mem_boxGradedPart (l := ⟨_, hcen⟩)
    (hMm.lTensor (Bg := Bg) hB hBg hdB hlA hlB hρ hρl) hN hφ
  rw [mem_boxGradedPart_iff] at hD
  replace hD := hD q.val.2
  -- The coordinate at `e_x'` of an element of degree `w` is a sum of elements of the degrees `h`
  -- with `ρ (gr_M x') h = w` (`TauCeti.basis_repr_mem_of_mem_lTensorGradedPart`).
  refine Submodule.iSup_induction _ (motive := fun y ↦
    (Algebra.TensorProduct.basis B bM).repr y q.val.1 ∈ _) hD ?_ (by simp)
    fun x y hx hy ↦ by simpa using add_mem hx hy
  rintro ⟨w, hw⟩ y hy
  refine (iSup_le fun hh ↦ ?_ : (⨆ hh : {h : GB // ρ (grM q.val.1) h = w}, Bg hh.val) ≤ _)
    (basis_repr_mem_of_mem_lTensorGradedPart hy q.val.1)
  obtain ⟨h, hsh⟩ := hh
  refine le_iSup_of_le ⟨h, ?_⟩ le_rfl
  -- `π` turns the balanced product into the grading of the generators.
  rw [BalancedProduct.center_smul_mk, BalancedProduct.mk_eq_mk_iff] at hw
  obtain ⟨k, hk, hkt⟩ := hw
  have hl : ((lA, 1) : G × GB) = ((lA, lB⁻¹) : G × GB) * ((1 : G), lB) := by
    ext <;> simp
  calc h • π (ρ (grM q.val.1) 1) (grN q.val.2)
      = π (ρ (grM q.val.1) h) (grN q.val.2) := by
        rw [← hπB, ← hρB, mul_one]
    _ = π (ρ (grM p.val.1) 1) (((lA, 1) : G × GB) • grN p.val.2) := by
        rw [hsh, ← hk, ← hkt, hπ, inv_smul_smul]
    _ = lB • π (ρ (grM p.val.1) 1) (grN p.val.2) := by
        rw [← inv_inv ((lA, 1) : G × GB), ← hπ, ← hπB, hl, mul_inv_rev, mul_smul,
          smul_eq_of_mem_zpowers hρ hρl (inv_mem (Subgroup.mem_zpowers _)), Prod.inv_mk, inv_one,
          ← hρ, one_smul, one_mul, inv_inv, ← hρB, mul_one]

end LTensorBasis

end TypeDStructure

end TauCeti
