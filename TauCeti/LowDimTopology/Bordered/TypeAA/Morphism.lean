/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Pi.Sum

/-!
# Functoriality of the type `AA` box tensor product in the type `D` structure

Let `M` be a type `AA` bimodule `_B M_A` (`TauCeti.UngradedAInfinityBimodule`) and `N`, `N'` type
`D` structures over `A` with generators `X` and `X'`. The box tensor products `M ⊠ N` and
`M ⊠ N'` are `A∞` modules over `Bᵐᵒᵖ` on the row vectors `X → M` and `X' → M`
(`TauCeti.TypeDStructure.typeAABoxModule`). This file shows that a homomorphism `F` from `N` to
`N'` of type `D` structures, a matrix of coefficients with `∂F = 0`, induces a morphism of `A∞`
modules `id_M ⊠ F` from `M ⊠ N` to `M ⊠ N'` (`TauCeti.TypeDStructure.typeAABoxHom`), as a
homomorphism of type `D` structures must for the box tensor product to be a functor in its type
`D` factor, that homotopic homomorphisms induce homotopic morphisms
(`TauCeti.TypeDStructure.typeAABoxHomotopy`), and that composites of homomorphisms induce
composites of morphisms up to homotopy (`TauCeti.TypeDStructure.typeAABoxCompHomotopy`).

Its component `f_{i+1}` (`TauCeti.TypeDStructure.typeAABoxMapAct`) sums, over the paths
`x₀ → ⋯ → xₖ` in `X` and `y₀ → ⋯ → yₗ` in `X'`, the operations

`m_{i,1,k+l+1}(b₁, …, bᵢ, φ x₀, δ x₀ x₁, …, δ xₖ₋₁ xₖ, F xₖ y₀, δ' y₀ y₁, …, δ' yₗ₋₁ yₗ)`

of `M`. These are the off-diagonal components of the operations of `M ⊠ C`, where `C` is the
mapping cone of `F` (`TauCeti.TypeDStructure.cone`), the type `D` structure on `X ⊕ X'` with the
block upper-triangular coefficient matrix `fromBlocks δ F 0 δ'`. A path of `C` never returns from
`X'` to `X`, so on row vectors `Sum.elim a c` the operations of `M ⊠ C` are

`Sum.elim a c ↦ Sum.elim (m_{i+1}(b, a)) (f_{i+1}(b, a) + m'_{i+1}(b, c))`

(`TauCeti.TypeDStructure.typeAABoxAct_cone_sumElim`). Since `M ⊠ C` is an `A∞` module, its
off-diagonal components form a morphism of `A∞` modules
(`TauCeti.UngradedAInfinityRightModuleHom.ofCone`). With no left input, `f₁` is the map
`TauCeti.TypeDStructure.typeABoxMap` induced by `F` on the box tensor products of the underlying
right module of `M` (`TauCeti.TypeDStructure.typeAABoxMapAct_zero`).

The box tensor products need a boundedness hypothesis, which is asked of `N`, `N'` and the mapping
cone separately: each is bounded, or the operations of `M` vanish from some number of right inputs
on, for each number of left inputs. When the coefficients of `N` and `N'` strictly increase heights
on their generators, all three are bounded (`TauCeti.TypeDStructure.isBounded_of_lt` and
`TauCeti.TypeDStructure.isBounded_cone`).

**Homotopies.** For any matrix `H`, not necessarily a homomorphism, the matrix
`fromBlocks δ H 0 δ'` is no longer a Maurer–Cartan element: its curvature is
`fromBlocks 0 (∂H) 0 0`, with `∂H` the differential of morphisms of type `D` structures. The
relations of the operations it twists plus the insertions of this curvature sum to zero
(`TauCeti.UngradedAInfinityBimodule.twistedLeftAct_stasheff_add_sum_eq_zero`), and their
off-diagonal components say that the components `h` of `H` satisfy the relations of a morphism up
to the components of `∂H` (`TauCeti.TypeDStructure.typeAABoxMapAct_stasheff`). So, over a ring of
characteristic two, a homotopy `∂H = F + G` between homomorphisms induces a homotopy between
`id_M ⊠ F` and `id_M ⊠ G` (`TauCeti.TypeDStructure.typeAABoxHomotopy`). These statements need
heights on the generators of `N` and `N'` strictly increasing along their coefficients, or
operations of `M` vanishing from some number of right inputs on, for each number of left inputs.

**Composites.** For homomorphisms `F` from `N` to `N'` and `G` from `N'` to `N''`, the composite
`(id_M ⊠ G) ∘ (id_M ⊠ F)` and the morphism `id_M ⊠ (F G)` induced by the composite `F * G` are
homotopic (`TauCeti.TypeDStructure.typeAABoxCompHomotopy`), as for type `A` modules
(`TauCeti.TypeDStructure.typeABoxCompHomotopy`). The homotopy sums the operations
`m_{i,1,…}(b, φ x₀, δ…, F, δ'…, G, δ''…)` along the paths stepping through `F` and then through `G`
(`TauCeti.TypeDStructure.typeAABoxCompHomotopyAct`). These are the `X''`-components of the
components of the map induced by the morphism `fromCols F 0` from `N` into the mapping cone of `G`,
whose differential is `fromCols 0 (F G)`. So the `X''`-components of the relations
`TauCeti.TypeDStructure.typeAABoxMapAct_stasheff` for `fromCols F 0` are the relations of a
homotopy between the two morphisms (`TauCeti.TypeDStructure.typeAABoxCompHomotopyAct_stasheff`).

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxMapAct`: the components of the map `id_M ⊠ F`, for any matrix
  `F` of coefficients.
* `TauCeti.TypeDStructure.typeAABoxHom`: for a homomorphism `F`, the morphism of `A∞` modules
  `id_M ⊠ F` from `M ⊠ N` to `M ⊠ N'`.
* `TauCeti.TypeDStructure.typeAABoxHomotopy`: for homomorphisms `F` and `G` and a matrix `H` with
  `∂H = F + G`, the homotopy between `id_M ⊠ F` and `id_M ⊠ G`.
* `TauCeti.TypeDStructure.typeAABoxCompHomotopyAct`: the components of the homotopy between a
  composite of induced morphisms and the morphism induced by the composite, for any matrices.
* `TauCeti.TypeDStructure.typeAABoxCompHomotopy`: for homomorphisms `F` and `G`, the homotopy
  between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and `id_M ⊠ (F G)`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxMapAct_zero`: with no left input, the component is the map
  induced by `F` on the type `A` box tensor products of the underlying right module.
* `TauCeti.TypeDStructure.typeAABoxAct_cone_sumElim`: the operations of the box tensor product with
  the mapping cone of `F` are block triangular.
* `TauCeti.TypeDStructure.typeAABoxHom_map`: the components of `id_M ⊠ F` over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxHom`: for a strictly unital bimodule,
  `id_M ⊠ F` is strictly unital.
* `TauCeti.TypeDStructure.typeAABoxMapAct_add`: the components are additive in the matrix.
* `TauCeti.TypeDStructure.typeAABoxMapAct_stasheff`: the components of any matrix `H` satisfy the
  relations of a morphism up to the components of `∂H`.
* `TauCeti.TypeDStructure.typeAABoxHomotopy_map`: the components of the induced homotopy.
* `TauCeti.TypeDStructure.typeAABoxCompHomotopyAct_stasheff`: the components of the composite
  homotopy satisfy the relations of a homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and
  `id_M ⊠ (F G)`.
* `TauCeti.TypeDStructure.typeAABoxCompHomotopy_map`: the components of the composite homotopy.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, and the maps induced by morphisms of type `D` structures
  and their composites).
-/

public section

open Finset MulOpposite

namespace TauCeti

namespace TypeDStructure

variable {R A B M : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup M] [Module R M] {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S : Type*} {ι : S → A}
  {X X' : Type*} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']

/-! ### The components of the induced map -/

/-- The components of the map **`id_M ⊠ F`** from the box tensor product `M ⊠ N` of a type `AA`
bimodule `M` with a type `D` structure `N` to `M ⊠ N'`, for a matrix `F` of coefficients from the
generators of `N` to those of `N'`: the operation `m_{i+1}(b, ·)` of the matrix bimodule of `M`
twisted by the block upper-triangular matrix `fromBlocks δ F 0 δ'`, from the row vectors supported
on `X` to the components on `X'`. With `i` left inputs it sums the operations
`m_{i,1,k+l+1}(b, φ x₀, δ…, F xₖ y₀, δ'…)` over the paths through `F`. As for
`TauCeti.TypeDStructure.typeAABoxAct`, this is `0` by convention when the sums are not finite. -/
noncomputable def typeAABoxMapAct (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X')
    (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X' → M) :=
  (LinearMap.llcomp R (X → M) (X ⊕ X' → M) (X' → M) (LinearMap.funLeft R M Sum.inr) ∘ₗ
    LinearMap.lcomp R (X ⊕ X' → M)
      ((LinearEquiv.sumArrowLequivProdArrow X X' R M).symm.toLinearMap ∘ₗ
        LinearMap.inl R (X → M) (X' → M))).compMultilinearMap
    ((Mm.matrix (X ⊕ X')).twistedLeftAct (Matrix.fromBlocks N.coeff F 0 N'.coeff) i)

/-- The `z`-component of `f_{i+1}(b, φ)` is the `inr z`-component of the operation of the matrix
bimodule of `M` twisted by `fromBlocks δ F 0 δ'` on the row vector `Sum.elim φ 0`. -/
theorem typeAABoxMapAct_apply (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X')
    (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (i : ℕ) (b : Fin i → B)
    (φ : X → M) (z : X') :
    typeAABoxMapAct N N' Mm F i b φ z =
      (Mm.matrix (X ⊕ X')).twistedLeftAct (Matrix.fromBlocks N.coeff F 0 N'.coeff) i b
        (Sum.elim φ 0) (Sum.inr z) := by
  simp [typeAABoxMapAct, LinearMap.funLeft_apply]

/-- **Forgetting the left action.** With no left input, the component `f₁` of `id_M ⊠ F` is the map
`TauCeti.TypeDStructure.typeABoxMap` induced by `F` on the box tensor products of the underlying
right module of `M`. No boundedness is needed: the two sides are the same sum, finite or not. -/
@[simp]
theorem typeAABoxMapAct_zero (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X')
    (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (b : Fin 0 → B) :
    typeAABoxMapAct N N' Mm F 0 b = typeABoxMap N N' Mm.toRightModule F := by
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [typeAABoxMapAct_apply, typeABoxMap_apply, UngradedAInfinityBimodule.twistedLeftAct_zero,
    UngradedAInfinityBimodule.toRightModule_matrix]

/-! ### The box tensor product with a mapping cone -/

section Cone

variable {N : TypeDStructure dA ι X} {N' : TypeDStructure dA ι X'}
  {Mm : UngradedAInfinityBimodule dB dA M} {F : Matrix X X' A} {hF : F ∈ morphisms N N'}
  {hF' : morphismDifferential N N' F = 0}

/-- Under either boundedness hypothesis on the mapping cone of `F`, the operations of the matrix
bimodule of `X ⊕ X'` along `fromBlocks δ F 0 δ'` vanish from some number of right inputs on. -/
private theorem exists_matrix_act_fromBlocks_eq_zero
    (hC : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (i : ℕ) :
    ∃ K, ∀ n, K ≤ n → ∀ b : Fin i → B,
      ((Mm.matrix (X ⊕ X')).act i n b fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 := by
  obtain ⟨K, hK⟩ := (cone N N' F hF hF').exists_matrixAct_eq_zero Mm hC i
  refine ⟨K, fun n hn b => ?_⟩
  rw [← cone_coeff (hF := hF) (hF' := hF')]
  exact hK n hn b _ fun _ => Or.inl rfl

/-- Under a bound on the operations of the matrix bimodule of `X ⊕ X'` along
`fromBlocks δ F 0 δ'`, the operations of the matrix bimodules of `X` along `δ` and of `X'` along
`δ'` vanish from the same number of right inputs on. -/
private theorem matrix_act_coeff_eq_zero {K i : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B,
      ((Mm.matrix (X ⊕ X')).act i n b fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0) :
    (∀ n, K ≤ n → ∀ b : Fin i → B, ((Mm.matrix X).act i n b fun _ => N.coeff) = 0) ∧
      ∀ n, K ≤ n → ∀ b : Fin i → B, ((Mm.matrix X').act i n b fun _ => N'.coeff) = 0 := by
  simp only [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq]
    at hK ⊢
  exact ⟨fun n hn b =>
    (ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero _ (hK n hn b)).1,
    fun n hn b => (ungradedMatrixAct_eq_zero_and_eq_zero_of_fromBlocks_eq_zero _ (hK n hn b)).2⟩

/-- **The operations twisted by a block upper-triangular matrix are block triangular.** For any
matrix `G` from the generators of `N` to those of `N'`, if the operations with `i` left inputs of
the matrix bimodule of `X ⊕ X'` along `fromBlocks δ G 0 δ'` vanish from `K` right inputs on, the
twisted operation `m_{i+1}(b, ·)` sends the row vector `Sum.elim a c` to
`Sum.elim (m_{i+1}(b, a)) (g_{i+1}(b, a) + m'_{i+1}(b, c))`, with `g_{i+1}` the component
`TauCeti.TypeDStructure.typeAABoxMapAct` of `G` and `m'_{i+1}` the operation of `M ⊠ N'`: a path
never returns from `X'` to `X`, and it steps from `X` to `X'` through an entry of `G`. -/
private theorem twistedLeftAct_fromBlocks_sumElim {G : Matrix X X' A} {i K : ℕ}
    (hK : ∀ n, K ≤ n → ∀ b : Fin i → B,
      ((Mm.matrix (X ⊕ X')).act i n b fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) = 0)
    (b : Fin i → B) (a : X → M) (c : X' → M) :
    (Mm.matrix (X ⊕ X')).twistedLeftAct (Matrix.fromBlocks N.coeff G 0 N'.coeff) i b
        (Sum.elim a c) =
      Sum.elim (N.typeAABoxAct Mm i b a)
        (typeAABoxMapAct N N' Mm G i b a + N'.typeAABoxAct Mm i b c) := by
  have hsum (ψ : X ⊕ X' → M) (w : X ⊕ X') :
      (Mm.matrix (X ⊕ X')).twistedLeftAct (Matrix.fromBlocks N.coeff G 0 N'.coeff) i b ψ w =
        ∑ n ∈ range K, ungradedMatrixAct (X ⊕ X') n (Mm.act i n b)
          (fun _ => Matrix.fromBlocks N.coeff G 0 N'.coeff) ψ w := by
    rw [UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ hK, Finset.sum_apply]
    simp only [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq]
  funext w
  rcases w with z | z
  · rw [hsum, Sum.elim_inl, typeAABoxAct_def,
      UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (matrix_act_coeff_eq_zero hK).1,
      Finset.sum_apply]
    refine sum_congr rfl fun n _ => ?_
    rw [ungradedMatrixAct_apply_inl _ _ (fun _ _ _ => by simp)]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Sum.elim_comp_inl,
      UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq]
  · have hac : Sum.elim a c = Sum.elim a (0 : X' → M) + Sum.elim (0 : X → M) c := by
      funext w
      cases w <;> simp
    rw [Sum.elim_inr, Pi.add_apply, typeAABoxMapAct_apply, hac, map_add, Pi.add_apply,
      typeAABoxAct_def,
      UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (matrix_act_coeff_eq_zero hK).2,
      Finset.sum_apply, hsum (Sum.elim 0 c)]
    refine congrArg _ (sum_congr rfl fun n _ => ?_)
    rw [ungradedMatrixAct_sumElim_zero_apply_inr _ _ (fun _ _ _ => by simp)]
    simp only [Matrix.toBlocks_fromBlocks₂₂, UngradedAInfinityBimodule.matrix_act,
      UngradedAInfinityBimodule.matrixAct_apply_eq]

/-- **The box tensor product with a mapping cone is block triangular.** Under either boundedness
hypothesis on the mapping cone `C` of a homomorphism `F` from `N` to `N'`, the operation
`m_{i+1}(b, ·)` of `M ⊠ C` sends the row vector `Sum.elim a c` to
`Sum.elim (m_{i+1}(b, a)) (f_{i+1}(b, a) + m'_{i+1}(b, c))`, with `f_{i+1}` the component of
`id_M ⊠ F` and `m'_{i+1}` the operation of `M ⊠ N'`: a path of `C` never returns from `X'` to `X`,
and it steps from `X` to `X'` through an entry of `F`. -/
theorem typeAABoxAct_cone_sumElim
    (hC : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (i : ℕ)
    (b : Fin i → B) (a : X → M) (c : X' → M) :
    (cone N N' F hF hF').typeAABoxAct Mm i b (Sum.elim a c) =
      Sum.elim (N.typeAABoxAct Mm i b a)
        (typeAABoxMapAct N N' Mm F i b a + N'.typeAABoxAct Mm i b c) := by
  obtain ⟨K, hK⟩ := exists_matrix_act_fromBlocks_eq_zero hC i
  rw [typeAABoxAct_def, cone_coeff]
  exact twistedLeftAct_fromBlocks_sumElim hK b a c

end Cone

/-! ### The morphism of `A∞` modules -/

section Hom

variable (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X')
  (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (hF : F ∈ morphisms N N')
  (hF' : morphismDifferential N N' F = 0)
  (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
  (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
  (hC : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)

/-- **A homomorphism of type `D` structures induces a morphism of type `AA` box tensor products.**
Let `M` be a type `AA` bimodule `_B M_A` and `F` a homomorphism from `N` to `N'` of type `D`
structures over `A`, and suppose that each of `N`, `N'` and the mapping cone of `F` is bounded, or
that the operations of `M` vanish from some number of right inputs on. Then the components
`TauCeti.TypeDStructure.typeAABoxMapAct` form a morphism `id_M ⊠ F` of `A∞` modules over `Bᵐᵒᵖ`
from `M ⊠ N` to `M ⊠ N'`, with `f_{n+1}(φ, c₁, …, cₙ) = f_{n+1}(unop cₙ, …, unop c₁, φ)`. -/
noncomputable def typeAABoxHom :
    UngradedAInfinityRightModuleHom (N.typeAABoxModule Mm h) (N'.typeAABoxModule Mm h') :=
  UngradedAInfinityRightModuleHom.ofCone ((cone N N' F hF hF').typeAABoxModule Mm hC)
    (LinearEquiv.sumArrowLequivProdArrow X X' R M)
    (fun n => ((typeAABoxMapAct N N' Mm F n).compLinearMap fun _ =>
      (opLinearEquiv R (M := B)).symm.toLinearMap).domDomCongr Fin.revPerm)
    (fun n c p => by
      obtain ⟨a, d, rfl⟩ : ∃ a d, p = Sum.elim a d := ⟨_, _, (Sum.elim_comp_inl_inr p).symm⟩
      rw [typeAABoxModule_act, typeAABoxModule_act, typeAABoxModule_act,
        typeAABoxAct_cone_sumElim hC,
        LinearEquiv.sumArrowLequivProdArrow_apply_sumElim,
        LinearEquiv.sumArrowLequivProdArrow_apply_sumElim]
      simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        Fin.revPerm_apply, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv_symm]
      exact Prod.ext rfl (add_comm _ _))

/-- The component `f_{n+1}(·, c₁, …, cₙ)` of `id_M ⊠ F` over `Bᵐᵒᵖ` is the component
`f_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in `B`. -/
@[simp]
theorem typeAABoxHom_map (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (typeAABoxHom N N' Mm F hF hF' h h' hC).map n c =
      typeAABoxMapAct N N' Mm F n fun l => unop (c (Fin.rev l)) := by
  rw [typeAABoxHom, UngradedAInfinityRightModuleHom.ofCone_map]
  simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    Fin.revPerm_apply, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv_symm]

/-- The component `f₁` of `id_M ⊠ F` is the map induced by `F` on the type `A` box tensor products
of the underlying right module of `M`. Over a ring of characteristic two, it is therefore a chain
map for the box tensor differentials
(`TauCeti.UngradedAInfinityRightModuleHom.map_zero_comp_act_zero`). -/
theorem typeAABoxHom_map_zero (c : Fin 0 → Bᵐᵒᵖ) :
    (typeAABoxHom N N' Mm F hF hF' h h' hC).map 0 c = typeABoxMap N N' Mm.toRightModule F := by
  rw [typeAABoxHom_map, typeAABoxMapAct_zero]

/-- **`id_M ⊠ F` is strictly unital** for the units `op (ιB s)` of `Bᵐᵒᵖ` when the bimodule is
strictly unital: its components with at least one left input vanish as soon as one of them is a
unit. With at least two left inputs this is `TauCeti.UngradedAInfinityBimodule.IsStrictlyUnital`
applied to every operation; with a single left input only the operations `m_{1,1,0}` without right
input survive, and they act on each component separately, so they send the row vectors supported on
`X` to row vectors vanishing on `X'`. -/
theorem isStrictlyUnital_typeAABoxHom {T : Type*} {ιB : T → B} (hMm : Mm.IsStrictlyUnital ιB ι) :
    (typeAABoxHom N N' Mm F hF hF' h h' hC).IsStrictlyUnital fun s => op (ιB s) := by
  refine UngradedAInfinityRightModuleHom.isStrictlyUnital_iff.2 fun n c l s hl => ?_
  have hb : unop (c (Fin.rev (Fin.rev l))) = ιB s := by rw [Fin.rev_rev, hl, unop_op]
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [typeAABoxHom_map, typeAABoxMapAct_apply, LinearMap.zero_apply, Pi.zero_apply]
  rcases le_or_gt 2 n with hn | -
  · rw [(hMm.matrix (X ⊕ X')).twistedLeftAct_eq_zero _ hn (l := Fin.rev l) hb,
      LinearMap.zero_apply, Pi.zero_apply]
  -- With one left input, every operation `m_{1,1,k}` with `k ≥ 1` vanishes on the unit, and
  -- `m_{1,1,0}` sees only the component of `Sum.elim φ 0` at `inr z`, which is `0`.
  obtain ⟨K, hK⟩ := exists_matrix_act_fromBlocks_eq_zero hC n
  rw [UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ hK, Finset.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  rw [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply]
  refine sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Fin.last_zero] at hx
      rw [hx, Sum.elim_inr, Pi.zero_apply, map_zero]
    · have := l.isLt
      rw [hMm.act_eq_zero_of_left (by omega) _ hb, LinearMap.zero_apply]
  · rfl

end Hom

/-! ### Homotopies of type `D` morphisms -/

section Homotopy

variable {N : TypeDStructure dA ι X} {N' : TypeDStructure dA ι X'}
  {Mm : UngradedAInfinityBimodule dB dA M} {U : Set (Matrix (X ⊕ X') (X ⊕ X') A)}

/-- The hypotheses shared by the two boundedness conditions: for each number `i` of left inputs,
the operations of the matrix bimodule of `X ⊕ X'` with at most `i` left inputs vanish from some
number of right inputs on, along matrices of a set `U` closed under the entrywise differential and
containing the block upper-triangular matrices `fromBlocks δ G 0 δ'` and the off-diagonal blocks
`fromBlocks 0 G 0 0`. -/
private structure Bound (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X')
    (Mm : UngradedAInfinityBimodule dB dA M) (U : Set (Matrix (X ⊕ X') (X ⊕ X') A)) : Prop where
  act_eq_zero : ∀ i, ∃ K, ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B)
    (u : Fin n → Matrix (X ⊕ X') (X ⊕ X') A), (∀ l, u l ∈ U) →
      (Mm.matrix (X ⊕ X')).act p n b u = 0
  fromBlocks_mem : ∀ G : Matrix X X' A, Matrix.fromBlocks N.coeff G 0 N'.coeff ∈ U
  fromBlocks_zero_mem : ∀ G : Matrix X X' A, Matrix.fromBlocks 0 G 0 0 ∈ U
  map_mem : ∀ P ∈ U, P.map dA ∈ U

/-- The components of the map induced by `G` as sums of insertions of the off-diagonal block
`fromBlocks 0 G 0 0` into the block upper-triangular matrix `fromBlocks δ F 0 δ'`, for any `F`. -/
private theorem Bound.typeAABoxMapAct_apply_eq_sum (hB : Bound N N' Mm U) {i K : ℕ}
    (hK : ∀ p ≤ i, ∀ n, K ≤ n → ∀ (b : Fin p → B) (u : Fin n → Matrix (X ⊕ X') (X ⊕ X') A),
      (∀ l, u l ∈ U) → (Mm.matrix (X ⊕ X')).act p n b u = 0)
    (F G : Matrix X X' A) (b : Fin i → B) (φ : X → M) (z : X') :
    typeAABoxMapAct N N' Mm G i b φ z = ∑ n ∈ range K, ∑ l : Fin n,
      (Mm.matrix (X ⊕ X')).act i n b
        (Function.update (fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) l
          (Matrix.fromBlocks 0 G 0 0)) (Sum.elim φ 0) (Sum.inr z) := by
  rw [typeAABoxMapAct_apply, UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _
    fun n hn b' => hK i le_rfl n hn b' _ fun _ => hB.fromBlocks_mem G, Finset.sum_apply]
  simp only [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq,
    sum_ungradedMatrixAct_update_fromBlocks_apply_inr]

private theorem Bound.typeAABoxMapAct_add (hB : Bound N N' Mm U) (F G : Matrix X X' A) (i : ℕ) :
    typeAABoxMapAct N N' Mm (F + G) i =
      typeAABoxMapAct N N' Mm F i + typeAABoxMapAct N N' Mm G i := by
  obtain ⟨K, hK⟩ := hB.act_eq_zero i
  refine MultilinearMap.ext fun b => LinearMap.ext fun φ => funext fun z => ?_
  have hE : Matrix.fromBlocks (0 : Matrix X X A) (F + G) (0 : Matrix X' X A) (0 : Matrix X' X' A) =
      Matrix.fromBlocks 0 F 0 0 + Matrix.fromBlocks 0 G 0 0 := by
    simp [Matrix.fromBlocks_add]
  simp only [add_apply, LinearMap.add_apply, Pi.add_apply,
    hB.typeAABoxMapAct_apply_eq_sum hK 0, hE, MultilinearMap.map_update_add, sum_add_distrib]

/-- The core of `TauCeti.TypeDStructure.typeAABoxMapAct_stasheff`: the relation of a morphism of
left modules for the components of the map induced by any matrix `H` is the insertion of the
curvature `fromBlocks 0 (∂H) 0 0` of `fromBlocks δ H 0 δ'`, which gives the components of the map
induced by `∂H`. -/
private theorem Bound.typeAABoxMapAct_stasheff [CharP R 2] (hB : Bound N N' Mm U)
    (H : Matrix X X' A) (i : ℕ) (b : Fin i → B) (φ : X → M) :
    ∑ p : Fin (i + 1), typeAABoxMapAct N N' Mm H p (fun l => b ⟨l, by omega⟩)
        (N.typeAABoxAct Mm (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ∑ p : Fin (i + 1), N'.typeAABoxAct Mm p (fun l => b ⟨l, by omega⟩)
        (typeAABoxMapAct N N' Mm H (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ungradedStasheffDiff (typeAABoxMapAct N N' Mm H) dB i b φ +
      ungradedStasheffMul (typeAABoxMapAct N N' Mm H) i b φ =
    typeAABoxMapAct N N' Mm (morphismDifferential N N' H) i b φ := by
  obtain ⟨K, hK⟩ := hB.act_eq_zero i
  set C := Matrix.fromBlocks N.coeff H 0 N'.coeff with hCdef
  have hcurv : dA.mapMatrix C + C * C = Matrix.fromBlocks 0 (morphismDifferential N N' H) 0 0 := by
    rw [LinearMap.mapMatrix_apply, hCdef, map_fromBlocks_add_fromBlocks_mul_fromBlocks]
  -- The relations of the operations twisted by `C`, with its curvature inserted once.
  have hrel := (Mm.matrix (X ⊕ X')).twistedLeftAct_stasheff_add_sum_eq_zero C (hB.fromBlocks_mem H)
    (by rw [LinearMap.mapMatrix_apply]; exact hB.map_mem _ (hB.fromBlocks_mem H))
    (by rw [hcurv]; exact hB.fromBlocks_zero_mem _) hK b (Sum.elim φ 0)
  set T := (Mm.matrix (X ⊕ X')).twistedLeftAct C
  -- On row vectors `Sum.elim a c`, the operations `T` are block triangular.
  have hblk (p : ℕ) (hp : p ≤ i) (b' : Fin p → B) (a : X → M) (c : X' → M) :
      T p b' (Sum.elim a c) =
        Sum.elim (N.typeAABoxAct Mm p b' a)
          (typeAABoxMapAct N N' Mm H p b' a + N'.typeAABoxAct Mm p b' c) :=
    twistedLeftAct_fromBlocks_sumElim
      (fun n hn b'' => hK p hp n hn b'' _ fun _ => hB.fromBlocks_mem H) b' a c
  have hblk₀ (p : ℕ) (hp : p ≤ i) (b' : Fin p → B) (z : X') :
      T p b' (Sum.elim φ 0) (Sum.inr z) = typeAABoxMapAct N N' Mm H p b' φ z := by
    rw [hblk p hp, Sum.elim_inr, map_zero, add_zero]
  funext z
  have hz := congrFun hrel (Sum.inr z)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at hz
  rw [hcurv, ← Bound.typeAABoxMapAct_apply_eq_sum hB hK H] at hz
  -- The composite terms: `T_p (T_{i-p} φ)` is `h_p (m_{i-p} φ) + m'_p (h_{i-p} φ)` at `inr z`.
  have hcomp : ∑ p : Fin (i + 1), T p (fun l => b ⟨l, by omega⟩)
      (T (i - p) (fun l => b ⟨p + l, by omega⟩) (Sum.elim φ 0)) (Sum.inr z) =
        ∑ p : Fin (i + 1), typeAABoxMapAct N N' Mm H p (fun l => b ⟨l, by omega⟩)
          (N.typeAABoxAct Mm (i - p) (fun l => b ⟨p + l, by omega⟩) φ) z +
        ∑ p : Fin (i + 1), N'.typeAABoxAct Mm p (fun l => b ⟨l, by omega⟩)
          (typeAABoxMapAct N N' Mm H (i - p) (fun l => b ⟨p + l, by omega⟩) φ) z := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    have hp := p.isLt
    rw [hblk (i - p) (by omega), map_zero, add_zero, hblk p (by omega), Sum.elim_inr, Pi.add_apply]
  have hdiff : ungradedStasheffDiff T dB i b (Sum.elim φ 0) (Sum.inr z) =
      ungradedStasheffDiff (typeAABoxMapAct N N' Mm H) dB i b φ z := by
    simp only [ungradedStasheffDiff_apply, Finset.sum_apply, hblk₀ i le_rfl]
  have hmul : ungradedStasheffMul T i b (Sum.elim φ 0) (Sum.inr z) =
      ungradedStasheffMul (typeAABoxMapAct N N' Mm H) i b φ z := by
    cases i with
    | zero => simp
    | succ i => simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, hblk₀ i (by omega)]
  rw [hcomp, hdiff, hmul] at hz
  simp only [Pi.add_apply, Finset.sum_apply]
  exact (add_eq_zero_iff_eq_of_charTwo R).mp hz

/-- Each boundedness hypothesis gives the hypotheses of `Bound`. -/
private theorem exists_bound
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    ∃ U, Bound N N' Mm U := by
  rcases hM with ⟨h, h', hh, hh'⟩ | hM
  · -- Along height-increasing matrices every long path meets a zero entry.
    refine ⟨{P | ∀ a b, P a b ≠ 0 → sumHeight h h' a < sumHeight h h' b},
      fun _ => ⟨univ.sup h + univ.sup h' + 2, fun p _ n hn b u hu => ?_⟩,
      fun G _ _ => sumHeight_lt_of_fromBlocks h hh h' hh' G,
      fun G _ _ => sumHeight_lt_of_fromBlocks h (by simp) h' (by simp) G,
      fun P hP a b hab => hP a b fun h0 => hab (by simp [h0])⟩
    have := univ_sup_sumHeight_le h h'
    rw [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq]
    exact ungradedMatrixAct_eq_zero_of_lt _ (sumHeight h h') (by omega) _ fun l => hu l
  · -- One bound serves for all numbers of left inputs up to `i`.
    refine ⟨Set.univ, exists_forall_le_forall_ge_act_apply_eq_zero _ fun p => ?_,
      fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    obtain ⟨K, hK⟩ := hM p
    refine ⟨K, fun n hn b u _ => ?_⟩
    rw [UngradedAInfinityBimodule.matrix_act,
      UngradedAInfinityBimodule.matrixAct_eq_zero_of_act_eq_zero _ _ (hK n hn), zero_apply,
      zero_apply]

variable (N N' Mm)

/-- **Additivity of the induced components.** If heights on the generators of `N` and `N'` strictly
increase along their nonzero coefficients, or if, for each number of left inputs, the operations of
`M` vanish from some number of right inputs on, then the components of `id_M ⊠ F` are additive in
the matrix `F`. -/
theorem typeAABoxMapAct_add
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (F G : Matrix X X' A) (i : ℕ) :
    typeAABoxMapAct N N' Mm (F + G) i = typeAABoxMapAct N N' Mm F i + typeAABoxMapAct N N' Mm G i :=
  (exists_bound hM).choose_spec.typeAABoxMapAct_add F G i

/-- **The components induced by a matrix of coefficients satisfy the morphism relations up to its
differential.** Over a ring of characteristic two, if heights on the generators of `N` and `N'`
strictly increase along their nonzero coefficients, or if, for each number of left inputs, the
operations of `M` vanish from some number of right inputs on, then for any matrix `H` from the
generators of `N` to those of `N'` the components `h = TauCeti.TypeDStructure.typeAABoxMapAct` of
`H` satisfy

`∑ₚ h_{p+1}(b₁, …, b_p, m_{i-p+1}(…, φ)) + ∑ₚ m'_{p+1}(b₁, …, b_p, h_{i-p+1}(…, φ))`
`+ ∑ₗ h_{i+1}(…, d bₗ, …, φ) + ∑ₗ h_i(…, bₗ bₗ₊₁, …, φ) = (∂H)_{i+1}(b₁, …, bᵢ, φ)`,

where `m` and `m'` are the operations of `M ⊠ N` and `M ⊠ N'` and `∂H` is the differential of
morphisms of type `D` structures. So a homomorphism, `∂F = 0`, induces a morphism of `A∞` modules,
and a homotopy `∂H = F + G` induces a homotopy (`TauCeti.TypeDStructure.typeAABoxHomotopy`). -/
theorem typeAABoxMapAct_stasheff [CharP R 2]
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (H : Matrix X X' A) (i : ℕ) (b : Fin i → B) (φ : X → M) :
    ∑ p : Fin (i + 1), typeAABoxMapAct N N' Mm H p (fun l => b ⟨l, by omega⟩)
        (N.typeAABoxAct Mm (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ∑ p : Fin (i + 1), N'.typeAABoxAct Mm p (fun l => b ⟨l, by omega⟩)
        (typeAABoxMapAct N N' Mm H (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ungradedStasheffDiff (typeAABoxMapAct N N' Mm H) dB i b φ +
      ungradedStasheffMul (typeAABoxMapAct N N' Mm H) i b φ =
    typeAABoxMapAct N N' Mm (morphismDifferential N N' H) i b φ :=
  (exists_bound hM).choose_spec.typeAABoxMapAct_stasheff H i b φ

variable {F G : Matrix X X' A} {hF : F ∈ morphisms N N'} {hF' : morphismDifferential N N' F = 0}
  {hG : G ∈ morphisms N N'} {hG' : morphismDifferential N N' G = 0}

/-- **Homotopic homomorphisms of type `D` structures induce homotopic morphisms of type `AA` box
tensor products.** Over a ring of characteristic two, let `F` and `G` be homomorphisms from `N` to
`N'` and `H` a matrix with `∂H = F + G`. If heights on the generators of `N` and `N'` strictly
increase along their nonzero coefficients, or if, for each number of left inputs, the operations of
`M` vanish from some number of right inputs on, then the components
`TauCeti.TypeDStructure.typeAABoxMapAct` of `H`, read over `Bᵐᵒᵖ`, form a homotopy between
`id_M ⊠ F` and `id_M ⊠ G`. The hypotheses `h`, `h'`, `hCF` and `hCG` are those of the box tensor
products and of the morphisms `TauCeti.TypeDStructure.typeAABoxHom`. -/
noncomputable def typeAABoxHomotopy [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N N' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (H : Matrix X X' A) (hH : morphismDifferential N N' H = F + G) :
    UngradedAInfinityRightModuleHom.Homotopy (typeAABoxHom N N' Mm F hF hF' h h' hCF)
      (typeAABoxHom N N' Mm G hG hG' h h' hCG) :=
  UngradedAInfinityRightModuleHom.Homotopy.ofLeft (N.typeAABoxModule_act Mm h)
    (N'.typeAABoxModule_act Mm h') (typeAABoxMapAct N N' Mm F)
    (typeAABoxHom_map N N' Mm F hF hF' h h' hCF) (typeAABoxMapAct N N' Mm G)
    (typeAABoxHom_map N N' Mm G hG hG' h h' hCG) (typeAABoxMapAct N N' Mm H)
    fun i b φ => by
      rw [typeAABoxMapAct_stasheff N N' Mm hM, hH, typeAABoxMapAct_add N N' Mm hM,
        add_apply, LinearMap.add_apply]

/-- The component `h_{n+1}(·, c₁, …, cₙ)` of the homotopy induced by `H` over `Bᵐᵒᵖ` is the
component `h_{n+1}(unop cₙ, …, unop c₁, ·)` of `H` with left inputs in `B`. -/
@[simp]
theorem typeAABoxHomotopy_map [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N N' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      ∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (H : Matrix X X' A) (hH : morphismDifferential N N' H = F + G) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (typeAABoxHomotopy N N' Mm h h' hCF hCG hM H hH).map n c =
      typeAABoxMapAct N N' Mm H n fun l => unop (c (Fin.rev l)) :=
  UngradedAInfinityRightModuleHom.Homotopy.ofLeft_map _ _ _ _ _ _ _ _ n c

end Homotopy

/-! ### Composites of type `D` homomorphisms -/

section Composition

variable {X'' : Type*} [Fintype X''] [DecidableEq X'']

/-- The components of the **homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and `id_M ⊠ (F G)`**, for
matrices `F` from the generators of `N` to those of `N'` and `G` from those of `N'` to those of
`N''`. With `i` left inputs it sums the operations
`m_{i,1,k+l+n+2}(b, φ x₀, δ…, F xₖ y₀, δ'…, G yₗ z₀, δ''…)` of `M` over the paths of generators that
step through an entry of `F` once and then through an entry of `G` once: it is the `X''`-component
of the operation `m_{i+1}(b, ·)` of the matrix bimodule of `M` twisted by the block
upper-triangular matrix on `X ⊕ (X' ⊕ X'')` with diagonal blocks `δ`, `δ'`, `δ''` and off-diagonal
blocks `F` and `G`, on row vectors supported on `X`. When `G` is a homomorphism, it is the
`X''`-component of the map induced by `F` into the mapping cone of `G`
(`TauCeti.TypeDStructure.typeAABoxCompHomotopyAct_apply_eq_typeAABoxMapAct`). As for
`TauCeti.TypeDStructure.typeAABoxMapAct`, this is `0` by convention when the sums are not
finite. -/
noncomputable def typeAABoxCompHomotopyAct (N : TypeDStructure dA ι X)
    (N' : TypeDStructure dA ι X') (N'' : TypeDStructure dA ι X'')
    (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (G : Matrix X' X'' A) (i : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin i => B) ((X → M) →ₗ[R] X'' → M) :=
  (LinearMap.llcomp R (X → M) (X ⊕ (X' ⊕ X'') → M) (X'' → M)
      (LinearMap.funLeft R M (Sum.inr ∘ Sum.inr)) ∘ₗ
    LinearMap.lcomp R (X ⊕ (X' ⊕ X'') → M)
      ((LinearEquiv.sumArrowLequivProdArrow X (X' ⊕ X'') R M).symm.toLinearMap ∘ₗ
        LinearMap.inl R (X → M) (X' ⊕ X'' → M))).compMultilinearMap
    ((Mm.matrix (X ⊕ (X' ⊕ X''))).twistedLeftAct
      (Matrix.fromBlocks N.coeff (Matrix.fromCols F 0) 0
        (Matrix.fromBlocks N'.coeff G 0 N''.coeff)) i)

/-- The `z`-component of `k_{i+1}(b, φ)` is the `inr (inr z)`-component of the operation of the
matrix bimodule of `M` twisted by the block upper-triangular matrix with off-diagonal blocks `F`
and `G`, on the row vector `Sum.elim φ 0`. -/
theorem typeAABoxCompHomotopyAct_apply (N : TypeDStructure dA ι X)
    (N' : TypeDStructure dA ι X') (N'' : TypeDStructure dA ι X'')
    (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) (G : Matrix X' X'' A) (i : ℕ)
    (b : Fin i → B) (φ : X → M) (z : X'') :
    typeAABoxCompHomotopyAct N N' N'' Mm F G i b φ z =
      (Mm.matrix (X ⊕ (X' ⊕ X''))).twistedLeftAct
        (Matrix.fromBlocks N.coeff (Matrix.fromCols F 0) 0
          (Matrix.fromBlocks N'.coeff G 0 N''.coeff)) i b (Sum.elim φ 0)
        (Sum.inr (Sum.inr z)) := by
  simp [typeAABoxCompHomotopyAct, LinearMap.funLeft_apply]

/-- When `G` is a homomorphism, the components `typeAABoxCompHomotopyAct N N' N'' Mm F G` are the
`X''`-components of the components of the map induced by the morphism `fromCols F 0` from `N` into
the mapping cone of `G`. -/
theorem typeAABoxCompHomotopyAct_apply_eq_typeAABoxMapAct (N : TypeDStructure dA ι X)
    {N' : TypeDStructure dA ι X'} {N'' : TypeDStructure dA ι X''}
    (Mm : UngradedAInfinityBimodule dB dA M) (F : Matrix X X' A) {G : Matrix X' X'' A}
    (hG : G ∈ morphisms N' N'') (hG' : morphismDifferential N' N'' G = 0) (i : ℕ)
    (b : Fin i → B) (φ : X → M) (z : X'') :
    typeAABoxCompHomotopyAct N N' N'' Mm F G i b φ z =
      typeAABoxMapAct N (cone N' N'' G hG hG') Mm (Matrix.fromCols F 0) i b φ (Sum.inr z) := by
  rw [typeAABoxCompHomotopyAct_apply, typeAABoxMapAct_apply, cone_coeff]

section Core

variable {N : TypeDStructure dA ι X} {N' : TypeDStructure dA ι X'} {N'' : TypeDStructure dA ι X''}
  {Mm : UngradedAInfinityBimodule dB dA M} {G : Matrix X' X'' A} {hG : G ∈ morphisms N' N''}
  {hG' : morphismDifferential N' N'' G = 0} {U : Set (Matrix (X ⊕ (X' ⊕ X'')) (X ⊕ (X' ⊕ X'')) A)}

/-- The `N'`-components of the components of the map induced by `fromCols F H` into the mapping
cone of `G` are the components of the map induced by `F`: a path ending in `X'` never visits
`X''`. -/
private theorem Bound.typeAABoxMapAct_cone_fromCols_apply_inl
    {U₁ : Set (Matrix (X ⊕ X') (X ⊕ X') A)} (hB : Bound N (cone N' N'' G hG hG') Mm U)
    (hB₁ : Bound N N' Mm U₁) (F : Matrix X X' A) (H : Matrix X X'' A) (i : ℕ) (b : Fin i → B)
    (φ : X → M) (y : X') :
    typeAABoxMapAct N (cone N' N'' G hG hG') Mm (Matrix.fromCols F H) i b φ (Sum.inl y) =
      typeAABoxMapAct N N' Mm F i b φ y := by
  obtain ⟨K, hK⟩ := hB.act_eq_zero i
  obtain ⟨K₁, hK₁⟩ := hB₁.act_eq_zero i
  rw [typeAABoxMapAct_apply, typeAABoxMapAct_apply,
    UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (K := K + K₁)
      fun n hn b' => hK i le_rfl n (by omega) b' _ fun _ => hB.fromBlocks_mem _,
    UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (K := K + K₁)
      fun n hn b' => hK₁ i le_rfl n (by omega) b' _ fun _ => hB₁.fromBlocks_mem _]
  simp only [Finset.sum_apply, UngradedAInfinityBimodule.matrix_act,
    UngradedAInfinityBimodule.matrixAct_apply_eq]
  refine sum_congr rfl fun n _ => ?_
  have h := ungradedMatrixAct_apply_of_injective (Mm.act i n b) (e := Sum.map id Sum.inl)
    (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩)
    (fun _ => Matrix.fromBlocks N.coeff (Matrix.fromCols F H) 0 (cone N' N'' G hG hG').coeff)
    (fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff)
    (fun _ a b => by rcases a with a | a <;> rcases b with b | b <;> simp)
    (fun _ a b ha => by
      rcases a with a | a | a
      · exact absurd ⟨Sum.inl a, rfl⟩ ha
      · exact absurd ⟨Sum.inr a, rfl⟩ ha
      · rcases b with b | b <;> simp)
    (Sum.elim φ 0) (Sum.inr y)
  rw [Sum.elim_comp_map, Function.comp_id, Pi.zero_comp] at h
  exact h

/-- The `N''`-components of the components of the map induced by `fromCols 0 H` into the mapping
cone of `G` are the components of the map induced by `H`: a path starting in `X` never visits
`X'`. -/
private theorem Bound.typeAABoxMapAct_cone_fromCols_zero_apply_inr
    {U₂ : Set (Matrix (X ⊕ X'') (X ⊕ X'') A)} (hB : Bound N (cone N' N'' G hG hG') Mm U)
    (hB₂ : Bound N N'' Mm U₂) (H : Matrix X X'' A) (i : ℕ) (b : Fin i → B) (φ : X → M)
    (z : X'') :
    typeAABoxMapAct N (cone N' N'' G hG hG') Mm (Matrix.fromCols 0 H) i b φ (Sum.inr z) =
      typeAABoxMapAct N N'' Mm H i b φ z := by
  obtain ⟨K, hK⟩ := hB.act_eq_zero i
  obtain ⟨K₂, hK₂⟩ := hB₂.act_eq_zero i
  rw [typeAABoxMapAct_apply, typeAABoxMapAct_apply,
    UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (K := K + K₂)
      fun n hn b' => hK i le_rfl n (by omega) b' _ fun _ => hB.fromBlocks_mem _,
    UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (K := K + K₂)
      fun n hn b' => hK₂ i le_rfl n (by omega) b' _ fun _ => hB₂.fromBlocks_mem _]
  simp only [Finset.sum_apply, UngradedAInfinityBimodule.matrix_act,
    UngradedAInfinityBimodule.matrixAct_apply_eq]
  refine sum_congr rfl fun n _ => ?_
  have h := ungradedMatrixAct_apply_of_injective_of_forall_notMem_range (Mm.act i n b)
    (e := Sum.map id Sum.inr) (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩)
    (fun _ => Matrix.fromBlocks N.coeff (Matrix.fromCols 0 H) 0 (cone N' N'' G hG hG').coeff)
    (fun _ => Matrix.fromBlocks N.coeff H 0 N''.coeff)
    (fun _ a b => by rcases a with a | a <;> rcases b with b | b <;> simp)
    (fun _ a b hb => by
      rcases b with b | b | b
      · exact absurd ⟨Sum.inl b, rfl⟩ hb
      · rcases a with a | a <;> simp
      · exact absurd ⟨Sum.inr b, rfl⟩ hb)
    (φ := Sum.elim φ 0) (fun a ha => by
      rcases a with a | a | a
      · exact absurd ⟨Sum.inl a, rfl⟩ ha
      · rfl
      · exact absurd ⟨Sum.inr a, rfl⟩ ha) (Sum.inr z)
  rw [Sum.elim_comp_map, Function.comp_id, Pi.zero_comp] at h
  exact h

/-- The core of `TauCeti.TypeDStructure.typeAABoxCompHomotopyAct_stasheff`: the
`X''`-components of the relations of `TauCeti.TypeDStructure.typeAABoxMapAct_stasheff` for the
map induced by `fromCols F 0` into the mapping cone of `G`, whose differential is
`fromCols 0 (F G)` when `F` is a homomorphism. -/
private theorem Bound.typeAABoxCompHomotopyAct_stasheff [CharP R 2]
    {U₁ : Set (Matrix (X ⊕ X') (X ⊕ X') A)} {U₂ : Set (Matrix (X ⊕ X'') (X ⊕ X'') A)}
    {U₃ : Set (Matrix (X' ⊕ X'') (X' ⊕ X'') A)} (hB : Bound N (cone N' N'' G hG hG') Mm U)
    (hB₁ : Bound N N' Mm U₁) (hB₂ : Bound N N'' Mm U₂) (hB₃ : Bound N' N'' Mm U₃)
    {F : Matrix X X' A} (hF' : morphismDifferential N N' F = 0) (i : ℕ) (b : Fin i → B)
    (φ : X → M) :
    ∑ p : Fin (i + 1), typeAABoxCompHomotopyAct N N' N'' Mm F G p (fun l => b ⟨l, by omega⟩)
        (N.typeAABoxAct Mm (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ∑ p : Fin (i + 1), N''.typeAABoxAct Mm p (fun l => b ⟨l, by omega⟩)
        (typeAABoxCompHomotopyAct N N' N'' Mm F G (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ungradedStasheffDiff (typeAABoxCompHomotopyAct N N' N'' Mm F G) dB i b φ +
      ungradedStasheffMul (typeAABoxCompHomotopyAct N N' N'' Mm F G) i b φ =
    ∑ p : Fin (i + 1), typeAABoxMapAct N' N'' Mm G p (fun l => b ⟨l, by omega⟩)
        (typeAABoxMapAct N N' Mm F (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      typeAABoxMapAct N N'' Mm (F * G) i b φ := by
  set k := typeAABoxCompHomotopyAct N N' N'' Mm F G
  -- The components of the map induced by `fromCols F 0` are those of `F` on `X'` and those of `k`
  -- on `X''`.
  have hT (p : ℕ) (b' : Fin p → B) (ψ : X → M) :
      typeAABoxMapAct N (cone N' N'' G hG hG') Mm (Matrix.fromCols F 0) p b' ψ =
        Sum.elim (typeAABoxMapAct N N' Mm F p b' ψ) (k p b' ψ) := by
    funext w
    rcases w with y | y
    · exact hB.typeAABoxMapAct_cone_fromCols_apply_inl hB₁ F 0 p b' ψ y
    · exact (typeAABoxCompHomotopyAct_apply_eq_typeAABoxMapAct N Mm F hG hG' p b' ψ y).symm
  -- On the mapping cone of `G`, the `X''`-components of the operations see the `X'`-components
  -- through the components of `G`.
  have hC (p : ℕ) (b' : Fin p → B) (a : X' → M) (c : X'' → M) (z : X'') :
      (cone N' N'' G hG hG').typeAABoxAct Mm p b' (Sum.elim a c) (Sum.inr z) =
        typeAABoxMapAct N' N'' Mm G p b' a z + N''.typeAABoxAct Mm p b' c z := by
    obtain ⟨K, hK⟩ := hB₃.act_eq_zero p
    rw [typeAABoxAct_def, cone_coeff, twistedLeftAct_fromBlocks_sumElim
      (fun n hn b'' => hK p le_rfl n hn b'' _ fun _ => hB₃.fromBlocks_mem G) b' a c,
      Sum.elim_inr, Pi.add_apply]
  funext z
  have key := congrFun (hB.typeAABoxMapAct_stasheff (Matrix.fromCols F 0) i b φ) (Sum.inr z)
  rw [morphismDifferential_cone_fromCols, hF', map_zero, add_zero,
    hB.typeAABoxMapAct_cone_fromCols_zero_apply_inr hB₂] at key
  have hdiff : ungradedStasheffDiff
      (typeAABoxMapAct N (cone N' N'' G hG hG') Mm (Matrix.fromCols F 0)) dB i b φ (Sum.inr z) =
      ungradedStasheffDiff k dB i b φ z := by
    simp only [ungradedStasheffDiff_apply, Finset.sum_apply, hT, Sum.elim_inr]
  have hmul : ungradedStasheffMul
      (typeAABoxMapAct N (cone N' N'' G hG hG') Mm (Matrix.fromCols F 0)) i b φ (Sum.inr z) =
        ungradedStasheffMul k i b φ z := by
    cases i with
    | zero => simp
    | succ i => simp only [ungradedStasheffMul_succ_apply, Finset.sum_apply, hT, Sum.elim_inr]
  simp only [Pi.add_apply, Finset.sum_apply, hT, Sum.elim_inr, hC, sum_add_distrib] at key
  rw [hdiff, hmul] at key
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [← key]
  -- The composite terms `g(f(φ))` occur on both sides; over characteristic two they cancel.
  generalize ∑ p : Fin (i + 1), typeAABoxMapAct N' N'' Mm G p (fun l => b ⟨l, by omega⟩)
    (typeAABoxMapAct N N' Mm F (i - p) (fun l => b ⟨p + l, by omega⟩) φ) z = c
  refine (show ∀ x : M, x = c + (c + x) from fun x => by
    rw [← add_assoc, add_self_eq_zero_of_charTwo R, zero_add]) _ |>.trans ?_
  congr 1
  abel

/-- Each boundedness hypothesis on three type `D` structures gives the hypotheses of `Bound` for the
mapping cone of a matrix `G` from `N'` to `N''` and `N`, and for each of the pairs `N, N'`,
`N, N''` and `N', N''`. -/
private theorem exists_bound_cone
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ) (h'' : X'' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      (∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∧ ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    (∃ U, Bound N (cone N' N'' G hG hG') Mm U) ∧ (∃ U₁, Bound N N' Mm U₁) ∧
      (∃ U₂, Bound N N'' Mm U₂) ∧ ∃ U₃, Bound N' N'' Mm U₃ := by
  rcases hM with ⟨h, h', h'', hh, hh', hh''⟩ | hM
  · -- The mapping cone of `G` is bounded by the height of `X''` shifted above that of `X'`.
    exact ⟨exists_bound (Or.inl ⟨h, sumHeight h' h'', hh, fun a b hab =>
        sumHeight_lt_of_fromBlocks h' hh' h'' hh'' G (by rwa [cone_coeff] at hab)⟩),
      exists_bound (Or.inl ⟨h, h', hh, hh'⟩), exists_bound (Or.inl ⟨h, h'', hh, hh''⟩),
      exists_bound (Or.inl ⟨h', h'', hh', hh''⟩)⟩
  · exact ⟨exists_bound (Or.inr hM), exists_bound (Or.inr hM), exists_bound (Or.inr hM),
      exists_bound (Or.inr hM)⟩

end Core

variable (N : TypeDStructure dA ι X) (N' : TypeDStructure dA ι X') (N'' : TypeDStructure dA ι X'')
  (Mm : UngradedAInfinityBimodule dB dA M)

/-- **The composite homotopy satisfies the relations of a homotopy between `(id_M ⊠ G) ∘
(id_M ⊠ F)` and `id_M ⊠ (F G)`.** Over a ring of characteristic two, let `F` from `N` to `N'` be a
matrix with `∂F = 0` and `G` a homomorphism from `N'` to `N''`. If heights on the generators of
`N`, `N'` and `N''` strictly increase along their nonzero coefficients, or if, for each number of
left inputs, the operations of `M` vanish from some number of right inputs on, then the components
`k = TauCeti.TypeDStructure.typeAABoxCompHomotopyAct` satisfy

`∑ₚ k_{p+1}(b₁, …, b_p, m_{i-p+1}(…, φ)) + ∑ₚ m''_{p+1}(b₁, …, b_p, k_{i-p+1}(…, φ))`
`+ ∑ₗ k_{i+1}(…, d bₗ, …, φ) + ∑ₗ k_i(…, bₗ bₗ₊₁, …, φ)`
`= ∑ₚ g_{p+1}(b₁, …, b_p, f_{i-p+1}(…, φ)) + (F G)_{i+1}(b₁, …, bᵢ, φ)`,

where `m` and `m''` are the operations of `M ⊠ N` and `M ⊠ N''`, and `f`, `g` and `(F G)` are the
components `TauCeti.TypeDStructure.typeAABoxMapAct` of `F`, `G` and the composite morphism
`F * G`. -/
theorem typeAABoxCompHomotopyAct_stasheff [CharP R 2]
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ) (h'' : X'' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      (∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∧ ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    {F : Matrix X X' A} (hF' : morphismDifferential N N' F = 0) {G : Matrix X' X'' A}
    (hG : G ∈ morphisms N' N'') (hG' : morphismDifferential N' N'' G = 0) (i : ℕ) (b : Fin i → B)
    (φ : X → M) :
    ∑ p : Fin (i + 1), typeAABoxCompHomotopyAct N N' N'' Mm F G p (fun l => b ⟨l, by omega⟩)
        (N.typeAABoxAct Mm (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ∑ p : Fin (i + 1), N''.typeAABoxAct Mm p (fun l => b ⟨l, by omega⟩)
        (typeAABoxCompHomotopyAct N N' N'' Mm F G (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      ungradedStasheffDiff (typeAABoxCompHomotopyAct N N' N'' Mm F G) dB i b φ +
      ungradedStasheffMul (typeAABoxCompHomotopyAct N N' N'' Mm F G) i b φ =
    ∑ p : Fin (i + 1), typeAABoxMapAct N' N'' Mm G p (fun l => b ⟨l, by omega⟩)
        (typeAABoxMapAct N N' Mm F (i - p) (fun l => b ⟨p + l, by omega⟩) φ) +
      typeAABoxMapAct N N'' Mm (F * G) i b φ := by
  obtain ⟨⟨_, hB⟩, ⟨_, hB₁⟩, ⟨_, hB₂⟩, ⟨_, hB₃⟩⟩ := exists_bound_cone (hG := hG) (hG' := hG') hM
  exact hB.typeAABoxCompHomotopyAct_stasheff hB₁ hB₂ hB₃ hF' i b φ

variable {F : Matrix X X' A} {G : Matrix X' X'' A} {hF : F ∈ morphisms N N'}
  {hF' : morphismDifferential N N' F = 0} {hG : G ∈ morphisms N' N''}
  {hG' : morphismDifferential N' N'' G = 0} {hFG : F * G ∈ morphisms N N''}
  {hFG' : morphismDifferential N N'' (F * G) = 0}

/-- The components of `(id_M ⊠ G) ∘ (id_M ⊠ F)`, read with left inputs in `B`: the component
`(g ∘ f)_{n+1}(φ, c₁, …, cₙ)` over `Bᵐᵒᵖ` is
`∑ₚ g_{p+1}(b₁, …, b_p, f_{n-p+1}(b_{p+1}, …, bₙ, φ))` with `bₗ = unop c_{n+1-l}`. -/
private theorem typeAABoxHom_comp_typeAABoxHom_map [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h'' : N''.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N'' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (n : ℕ) (b : Fin n → B) (φ : X → M) :
    ((typeAABoxHom N' N'' Mm G hG hG' h' h'' hCG).comp
        (typeAABoxHom N N' Mm F hF hF' h h' hCF)).map n (fun l => op (b (Fin.rev l))) φ =
      ∑ p : Fin (n + 1), typeAABoxMapAct N' N'' Mm G p (fun l => b ⟨l, by omega⟩)
        (typeAABoxMapAct N N' Mm F (n - p) (fun l => b ⟨p + l, by omega⟩) φ) := by
  rw [UngradedAInfinityRightModuleHom.comp_map_apply]
  refine (sum_comp_op _ _ (typeAABoxHom_map N' N'' Mm G hG hG' h' h'' hCG) _ _
    (typeAABoxHom_map N N' Mm F hF hF' h h' hCF) n (fun l => op (b (Fin.rev l))) φ).trans ?_
  simp only [Fin.rev_rev, unop_op]

/-- **Composites of homomorphisms of type `D` structures induce composites of morphisms of type
`AA` box tensor products, up to homotopy.** Over a ring of characteristic two, let `F` from `N` to
`N'` and `G` from `N'` to `N''` be homomorphisms of type `D` structures. If heights on the
generators of `N`, `N'` and `N''` strictly increase along their nonzero coefficients, or if, for
each number of left inputs, the operations of `M` vanish from some number of right inputs on, then
the components `TauCeti.TypeDStructure.typeAABoxCompHomotopyAct`, read over `Bᵐᵒᵖ`, form a
homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and `id_M ⊠ (F G)`. The hypotheses `h`, `h'`, `h''`,
`hCF`, `hCG` and `hCFG` are those of the box tensor products and of the morphisms
`TauCeti.TypeDStructure.typeAABoxHom`. -/
noncomputable def typeAABoxCompHomotopy [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h'' : N''.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N'' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCFG : (cone N N'' (F * G) hFG hFG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ) (h'' : X'' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      (∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∧ ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) :
    UngradedAInfinityRightModuleHom.Homotopy
      ((typeAABoxHom N' N'' Mm G hG hG' h' h'' hCG).comp (typeAABoxHom N N' Mm F hF hF' h h' hCF))
      (typeAABoxHom N N'' Mm (F * G) hFG hFG' h h'' hCFG) :=
  UngradedAInfinityRightModuleHom.Homotopy.ofLeft (N.typeAABoxModule_act Mm h)
    (N''.typeAABoxModule_act Mm h'')
    (fun n => ((((typeAABoxHom N' N'' Mm G hG hG' h' h'' hCG).comp
      (typeAABoxHom N N' Mm F hF hF' h h' hCF)).map n).compLinearMap fun _ =>
        (opLinearEquiv R (M := B)).toLinearMap).domDomCongr Fin.revPerm)
    (fun n c => by
      simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        Fin.revPerm_apply, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv, Fin.rev_rev, op_unop])
    (typeAABoxMapAct N N'' Mm (F * G)) (typeAABoxHom_map N N'' Mm (F * G) hFG hFG' h h'' hCFG)
    (typeAABoxCompHomotopyAct N N' N'' Mm F G)
    fun n b φ => by
      rw [typeAABoxCompHomotopyAct_stasheff N N' N'' Mm hM hF' hG hG']
      simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        Fin.revPerm_apply, LinearEquiv.coe_toLinearMap, coe_opLinearEquiv]
      rw [typeAABoxHom_comp_typeAABoxHom_map N N' N'' Mm h h' h'' hCF hCG]

/-- The component `k_{n+1}(·, c₁, …, cₙ)` of the homotopy between `(id_M ⊠ G) ∘ (id_M ⊠ F)` and
`id_M ⊠ (F G)` over `Bᵐᵒᵖ` is the component `k_{n+1}(unop cₙ, …, unop c₁, ·)` with left inputs in
`B`. -/
@[simp]
theorem typeAABoxCompHomotopy_map [CharP R 2]
    (h : N.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h' : N'.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (h'' : N''.IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCF : (cone N N' F hF hF').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCG : (cone N' N'' G hG hG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hCFG : (cone N N'' (F * G) hFG hFG').IsBounded ∨ ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0)
    (hM : (∃ (h : X → ℕ) (h' : X' → ℕ) (h'' : X'' → ℕ), (∀ x y, N.coeff x y ≠ 0 → h x < h y) ∧
      (∀ x y, N'.coeff x y ≠ 0 → h' x < h' y) ∧ ∀ x y, N''.coeff x y ≠ 0 → h'' x < h'' y) ∨
      ∀ i, ∃ K, ∀ n, K ≤ n → Mm.act i n = 0) (n : ℕ) (c : Fin n → Bᵐᵒᵖ) :
    (typeAABoxCompHomotopy N N' N'' Mm h h' h'' hCF hCG hCFG hM).map n c =
      typeAABoxCompHomotopyAct N N' N'' Mm F G n fun l => unop (c (Fin.rev l)) :=
  UngradedAInfinityRightModuleHom.Homotopy.ofLeft_map _ _ _ _ _ _ _ _ n c

end Composition

end TypeDStructure

end TauCeti
