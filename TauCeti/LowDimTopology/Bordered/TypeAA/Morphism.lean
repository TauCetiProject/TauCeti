/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded
public import TauCeti.LowDimTopology.Bordered.TypeA.Morphism
public import TauCeti.LowDimTopology.Bordered.TypeAA.BoxTypeD

/-!
# Functoriality of the type `AA` box tensor product in the type `D` structure

Let `M` be a type `AA` bimodule `_B M_A` (`TauCeti.UngradedAInfinityBimodule`) and `N`, `N'` type
`D` structures over `A` with generators `X` and `X'`. The box tensor products `M ⊠ N` and
`M ⊠ N'` are `A∞` modules over `Bᵐᵒᵖ` on the row vectors `X → M` and `X' → M`
(`TauCeti.TypeDStructure.typeAABoxModule`). This file shows that a homomorphism `F` from `N` to
`N'` of type `D` structures, a matrix of coefficients with `∂F = 0`, induces a morphism of `A∞`
modules `id_M ⊠ F` from `M ⊠ N` to `M ⊠ N'` (`TauCeti.TypeDStructure.typeAABoxHom`), as a
homomorphism of type `D` structures must for the box tensor product to be a functor in its type
`D` factor.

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
(`TauCeti.UngradedAInfinityRightModuleHom.ofCone`). With no left input, `f₁` is the chain map
`TauCeti.TypeDStructure.typeABoxMap` induced by `F` on the box tensor products of the underlying
right module of `M` (`TauCeti.TypeDStructure.typeAABoxMapAct_zero`).

The box tensor products need a boundedness hypothesis, which is asked of `N`, `N'` and the mapping
cone separately: each is bounded, or the operations of `M` vanish from some number of right inputs
on, for each number of left inputs. When the coefficients of `N` and `N'` strictly increase heights
on their generators, all three are bounded (`TauCeti.TypeDStructure.isBounded_of_lt` and
`TauCeti.TypeDStructure.isBounded_cone`).

## Main definitions

* `TauCeti.TypeDStructure.typeAABoxMapAct`: the components of the map `id_M ⊠ F`, for any matrix
  `F` of coefficients.
* `TauCeti.TypeDStructure.typeAABoxHom`: for a homomorphism `F`, the morphism of `A∞` modules
  `id_M ⊠ F` from `M ⊠ N` to `M ⊠ N'`.

## Main results

* `TauCeti.TypeDStructure.typeAABoxMapAct_zero`: with no left input, the component is the map
  induced by `F` on the type `A` box tensor products of the underlying right module.
* `TauCeti.TypeDStructure.typeAABoxAct_cone_sumElim`: the operations of the box tensor product with
  the mapping cone of `F` are block triangular.
* `TauCeti.TypeDStructure.typeAABoxHom_map`: the components of `id_M ⊠ F` over `Bᵐᵒᵖ`.
* `TauCeti.TypeDStructure.isStrictlyUnital_typeAABoxHom`: for a strictly unital bimodule,
  `id_M ⊠ F` is strictly unital.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer
  homology*, Geom. Topol. **19** (2015), 525–724,
  [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3 (box tensor products of type `AA`
  bimodules with type `D` structures, and the maps induced by morphisms of type `D` structures).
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
  have h : (LinearEquiv.sumArrowLequivProdArrow X X' R M).symm (φ, 0) = Sum.elim φ 0 := by
    funext a
    cases a <;> simp
  simp [typeAABoxMapAct, LinearMap.funLeft_apply, h]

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
  exact ⟨fun n hn b => (ungradedMatrixAct_fromBlocks_eq_zero _ (hK n hn b)).1,
    fun n hn b => (ungradedMatrixAct_fromBlocks_eq_zero _ (hK n hn b)).2⟩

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
  have hsum (ψ : X ⊕ X' → M) (w : X ⊕ X') :
      (Mm.matrix (X ⊕ X')).twistedLeftAct (Matrix.fromBlocks N.coeff F 0 N'.coeff) i b ψ w =
        ∑ n ∈ range K, ungradedMatrixAct (X ⊕ X') n (Mm.act i n b)
          (fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) ψ w := by
    rw [UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ hK, Finset.sum_apply]
    simp only [UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq]
  funext w
  rcases w with z | z
  · rw [typeAABoxAct_def, cone_coeff, hsum, Sum.elim_inl, typeAABoxAct_def,
      UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (matrix_act_coeff_eq_zero hK).1,
      Finset.sum_apply]
    refine sum_congr rfl fun n _ => ?_
    rw [ungradedMatrixAct_apply_inl _ _ (fun _ _ _ => by simp)]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Sum.elim_comp_inl,
      UngradedAInfinityBimodule.matrix_act, UngradedAInfinityBimodule.matrixAct_apply_eq]
  · have hac : Sum.elim a c = Sum.elim a (0 : X' → M) + Sum.elim (0 : X → M) c := by
      funext w
      cases w <;> simp
    rw [Sum.elim_inr, Pi.add_apply, typeAABoxMapAct_apply, typeAABoxAct_def, cone_coeff, hac,
      map_add, Pi.add_apply, typeAABoxAct_def,
      UngradedAInfinityBimodule.twistedLeftAct_apply_eq_sum _ _ (matrix_act_coeff_eq_zero hK).2,
      Finset.sum_apply, hsum (Sum.elim 0 c)]
    refine congrArg _ (sum_congr rfl fun n _ => ?_)
    rw [ungradedMatrixAct_sumElim_zero_apply_inr _ _ (fun _ _ _ => by simp)]
    simp only [Matrix.toBlocks_fromBlocks₂₂, UngradedAInfinityBimodule.matrix_act,
      UngradedAInfinityBimodule.matrixAct_apply_eq]

end Cone

/-! ### The morphism of `A∞` modules -/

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
      have he (a : X → M) (d : X' → M) :
          LinearEquiv.sumArrowLequivProdArrow X X' R M (Sum.elim a d) = (a, d) := by
        ext <;> simp
      rw [typeAABoxModule_act, typeAABoxModule_act, typeAABoxModule_act,
        typeAABoxAct_cone_sumElim hC, he, he]
      simp [add_comm])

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
of the underlying right module of `M`; it is a chain map for the box tensor differentials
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
  · rw [(hMm.matrix (X ⊕ X')).twistedLeftAct_eq_zero _ hn (l := Fin.rev l) hb]
    rfl
  -- With one left input, every operation `m_{1,1,k}` with `k ≥ 1` vanishes on the unit, and
  -- `m_{1,1,0}` sees only the component of `Sum.elim φ 0` at `inr z`, which is `0`.
  rw [UngradedAInfinityBimodule.twistedLeftAct_def]
  by_cases hfin : (Function.support fun k => ungradedBimoduleLeftFamily (Mm.matrix (X ⊕ X')).act k
      (fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) n).Finite
  · rw [finsum_eq_sum _ hfin, _root_.sum_apply, LinearMap.sum_apply, Finset.sum_apply]
    refine sum_eq_zero fun k _ => ?_
    rw [ungradedBimoduleLeftFamily_apply, UngradedAInfinityBimodule.matrix_act,
      UngradedAInfinityBimodule.matrixAct_apply]
    refine sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Fin.last_zero] at hx
        rw [hx, Sum.elim_inr, Pi.zero_apply, map_zero]
      · have := l.isLt
        rw [hMm.act_eq_zero_of_left (by omega) _ hb, LinearMap.zero_apply]
    · rfl
  · rw [finsum_of_infinite_support hfin, _root_.zero_apply, LinearMap.zero_apply, Pi.zero_apply]

end TypeDStructure

end TauCeti
