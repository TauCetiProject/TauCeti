/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Cone
public import TauCeti.LowDimTopology.Bordered.TypeA.Homology

/-!
# The exact triangle of the box tensor product with a mapping cone

A homomorphism `F` from a type `D` structure `N` to a type `D` structure `N'` has a mapping cone
`TauCeti.TypeDStructure.cone`, the type `D` structure on the generators `X ⊕ X'` with coefficient
matrix `fromBlocks δ F 0 δ'`. Pairing with a type `A` module `M` turns it into the mapping cone of
the chain map `T_F : M ⊠ N → M ⊠ N'` induced by `F` (`TauCeti.TypeDStructure.typeABoxMap`), whose
homology fits into an exact triangle. This is how bordered Floer homology deduces exact triangles
of Floer homology, such as the surgery exact triangle, from homotopy equivalences of type `D`
structures with mapping cones.

* **The box tensor differential of a mapping cone.** On a row vector `Sum.elim a b` with
  components `a : X → M` and `b : X' → M`, the box tensor differential of the cone is
  `Sum.elim (∂ a) (T_F a + ∂' b)`, when the operations of the matrix module of `X ⊕ X'` along
  `fromBlocks δ F 0 δ'` vanish from some arity on
  (`TauCeti.TypeDStructure.typeABoxDifferential_cone_sumElim`). When `N` and `N'` are bounded, it
  squares to zero, so `T_F` is a chain map
  (`TypeDStructure.typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_isBounded`).
* **The box tensor product over the idempotents.** A row vector lies in `M ⊗ cone F` exactly when
  its two components lie in `M ⊗ N` and `M ⊗ N'`
  (`TauCeti.TypeDStructure.mem_typeABoxTensor_cone_iff`), so
  `M ⊗ cone F ≃ (M ⊗ N) × (M ⊗ N')` (`TauCeti.TypeDStructure.typeABoxTensorConeEquiv`). For a
  strictly unital bounded module whose idempotents are cycles, over a ring of characteristic two,
  this identifies the box tensor differential of the cone with the mapping cone
  `LinearMap.mappingCone` of the restriction of `T_F` to the box tensor products over the
  idempotents (`TauCeti.TypeDStructure.typeABoxTensorMap`)
  (`TauCeti.TypeDStructure.typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential`).
* **The exact triangle.** Consequently the maps induced on homology by `T_F`, by the inclusion
  `b ↦ Sum.elim 0 b` of `M ⊗ N'` into `M ⊗ cone F`
  (`TauCeti.TypeDStructure.typeABoxTensorConeInr`), and by the projection `φ ↦ φ ∘ Sum.inl` of
  `M ⊗ cone F` onto `M ⊗ N` (`TauCeti.TypeDStructure.typeABoxTensorConeFst`) form an exact triangle

  `H(M ⊠ N) → H(M ⊠ N') → H(M ⊠ cone F) → H(M ⊠ N)`

  (`TauCeti.TypeDStructure.exact_typeABoxTensor_cone`), by the exact triangle of a mapping cone of
  differential modules (`LinearMap.exact_homologyMap_homologyMap_inr`).
* **Structures homotopy equivalent to a cone.** If a type `D` structure `N''` is homotopy
  equivalent to the cone, by homomorphisms `P₀ : N'' → cone F` and `Q₀ : cone F → N''` with
  `∂H₀ = P₀ Q₀ + 1` and `∂H₀' = Q₀ P₀ + 1`, the homology of `M ⊠ N''` takes the place of that of
  the cone (`TauCeti.TypeDStructure.typeABoxTensorHomologyEquiv`): the maps induced by `T_F`, by
  `T_{Q₀}` after the inclusion, and by the projection after `T_{P₀}` form an exact triangle
  `H(M ⊠ N) → H(M ⊠ N') → H(M ⊠ N'') → H(M ⊠ N)`
  (`TauCeti.TypeDStructure.exact_typeABoxTensor_of_homotopyEquiv_cone`).

The bounded module hypothesis, that the operations `m_{k+1}` of `M` vanish for large `k`, makes the
box tensor products with every type `D` structure finite sums; the type `D` structures need not be
bounded, as for the type `D` structure of the `∞`-framed solid torus, whose generator carries a
coefficient of itself.

## Main definitions

* `TauCeti.TypeDStructure.typeABoxTensorConeEquiv`: `M ⊗ cone F ≃ (M ⊗ N) × (M ⊗ N')`.
* `TauCeti.TypeDStructure.typeABoxTensorConeInr`, `TauCeti.TypeDStructure.typeABoxTensorConeFst`:
  the inclusion of `M ⊗ N'` into `M ⊗ cone F` and the projection of `M ⊗ cone F` onto `M ⊗ N`.

## Main results

* `TauCeti.TypeDStructure.typeABoxDifferential_cone_sumElim`: the box tensor differential of a
  mapping cone.
* `TauCeti.TypeDStructure.typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential`: over the
  idempotents it is the mapping cone of `T_F`.
* `TauCeti.TypeDStructure.exact_typeABoxTensor_cone`: the exact triangle of homologies.
* `TauCeti.TypeDStructure.exact_typeABoxTensor_of_homotopyEquiv_cone`: the exact triangle for a
  type `D` structure homotopy equivalent to the cone.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (the box tensor product and its functoriality) and Chapter 11 (the surgery exact
  triangle, deduced from a homotopy equivalence of type `D` structures with a mapping cone).
* C. Weibel, *An Introduction to Homological Algebra*, Section 1.5 (mapping cones and their long
  exact sequences).
-/

public section

open Finset

namespace TauCeti

namespace TypeDStructure

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X X' : Type*} [Fintype X] [Fintype X']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {Mm : UngradedAInfinityRightModule d M} {F : Matrix X X' A} {hF : F ∈ morphisms N N'}
  {hF' : morphismDifferential N N' F = 0}

/-! ### The box tensor differential of a mapping cone -/

section Differential

variable [DecidableEq X] [DecidableEq X'] {K : ℕ}

/-- **The box tensor differential of a mapping cone.** When the operations of the matrix module of
`X ⊕ X'` along `fromBlocks δ F 0 δ'` vanish from some arity on, the box tensor differential of the
mapping cone of `F` sends the row vector `Sum.elim a b` to `Sum.elim (∂ a) (T_F a + ∂' b)`. -/
theorem typeABoxDifferential_cone_sumElim
    (hK : ∀ n, K ≤ n →
      (Mm.matrixAct (X ⊕ X') n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0)
    (a : X → M) (b : X' → M) :
    (cone N N' F hF hF').typeABoxDifferential Mm (Sum.elim a b) =
      Sum.elim (N.typeABoxDifferential Mm a)
        (typeABoxMap N N' Mm F a + N'.typeABoxDifferential Mm b) := by
  have hC : ∀ n, K ≤ n →
      ((Mm.matrix (X ⊕ X')).act n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 :=
    fun n hn => by rw [UngradedAInfinityRightModule.matrix_act]; exact hK n hn
  funext w
  rcases w with z | z
  · rw [typeABoxDifferential_def, cone_coeff, twistedDifferential_fromBlocks_apply_inl hC,
      Sum.elim_comp_inl, Sum.elim_inl]
  · rw [typeABoxDifferential_def, cone_coeff, twistedDifferential_fromBlocks_apply_inr hC,
      Sum.elim_inr, Pi.add_apply]

/-- **The box tensor differential of a mapping cone, for a bounded module.** If the operations
`m_{k+1}` of `M` vanish for `k ≥ K`, the box tensor differential of the mapping cone of `F` sends
`Sum.elim a b` to `Sum.elim (∂ a) (T_F a + ∂' b)`. -/
theorem typeABoxDifferential_cone_sumElim_of_act_eq_zero (hK : ∀ n, K ≤ n → Mm.act n = 0)
    (a : X → M) (b : X' → M) :
    (cone N N' F hF hF').typeABoxDifferential Mm (Sum.elim a b) =
      Sum.elim (N.typeABoxDifferential Mm a)
        (typeABoxMap N N' Mm F a + N'.typeABoxDifferential Mm b) :=
  typeABoxDifferential_cone_sumElim (K := K) (fun n hn => by
    rw [Mm.matrixAct_eq_zero_of_act_eq_zero _ (hK n hn), zero_apply]) a b

/-- **The operations vanish along the coefficients of a bounded mapping cone from some arity on**:
if the mapping cone of `F` is bounded, then for each module, `m_{n+1}(·, C, …, C)` vanishes for
large `n`, where `C = fromBlocks δ F 0 δ'`. -/
theorem IsBounded.exists_matrixAct_fromBlocks_eq_zero (hC : (cone N N' F hF hF').IsBounded)
    (Mm : UngradedAInfinityRightModule d M) :
    ∃ K, ∀ n, K ≤ n →
      (Mm.matrixAct (X ⊕ X') n fun _ => Matrix.fromBlocks N.coeff F 0 N'.coeff) = 0 := by
  obtain ⟨K, hK⟩ := hC.exists_matrixAct_eq_zero
  exact ⟨K, by simpa only [cone_coeff] using hK Mm⟩

/-- **A homomorphism of bounded type `D` structures induces a chain map of box tensor products.**
Over a ring of characteristic two, if the iterates of `N` and `N'` vanish eventually and `∂F = 0`,
then `∂' ∘ T_F = T_F ∘ ∂`, whatever the operations of `M`: the box tensor differential of the
mapping cone of `F` squares to zero, and this is its component from `N` to `N'`. -/
theorem typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_isBounded [CharP R 2]
    (hN : N.IsBounded) (hN' : N'.IsBounded) (hF' : morphismDifferential N N' F = 0) (φ : X → M) :
    N'.typeABoxDifferential Mm (typeABoxMap N N' Mm F φ) =
      typeABoxMap N N' Mm F (N.typeABoxDifferential Mm φ) := by
  rw [← morphismDifferential_withUnitIdem] at hF'
  have hC := isBounded_cone_withUnitIdem hN hN' hF'
  obtain ⟨K, hK⟩ := hC.exists_matrixAct_fromBlocks_eq_zero Mm
  have h (a : X → M) (b : X' → M) := typeABoxDifferential_cone_sumElim
    (hF := mem_morphisms_withUnitIdem N N' F) (hF' := hF') hK a b
  have hsq := typeABoxDifferential_typeABoxDifferential_of_isBounded _ Mm hC (Sum.elim φ 0)
  rw [h, h, map_zero, add_zero] at hsq
  have hz := congrArg (· ∘ Sum.inr) hsq
  simp only [Sum.elim_comp_inr, typeABoxDifferential_withUnitIdem, typeABoxMap_withUnitIdem] at hz
  exact ((add_eq_zero_iff_eq_of_charTwo R).mp hz).symm

end Differential

/-! ### The box tensor product of a mapping cone over the idempotents -/

/-- A row vector lies in the box tensor product of `M` with the mapping cone of `F` over the
idempotents exactly when its components on `X` and on `X'` lie in `M ⊗ N` and `M ⊗ N'`. -/
theorem mem_typeABoxTensor_cone_iff {φ : X ⊕ X' → M} :
    φ ∈ (cone N N' F hF hF').typeABoxTensor Mm ↔
      φ ∘ Sum.inl ∈ N.typeABoxTensor Mm ∧ φ ∘ Sum.inr ∈ N'.typeABoxTensor Mm := by
  simp [Sum.forall]

variable (N N' Mm F hF hF') in
/-- The box tensor product of `M` with the mapping cone of `F` over the idempotents is the product
`(M ⊗ N) × (M ⊗ N')`, by the components of a row vector on `X` and on `X'`. -/
noncomputable def typeABoxTensorConeEquiv :
    (cone N N' F hF hF').typeABoxTensor Mm ≃ₗ[R] N.typeABoxTensor Mm × N'.typeABoxTensor Mm where
  toFun φ := (⟨φ.val ∘ Sum.inl, (mem_typeABoxTensor_cone_iff.1 φ.property).1⟩,
    ⟨φ.val ∘ Sum.inr, (mem_typeABoxTensor_cone_iff.1 φ.property).2⟩)
  invFun x := ⟨Sum.elim x.1 x.2, mem_typeABoxTensor_cone_iff.2 ⟨x.1.property, x.2.property⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext (Sum.elim_comp_inl_inr φ.val)
  right_inv _ := rfl

@[simp]
theorem coe_typeABoxTensorConeEquiv_apply_fst (φ : (cone N N' F hF hF').typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv N N' Mm F hF hF' φ).1 : X → M) = φ.val ∘ Sum.inl :=
  (rfl)

@[simp]
theorem coe_typeABoxTensorConeEquiv_apply_snd (φ : (cone N N' F hF hF').typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv N N' Mm F hF hF' φ).2 : X' → M) = φ.val ∘ Sum.inr :=
  (rfl)

@[simp]
theorem coe_typeABoxTensorConeEquiv_symm_apply
    (x : N.typeABoxTensor Mm × N'.typeABoxTensor Mm) :
    ((typeABoxTensorConeEquiv N N' Mm F hF hF').symm x : X ⊕ X' → M) = Sum.elim x.1 x.2 :=
  (rfl)

variable (N N' Mm F hF hF') in
/-- The inclusion `b ↦ Sum.elim 0 b` of `M ⊗ N'` into the box tensor product of `M` with the
mapping cone of `F` over the idempotents. -/
noncomputable def typeABoxTensorConeInr :
    N'.typeABoxTensor Mm →ₗ[R] (cone N N' F hF hF').typeABoxTensor Mm :=
  (typeABoxTensorConeEquiv N N' Mm F hF hF').symm.toLinearMap ∘ₗ
    LinearMap.inr R (N.typeABoxTensor Mm) (N'.typeABoxTensor Mm)

@[simp]
theorem coe_typeABoxTensorConeInr_apply (b : N'.typeABoxTensor Mm) :
    (typeABoxTensorConeInr N N' Mm F hF hF' b : X ⊕ X' → M) = Sum.elim (0 : X → M) b :=
  (rfl)

variable (N N' Mm F hF hF') in
/-- The projection `φ ↦ φ ∘ Sum.inl` of the box tensor product of `M` with the mapping cone of `F`
over the idempotents onto `M ⊗ N`. -/
noncomputable def typeABoxTensorConeFst :
    (cone N N' F hF hF').typeABoxTensor Mm →ₗ[R] N.typeABoxTensor Mm :=
  LinearMap.fst R (N.typeABoxTensor Mm) (N'.typeABoxTensor Mm) ∘ₗ
    (typeABoxTensorConeEquiv N N' Mm F hF hF').toLinearMap

@[simp]
theorem coe_typeABoxTensorConeFst_apply (φ : (cone N N' F hF hF').typeABoxTensor Mm) :
    (typeABoxTensorConeFst N N' Mm F hF hF' φ : X → M) = φ.val ∘ Sum.inl :=
  (rfl)

section StrictUnit

variable [DecidableEq X] [DecidableEq X'] [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0)

/-- **A homomorphism of bounded type `D` structures induces a chain map of box tensor products over
the idempotents**, for a strictly unital module, whatever its operations: `T_F ∘ ∂ = ∂' ∘ T_F`. -/
theorem typeABoxTensorMap_comp_typeABoxTensorDifferential_of_isBounded (hN : N.IsBounded)
    (hN' : N'.IsBounded) (hF : F * N'.idMorphism = F) (hF' : morphismDifferential N N' F = 0) :
    typeABoxTensorMap N N' Mm hMm hι hF ∘ₗ N.typeABoxTensorDifferential hMm hι =
      N'.typeABoxTensorDifferential hMm hι ∘ₗ typeABoxTensorMap N N' Mm hMm hι hF :=
  LinearMap.ext fun φ => Subtype.ext <| by
    simpa using (typeABoxDifferential_typeABoxMap_of_morphismDifferential_eq_zero_of_isBounded
      hN hN' hF' (φ : X → M)).symm

variable {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)

include hK in
/-- **The box tensor product with a mapping cone is the mapping cone of the induced map.** For a
strictly unital module whose operations `m_{k+1}` vanish for `k ≥ K` and whose idempotents are
cycles, over a ring of characteristic two, the identification
`M ⊗ cone F ≃ (M ⊗ N) × (M ⊗ N')` carries the box tensor differential of the cone to the mapping
cone `(a, b) ↦ (-∂ a, T_F a + ∂' b)` of `T_F`. -/
theorem typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential :
    (typeABoxTensorConeEquiv N N' Mm F hF hF').toLinearMap ∘ₗ
        (cone N N' F hF hF').typeABoxTensorDifferential hMm hι =
      LinearMap.mappingCone (N.typeABoxTensorDifferential hMm hι)
          (N'.typeABoxTensorDifferential hMm hι)
          (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF)) ∘ₗ
        (typeABoxTensorConeEquiv N N' Mm F hF hF').toLinearMap := by
  refine LinearMap.ext fun φ => ?_
  have hφ : φ.val = Sum.elim (φ.val ∘ Sum.inl) (φ.val ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr φ.val).symm
  have h := typeABoxDifferential_cone_sumElim_of_act_eq_zero (hF := hF) (hF' := hF') hK
    (φ.val ∘ Sum.inl) (φ.val ∘ Sum.inr)
  rw [← hφ] at h
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      coe_typeABoxTensorConeEquiv_apply_fst, coe_typeABoxTensorDifferential_apply,
      LinearMap.mappingCone_apply, Submodule.coe_neg]
    rw [h, Sum.elim_comp_inl, neg_eq_self_of_charTwo R]
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      coe_typeABoxTensorConeEquiv_apply_snd, coe_typeABoxTensorDifferential_apply,
      LinearMap.mappingCone_apply, Submodule.coe_add, coe_typeABoxTensorMap_apply]
    rw [h, Sum.elim_comp_inr, coe_typeABoxTensorConeEquiv_apply_fst]

include hK in
/-- The inclusion of `M ⊗ N'` into the box tensor product with the mapping cone is a chain map,
for a strictly unital bounded module. -/
theorem typeABoxTensorConeInr_comp_typeABoxTensorDifferential :
    typeABoxTensorConeInr N N' Mm F hF hF' ∘ₗ N'.typeABoxTensorDifferential hMm hι =
      (cone N N' F hF hF').typeABoxTensorDifferential hMm hι ∘ₗ
        typeABoxTensorConeInr N N' Mm F hF hF' := by
  refine LinearMap.ext fun b => Subtype.ext ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, coe_typeABoxTensorConeInr_apply,
    coe_typeABoxTensorDifferential_apply]
  rw [typeABoxDifferential_cone_sumElim_of_act_eq_zero hK, map_zero, map_zero, zero_add]

include hK in
/-- The projection of the box tensor product with the mapping cone onto `M ⊗ N` is a chain map,
for a strictly unital bounded module. -/
theorem typeABoxTensorConeFst_comp_typeABoxTensorDifferential :
    typeABoxTensorConeFst N N' Mm F hF hF' ∘ₗ
        (cone N N' F hF hF').typeABoxTensorDifferential hMm hι =
      N.typeABoxTensorDifferential hMm hι ∘ₗ typeABoxTensorConeFst N N' Mm F hF hF' := by
  refine LinearMap.ext fun φ => Subtype.ext ?_
  have hφ : φ.val = Sum.elim (φ.val ∘ Sum.inl) (φ.val ∘ Sum.inr) :=
    (Sum.elim_comp_inl_inr φ.val).symm
  simp only [LinearMap.coe_comp, Function.comp_apply, coe_typeABoxTensorConeFst_apply,
    coe_typeABoxTensorDifferential_apply]
  conv_lhs => rw [hφ, typeABoxDifferential_cone_sumElim_of_act_eq_zero hK]
  exact Sum.elim_comp_inl _ _

/-- **The exact triangle of the box tensor product with a mapping cone.** Let `M` be a strictly
unital module whose operations `m_{k+1}` vanish for `k ≥ K`, over a differential algebra whose
idempotents are cycles, over a ring of characteristic two, and let `F` be a homomorphism of type `D`
structures from `N` to `N'`. Then the maps induced on homology by `T_F`, by the inclusion of
`M ⊗ N'` into the box tensor product with the mapping cone of `F`, and by the projection of the
latter onto `M ⊗ N` form an exact triangle
`H(M ⊠ N) → H(M ⊠ N') → H(M ⊠ cone F) → H(M ⊠ N)`: the sequence is exact at each of the three
places. -/
theorem exact_typeABoxTensor_cone :
    Function.Exact
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF'))
        (LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK)) ∧
      Function.Exact
        (LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK))
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK)) ∧
      Function.Exact
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK))
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF')) := by
  have hN := typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero (N := N) hMm hι hK
  have hN' := typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero (N := N') hMm hι hK
  have hC :=
    typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero (N := cone N N' F hF hF') hMm hι hK
  have hT := typeABoxTensorMap_comp_typeABoxTensorDifferential
    (hF := mul_idMorphism hF) hMm hι hK hF'
  have hmodel := LinearMap.mappingCone_comp_self _ hN hN' hT
  -- Transport the exact triangle of the mapping cone of `T_F` along `M ⊗ cone F ≃ M ⊗ N × M ⊗ N'`.
  set E := typeABoxTensorConeEquiv N N' Mm F hF hF'
  set HE := E.homologyEquiv hC hmodel
    (typeABoxTensorConeEquiv_comp_typeABoxTensorDifferential hMm hι hK)
  have hinr : LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF') hN' hC
      (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK) =
      HE.symm.toLinearMap ∘ₗ LinearMap.homologyMap (LinearMap.inr R _ _) hN' hmodel
        (LinearMap.inr_comp_eq_mappingCone_comp_inr _ _) := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eq_comm, LinearEquiv.symm_apply_eq,
      LinearMap.homologyMap_mk, LinearMap.homologyMap_mk, LinearEquiv.homologyEquiv_mk]
    exact congrArg _ (Subtype.ext (E.apply_symm_apply _).symm)
  have hfst : LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF') hC hN
      (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK) =
      LinearMap.homologyMap (LinearMap.fst R _ _) hmodel hN
        (LinearMap.fst_comp_mappingCone _ _) ∘ₗ HE.toLinearMap := by
    refine LinearMap.ext fun c => ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.homologyEquiv_mk,
      LinearMap.homologyMap_mk, LinearMap.homologyMap_mk]
    -- `typeABoxTensorConeFst` is the projection `fst` after the equivalence, by definition.
    rfl
  rw [hinr, hfst]
  exact ⟨LinearEquiv.postcomp_exact_iff_exact.2
      (LinearMap.exact_homologyMap_homologyMap_inr _ hN hN' hT),
    (LinearEquiv.conj_symm_exact_iff_exact _ _ HE).2
      (LinearMap.exact_homologyMap_inr_homologyMap_fst _ hN hN' hT),
    LinearEquiv.precomp_exact_iff_exact.2
      (LinearMap.exact_homologyMap_fst_homologyMap _ hN hN' hT)⟩

end StrictUnit

/-! ### Homotopy equivalent type `D` structures -/

section HomotopyEquiv

variable [DecidableEq X] [DecidableEq X'] [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
  (hι : ∀ s, d (ι s) = 0) {K : ℕ} (hK : ∀ n, K ≤ n → Mm.act n = 0)
  {P : Matrix X X' A} {Q : Matrix X' X A} {H : Matrix X X A} {H' : Matrix X' X' A}

variable {X'' : Type*} [Fintype X''] [DecidableEq X''] {N'' : TypeDStructure d ι X''}
  {P₀ : Matrix X'' (X ⊕ X') A} {Q₀ : Matrix (X ⊕ X') X'' A} {H₀ : Matrix X'' X'' A}
  {H₀' : Matrix (X ⊕ X') (X ⊕ X') A}

/-- **The exact triangle for a type `D` structure homotopy equivalent to a mapping cone.** Let `M`
be a strictly unital module whose operations `m_{k+1}` vanish for `k ≥ K`, over a differential
algebra whose idempotents are cycles, over a ring of characteristic two, and let `F` be a
homomorphism of type `D` structures from `N` to `N'`. Let `N''` be homotopy equivalent to the
mapping cone of `F`, by homomorphisms `P₀` from `N''` to the cone and `Q₀` back, with
`∂H₀ = P₀ Q₀ + 1` and `∂H₀' = Q₀ P₀ + 1`. Then, with `Φ` the isomorphism from the homology of the
box tensor product with the cone to that of `M ⊗ N''` induced by `T_{Q₀}`, the maps induced on
homology by `T_F`, by `Φ` after the inclusion of `M ⊗ N'` into the cone, and by the projection onto
`M ⊗ N` after `Φ⁻¹` form an exact triangle `H(M ⊠ N) → H(M ⊠ N') → H(M ⊠ N'') → H(M ⊠ N)`. -/
theorem exact_typeABoxTensor_of_homotopyEquiv_cone
    (hP₀ : P₀ * (cone N N' F hF hF').idMorphism = P₀)
    (hP₀' : morphismDifferential N'' (cone N N' F hF hF') P₀ = 0)
    (hQ₀ : Q₀ * N''.idMorphism = Q₀)
    (hQ₀' : morphismDifferential (cone N N' F hF hF') N'' Q₀ = 0)
    (hH₀ : H₀ * N''.idMorphism = H₀)
    (hH₀₁ : morphismDifferential N'' N'' H₀ = P₀ * Q₀ + N''.idMorphism)
    (hH₀' : H₀' * (cone N N' F hF hF').idMorphism = H₀')
    (hH₀₂ : morphismDifferential (cone N N' F hF hF') (cone N N' F hF hF') H₀' =
      Q₀ * P₀ + (cone N N' F hF hF').idMorphism) :
    Function.Exact
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF'))
        ((typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).toLinearMap ∘ₗ
          LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK)) ∧
      Function.Exact
        ((typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).toLinearMap ∘ₗ
          LinearMap.homologyMap (typeABoxTensorConeInr N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeInr_comp_typeABoxTensorDifferential hMm hι hK))
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK) ∘ₗ
          (typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).symm.toLinearMap) ∧
      Function.Exact
        (LinearMap.homologyMap (typeABoxTensorConeFst N N' Mm F hF hF')
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
            (typeABoxTensorConeFst_comp_typeABoxTensorDifferential hMm hι hK) ∘ₗ
          (typeABoxTensorHomologyEquiv (cone N N' F hF hF') N'' Mm hMm hι hK hQ₀ hQ₀' hP₀ hP₀'
            hH₀' hH₀₂ hH₀ hH₀₁).symm.toLinearMap)
        (LinearMap.homologyMap (typeABoxTensorMap N N' Mm hMm hι (mul_idMorphism hF))
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm hι hK)
          (typeABoxTensorMap_comp_typeABoxTensorDifferential hMm hι hK hF')) := by
  obtain ⟨h₁, h₂, h₃⟩ := exact_typeABoxTensor_cone (hF' := hF') hMm hι hK
  exact ⟨LinearEquiv.postcomp_exact_iff_exact.2 h₁,
    (LinearEquiv.conj_exact_iff_exact _ _ _).2 h₂, LinearEquiv.precomp_exact_iff_exact.2 h₃⟩

end HomotopyEquiv

end TypeDStructure

end TauCeti
