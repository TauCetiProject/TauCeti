/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.LTensor
public import TauCeti.LowDimTopology.Bordered.TypeA.OneStrand
import TauCeti.LinearAlgebra.Multilinear.TensorProduct

/-!
# The module of three points tensored with a second algebra

Let `M` be a matching on a finite linearly ordered set, `A` the matched summand with one strand,
and `k < i < j` three points such that `i` is the only point strictly between `k` and `j` and `k`
and `j` are matched. The one-generator module of three points
`TauCeti.StrandsAlgebra.threePointTypeA` has the operations
`m_{n+3}(x, a₀, …, aₙ₊₁) = p(a₀) q(a₁) ⋯ q(aₙ) r(aₙ₊₁) x`, where `p`, `q` and `r` are the
coordinates of the chords `ρ_ij`, `ρ_kj` and `ρ_ki`. For a second differential algebra `B`, the
`A∞` module `B ⊗ R` over `A ⊗ B` (`TauCeti.UngradedAInfinityRightModule.lTensor`) is the one whose
box tensor products with type `DD` structures over `A` and `B` give type `D` structures over `B`
(`TauCeti.LowDimTopology.Bordered.TypeA.TypeDD`).

This file computes its operations on general inputs, not only pure tensors. Reading each coordinate
in the first factor of `A ⊗ B` gives the map `a ⊗ b ↦ p(a) b` from `A ⊗ B` to `B`, and likewise
for `q` and `r`; then

`m_{n+3}(b₀ ⊗ x, u₀, …, uₙ₊₁) = b₀ p(u₀) q(u₁) ⋯ q(uₙ) r(uₙ₊₁) ⊗ x`,

the product being taken in `B` in this order
(`TauCeti.StrandsAlgebra.threePointTypeA_lTensor_act_add_two_tmul`). So the operations of arity at
least four vanish as soon as the input `u₁` has no component along `ρ_kj` in its first factor
(`TauCeti.StrandsAlgebra.threePointTypeA_lTensor_act_add_three_eq_zero`). For a type `DD` structure
whose coefficients never involve `ρ_kj` on the side of `A`, the operations of the matrix module
of `B ⊗ R` therefore vanish from arity four on along its coefficients
(`TauCeti.StrandsAlgebra.threePointTypeA_lTensor_matrixAct_eq_zero`), although neither the module
of three points nor, in general, the type `DD` structure is bounded. This is the finiteness the box
tensor product `TauCeti.TypeDStructure.typeABoxTypeD` needs.

## Main results

* `TauCeti.StrandsAlgebra.threePointTypeA_lTensor_act_add_two_tmul`: the higher operations of
  `B ⊗ R`.
* `TauCeti.StrandsAlgebra.threePointTypeA_lTensor_act_add_three_eq_zero`: they vanish when the
  second input has no `ρ_kj`-component.
* `TauCeti.StrandsAlgebra.threePointTypeA_lTensor_matrixAct_eq_zero`: the operations of the matrix
  module vanish from arity four on along matrices whose second entry has no `ρ_kj`-component.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.3
  (box tensor products of type `A` modules with type `DD` structures).
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace StrandsAlgebra

variable {R α β : Type*} [CommRing R] [CharP R 2] [LinearOrder α] [Fintype α] [DecidableEq β]
  {M : α → β} {k i j : α} {hki : k < i} {hij : i < j} {hM : M k = M j}
  {hbetween : ∀ m, k < m → m < j → m = i} {B : Type*} [Ring B] [Algebra R B] {dB : B →ₗ[R] B}
  (hB : IsUngradedDGAlgebra dB)

/-- **The higher operations of `B ⊗ R` for the module of three points** `k < i < j`. Writing
`p`, `q` and `r` for the coordinates of `ρ_ij`, `ρ_kj` and `ρ_ki`, each read in the first factor of
`A ⊗ B` as the map `a ⊗ b ↦ p(a) b` to `B`, the operation
`m_{n+3}(b₀ ⊗ x, u₀, …, uₙ₊₁)` is `b₀ p(u₀) q(u₁) ⋯ q(uₙ) r(uₙ₊₁) ⊗ x`. -/
theorem threePointTypeA_lTensor_act_add_two_tmul (n : ℕ)
    (u : Fin (n + 2) → matchedSummand R M 1 ⊗[R] B) (b₀ : B) (x : R) :
    ((threePointTypeA R M hki hij hM hbetween).lTensor hB).act (n + 2) u (b₀ ⊗ₜ[R] x) =
      (b₀ * TensorProduct.lid R B ((oneStrandChordCoord R M hij).rTensor B (u 0)) *
        (List.ofFn fun l : Fin n => TensorProduct.lid R B
          ((oneStrandChordCoord R M (hki.trans hij)).rTensor B (u l.succ.castSucc))).prod *
        TensorProduct.lid R B ((oneStrandChordCoord R M hki).rTensor B
          (u (Fin.last (n + 1))))) ⊗ₜ[R] x := by
  -- The coordinate read at each input, as a map `A ⊗ B → B`.
  let c : Fin (n + 2) → matchedSummand R M 1 ⊗[R] B →ₗ[R] B :=
    Fin.cons (TensorProduct.lid R B ∘ₗ (oneStrandChordCoord R M hij).rTensor B)
      (Fin.snoc (fun _ : Fin n => TensorProduct.lid R B ∘ₗ
        (oneStrandChordCoord R M (hki.trans hij)).rTensor B)
        (TensorProduct.lid R B ∘ₗ (oneStrandChordCoord R M hki).rTensor B))
  have hc : ∀ v : Fin (n + 2) → matchedSummand R M 1 ⊗[R] B,
      (List.ofFn fun l => c l (v l)).prod =
        TensorProduct.lid R B ((oneStrandChordCoord R M hij).rTensor B (v 0)) *
        (List.ofFn fun l : Fin n => TensorProduct.lid R B
          ((oneStrandChordCoord R M (hki.trans hij)).rTensor B (v l.succ.castSucc))).prod *
        TensorProduct.lid R B ((oneStrandChordCoord R M hki).rTensor B (v (Fin.last (n + 1)))) :=
    fun v => by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ', List.prod_concat, ← mul_assoc]
      simp [c, ← Fin.succ_last]
  -- A product of scalar multiples in `B` is the product of the scalars times the product.
  have hsmul (s : Fin (n + 2) → R) (b : Fin (n + 2) → B) :
      (List.ofFn fun l => s l • b l).prod = (∏ l, s l) • (List.ofFn b).prod := by
    simpa using (MultilinearMap.mkPiAlgebraFin R (n + 2) B).map_smul_univ s b
  have h := MultilinearMap.map_apply_eq_map_apply_of_tmul
    (f := ((threePointTypeA R M hki hij hM hbetween).lTensor hB).act (n + 2))
    (g := (MultilinearMap.mkPiAlgebraFin R (n + 2) B).compLinearMap c)
    (LinearMap.applyₗ (b₀ ⊗ₜ[R] x)) ((TensorProduct.mk R B R).flip x ∘ₗ LinearMap.mulLeft R b₀)
    (fun a b => by
      -- On pure tensors both sides are `b₀ b₀' ⋯ ⊗ x` times the product of the coordinates.
      have hca : ∀ l, c l (a l ⊗ₜ[R] b l) =
          (Fin.cons (oneStrandChordCoord R M hij) (Fin.snoc
            (fun _ : Fin n => oneStrandChordCoord R M (hki.trans hij))
            (oneStrandChordCoord R M hki)) : Fin (n + 2) → Module.Dual R _) l (a l) • b l := by
        intro l
        refine Fin.cases ?_ (fun l => Fin.lastCases ?_ (fun l => ?_) l) l <;> simp [c]
      have hprod : (∏ l, (Fin.cons (oneStrandChordCoord R M hij) (Fin.snoc
            (fun _ : Fin n => oneStrandChordCoord R M (hki.trans hij))
            (oneStrandChordCoord R M hki)) : Fin (n + 2) → Module.Dual R _) l (a l)) =
          oneStrandChordCoord R M hij (a 0) *
            (∏ l : Fin n, oneStrandChordCoord R M (hki.trans hij) (a l.succ.castSucc)) *
            oneStrandChordCoord R M hki (a (Fin.last (n + 1))) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
        simp [← Fin.succ_last, mul_assoc]
      simp only [LinearMap.applyₗ_apply_apply, UngradedAInfinityRightModule.lTensor_act_tmul_tmul,
        threePointTypeA_act_add_two_apply, Nat.add_eq_zero_iff, two_ne_zero, and_false,
        ↓reduceIte, add_zero, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.flip_apply, TensorProduct.mk_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebraFin_apply, hca, hsmul, hprod, mul_smul_comm,
        TensorProduct.smul_tmul, smul_eq_mul]) u
  simpa only [LinearMap.applyₗ_apply_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply, hc, mul_assoc]
    using h

/-- **The operations of `B ⊗ R` of arity at least four vanish along inputs without `ρ_kj`.** If
the second input `u₁` of `m_{n+4}` has no component along `ρ_kj` in its first factor, the
operation vanishes, whatever the other inputs. -/
theorem threePointTypeA_lTensor_act_add_three_eq_zero (n : ℕ)
    (u : Fin (n + 3) → matchedSummand R M 1 ⊗[R] B)
    (hu : TensorProduct.lid R B ((oneStrandChordCoord R M (hki.trans hij)).rTensor B (u 1)) = 0) :
    ((threePointTypeA R M hki hij hM hbetween).lTensor hB).act (n + 3) u = 0 := by
  refine LinearMap.ext fun v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul b₀ x =>
    rw [threePointTypeA_lTensor_act_add_two_tmul hB (n + 1), LinearMap.zero_apply,
      List.ofFn_succ, List.prod_cons]
    simp [hu]
  | add v w hv hw => simp [hv, hw]

/-- **The operations of the matrix module of `B ⊗ R` vanish from arity four on** along matrices
whose second entry has no component along `ρ_kj` in its first factor. In particular they vanish,
for `n ≥ 3`, along the coefficients of a type `DD` structure over `A` and `B` none of whose
coefficients involves `ρ_kj` on the side of `A`. -/
theorem threePointTypeA_lTensor_matrixAct_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Matrix Y Y (matchedSummand R M 1 ⊗[R] B))
    (hF : ∀ x y, TensorProduct.lid R B
      ((oneStrandChordCoord R M (hki.trans hij)).rTensor B (F ⟨1, by omega⟩ x y)) = 0) :
    ((threePointTypeA R M hki hij hM hbetween).lTensor hB).matrixAct Y n F = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 3 := ⟨n - 3, by omega⟩
  refine LinearMap.ext fun φ => funext fun z => ?_
  rw [UngradedAInfinityRightModule.matrixAct_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [threePointTypeA_lTensor_act_add_three_eq_zero hB n _ (hF _ _), LinearMap.zero_apply,
    ite_self]

end StrandsAlgebra

end TauCeti
