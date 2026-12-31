/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.SurgeryTriangle
public import TauCeti.LowDimTopology.Bordered.TypeA.Cone
import TauCeti.Algebra.CharP.Two

/-!
# The exact triangle `∞, -1, 0` of box tensor products with the solid-torus type `D` structures

Bordered Floer homology recovers the surgery exact triangle of Heegaard Floer homology for the
fillings of a torus boundary with framings `∞`, `-1` and `0` from a statement about the type `D`
structures of the solid tori: the structure `N_0 = TauCeti.StrandsAlgebra.torusRho₁₂TypeD` of the
`0`-framed solid torus is homotopy equivalent to the mapping cone
`TauCeti.StrandsAlgebra.torusSurgeryCone 0` of the surgery map
`TauCeti.StrandsAlgebra.torusSurgeryMap 0` from `N_∞ = TauCeti.StrandsAlgebra.torusRho₂₃TypeD` to
`N_{-1} = TauCeti.StrandsAlgebra.torusChainTypeD 0`
(`TauCeti.StrandsAlgebra.exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero`). Pairing with
a type `A` module `M` over the torus algebra turns this into an exact triangle of homologies of box
tensor products,

`H(M ⊠ N_∞) → H(M ⊠ N_{-1}) → H(M ⊠ N_0) → H(M ⊠ N_∞)`,

whose first map is induced by the surgery map
(`TauCeti.StrandsAlgebra.exists_exact_typeABoxTensor_torusRho₂₃TypeD_torusChainTypeD_zero`). This
is the exact triangle of a mapping cone
(`TauCeti.TypeDStructure.exact_typeABoxTensor_of_homotopyEquiv_cone`), for a strictly unital type
`A` module whose operations `m_{k+1}` vanish for large `k`. Such a module can be paired with
`N_∞`, which is not bounded: its generator carries the coefficient `ρ₂₃` of itself.

When `M` is the type `A` module of a knot complement, the three box tensor products compute `HF̂`
of the `∞`, `-1` and `0` surgeries on the knot, by the pairing theorem. These are statements about
the algebraic modules and structures: their identification with the invariants defined by
holomorphic curves is not part of this file.

## Main results

* `TauCeti.StrandsAlgebra.exists_exact_typeABoxTensor_torusRho₂₃TypeD_torusChainTypeD_zero`: the
  exact triangle `H(M ⊠ N_∞) → H(M ⊠ N_{-1}) → H(M ⊠ N_0) → H(M ⊠ N_∞)`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 (the surgery exact triangle).
-/

public section

namespace TauCeti

namespace StrandsAlgebra

open PointedMatchedCircle TypeDStructure

variable {R M : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]
  {Mm : UngradedAInfinityRightModule (matchedSummandDifferential R genusOne.pair 1) M}

/-- **The surgery exact triangle `∞, -1, 0` of box tensor products.** Over a ring of characteristic
two, let `M` be a strictly unital type `A` module over the torus algebra whose operations `m_{k+1}`
vanish for `k ≥ K`. Then the map induced on homology by the surgery map from
`N_∞ = torusRho₂₃TypeD` to `N_{-1} = torusChainTypeD 0` extends to an exact triangle
`H(M ⊠ N_∞) → H(M ⊠ N_{-1}) → H(M ⊠ N_0) → H(M ⊠ N_∞)` with `N_0 = torusRho₁₂TypeD`, the box
tensor products being taken over the idempotents. The other two maps are asserted to exist; the
statement does not name them. -/
theorem exists_exact_typeABoxTensor_torusRho₂₃TypeD_torusChainTypeD_zero
    (hMm : Mm.IsStrictlyUnital (oneStrandIdem R genusOne.pair)) {K : ℕ}
    (hK : ∀ n, K ≤ n → Mm.act n = 0) :
    ∃ (u : ((torusChainTypeD R 0).typeABoxTensorDifferential hMm
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)).homology
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK) →ₗ[R]
        ((torusRho₁₂TypeD R).typeABoxTensorDifferential hMm
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)).homology
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK))
      (v : ((torusRho₁₂TypeD R).typeABoxTensorDifferential hMm
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)).homology
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK) →ₗ[R]
        ((torusRho₂₃TypeD R).typeABoxTensorDifferential hMm
          (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)).homology
          (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK)),
      Function.Exact
          (LinearMap.homologyMap
            (typeABoxTensorMap (torusRho₂₃TypeD R) (torusChainTypeD R 0) Mm hMm _
              (mul_idMorphism (torusSurgeryMap_mem_morphisms R 0)))
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK)
            (typeABoxTensorMap_comp_typeABoxTensorDifferential
              hMm _ hK (morphismDifferential_torusSurgeryMap R 0))) u ∧
        Function.Exact u v ∧
        Function.Exact v
          (LinearMap.homologyMap
            (typeABoxTensorMap (torusRho₂₃TypeD R) (torusChainTypeD R 0) Mm hMm _
              (mul_idMorphism (torusSurgeryMap_mem_morphisms R 0)))
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK)
            (typeABoxTensorDifferential_comp_self_eq_zero_of_act_eq_zero hMm _ hK)
            (typeABoxTensorMap_comp_typeABoxTensorDifferential
              hMm _ hK (morphismDifferential_torusSurgeryMap R 0))) := by
  obtain ⟨F, hF, G, hG, hF', hG', hFG, -, -, -, H, hH, hH'⟩ :=
    exists_homotopyEquiv_torusRho₁₂TypeD_torusSurgeryCone_zero R
  -- `F G` is the identity, so the zero morphism is a homotopy from `F G` to the identity.
  have h₀ : (torusRho₁₂TypeD R).morphismDifferential (torusRho₁₂TypeD R) 0 =
      F * G + (torusRho₁₂TypeD R).idMorphism := by
    rw [map_zero, hFG, add_self_eq_zero_of_charTwo R]
  exact ⟨_, _, exact_typeABoxTensor_of_homotopyEquiv_cone hMm _ hK
    (mul_idMorphism hF) hF' (mul_idMorphism hG) hG' (zero_mul _) h₀ (mul_idMorphism hH) hH'⟩

end StrandsAlgebra

end TauCeti
