/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.BaseChange
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Chevalley.Transport
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Weyl automorphisms of a rational Chevalley Lie algebra

Let `P` be a finite integral root pairing with a table `c` of Chevalley constants, and let `L` be
the rational Chevalley Lie algebra over the full cocharacter lattice `Y`, with root vectors `eᵢ`
and Cartan vectors `H_y`. For every root `i` the vectors `(H_{αᵢ∨}, eᵢ, e_{-i})` form an `sl₂`
triple, and `ad eᵢ` is nilpotent on `L`. The Weyl automorphism `wᵢ` of the triple
satisfies

```text
wᵢ H_y = H_{sᵢ y},    wᵢ eⱼ = ± e_{sᵢ j}.
```

Here `sᵢ` is the coreflection on `Y` and the reflection on the roots. The lattice
`Y` need not have finite rank and the coroots need not span it.

The first formula shows that `wᵢ eⱼ` is a multiple `a • e_{sᵢ j}`. The Chevalley involution
exchanges `eᵢ` with `-e_{-i}`, so it commutes with `wᵢ`, and therefore `wᵢ e_{-j}` is the multiple
of `e_{-sᵢ j}` by the same scalar. The bracket of the two is `a² • H_{sᵢ αⱼ∨}`, so `a² = 1`.

The sign argument follows `TauCeti.IsChevalleySystem.weylAut_apply_eq_or_eq_neg` and
`TauCeti.IsChevalleySystem.aut_apply_eq_or_eq_neg`, which treat a Chevalley system in a Lie algebra
with nondegenerate Killing form. It is adapted here to the full cocharacter lattice, for which the
Lie algebra can have a center.

## Main results

* `RootPairing.ChevalleyLieAlgebra.rootWeylAut`: the Weyl automorphism of a root.
* `RootPairing.ChevalleyLieAlgebra.rootWeylAut_tmul_cartan`,
  `RootPairing.ChevalleyLieAlgebra.rootWeylAut_tmul_root_eq_or_eq_neg`: the two formulas.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 3.
* R. W. Carter, *Simple Groups of Lie Type*, §6.4.
-/

public section

open LieAlgebra TauCeti Module Set
open scoped TensorProduct

namespace RootPairing.ChevalleyLieAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants)

local notation "Lℚ" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c
local notation "e[" i "]" => ((1 : ℚ) ⊗ₜ[ℤ] root c i : Lℚ)
local notation "H[" y "]" => ((1 : ℚ) ⊗ₜ[ℤ] cartan c y : Lℚ)

/-! ### The Weyl automorphism of a root -/

variable (i : ι)

/-- The **Weyl automorphism of a root** `i` of the rational Chevalley Lie algebra:
`exp (ad eᵢ) ∘ exp (ad (-e_{-i})) ∘ exp (ad eᵢ)`. -/
noncomputable def rootWeylAut : Lℚ ≃ₗ⁅ℚ⁆ Lℚ :=
  weylAut (isSl2Triple_tmul_root c ℚ i) (isNilpotent_ad_tmul_root c i).exists_pow_apply_eq_zero
    (isNilpotent_ad_tmul_root c (P.reflectionPerm i i)).exists_pow_apply_eq_zero

/-- The Weyl automorphism of a root is that of its `sl₂` triple. -/
theorem rootWeylAut_def : rootWeylAut c i =
    weylAut (isSl2Triple_tmul_root c ℚ i) (isNilpotent_ad_tmul_root c i).exists_pow_apply_eq_zero
      (isNilpotent_ad_tmul_root c (P.reflectionPerm i i)).exists_pow_apply_eq_zero := (rfl)

/-- **The Weyl automorphism of a root acts on the Cartan vectors by the coreflection.** -/
@[simp]
theorem rootWeylAut_tmul_cartan (y : Y) :
    rootWeylAut c i H[y] = H[P.coreflection i y] := by
  rw [rootWeylAut_def, weylAut_apply_of_lie_eq_smul _ _ _ (tmul_cartan_lie_tmul_root c y i)
    (tmul_cartan_lie_tmul_root_reflectionPerm c y i), P.coreflection_apply]
  simp [TensorProduct.tmul_sub, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

private theorem exists_rootWeylAut_tmul_root_eq_smul (j : ι) :
    ∃ a : ℚ, rootWeylAut c i e[j] = a • e[P.reflectionPerm i j] := by
  refine exists_eq_smul_tmul_root_of_forall_cartan_lie c fun y ↦ ?_
  rw [rootWeylAut_def, lie_weylAut_apply _ _ _ (tmul_cartan_lie_tmul_root c y i)
    (tmul_cartan_lie_tmul_root_reflectionPerm c y i) (tmul_cartan_lie_tmul_root c y j)
    (tmul_cartan_lie_tmul_root c (P.coroot i) j), P.root_reflectionPerm, P.reflection_apply_root,
    P.root_coroot_eq_pairing]
  congr 1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem rootWeylAut_tmul_root_reflectionPerm {j : ι} {a : ℚ}
    (h : rootWeylAut c i e[j] = a • e[P.reflectionPerm i j]) :
    rootWeylAut c i e[P.reflectionPerm j j] =
      a • e[P.reflectionPerm i (P.reflectionPerm j j)] := by
  let ω : Lℚ →ₗ⁅ℚ⁆ Lℚ := ((chevalleyInvolution c).baseChange ℚ).toLieHom
  have hω (k : ι) : ω e[k] = -e[P.reflectionPerm k k] := by
    simp [ω, TensorProduct.tmul_neg]
  have hc : ω (rootWeylAut c i e[j]) = rootWeylAut c i (ω e[j]) :=
    ω.map_weylAut _ _ _ (hω i) (by rw [hω, P.reflectionPerm_reflectionPerm_self]) _
  simp only [h, map_smul, hω, map_neg, smul_neg, neg_inj] at hc
  rw [← hc, P.reflectionPerm_reflectionPerm_self_right]

/-- **The Weyl automorphism of a root permutes the root vectors up to sign**: it sends `eⱼ` to
`e_{sᵢ j}` or to `-e_{sᵢ j}`. -/
theorem rootWeylAut_tmul_root_eq_or_eq_neg (j : ι) :
    rootWeylAut c i e[j] = e[P.reflectionPerm i j] ∨
      rootWeylAut c i e[j] = -e[P.reflectionPerm i j] := by
  obtain ⟨a, ha⟩ := exists_rootWeylAut_tmul_root_eq_smul c i j
  have h := congrArg (rootWeylAut c i) (tmul_root_lie_tmul_root_reflectionPerm c j)
  rw [LieEquiv.map_lie, ha, rootWeylAut_tmul_root_reflectionPerm c i ha, rootWeylAut_tmul_cartan,
    P.reflectionPerm_reflectionPerm_self_right, ← P.coroot_reflectionPerm] at h
  have hs (x y : Lℚ) : ⁅a • x, a • y⁆ = a • a • ⁅x, y⁆ :=
    (smul_lie a x (a • y)).trans (congrArg (a • ·) (lie_smul a x y))
  simp only [hs, tmul_root_lie_tmul_root_reflectionPerm, smul_smul] at h
  have ha' : a * a = 1 :=
    smul_left_injective ℚ (tmul_cartan_coroot_ne_zero c ℚ _) (h.trans (one_smul ℚ _).symm)
  rcases mul_self_eq_one_iff.mp ha' with rfl | rfl
  · exact .inl (by rw [ha, one_smul])
  · exact .inr (by rw [ha, neg_one_smul])

end RootPairing.ChevalleyLieAlgebra
