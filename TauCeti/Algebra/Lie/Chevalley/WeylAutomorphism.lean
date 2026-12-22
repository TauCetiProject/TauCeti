/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.BaseChange
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Chevalley.Reductive
import TauCeti.Algebra.Lie.Chevalley.Transport
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Weyl automorphisms of a rational Chevalley Lie algebra

Let `P` be a finite integral root pairing with a table `c` of Chevalley constants, and let `L` be
the rational Chevalley Lie algebra over the full cocharacter lattice `Y`, with root vectors `eᵢ`
and Cartan vectors `H_y`. For every root `i` the vectors `(H_{αᵢ∨}, eᵢ, e_{-i})` form an `sl₂`
triple, and `eᵢ` acts locally nilpotently on `L`. The Weyl automorphism `wᵢ` of the triple
satisfies

```text
wᵢ H_y = H_{sᵢ y},    wᵢ eⱼ = ± e_{sᵢ j}.
```

Here `sᵢ` is the coreflection on `Y` and the reflection on the roots. The lattice
`Y` need not have finite rank and the coroots need not span it.

The first formula shows that `wᵢ eⱼ` is a multiple `a • e_{sᵢ j}`. The Chevalley involution
exchanges `eᵢ` with `-e_{-i}`, so it commutes with `wᵢ`, and therefore `wᵢ e_{-j}` is the multiple
of `e_{-sᵢ j}` by the same scalar. The bracket of the two is `a² • H_{sᵢ αⱼ∨}`, so `a² = 1`.

## Main results

* `RootPairing.ChevalleyLieAlgebra.isSl2Triple_tmul_root`: the `sl₂` triple of a root.
* `RootPairing.ChevalleyLieAlgebra.exists_ad_tmul_root_pow_apply_eq_zero`: root vectors act
  locally nilpotently.
* `RootPairing.ChevalleyLieAlgebra.eq_smul_tmul_root_of_forall_cartan_lie`: the root spaces are
  one-dimensional.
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

private theorem tmul_cartan_lie_tmul_root (y : Y) (i : ι) :
    ⁅H[y], e[i]⁆ = (P.toLinearMap (P.root i) y : ℚ) • e[i] := by
  rw [Int.cast_smul_eq_zsmul]
  simp [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_smul]

private theorem tmul_root_ne_zero (i : ι) : e[i] ≠ 0 := fun h ↦ by
  simpa using congrArg (fun z ↦ (baseChangeEquiv c ℚ z).2 i) h

private theorem tmul_cartan_coroot_ne_zero (i : ι) : H[P.coroot i] ≠ 0 := fun h ↦ by
  have := tmul_cartan_lie_tmul_root c (P.coroot i) i
  rw [h, zero_lie, P.root_coroot_eq_pairing, P.pairing_same] at this
  exact tmul_root_ne_zero c i ((smul_eq_zero_iff_right (by norm_num)).mp this.symm)

/-- **The `sl₂` triple of a root** in the rational Chevalley Lie algebra. -/
theorem isSl2Triple_tmul_root (i : ι) :
    IsSl2Triple H[P.coroot i] e[i] e[P.reflectionPerm i i] where
  h_ne_zero := tmul_cartan_coroot_ne_zero c i
  lie_e_f := tmul_root_lie_tmul_root_reflectionPerm c i
  lie_h_e_nsmul := tmul_cartan_coroot_lie_tmul_root c i
  lie_h_f_nsmul := tmul_cartan_coroot_lie_tmul_root_reflectionPerm c i

/-! ### Local nilpotence of the root vectors -/

private theorem ad_tmul_root_pow_two_tmul_cartan (i : ι) (y : Y) :
    (ad ℚ Lℚ e[i] ^ 2) H[y] = 0 := by
  have h : ⁅e[i], H[y]⁆ = -((P.toLinearMap (P.root i) y : ℚ) • e[i]) := by
    rw [← lie_skew, tmul_cartan_lie_tmul_root]
  rw [pow_two, _root_.mul_apply_eq_comp, ad_apply, ad_apply, h]
  simp

private theorem exists_ad_pow_apply_tmul_root_eq_zero (i : ι) :
    ∀ (n : ℕ) (j : ι), (∀ k, P.pairing k i < P.pairing j i + 2 * n) →
      ∃ m, (ad ℚ Lℚ e[i] ^ m) e[j] = 0
  | 0, j, h => absurd (h j) (by simp)
  | n + 1, j, h => by
    by_cases h0 : P.root i + P.root j = 0
    · refine ⟨2 + 1, ?_⟩
      rw [pow_succ, _root_.mul_apply_eq_comp, ad_apply]
      have : ⁅e[i], e[j]⁆ = H[P.coroot i] := by
        rw [LieAlgebra.ExtendScalars.bracket_tmul, root_lie_root_of_add_eq_zero c h0, one_mul]
      rw [this, ad_tmul_root_pow_two_tmul_cartan]
    by_cases hmem : P.root i + P.root j ∈ range P.root
    · obtain ⟨k, hk⟩ := hmem
      have hp : P.pairing k i = P.pairing j i + 2 := by
        rw [← P.root_coroot_eq_pairing k i, hk, map_add, LinearMap.add_apply,
          P.root_coroot_eq_pairing, P.root_coroot_eq_pairing, P.pairing_same, add_comm]
      obtain ⟨m, hm⟩ := exists_ad_pow_apply_tmul_root_eq_zero i n k fun l ↦ by
        have := h l
        push_cast at this
        omega
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, _root_.mul_apply_eq_comp, ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        root_lie_root_of_root_eq_add c hk, TensorProduct.tmul_smul, map_zsmul, one_mul, hm,
        smul_zero]
    · refine ⟨1, ?_⟩
      rw [pow_one, ad_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        root_lie_root_of_notMem_of_add_ne_zero c hmem h0, TensorProduct.tmul_zero]

/-- **Root vectors act locally nilpotently** on the rational Chevalley Lie algebra. -/
theorem exists_ad_tmul_root_pow_apply_eq_zero (i : ι) (x : Lℚ) :
    ∃ n, (ad ℚ Lℚ e[i] ^ n) x = 0 := by
  let N := (ad ℚ Lℚ e[i]).maxGenEigenspace 0
  have hN (z : Lℚ) : z ∈ N ↔ ∃ n, (ad ℚ Lℚ e[i] ^ n) z = 0 := by
    simp [N, End.mem_maxGenEigenspace]
  rw [← hN, ← (baseChangeEquiv c ℚ).symm_apply_apply x, ← Prod.mk.eta (p := baseChangeEquiv c ℚ x),
    baseChangeEquiv_symm_apply]
  refine N.add_mem ?_ (N.sum_mem fun j _ ↦ ?_)
  · induction (baseChangeEquiv c ℚ x).1 with
    | tmul a y =>
      rw [LinearMap.baseChange_tmul, ← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul']
      exact N.smul_mem a ((hN _).mpr ⟨2, ad_tmul_root_pow_two_tmul_cartan c i y⟩)
    | add y z hy hz => rw [map_add]; exact N.add_mem hy hz
  · obtain ⟨M, hM⟩ := (finite_range fun k ↦ P.pairing k i).bddAbove
    have hsmul : (baseChangeEquiv c ℚ x).2 j ⊗ₜ[ℤ] root c j =
        (baseChangeEquiv c ℚ x).2 j • e[j] := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine (congrArg (· ∈ N) hsmul).mpr <| N.smul_mem _ ((hN _).mpr
      (exists_ad_pow_apply_tmul_root_eq_zero c i (M - P.pairing j i + 1).toNat j fun k ↦ ?_))
    have hk := hM (mem_range_self k)
    have hj := hM (mem_range_self j)
    omega

/-! ### Root spaces -/

private theorem baseChangeEquiv_tmul_cartan_lie (y : Y) (x : Lℚ) :
    (baseChangeEquiv c ℚ ⁅H[y], x⁆).1 = 0 ∧ ∀ i, (baseChangeEquiv c ℚ ⁅H[y], x⁆).2 i =
      P.toLinearMap (P.root i) y * (baseChangeEquiv c ℚ x).2 i := by
  have hfst (z : ChevalleyLieAlgebra c) : (equivProd c ⁅cartan c y, z⁆).1 = 0 := by
    let f : ChevalleyLieAlgebra c →ₗ[ℤ] Y := (LinearMap.fst ℤ Y (ι →₀ ℤ)) ∘ₗ
      (equivProd c).toLinearMap ∘ₗ (ad ℤ (ChevalleyLieAlgebra c) (cartan c y))
    exact LinearMap.congr_fun (linearMap_ext (f := f) (g := 0) (by simp [f]) (by simp [f])) z
  induction x with
  | tmul a z =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    refine ⟨by rw [baseChangeEquiv_tmul_fst, hfst, TensorProduct.tmul_zero], fun i ↦ ?_⟩
    rw [baseChangeEquiv_tmul_snd_apply, baseChangeEquiv_tmul_snd_apply, equivProd_cartan_lie_snd]
    simp [mul_assoc]
  | add x z hx hz =>
    have h : ⁅H[y], x + z⁆ = ⁅H[y], x⁆ + ⁅H[y], z⁆ := map_add (ad ℚ Lℚ H[y]) x z
    refine ⟨by rw [h, map_add, Prod.fst_add, hx.1, hz.1, add_zero], fun i ↦ ?_⟩
    rw [h, map_add, map_add, Prod.snd_add, Prod.snd_add, add_apply, add_apply, hx.2, hz.2, mul_add]

/-- **The root spaces of the rational Chevalley Lie algebra are lines**: a vector on which every
`H_y` acts by `⟨αᵢ, y⟩` is a multiple of `eᵢ`. -/
theorem eq_smul_tmul_root_of_forall_cartan_lie {i : ι} {x : Lℚ}
    (hx : ∀ y, ⁅H[y], x⁆ = (P.toLinearMap (P.root i) y : ℚ) • x) : ∃ a : ℚ, x = a • e[i] := by
  classical
  refine ⟨(baseChangeEquiv c ℚ x).2 i, (baseChangeEquiv c ℚ).injective (Prod.ext ?_ ?_)⟩
  · have h := (baseChangeEquiv_tmul_cartan_lie c (P.coroot i) x).1
    rw [hx, map_smul, Prod.smul_fst, P.root_coroot_eq_pairing, P.pairing_same] at h
    rw [(smul_eq_zero_iff_right (by norm_num)).mp h]
    simp
  · ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    obtain ⟨y, hy⟩ : ∃ y, P.toLinearMap (P.root j) y ≠ P.toLinearMap (P.root i) y := by
      by_contra! h
      have := P.isPerfPair_toLinearMap
      exact hj (P.root.injective
        ((LinearMap.IsPerfPair.bijective_left P.toLinearMap).1 (LinearMap.ext h)))
    have h := (baseChangeEquiv_tmul_cartan_lie c y x).2 j
    rw [hx, map_smul, Prod.smul_snd, smul_apply, smul_eq_mul] at h
    have h0 : (baseChangeEquiv c ℚ x).2 j = 0 := by
      by_contra h0
      exact hy (by exact_mod_cast (mul_right_cancel₀ h0 h).symm)
    simp [h0, Finsupp.single_eq_of_ne hj]

/-! ### The Weyl automorphism of a root -/

variable (i : ι)

/-- The **Weyl automorphism of a root** `i` of the rational Chevalley Lie algebra:
`exp (ad eᵢ) ∘ exp (ad (-e_{-i})) ∘ exp (ad eᵢ)`. -/
noncomputable def rootWeylAut : Lℚ ≃ₗ⁅ℚ⁆ Lℚ :=
  weylAut (isSl2Triple_tmul_root c i) (exists_ad_tmul_root_pow_apply_eq_zero c i)
    (exists_ad_tmul_root_pow_apply_eq_zero c (P.reflectionPerm i i))

/-- The Weyl automorphism of a root is that of its `sl₂` triple. -/
theorem rootWeylAut_def : rootWeylAut c i =
    weylAut (isSl2Triple_tmul_root c i) (exists_ad_tmul_root_pow_apply_eq_zero c i)
      (exists_ad_tmul_root_pow_apply_eq_zero c (P.reflectionPerm i i)) := (rfl)

private theorem tmul_cartan_lie_tmul_root_reflectionPerm (y : Y) :
    ⁅H[y], e[P.reflectionPerm i i]⁆ =
      -((P.toLinearMap (P.root i) y : ℚ) • e[P.reflectionPerm i i]) := by
  rw [tmul_cartan_lie_tmul_root, P.root_reflectionPerm, P.reflection_apply_self, map_neg,
    LinearMap.neg_apply, Int.cast_neg, neg_smul]

/-- **The Weyl automorphism of a root acts on the Cartan vectors by the coreflection.** -/
@[simp]
theorem rootWeylAut_tmul_cartan (y : Y) :
    rootWeylAut c i H[y] = H[P.coreflection i y] := by
  rw [rootWeylAut_def, weylAut_apply_of_lie_eq_smul _ _ _ (tmul_cartan_lie_tmul_root c y i)
    (tmul_cartan_lie_tmul_root_reflectionPerm c i y), P.coreflection_apply, map_sub, map_zsmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]

private theorem exists_rootWeylAut_tmul_root_eq_smul (j : ι) :
    ∃ a : ℚ, rootWeylAut c i e[j] = a • e[P.reflectionPerm i j] := by
  refine eq_smul_tmul_root_of_forall_cartan_lie c fun y ↦ ?_
  rw [rootWeylAut_def, lie_weylAut_apply _ _ _ (tmul_cartan_lie_tmul_root c y i)
    (tmul_cartan_lie_tmul_root_reflectionPerm c i y) (tmul_cartan_lie_tmul_root c y j)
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
  rw [h, map_smul, hω, hω, map_neg, smul_neg, neg_inj] at hc
  rw [← hc, P.reflectionPerm_reflectionPerm_self_right]

private theorem smul_lie_smul {L : Type*} [LieRing L] [LieAlgebra ℚ L] (a : ℚ) (x y : L) :
    ⁅a • x, a • y⁆ = (a * a) • ⁅x, y⁆ := by
  rw [smul_lie, lie_smul, smul_smul]

/-- **The Weyl automorphism of a root permutes the root vectors up to sign**: it sends `eⱼ` to
`e_{sᵢ j}` or to `-e_{sᵢ j}`. -/
theorem rootWeylAut_tmul_root_eq_or_eq_neg (j : ι) :
    rootWeylAut c i e[j] = e[P.reflectionPerm i j] ∨
      rootWeylAut c i e[j] = -e[P.reflectionPerm i j] := by
  obtain ⟨a, ha⟩ := exists_rootWeylAut_tmul_root_eq_smul c i j
  have h := congrArg (rootWeylAut c i) (tmul_root_lie_tmul_root_reflectionPerm c j)
  rw [LieEquiv.map_lie, ha, rootWeylAut_tmul_root_reflectionPerm c i ha, rootWeylAut_tmul_cartan,
    P.reflectionPerm_reflectionPerm_self_right, ← P.coroot_reflectionPerm] at h
  have h' : (a * a) • ⁅e[P.reflectionPerm i j],
      e[P.reflectionPerm (P.reflectionPerm i j) (P.reflectionPerm i j)]⁆ =
        H[P.coroot (P.reflectionPerm i j)] := (smul_lie_smul a _ _).symm.trans h
  rw [tmul_root_lie_tmul_root_reflectionPerm] at h'
  have ha' : a * a = 1 := by
    have := sub_eq_zero.mpr h'
    rw [← one_smul ℚ H[P.coroot (P.reflectionPerm i j)], smul_smul, mul_one, ← sub_smul,
      smul_eq_zero_iff_left (tmul_cartan_coroot_ne_zero c _)] at this
    exact sub_eq_zero.mp this
  rcases mul_self_eq_one_iff.mp ha' with rfl | rfl
  · exact .inl (by rw [ha, one_smul])
  · exact .inr (by rw [ha, neg_one_smul])

end RootPairing.ChevalleyLieAlgebra
