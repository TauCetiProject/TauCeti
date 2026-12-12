/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Invariance

/-!
# Quasi-isomorphism invariance of the box tensor product in the type `A` module

Let `(A, d)` be a differential algebra over a ring `R` of characteristic two, with idempotent
cycles `ι s`, and let `N` be a type `D` structure over `A` whose coefficients strictly increase a
height `h : X → ℕ` on its generators: `coeff x y ≠ 0` only when `h x < h y`. This file proves that
the box tensor product `M ⊠ N` over the idempotents (`TauCeti.TypeDStructure.typeABoxTensor`), with
strictly unital type `A` modules `M`, carries quasi-isomorphisms of type `A` modules to
quasi-isomorphisms. A morphism `f : M → M'` of `A∞` modules is a *quasi-isomorphism* when its
first component `f₁` induces a bijection between the homologies of the differentials `m₁` and
`m'₁`. This is weaker than being a homotopy equivalence, under which
`TauCeti.TypeDStructure.typeABoxTensorHomologyEquivOfHomOfIsBounded` gives the same conclusion for
every bounded `N`. Quasi-isomorphism invariance is what lets `M ⊠ N` compute a derived tensor
product: replacing the type `A` module by a quasi-isomorphic one does not change the homology.

* **Acyclicity.** If `m₁` is acyclic on `M`, then so is the box tensor differential of `M ⊠ N`
  (`TauCeti.TypeDStructure.ker_le_range_typeABoxTensorDifferential`). The height filters `M ⊠ N`.
  Where a row vector `φ` vanishes on the generators of height `< k`, the box tensor differential at
  a generator `z` of height `k` is `m₁ (φ z)`: a longer path `x₀ → ⋯ → z` of nonzero coefficients
  starts at a generator `x₀` of smaller height, where `φ` vanishes, and the operations of `M` are
  linear in the module input. So a cycle vanishing below height `k` has components of height `k`
  which are cycles of `m₁`, hence boundaries `m₁ p`. Since the idempotents are cycles,
  `m₁ (m₂(p, ι s)) = m₂(m₁ p, ι s)`, and since `m₂(·, ι s)` is a projection for a strictly unital
  module, `m₂(p, ι (idem z))` is a primitive lying in `M ⊠ N`. Subtracting its box tensor
  differential leaves a cycle vanishing below height `k + 1`, and induction on `k` concludes.
* **Quasi-isomorphism invariance.** If a strictly unital morphism `f` of strictly unital modules is
  a quasi-isomorphism, then the induced map `T_f : M ⊠ N → M' ⊠ N`
  (`TauCeti.TypeDStructure.typeABoxTensorMapOfHom`) induces a bijection on homology
  (`TauCeti.TypeDStructure.homologyMap_typeABoxTensorMapOfHom_bijective`). The mapping cone of `f`
  (`TauCeti.UngradedAInfinityRightModuleHom.cone`) is a strictly unital module whose `m₁` is the
  mapping cone of `f₁`, acyclic since `f₁` is a quasi-isomorphism
  (`LinearMap.ker_le_range_mappingCone_iff`). So its box tensor product with `N` is acyclic, and
  that box tensor product is the mapping cone of `T_f`.

The corresponding statements for differential modules, whose box tensor product has no higher
operations to account for, are `TauCeti.TypeDStructure.ker_le_range_boxTensorDifferential` and
`TauCeti.TypeDStructure.homologyMap_boxTensorMap_bijective`. The height hypothesis bounds `N`, so
that the box tensor differential is a finite sum whatever the higher operations of the modules.

## Main results

* `TauCeti.TypeDStructure.ker_le_range_typeABoxTensorDifferential`: `M ⊠ N` is acyclic when `m₁`
  is acyclic on `M`.
* `TauCeti.TypeDStructure.homologyMap_typeABoxTensorMapOfHom_bijective`: `T_f` is a
  quasi-isomorphism when `f` is.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (strictly unital `A∞` modules, boundedness of type `D` structures, and the box tensor
  product as a model of the derived tensor product).
-/

public section

open Finset LinearMap

namespace TauCeti

namespace TypeDStructure

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {d : A →ₗ[R] A} {S : Type*} {ι : S → A} {X : Type*}
  [Fintype X] [DecidableEq X] {N : TypeDStructure d ι X} {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {h : X → ℕ}

/-! ### Acyclicity -/

/-- Where a row vector `φ` vanishes on every generator below `z`, the `z`-component of its box
tensor differential is `m₁ (φ z)`, since the coefficients increase the height. -/
private theorem typeABoxDifferential_apply_eq_act_zero (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    {φ : X → M} {z : X} (hφ : ∀ x, h x < h z → φ x = 0) :
    N.typeABoxDifferential Mm φ z = Mm.act 0 ![] (φ z) := by
  -- Every path of positive length into `z` meets a zero coefficient or starts where `φ` vanishes.
  have hpath (n : ℕ) (x : Fin (n + 2) → X) (hx : x (Fin.last (n + 1)) = z) :
      Mm.act (n + 1) (fun l => N.coeff (x l.castSucc) (x l.succ)) (φ (x 0)) = 0 := by
    by_cases hne : ∀ l : Fin (n + 1), N.coeff (x l.castSucc) (x l.succ) ≠ 0
    · have hmono : StrictMono (h ∘ x) := Fin.strictMono_iff_lt_succ.mpr fun l => hh _ _ (hne l)
      rw [hφ (x 0) (hx ▸ hmono (Fin.last_pos (n := n))), map_zero]
    · push Not at hne
      obtain ⟨l, hl⟩ := hne
      rw [(Mm.act (n + 1)).map_coord_zero l hl, LinearMap.zero_apply]
  rw [typeABoxDifferential_apply_eq_sum_of_lt N Mm h hh, sum_range_succ',
    sum_eq_zero fun n _ => sum_eq_zero fun x _ => by split_ifs with hx; exacts [hpath n x hx, rfl],
    zero_add, ← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
  simp [Subsingleton.elim (fun _ : Fin 0 => _) ![]]

/-- **The inductive step.** A cycle of the box tensor differential in `M ⊠ N` which vanishes on
the generators of height `< k` is a boundary, provided every generator has height `< k + n`. Its
components of height `k` are cycles of `m₁`; subtracting the box tensor differential of their
primitives, projected by the idempotents, leaves a cycle vanishing on the generators of height
`< k + 1`. -/
private theorem exists_typeABoxDifferential_eq [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hMex : ker (Mm.act 0 ![]) ≤ range (Mm.act 0 ![]))
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) (n : ℕ) :
    ∀ k, (∀ x, h x < k + n) → ∀ φ ∈ N.typeABoxTensor Mm, N.typeABoxDifferential Mm φ = 0 →
      (∀ x, h x < k → φ x = 0) → ∃ ψ ∈ N.typeABoxTensor Mm, N.typeABoxDifferential Mm ψ = φ := by
  induction n with
  | zero =>
    intro k hk φ _ _ hφk
    refine ⟨0, zero_mem _, ?_⟩
    rw [map_zero]
    exact (funext fun x => hφk x (hk x)).symm
  | succ n ih =>
    intro k hk φ hφ hcyc hφk
    -- The components of `φ` of height `k` are cycles of `m₁`, so they have primitives `p`.
    have hprim : ∀ y, h y = k → ∃ p, Mm.act 0 ![] p = φ y := fun y hy =>
      hMex <| mem_ker.mpr <| by
        rw [← typeABoxDifferential_apply_eq_act_zero hh fun x hx => hφk x (hy ▸ hx), hcyc,
          Pi.zero_apply]
    choose! p hp using hprim
    let ψ₀ : X → M := fun y => if h y = k then Mm.act 1 (fun _ => ι (N.idem y)) (p y) else 0
    have hψ₀ : ψ₀ ∈ N.typeABoxTensor Mm := mem_typeABoxTensor_iff.mpr fun y => by
      by_cases hy : h y = k
      · simp only [ψ₀, ite_eq_left hy, hMm.act_one_act_one (hι _) (hidem _)]
      · simp only [ψ₀, ite_eq_right hy, map_zero]
    obtain ⟨ψ₁, hψ₁, hdψ₁⟩ := ih (k + 1) (fun x => by have := hk x; omega)
      (φ - N.typeABoxDifferential Mm ψ₀)
      (sub_mem hφ (typeABoxDifferential_mem_typeABoxTensor hMm hι hψ₀))
      (by rw [map_sub, hcyc, N.typeABoxDifferential_typeABoxDifferential_of_lt Mm h hh, sub_zero])
      fun y hy => by
        -- Below height `k + 1`, the box tensor differential of `ψ₀` is `m₁ ∘ ψ₀`.
        rw [Pi.sub_apply, typeABoxDifferential_apply_eq_act_zero hh fun x hx =>
          ite_eq_right (by omega), sub_eq_zero]
        by_cases hyk : h y = k
        · rw [ite_eq_left hyk, ← Mm.act_one_act_zero (hι _), hp y hyk,
            mem_typeABoxTensor_iff.mp hφ y]
        · rw [ite_eq_right hyk, map_zero, hφk y (by omega)]
    exact ⟨ψ₀ + ψ₁, add_mem hψ₀ hψ₁, by rw [map_add, hdψ₁, add_sub_cancel]⟩

/-- **The box tensor product of a module with acyclic `m₁` is acyclic.** Over a ring of
characteristic two, with idempotents that are cycles, let `M` be a strictly unital type `A` module
whose differential `m₁` is acyclic, and let the coefficients of `N` strictly increase a height on
its generators. Then every cycle of `M ⊠ N` is a boundary. -/
theorem ker_le_range_typeABoxTensorDifferential [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hidem : ∀ s, IsIdempotentElem (ι s)) (hι : ∀ s, d (ι s) = 0)
    (hMex : ker (Mm.act 0 ![]) ≤ range (Mm.act 0 ![]))
    (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    ker (N.typeABoxTensorDifferential hMm hι) ≤ range (N.typeABoxTensorDifferential hMm hι) := by
  intro φ hφ
  obtain ⟨ψ, hψ, hdψ⟩ := exists_typeABoxDifferential_eq hMm hidem hι hMex hh
    (univ.sup h + 1) 0
    (fun x => by rw [zero_add]; exact Nat.lt_succ_of_le (le_sup (mem_univ x)))
    (φ : X → M) φ.property
    (by rw [← coe_typeABoxTensorDifferential_apply hMm hι, mem_ker.mp hφ, ZeroMemClass.coe_zero])
    (fun _ hx => absurd hx (Nat.not_lt_zero _))
  exact ⟨⟨ψ, hψ⟩, Subtype.ext (by rw [coe_typeABoxTensorDifferential_apply, hdψ])⟩

/-! ### Quasi-isomorphism invariance -/

/-- **The box tensor product preserves quasi-isomorphisms of type `A` modules.** Over a ring of
characteristic two, with idempotents that are cycles, let `f : M → M'` be a strictly unital
morphism of strictly unital type `A` modules, and let the coefficients of `N` strictly increase a
height on its generators. If `f₁` induces a bijection between the homologies of `m₁` and `m'₁`,
then `T_f : M ⊠ N → M' ⊠ N` induces a bijection on homology. -/
theorem homologyMap_typeABoxTensorMapOfHom_bijective [CharP R 2] (hMm : Mm.IsStrictlyUnital ι)
    (hMm' : Mm'.IsStrictlyUnital ι) (hidem : ∀ s, IsIdempotentElem (ι s))
    (hι : ∀ s, d (ι s) = 0) {f : UngradedAInfinityRightModuleHom Mm Mm'}
    (hf : f.IsStrictlyUnital ι) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y)
    (hbij : Function.Bijective (homologyMap (f.map 0 ![]) (Mm.act_zero_comp_act_zero ![] ![])
      (Mm'.act_zero_comp_act_zero ![] ![]) (f.map_zero_comp_act_zero ![] ![]))) :
    Function.Bijective (homologyMap (N.typeABoxTensorMapOfHom hMm hMm' hι hf)
      (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm hι (N.isBounded_of_lt h hh))
      (typeABoxTensorDifferential_comp_self_eq_zero_of_isBounded hMm' hι (N.isBounded_of_lt h hh))
      (typeABoxTensorMapOfHom_comp_typeABoxTensorDifferential_of_isBounded hMm hMm' hι
        (N.isBounded_of_lt h hh) hf)) := by
  rw [← ker_le_range_mappingCone_iff] at hbij ⊢
  rw [← f.cone_act_zero_eq_mappingCone] at hbij
  -- The mapping cone of `f` has acyclic `m₁`, so its box tensor product with `N` is acyclic.
  have hCex := ker_le_range_typeABoxTensorDifferential (N := N) (hf.cone hMm hMm') hidem hι hbij hh
  have hK : ∀ n, univ.sup h + 1 ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0 :=
    fun n hn => f.cone.matrixAct_eq_zero_of_lt X h (by omega) fun _ => hh
  rintro ⟨φ, ψ⟩ hφψ
  simp only [mem_ker, mappingCone_apply, neg_eq_self_of_charTwo R, Prod.mk_eq_zero] at hφψ
  obtain ⟨hφ, hφψ⟩ := hφψ
  -- The pair `(φ, ψ)` is a row vector with entries in the mapping cone of `f`, and a cycle there.
  let χ : N.typeABoxTensor f.cone := ⟨fun x => ((φ : X → M) x, (ψ : X → M') x),
    hf.mem_typeABoxTensor_cone_iff.2 ⟨φ.property, ψ.property⟩⟩
  obtain ⟨ξ, hξ⟩ := hCex (x := χ) <| mem_ker.mpr <| Subtype.ext <| funext fun y => by
    have h₁ := congrFun (congrArg Subtype.val hφ) y
    have h₂ := congrFun (congrArg Subtype.val hφψ) y
    simp only [coe_typeABoxTensorDifferential_apply, coe_typeABoxTensorMapOfHom_apply,
      Submodule.coe_add, Pi.add_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at h₁ h₂
    rw [coe_typeABoxTensorDifferential_apply, typeABoxDifferential_cone_apply N f hK]
    exact Prod.ext h₁ (by rw [add_comm]; exact h₂)
  -- Its primitive splits into a primitive of `(φ, ψ)` for the mapping cone of `T_f`.
  have hξ' (y : X) := congrFun (congrArg Subtype.val hξ) y
  simp only [coe_typeABoxTensorDifferential_apply, typeABoxDifferential_cone_apply N f hK, χ,
    Prod.mk.injEq] at hξ'
  obtain ⟨hξ₁, hξ₂⟩ := hf.mem_typeABoxTensor_cone_iff.1 ξ.property
  refine ⟨(⟨_, hξ₁⟩, ⟨_, hξ₂⟩), ?_⟩
  simp only [mappingCone_apply, neg_eq_self_of_charTwo R]
  refine Prod.ext (Subtype.ext (funext fun y => ?_)) (Subtype.ext (funext fun y => ?_)) <;>
    simp only [coe_typeABoxTensorDifferential_apply, coe_typeABoxTensorMapOfHom_apply,
      Submodule.coe_add, Pi.add_apply]
  · exact (hξ' y).1
  · rw [add_comm]
    exact (hξ' y).2

end TypeDStructure

end TauCeti
