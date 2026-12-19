/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Hom
import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.TwistedDifferential

/-!
# Composites of morphisms of type `A` modules on box tensor products

A morphism `f` of `A∞` modules from `M` to `M'` induces the map
`T_f (m ⊗ x) = ∑_k (f_{k+1} ⊗ 1) (m ⊗ δ^k (x))` from `M ⊠ N` to `M' ⊠ N`, for a type `D`
structure `N` (`TauCeti.TypeDStructure.typeABoxMapOfHom`). This file shows that the map of a
composite is the composite of the maps: `T_{g ∘ f} = T_g ∘ T_f`, for the composite
`TauCeti.UngradedAInfinityRightModuleHom.comp` of morphisms of `A∞` modules, when the type `D`
structure is bounded or the modules and the morphisms are.

On row vectors `φ : X → M`, `T_f φ` is the sum over `n` of the maps `P^f_n` whose `z`-component
is the sum, over the paths of generators `x₀ → ⋯ → xₙ = z`, of `f_{n+1}(φ x₀, δ x₀ x₁, …)`. A
path of length `n` from `x₀` to `z` is a path of length `k` followed by a path of length `n - k`,
and the component `(g ∘ f)_{n+1}` is the sum over `k` of `g_{n-k+1}` after `f_{k+1}`, so
`P^{g ∘ f}_n = ∑_{k ≤ n} P^g_{n-k} ∘ P^f_k`. Summing over `n` gives `T_{g ∘ f} = T_g ∘ T_f`, as
for the square of a twisted differential
(`TauCeti.UngradedAInfinityRightModule.twistedDifferential_twistedDifferential_eq_sum`). This
argument never uses the structure equation of `δ`, so it is proved for the differentials of the
matrix modules of the mapping cones twisted by any matrix
(`TauCeti.UngradedAInfinityRightModuleHom.snd_twistedDifferential_cone_comp`, in
`TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded.TwistedDifferential`), and this file
specializes it to the coefficient matrix of a type `D` structure.

Together with the identity `T_{id} = id`
(`TauCeti.TypeDStructure.typeABoxMapOfHom_id_of_isBounded`), this makes `M ↦ M ⊠ N` functorial in
morphisms of type `A` modules, for a bounded type `D` structure: morphisms `f : M → M'` and
`g : M' → M` induce maps whose composites `T_g ∘ T_f` and `T_f ∘ T_g` are the maps of `g ∘ f` and
`f ∘ g`. This reduces the invariance of the box tensor product under homotopy equivalences of type
`A` modules to the fact that homotopic morphisms induce homotopic maps.

## Main results

* `TauCeti.TypeDStructure.typeABoxMapOfHom_comp_of_isBounded`: `T_{g ∘ f} = T_g ∘ T_f` for a
  bounded type `D` structure.
* `TauCeti.TypeDStructure.typeABoxMapOfHom_comp_of_lt`: the same for a type `D` structure whose
  coefficients increase a height on its generators.
* `TauCeti.TypeDStructure.typeABoxMapOfHom_comp_of_act_eq_zero`: the same when the operations of
  the modules and the components of the morphisms vanish from some arity on.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (morphisms of `A∞` modules over `𝔽₂`, their composition, and the box tensor product
  with its functoriality).
-/

public section

open Finset

namespace TauCeti

namespace TypeDStructure

variable {R A M M' M'' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X : Type*} [Fintype X] [DecidableEq X] {Mm : UngradedAInfinityRightModule d M}
  {Mm' : UngradedAInfinityRightModule d M'} {Mm'' : UngradedAInfinityRightModule d M''}

/-- The map of a composite is the composite of the maps, when the operations of the matrix
modules of the mapping cones of `f`, `g` and `g ∘ f` along `δ` vanish from arity `K` on. -/
private theorem typeABoxMapOfHom_comp_of_bound [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    {K : ℕ} (hf : ∀ n, K ≤ n → (f.cone.matrixAct X n fun _ => N.coeff) = 0)
    (hg : ∀ n, K ≤ n → (g.cone.matrixAct X n fun _ => N.coeff) = 0)
    (hgf : ∀ n, K ≤ n → ((g.comp f).cone.matrixAct X n fun _ => N.coeff) = 0) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f :=
  LinearMap.ext fun φ => funext fun z => by
    simp only [LinearMap.comp_apply, typeABoxMapOfHom_apply, typeABoxDifferential_def]
    exact UngradedAInfinityRightModuleHom.snd_twistedDifferential_cone_comp N.coeff g f hf hg hgf
      φ z

/-- **The map of a composite is the composite of the maps**, for a bounded type `D` structure.
Over a ring of characteristic two, if the iterates `δⁿ` of `N` vanish for all large `n`, then
`T_{g ∘ f} = T_g ∘ T_f` for morphisms `f` from `M` to `M'` and `g` from `M'` to `M''` of `A∞`
modules, whatever their operations. -/
theorem typeABoxMapOfHom_comp_of_isBounded [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    (hN : N.IsBounded) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f := by
  obtain ⟨K, hK⟩ := N.isBounded_iff.mp hN
  exact N.typeABoxMapOfHom_comp_of_bound g f
    (fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    (fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)
    (fun n hn => N.matrixAct_eq_zero_of_iteratedCoeff_eq_zero _ (hK n hn) fun _ => Or.inl rfl)

/-- **The map of a composite is the composite of the maps**, for a type `D` structure with a
height. Over a ring of characteristic two, if a height on the generators strictly increases
along every nonzero coefficient of `N`, then `T_{g ∘ f} = T_g ∘ T_f`. -/
theorem typeABoxMapOfHom_comp_of_lt [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    (h : X → ℕ) (hh : ∀ x y, N.coeff x y ≠ 0 → h x < h y) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f :=
  N.typeABoxMapOfHom_comp_of_isBounded g f (N.isBounded_of_lt h hh)

/-- **The map of a composite of bounded morphisms is the composite of the maps.** Over a ring of
characteristic two, if the operations of `M`, `M'` and `M''` and the components of `f` and `g`
vanish from arity `K` on, then `T_{g ∘ f} = T_g ∘ T_f`, whatever the type `D` structure. -/
theorem typeABoxMapOfHom_comp_of_act_eq_zero [CharP R 2] (N : TypeDStructure d ι X)
    (g : UngradedAInfinityRightModuleHom Mm' Mm'') (f : UngradedAInfinityRightModuleHom Mm Mm')
    {K : ℕ} (hM : ∀ n, K ≤ n → Mm.act n = 0) (hM' : ∀ n, K ≤ n → Mm'.act n = 0)
    (hM'' : ∀ n, K ≤ n → Mm''.act n = 0) (hf : ∀ n, K ≤ n → f.map n = 0)
    (hg : ∀ n, K ≤ n → g.map n = 0) :
    N.typeABoxMapOfHom (g.comp f) = N.typeABoxMapOfHom g ∘ₗ N.typeABoxMapOfHom f := by
  -- All the operations involved vanish from arity `K + K` on.
  refine N.typeABoxMapOfHom_comp_of_bound g f (K := K + K) (fun n hn => ?_) (fun n hn => ?_)
    fun n hn => ?_
  · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X
      (f.cone_act_eq_zero (hM n (by omega)) (hM' n (by omega)) (hf n (by omega))), zero_apply]
  · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X
      (g.cone_act_eq_zero (hM' n (by omega)) (hM'' n (by omega)) (hg n (by omega))), zero_apply]
  · rw [UngradedAInfinityRightModule.matrixAct_eq_zero_of_act_eq_zero _ X
      ((g.comp f).cone_act_eq_zero (hM n (by omega)) (hM'' n (by omega))
        (g.comp_map_eq_zero f hf hg hn)), zero_apply]

end TypeDStructure

end TauCeti
