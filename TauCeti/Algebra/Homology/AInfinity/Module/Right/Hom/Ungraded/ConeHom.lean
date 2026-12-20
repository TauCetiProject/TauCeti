/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Hom.Ungraded

/-!
# Bounded mapping cones and homotopies from morphisms into mapping cones

Over a ring of characteristic two, a homotopy `h` between morphisms `f` and `g` of ungraded `A∞`
right modules from `M` to `M'` gives the morphism `(id, h)` from `M` into the mapping cone of
`f + g` (`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`). This file proves the
converse, for any module identified with that mapping cone: let `C` be an `A∞` module and
`e : C ≃ M × M'` a linear equivalence carrying its operations to the block triangular form

`(m, m') ↦ (m_{n+1}(m, a…), m'_{n+1}(m', a…) + f_{n+1}(m, a…) + g_{n+1}(m, a…))`,

and let `Φ` be a morphism from `M` to `C` whose first components, read through `e`, are those of
the identity. Then the second components of `Φ` form a homotopy between `f` and `g`
(`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofConeHom`). Its relation of length `n` is the
second component of the relation of `Φ`, where the cone contributes `f_{n+1} + g_{n+1}` through
the identity components.

This is how homotopies pass to constructions that are functorial in morphisms of modules: such a
construction carries `(id, h)` to a morphism into its value on the mapping cone, and when that
value is block triangular with off-diagonal part the sum of the images of `f` and `g`, the second
components of the image are a homotopy between those images. The box tensor products of type `A`
modules with type `DA` bimodules are an example
(`TauCeti.LowDimTopology.Bordered.TypeA.BoxTypeDA.Hom`).

The mapping cone of a morphism of bounded modules whose components vanish from some arity on is
itself bounded (`TauCeti.UngradedAInfinityRightModuleHom.exists_forall_ge_cone_act_eq_zero`), as
such constructions require; so are the identity, sums and composites of bounded morphisms, and the
morphism `(id, h)` of a homotopy whose components vanish from some arity on.

## Main definitions

* `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.ofConeHom`: the homotopy given by a morphism
  into a block triangular module.

## Main results

* `TauCeti.UngradedAInfinityRightModuleHom.exists_forall_ge_cone_act_eq_zero`: the mapping cone of
  a bounded morphism of bounded modules is bounded.
* `TauCeti.UngradedAInfinityRightModuleHom.exists_forall_ge_add_map_eq_zero`,
  `TauCeti.UngradedAInfinityRightModuleHom.exists_forall_ge_comp_map_eq_zero` and
  `TauCeti.UngradedAInfinityRightModuleHom.Homotopy.exists_forall_ge_toConeHom_map_eq_zero`: the
  sum and the composite of bounded morphisms, and the morphism `(id, h)` of a bounded homotopy, are
  bounded.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  §2.1 (morphisms of `A∞` modules over `𝔽₂` and their homotopies).
-/

public section

open Finset

namespace TauCeti

namespace UngradedAInfinityRightModuleHom

variable {R A M M' P : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup P] [Module R P] {d : A →ₗ[R] A}
  {Mm : UngradedAInfinityRightModule d M} {Mm' : UngradedAInfinityRightModule d M'}
  {f g : UngradedAInfinityRightModuleHom Mm Mm'}

/-- **The mapping cone of a bounded morphism is bounded.** If the operations of `M` and `M'` and
the components of `f` vanish from some arity on, so do the operations of the mapping cone of `f`,
so that it can be paired with structures needing bounded modules. -/
theorem exists_forall_ge_cone_act_eq_zero (hM : ∃ K, ∀ k, K ≤ k → Mm.act k = 0)
    (hM' : ∃ K, ∀ k, K ≤ k → Mm'.act k = 0) (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) :
    ∃ K, ∀ k, K ≤ k → f.cone.act k = 0 :=
  let ⟨K, hK⟩ := hM
  let ⟨K', hK'⟩ := hM'
  let ⟨L, hL⟩ := hf
  ⟨max K (max K' L), fun k hk => f.cone_act_eq_zero (hK k (by omega)) (hK' k (by omega))
    (hL k (by omega))⟩

/-- The component of `f + g` of a given arity vanishes when those of `f` and `g` do. -/
theorem add_map_eq_zero {n : ℕ} (hf : f.map n = 0) (hg : g.map n = 0) : (f + g).map n = 0 := by
  rw [add_map, hf, hg, add_zero]

/-- If the components of `f` and of `g` vanish from some arity on, so do those of `f + g`. -/
theorem exists_forall_ge_add_map_eq_zero (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0)
    (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0) : ∃ K, ∀ k, K ≤ k → (f + g).map k = 0 :=
  let ⟨K, hK⟩ := hf
  let ⟨K', hK'⟩ := hg
  ⟨K + K', fun k hk => add_map_eq_zero (hK k (by omega)) (hK' k (by omega))⟩

/-- If the components of `f` and of `g` vanish from some arity on, so do those of `g ∘ f`. -/
theorem exists_forall_ge_comp_map_eq_zero [CharP R 2] {M'' : Type*} [AddCommGroup M'']
    [Module R M''] {Mm'' : UngradedAInfinityRightModule d M''}
    {f : UngradedAInfinityRightModuleHom Mm Mm'} {g : UngradedAInfinityRightModuleHom Mm' Mm''}
    (hf : ∃ K, ∀ k, K ≤ k → f.map k = 0) (hg : ∃ K, ∀ k, K ≤ k → g.map k = 0) :
    ∃ K, ∀ k, K ≤ k → (g.comp f).map k = 0 :=
  let ⟨K, hK⟩ := hf
  let ⟨K', hK'⟩ := hg
  ⟨K + K', fun _ hk => g.comp_map_eq_zero f hK hK' hk⟩

/-- The components of the identity morphism vanish from some arity on. -/
theorem exists_forall_ge_id_map_eq_zero [CharP R 2] : ∃ K, ∀ k, K ≤ k → (id Mm).map k = 0 :=
  ⟨1, fun _ hk => id_map_eq_zero (by omega)⟩

namespace Homotopy

/-- The component of the morphism `(id, H)` into the mapping cone of `f + g` with `n ≠ 0` inputs
vanishes when the component of `H` with `n` inputs does. -/
theorem toConeHom_map_eq_zero [CharP R 2] (H : Homotopy f g) {n : ℕ} (hn : n ≠ 0)
    (hH : H.map n = 0) : H.toConeHom.map n = 0 := by
  ext a m <;> simp [id_map_eq_zero hn, hH]

/-- If the components of a homotopy `H` vanish from some arity on, so do those of the morphism
`(id, H)` into the mapping cone of `f + g`. -/
theorem exists_forall_ge_toConeHom_map_eq_zero [CharP R 2] (H : Homotopy f g)
    (hH : ∃ K, ∀ k, K ≤ k → H.map k = 0) : ∃ K, ∀ k, K ≤ k → H.toConeHom.map k = 0 :=
  let ⟨K, hK⟩ := hH
  ⟨K + 1, fun k hk => H.toConeHom_map_eq_zero (by omega) (hK k (by omega))⟩

/-- **A morphism into a block triangular module gives a homotopy.** Over a ring of characteristic
two, let `Cc` be an `A∞` module structure on `P`, and let `e : P ≃ₗ[R] M × M'` carry its operations
to the block triangular form
`(m, m') ↦ (m_{n+1}(m, a…), m'_{n+1}(m', a…) + f_{n+1}(m, a…) + g_{n+1}(m, a…))`. If `Φ` is a
morphism from `M` to `Cc` whose first components through `e` are the components of the identity,
then its second components through `e` form a homotopy between `f` and `g`. This is the converse of
`TauCeti.UngradedAInfinityRightModuleHom.Homotopy.toConeHom`, whose morphism has this form for the
mapping cone of `f + g` and `e` the identity. -/
def ofConeHom [CharP R 2] (Cc : UngradedAInfinityRightModule d P) (e : P ≃ₗ[R] M × M')
    (he : ∀ n a p, e (Cc.act n a p) =
      (Mm.act n a (e p).1, Mm'.act n a (e p).2 + (f.map n a + g.map n a) (e p).1))
    (Φ : UngradedAInfinityRightModuleHom Mm Cc)
    (hΦ : ∀ n a m, (e (Φ.map n a m)).1 = (id Mm).map n a m) : Homotopy f g where
  map n := (LinearMap.compRight R (LinearMap.snd R M M' ∘ₗ e.toLinearMap)).compMultilinearMap
    (Φ.map n)
  stasheff n a m := by
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compRight_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.snd_apply]
    -- Through the identity components, a morphism `F` contributes its own component.
    have hid (F : UngradedAInfinityRightModuleHom Mm Mm') :
        ∑ k : Fin (n + 1), F.map (n - k) (fun l => a ⟨k + l, by have := l.isLt; omega⟩)
          ((id Mm).map k (fun l => a ⟨l, by have := l.isLt; have := k.isLt; omega⟩) m) =
          F.map n a m := by
      rw [← comp_map_apply, comp_id]
    have hdiff : (e (ungradedStasheffDiff Φ.map d n a m)).2 =
        ungradedStasheffDiff (fun n => (LinearMap.compRight R
          (LinearMap.snd R M M' ∘ₗ e.toLinearMap)).compMultilinearMap (Φ.map n)) d n a m := by
      simp [ungradedStasheffDiff_apply, Prod.snd_sum]
    have hmul : (e (ungradedStasheffMul Φ.map n a m)).2 =
        ungradedStasheffMul (fun n => (LinearMap.compRight R
          (LinearMap.snd R M M' ∘ₗ e.toLinearMap)).compMultilinearMap (Φ.map n)) n a m := by
      cases n with
      | zero => simp
      | succ n => simp [ungradedStasheffMul_succ_apply, Prod.snd_sum]
    -- The second component of the relation of `Φ`: the operations of `Cc` on the values of `Φ`
    -- contribute those of `M'` on the second components, and `f + g` on the identity components.
    have h := congrArg (fun q => (e q).2) (Φ.stasheff n a m)
    simp only [map_add, map_sum, Prod.snd_add, Prod.snd_sum, map_zero, Prod.snd_zero, he, hΦ,
      LinearMap.add_apply, sum_add_distrib, hid] at h
    rw [← hdiff, ← hmul]
    refine (add_eq_zero_iff_eq_of_charTwo R).mp ?_
    rw [← h]
    abel

@[simp]
theorem ofConeHom_map_apply [CharP R 2] (Cc : UngradedAInfinityRightModule d P)
    (e : P ≃ₗ[R] M × M')
    (he : ∀ n a p, e (Cc.act n a p) =
      (Mm.act n a (e p).1, Mm'.act n a (e p).2 + (f.map n a + g.map n a) (e p).1))
    (Φ : UngradedAInfinityRightModuleHom Mm Cc)
    (hΦ : ∀ n a m, (e (Φ.map n a m)).1 = (id Mm).map n a m) (n : ℕ) (a : Fin n → A) (m : M) :
    (ofConeHom Cc e he Φ hΦ).map n a m = (e (Φ.map n a m)).2 :=
  (rfl)

end Homotopy

end UngradedAInfinityRightModuleHom

end TauCeti
