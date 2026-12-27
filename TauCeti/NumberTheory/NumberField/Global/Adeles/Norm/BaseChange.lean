/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Pi
import TauCeti.RingTheory.TensorProduct.Pi

/-!
# The adele norm is the norm of the base change

Let `L / K` be an extension of number fields. The adele ring `𝔸_L` is the base change
`𝔸_K ⊗[K] L` (`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`), a free `𝔸_K`-algebra of
rank `[L : K]`, so it has an algebra norm `N_{𝔸_K ⊗ L / 𝔸_K}`. This file proves that this norm is
the adele norm `N_{L/K} : 𝔸_L → 𝔸_K` (`TauCeti.GlobalNumberFields.adeleNorm`), defined place by
place as `∏_{w ∣ v} N_{L_w/K_v}`, and likewise for the finite and infinite adeles.

At a place `v` of `K`, evaluation at `v` carries the algebra norm of `𝔸_K ⊗[K] L` to that of
`K_v ⊗[K] L` (`TauCeti.Algebra.norm_rTensor`), and the semilocal isomorphism
`K_v ⊗[K] L ≃ ∏_{w ∣ v} L_w` turns the latter into the product of the local norms.

As an algebra norm, the adele norm commutes with transport along ring automorphisms of `K` and `L`
compatible with `K → L` (`Algebra.norm_eq_of_equiv_equiv`); for CM fields this says that the norm
commutes with complex conjugation.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv`: for
  `s ∈ 𝔸_{K,f} ⊗[K] L`, the finite adele norm of its image in `𝔸_{L,f}` is the algebra norm of `s`.
* `TauCeti.GlobalNumberFields.infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv`: the same for
  the infinite adeles.
* `TauCeti.GlobalNumberFields.adeleNorm_adeleBaseChangeAlgEquiv`: the same for the adeles.
* `TauCeti.GlobalNumberFields.adeleNorm_eq_algebraNorm`: the adele norm is the algebra norm of
  `𝔸_L` over `𝔸_K`.
* `TauCeti.GlobalNumberFields.finiteAdeleNorm_eq_algebraNorm`: the same for the finite adeles.
* `TauCeti.GlobalNumberFields.adeleNorm_adeleEquiv`: `N_{L/K}(f a) = e (N_{L/K} a)` for ring
  automorphisms `e` of `K` and `f` of `L` compatible with `K → L`.
* `TauCeti.GlobalNumberFields.finiteAdeleNorm_finiteAdeleEquiv`: the same for the finite adeles.

## Attribution

For CM fields and finite adeles, `adeleNorm_adeleEquiv` is `New.adeleNorm_star` in
`grh/src/Lib/Adelic/Adeles/IdeleModulus.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), proved there through the same
`Algebra.norm_eq_of_equiv_equiv`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, (8.4), and Chapter VI, §2.
-/

public section
noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension InfiniteAdeleExtension FiniteAdeleExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

attribute [local instance] Fintype.ofFinite in
/-- **The finite adele norm is the norm of the base change.** For `s ∈ 𝔸_{K,f} ⊗[K] L`, the
finite adele norm of the image of `s` in `𝔸_{L,f}` is the norm of `s` over `𝔸_{K,f}`. -/
theorem finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv (s : FiniteAdeleRing (𝓞 K) K ⊗[K] L) :
    finiteAdeleNorm K L (finiteAdeleBaseChangeAlgEquiv K L s) =
      Algebra.norm (FiniteAdeleRing (𝓞 K) K) s := by
  refine FiniteAdeleRing.ext K fun v ↦ ?_
  have h := Algebra.norm_rTensor (B := L)
    (FiniteAdeleRing.proj K v : FiniteAdeleRing (𝓞 K) K →ₐ[K] v.adicCompletion K) s
  rw [finiteAdeleNorm_apply, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (h.trans (FiniteAdeleRing.proj_apply ..))
  rw [v.norm_eq_prod_norm_adicCompletionSemilocalEquiv (B := 𝓞 L)]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [v.coe_adicCompletionSemilocalEquiv, coe_finiteAdeleBaseChangeAlgEquiv,
    finiteAdeleBaseChangeHom_apply]
  -- `Algebra.TensorProduct.rTensor L f` abbreviates `map f (.id K L)`, whose underlying linear
  -- map is `TensorProduct.map f.toLinearMap LinearMap.id` by definition.
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **The infinite adele norm is the norm of the base change.** For `s ∈ K_∞ ⊗[K] L`, the
infinite adele norm of the image of `s` in `L_∞` is the norm of `s` over `K_∞`. -/
theorem infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv (s : InfiniteAdeleRing K ⊗[K] L) :
    infiniteAdeleNorm K L (infiniteAdeleBaseChangeAlgEquiv K L s) =
      Algebra.norm (InfiniteAdeleRing K) s := by
  funext v
  -- `infiniteAdeleBaseChangeEquiv_apply_of_liesOver` computes the components of the continuous
  -- comparison, which needs module topologies on the tensor products; equip them with these.
  let : TopologicalSpace (InfiniteAdeleRing K ⊗[K] L) := moduleTopology (InfiniteAdeleRing K) _
  have : IsModuleTopology (InfiniteAdeleRing K) (InfiniteAdeleRing K ⊗[K] L) := ⟨rfl⟩
  let : TopologicalSpace (v.Completion ⊗[K] L) := moduleTopology v.Completion _
  have : IsModuleTopology v.Completion (v.Completion ⊗[K] L) := ⟨rfl⟩
  have h := Algebra.norm_rTensor (B := L)
    (Pi.evalAlgHom K (fun v' : InfinitePlace K ↦ v'.Completion) v) s
  rw [infiniteAdeleNorm_apply, finprod_eq_prod_of_fintype]
  refine Eq.trans ?_ (h.trans (Pi.evalAlgHom_apply ..))
  rw [← Algebra.norm_eq_of_algEquiv (infiniteSemilocalContinuousEquiv L v).toAlgEquiv,
    Algebra.norm_pi]
  refine Finset.prod_congr rfl fun w _ ↦ congrArg _ ?_
  rw [← infiniteAdeleBaseChangeEquiv_toAlgEquiv K L, ContinuousAlgEquiv.coe_toAlgEquiv,
    infiniteAdeleBaseChangeEquiv_apply_of_liesOver K L v s w, ContinuousAlgEquiv.coe_toAlgEquiv]

/-- **The adele norm is the norm of the base change.** For `s ∈ 𝔸_K ⊗[K] L`, the adele norm of
the image of `s` in `𝔸_L` is the norm of `s` over `𝔸_K`. -/
theorem adeleNorm_adeleBaseChangeAlgEquiv (s : AdeleRing (𝓞 K) K ⊗[K] L) :
    adeleNorm K L (adeleBaseChangeAlgEquiv K L s) = Algebra.norm (AdeleRing (𝓞 K) K) s := by
  rw [adeleBaseChangeAlgEquiv_apply_prod, ← Algebra.TensorProduct.prodLeft_toLinearEquiv (S := K),
    AlgEquiv.toLinearEquiv_apply]
  refine Prod.ext ?_ ?_
  · rw [adeleNorm_fst, infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv,
      Algebra.TensorProduct.prodLeft_apply_fst, Algebra.norm_rTensor]
    -- The `simp` lemma `AlgHom.fst_apply` only fires on the `AdeleRing` synonym when instantiated.
    exact AlgHom.fst_apply (R := K) _
  · rw [adeleNorm_snd, finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv,
      Algebra.TensorProduct.prodLeft_apply_snd, Algebra.norm_rTensor]
    exact AlgHom.snd_apply (R := K) _

/-- **The adele norm is an algebra norm.** The adele norm `𝔸_L → 𝔸_K` is the algebra norm of `𝔸_L`
over `𝔸_K` for the algebra structure given by the extension of adeles. -/
theorem adeleNorm_eq_algebraNorm (a : AdeleRing (𝓞 L) L) :
    adeleNorm K L a = Algebra.norm (AdeleRing (𝓞 K) K) a := by
  rw [← Algebra.norm_eq_of_algEquiv (adeleBaseChangeAlgEquiv K L).symm,
    ← adeleNorm_adeleBaseChangeAlgEquiv, AlgEquiv.apply_symm_apply]

/-- **The finite adele norm is an algebra norm.** The finite adele norm `𝔸_{L,f} → 𝔸_{K,f}` is the
algebra norm of `𝔸_{L,f}` over `𝔸_{K,f}` for the algebra structure given by the extension of finite
adeles. -/
theorem finiteAdeleNorm_eq_algebraNorm (a : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleNorm K L a = Algebra.norm (FiniteAdeleRing (𝓞 K) K) a := by
  rw [← Algebra.norm_eq_of_algEquiv (finiteAdeleBaseChangeAlgEquiv K L).symm,
    ← finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv, AlgEquiv.apply_symm_apply]

/-- **The adele norm commutes with compatible automorphisms.** If ring automorphisms `e` of `K` and
`f` of `L` are compatible with `K → L`, then `N_{L/K}(f a) = e (N_{L/K} a)` for every adele `a` of
`L`, where `e` and `f` act on adeles by transport (`TauCeti.GlobalNumberFields.adeleEquiv`). -/
theorem adeleNorm_adeleEquiv {e : K ≃+* K} {f : L ≃+* L}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K L (e x)) (a : AdeleRing (𝓞 L) L) :
    adeleNorm K L (adeleEquiv L L f a) = adeleEquiv K K e (adeleNorm K L a) := by
  rw [adeleNorm_eq_algebraNorm, adeleNorm_eq_algebraNorm,
    Algebra.norm_eq_of_equiv_equiv (adeleEquiv K K e) (adeleEquiv L L f) ?_ a,
    RingEquiv.apply_symm_apply]
  ext b
  simp only [RingHom.comp_apply, algebraMap_adeleExtensionAlgebra, RingHom.coe_coe,
    adeleEquiv_adeleExtension K L hef]

/-- **The finite adele norm commutes with compatible automorphisms.** If ring automorphisms `e` of
`K` and `f` of `L` are compatible with `K → L`, then `N_{L/K}(f a) = e (N_{L/K} a)` for every
finite adele `a` of `L`. -/
theorem finiteAdeleNorm_finiteAdeleEquiv {e : K ≃+* K} {f : L ≃+* L}
    (hef : ∀ x, f (algebraMap K L x) = algebraMap K L (e x)) (a : FiniteAdeleRing (𝓞 L) L) :
    finiteAdeleNorm K L (finiteAdeleEquiv L L f a) =
      finiteAdeleEquiv K K e (finiteAdeleNorm K L a) := by
  -- This is the finite part of `adeleNorm_adeleEquiv` at the adele `(0, a)`.
  have h := congrArg Prod.snd (adeleNorm_adeleEquiv hef ((0, a) : AdeleRing (𝓞 L) L))
  rwa [adeleNorm_snd, adeleEquiv_snd, adeleEquiv_snd, adeleNorm_snd] at h

end TauCeti.GlobalNumberFields
