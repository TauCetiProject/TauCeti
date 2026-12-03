/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Basic
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.RingTheory.NormTrace.Pi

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

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv`: for
  `s ∈ 𝔸_{K,f} ⊗[K] L`, the finite adele norm of its image in `𝔸_{L,f}` is the algebra norm of `s`.
* `TauCeti.GlobalNumberFields.infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv`: the same for
  the infinite adeles.
* `TauCeti.GlobalNumberFields.adeleNorm_adeleBaseChangeAlgEquiv`: the same for the adeles.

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
  rw [v.coe_adicCompletionSemilocalEquiv]
  have he : finiteAdeleBaseChangeAlgEquiv K L s = finiteAdeleBaseChangeHom K L s :=
    AlgHom.congr_fun (finiteAdeleBaseChangeAlgEquiv_toAlgHom K L) s
  rw [he, finiteAdeleBaseChangeHom_apply]
  rfl

attribute [local instance] Fintype.ofFinite in
/-- **The infinite adele norm is the norm of the base change.** For `s ∈ K_∞ ⊗[K] L`, the
infinite adele norm of the image of `s` in `L_∞` is the norm of `s` over `K_∞`. -/
theorem infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv (s : InfiniteAdeleRing K ⊗[K] L) :
    infiniteAdeleNorm K L (infiniteAdeleBaseChangeAlgEquiv K L s) =
      Algebra.norm (InfiniteAdeleRing K) s := by
  funext v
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
    infiniteAdeleBaseChangeEquiv_apply_of_liesOver K L v s w]
  rfl


omit [NumberField L] in
/-- The infinite component of `s ∈ 𝔸_K ⊗[K] L`, after distributing the tensor product over the
product `𝔸_K = K_∞ × 𝔸_{K,f}`, is its base change along the projection `𝔸_K → K_∞`. -/
private theorem fst_prodLeft (s : AdeleRing (𝓞 K) K ⊗[K] L) :
    (TensorProduct.prodLeft K K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) L s).1 =
      Algebra.TensorProduct.rTensor L
        (AlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) s := by
  induction s using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add s t hs ht => simp_all

omit [NumberField L] in
/-- The finite component of `s ∈ 𝔸_K ⊗[K] L`, after distributing the tensor product over the
product `𝔸_K = K_∞ × 𝔸_{K,f}`, is its base change along the projection `𝔸_K → 𝔸_{K,f}`. -/
private theorem snd_prodLeft (s : AdeleRing (𝓞 K) K ⊗[K] L) :
    (TensorProduct.prodLeft K K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) L s).2 =
      Algebra.TensorProduct.rTensor L
        (AlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) s := by
  induction s using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add s t hs ht => simp_all

/-- **The adele norm is the norm of the base change.** For `s ∈ 𝔸_K ⊗[K] L`, the adele norm of
the image of `s` in `𝔸_L` is the norm of `s` over `𝔸_K`. -/
theorem adeleNorm_adeleBaseChangeAlgEquiv (s : AdeleRing (𝓞 K) K ⊗[K] L) :
    adeleNorm K L (adeleBaseChangeAlgEquiv K L s) = Algebra.norm (AdeleRing (𝓞 K) K) s := by
  have he : adeleBaseChangeAlgEquiv K L s = adeleBaseChangeHom K L s :=
    AlgHom.congr_fun (adeleBaseChangeAlgEquiv_toAlgHom K L) s
  have hfst : (adeleBaseChangeHom K L s).1 = infiniteAdeleBaseChangeAlgEquiv K L
      (Algebra.TensorProduct.rTensor L
        (AlgHom.fst K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) s) := by
    rw [adeleBaseChangeHom_fst, fst_prodLeft]
    exact (AlgHom.congr_fun (infiniteAdeleBaseChangeAlgEquiv_toAlgHom K L) _).symm
  have hsnd : (adeleBaseChangeHom K L s).2 = finiteAdeleBaseChangeAlgEquiv K L
      (Algebra.TensorProduct.rTensor L
        (AlgHom.snd K (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) s) := by
    rw [adeleBaseChangeHom_snd, snd_prodLeft]
    exact (AlgHom.congr_fun (finiteAdeleBaseChangeAlgEquiv_toAlgHom K L) _).symm
  rw [he]
  refine Prod.ext ?_ ?_
  · rw [adeleNorm_fst, hfst, infiniteAdeleNorm_infiniteAdeleBaseChangeAlgEquiv,
      Algebra.norm_rTensor]
    rfl
  · rw [adeleNorm_snd, hsnd, finiteAdeleNorm_finiteAdeleBaseChangeAlgEquiv,
      Algebra.norm_rTensor]
    rfl

end TauCeti.GlobalNumberFields
