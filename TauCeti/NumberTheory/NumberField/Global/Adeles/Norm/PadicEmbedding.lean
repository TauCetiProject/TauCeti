/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding
public import TauCeti.RingTheory.Norm.Embeddings

/-!
# The extension of a `p`-adic embedding to the finite adeles, at norms

Let `L / K` be an extension of number fields, `p` a prime, `F` a normed field which is a normed
algebra over `ℚ_[p]`, `E` an algebraically closed field of characteristic zero (such as `ℂ`, or
`F` itself when it is algebraically closed), `ι : E →+* F` and `τ : K →+* E`. The continuous
extension of `ι ∘ τ` to the finite adeles of `K`, evaluated at the norm `N_{L/K} x` of a finite
adele `x` of `L`, is the product over the embeddings `σ : L → E` above `τ` of the extensions of
`ι ∘ σ` at `x`. This is the adelic form of `τ (N_{L/K} y) = ∏_{σ ∣ τ} σ y`, the product over the
`σ : L → E` with `σ|_K = τ`, and follows from it by density of `L` in its finite adeles.

## Main results

* `RingHom.finiteAdeleRingExtension_finiteAdeleNorm`: the extension of `ι ∘ τ` at a norm is the
  product of the extensions of the `ι ∘ σ` with `σ` above `τ`.
-/

public section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields

namespace RingHom

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {F : Type*} [NormedField F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]

open scoped Classical in
/-- **The extension of an embedding to the finite adeles on norms.** For `ι : E →+* F`, with `E`
algebraically closed of characteristic zero, and an embedding `τ : K → E`, the extension of `ι ∘ τ`
to the finite adeles, at the norm of a finite adele `x` of `L`, is the product over the embeddings
`σ : L → E` above `τ` of the extensions of `ι ∘ σ` at `x`. -/
theorem finiteAdeleRingExtension_finiteAdeleNorm (ι : E →+* F) (τ : K →+* E)
    (x : FiniteAdeleRing (𝓞 L) L) :
    (ι.comp τ).finiteAdeleRingExtension p (finiteAdeleNorm K L x) =
      ∏ σ ∈ Finset.univ.filter fun σ : L →+* E ↦ σ.comp (algebraMap K L) = τ,
        (ι.comp σ).finiteAdeleRingExtension p x := by
  have hl : Continuous fun x ↦ (ι.comp τ).finiteAdeleRingExtension p (finiteAdeleNorm K L x) :=
    ((ι.comp τ).continuous_finiteAdeleRingExtension p).comp (continuous_finiteAdeleNorm K L)
  have hr : Continuous fun x ↦ ∏ σ ∈ Finset.univ.filter fun σ : L →+* E ↦
      σ.comp (algebraMap K L) = τ, (ι.comp σ).finiteAdeleRingExtension p x :=
    continuous_finsetProd _ fun σ _ ↦ (ι.comp σ).continuous_finiteAdeleRingExtension p
  -- Both sides are continuous, so it suffices to compare them on the dense image of `L`.
  refine congrFun ((FiniteAdeleRing.denseRange_algebraMap (𝓞 L) L).equalizer hl hr
    (funext fun y ↦ ?_)) x
  simp only [Function.comp_apply, finiteAdeleNorm_algebraMap, finiteAdeleRingExtension_algebraMap,
    RingHom.comp_apply]
  rw [τ.apply_norm_eq_finprod_comp_algebraMap_eq,
    finprod_cond_eq_prod_of_cond_iff _ fun _ ↦ (Finset.mem_filter_univ _).symm, map_prod]

end RingHom
