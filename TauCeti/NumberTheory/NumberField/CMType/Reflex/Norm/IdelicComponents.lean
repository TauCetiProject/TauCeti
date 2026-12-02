/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.FiniteIdelic
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfiniteBaseChange
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic

/-!
# The infinite and finite components of the idelic reflex norm

Let `Φ` be a CM type on a number field `E` and `k ⊆ ℂ` a number field containing the reflex
field. The reflex norm on `R`-points `N_{k,Φ} : (k ⊗_ℚ R)ˣ → (E ⊗_ℚ R)ˣ` with `R = 𝔸_{ℚ,∞}` the
infinite adeles of `ℚ` gives the reflex norm on infinite ideles `𝔸_{k,∞}ˣ → 𝔸_{E,∞}ˣ`, through
the base change of infinite adeles `𝔸_{ℚ,∞} ⊗_ℚ L ≃ 𝔸_{L,∞}`
(`TauCeti.GlobalNumberFields.infiniteAdeleBaseChangeAlgEquiv`). The idelic reflex norm
`𝔸_kˣ → 𝔸_Eˣ` (`TauCeti.CMType.idelicReflexNorm`) is the product of this map and the reflex norm
on finite ideles (`TauCeti.CMType.finiteIdelicReflexNorm`) along `𝔸_L = 𝔸_{L,∞} × 𝔸_{L,f}`,
because the reflex norm on `R`-points is natural in `R` (`TauCeti.CMType.reflexNormBaseChange_map`)
and the base change of adeles is the product of the base changes of infinite and finite adeles.

## Main definitions

* `TauCeti.CMType.infiniteIdelicReflexNorm Φ hk`: the reflex norm `𝔸_{k,∞}ˣ →* 𝔸_{E,∞}ˣ`.

## Main results

* `TauCeti.CMType.fst_idelicReflexNorm`: the infinite component of the idelic reflex norm is the
  reflex norm on infinite ideles of the infinite component.
* `TauCeti.CMType.toFiniteIdele_idelicReflexNorm`: the finite component of the idelic reflex norm
  is the reflex norm on finite ideles of the finite component.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension InfiniteAdeleExtension FiniteAdeleExtension

namespace TauCeti

namespace GlobalNumberFields

variable (L : Type*) [Field L] [NumberField L]

/-- The infinite component of the base change of adeles `L ⊗_ℚ 𝔸_ℚ ≃ 𝔸_L` is the base change of
infinite adeles of the infinite component. -/
theorem fst_adeleBaseChangeAlgEquiv_ofCommRight (y : L ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ) :
    ((adeleBaseChangeAlgEquiv ℚ L).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ L) y).1 =
      (infiniteAdeleBaseChangeAlgEquiv ℚ L).ofCommRight
          (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ L)
        (Algebra.TensorProduct.map (B := AdeleRing (𝓞 ℚ) ℚ) (AlgHom.id ℚ L)
          (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul x a =>
    simp only [AlgEquiv.ofCommRight_apply, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, adeleBaseChangeAlgEquiv_tmul,
      infiniteAdeleBaseChangeAlgEquiv_tmul]
    rw [AdeleRing.fst_mul, adeleExtension_fst, AdeleRing.algebraMap_fst_def]
    rfl
  | add y z hy hz =>
    rw [map_add, map_add, map_add, ← hy, ← hz]
    rfl

/-- The finite component of the base change of adeles `L ⊗_ℚ 𝔸_ℚ ≃ 𝔸_L` is the base change of
finite adeles of the finite component. -/
theorem snd_adeleBaseChangeAlgEquiv_ofCommRight (y : L ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ) :
    ((adeleBaseChangeAlgEquiv ℚ L).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ L) y).2 =
      (finiteAdeleBaseChangeAlgEquiv ℚ L).ofCommRight
          (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ L)
        (Algebra.TensorProduct.map (B := AdeleRing (𝓞 ℚ) ℚ) (AlgHom.id ℚ L)
          (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul x a =>
    simp only [AlgEquiv.ofCommRight_apply, Algebra.TensorProduct.comm_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, adeleBaseChangeAlgEquiv_tmul,
      finiteAdeleBaseChangeAlgEquiv_tmul]
    -- The adele type synonym hides the product-ring second projection from rewriting.
    change (adeleExtension (𝓞 ℚ) ℚ (𝓞 L) L a).2 * (algebraMap L (AdeleRing (𝓞 L) L) x).2 = _
    rw [adeleExtension_snd, AdeleRing.algebraMap_snd_def]
    rfl
  | add y z hy hz =>
    rw [map_add, map_add, map_add, ← hy, ← hz]
    rfl

end GlobalNumberFields

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- **The reflex norm on infinite ideles** `𝔸_{k,∞}ˣ → 𝔸_{E,∞}ˣ` of a CM type `Φ` on `E`, for a
number field `k ⊆ ℂ` containing the reflex field: the reflex norm `N_{k,Φ}` on `𝔸_{ℚ,∞}`-points,
transported by `k ⊗_ℚ 𝔸_{ℚ,∞} ≃ 𝔸_{k,∞}` and `E ⊗_ℚ 𝔸_{ℚ,∞} ≃ 𝔸_{E,∞}`. -/
def infiniteIdelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (InfiniteAdeleRing k)ˣ →* (InfiniteAdeleRing E)ˣ :=
  (Units.mapEquiv ((infiniteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight
      (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)).toMulEquiv).toMonoidHom.comp
    ((Φ.reflexNormUnits hk (InfiniteAdeleRing ℚ)).comp
      (Units.mapEquiv ((infiniteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
        (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm.toMulEquiv).toMonoidHom)

/-- The reflex norm on infinite ideles is the reflex norm on `𝔸_{ℚ,∞}`-points, transported by the
base change of infinite adeles. -/
theorem coe_infiniteIdelicReflexNorm_apply (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (InfiniteAdeleRing k)ˣ) :
    (Φ.infiniteIdelicReflexNorm hk a : InfiniteAdeleRing E) =
      (infiniteAdeleBaseChangeAlgEquiv ℚ E).ofCommRight
          (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (Φ.reflexNormBaseChange hk (InfiniteAdeleRing ℚ)
          (((infiniteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
            (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).symm a)) := by
  simp [infiniteIdelicReflexNorm, coe_reflexNormUnits_apply]

/-- **The reflex norm on principal infinite ideles.** For `a ∈ kˣ`, the reflex norm of the
principal infinite idele `a` is the principal infinite idele `N_{k,Φ}(a)`. -/
@[simp]
theorem infiniteIdelicReflexNorm_algebraMap (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : kˣ) :
    (Φ.infiniteIdelicReflexNorm hk
        (Units.map (algebraMap k (InfiniteAdeleRing k) : k →* InfiniteAdeleRing k) a) :
        InfiniteAdeleRing E) =
      algebraMap E (InfiniteAdeleRing E) (Φ.reflexNorm hk a) := by
  simp [coe_infiniteIdelicReflexNorm_apply, Algebra.TensorProduct.algebraMap_apply,
    reflexNormBaseChange_tmul_one]

/-- **The infinite component of the idelic reflex norm.** The infinite component of
`N_{k,Φ}(a)` for an idele `a` of `k` is the reflex norm on infinite ideles of the infinite
component of `a`. -/
theorem fst_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E).1 =
      Φ.infiniteIdelicReflexNorm hk
        (Units.map (MonoidHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)) a) := by
  rw [coe_idelicReflexNorm_apply, fst_adeleBaseChangeAlgEquiv_ofCommRight,
    reflexNormBaseChange_map Φ hk (R := AdeleRing (𝓞 ℚ) ℚ), coe_infiniteIdelicReflexNorm_apply]
  congr 2
  apply ((infiniteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
    (infiniteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).injective
  rw [AlgEquiv.apply_symm_apply, ← fst_adeleBaseChangeAlgEquiv_ofCommRight,
    AlgEquiv.apply_symm_apply]
  rfl

/-- **The finite component of the idelic reflex norm.** The finite component of `N_{k,Φ}(a)` for
an idele `a` of `k` is the reflex norm on finite ideles of the finite component of `a`. -/
theorem toFiniteIdele_idelicReflexNorm (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    IdeleGroup.toFiniteIdele (𝓞 E) E (Φ.idelicReflexNorm hk a) =
      Φ.finiteIdelicReflexNorm hk (IdeleGroup.toFiniteIdele (𝓞 k) k a) := by
  ext1
  rw [IdeleGroup.coe_toFiniteIdele, coe_idelicReflexNorm_apply,
    snd_adeleBaseChangeAlgEquiv_ofCommRight, reflexNormBaseChange_map Φ hk (R := AdeleRing (𝓞 ℚ) ℚ),
    coe_finiteIdelicReflexNorm_apply]
  congr 2
  apply ((finiteAdeleBaseChangeAlgEquiv ℚ k).ofCommRight
    (finiteAdeleBaseChangeAlgEquiv_one_tmul ℚ k)).injective
  rw [AlgEquiv.apply_symm_apply, ← snd_adeleBaseChangeAlgEquiv_ofCommRight,
    AlgEquiv.apply_symm_apply]
  exact (IdeleGroup.coe_toFiniteIdele _ _ a).symm

end CMType

end TauCeti
