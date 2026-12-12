/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Continuity
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.BaseChange

/-!
# Base change of algebraic Hecke characters on finite ideles

Let `θ` be a character of the finite ideles of a number field `K` with open kernel and infinity
type `n`: on principal finite ideles, `θ(a) = ∏ τ, τ(a) ^ (-n τ)`. For every extension `L / K` of
number fields, the **base change** `θ ∘ N_{L/K}`, with `N_{L/K}` the norm from the finite ideles
of `L` to those of `K`, has open kernel, since the norm is continuous, and infinity type the base
change of `n`, whose exponent at `τ : L → ℂ` is `n (τ|_K)`. Indeed, on a principal finite idele
the norm of finite ideles is the norm of `L / K`, and
`∏_{σ : K → ℂ} σ(N_{L/K} a) ^ m(σ) = ∏_{τ : L → ℂ} τ(a) ^ m(τ|_K)`. So `θ ∘ N_{L/K}` is again an
algebraic Hecke character, for every number field `K`.

The hypotheses on `θ` have the form used in `MonoidHom.exists_pow_eq_prod_of_isOpen_ker` and
`MonoidHom.norm_map_eq_ideleNorm_rpow`. For Hecke characters as characters of the idele class
group, base change is `TauCeti.GlobalNumberFields.HeckeCharacter.IsAlgebraic.baseChange`.

## Main results

* `MonoidHom.coe_comp_unitsMap_finiteAdeleNorm_apply_unitEmbedding`: the value of `θ ∘ N_{L/K}`
  at a principal finite idele.
* `MonoidHom.isOpen_ker_comp_unitsMap_finiteAdeleNorm_and_coe_apply_unitEmbedding`: `θ ∘ N_{L/K}`
  has open kernel and infinity type the base change of `n`.

## Provenance

Adapted from `New.AlgHeckeChar.baseChange` in
`grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean` of
[grh-lean at `72fead1`](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026
Anthropic, PBC). See J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968),
Chapter II.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields

namespace MonoidHom

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- **Base change of algebraic Hecke characters.** If `θ` has infinity type `n`, that is
`θ(a) = ∏ τ, τ(a) ^ (-n τ)` on principal finite ideles of `K`, then `θ ∘ N_{L/K}` has infinity
type the base change of `n`: its exponent at `τ : L → ℂ` is `n (τ|_K)`. -/
theorem coe_comp_unitsMap_finiteAdeleNorm_apply_unitEmbedding
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (a : Lˣ) :
    (θ.comp (Units.map (finiteAdeleNorm K L)) (unitEmbedding (𝓞 L) L a) : ℂ) =
      ∏ τ : L →+* ℂ, τ (a : L) ^ (-AlgebraicInfinityType.baseChange L n τ) := by
  have h := congrArg Units.val (DFunLike.congr_fun
    (AlgebraicInfinityType.embeddingCharacter_baseChange (L := L) (-n)) a)
  rw [MonoidHom.comp_apply, unitsMap_finiteAdeleNorm_unitEmbedding, hθ]
  simpa only [MonoidHom.comp_apply, map_neg, Pi.neg_apply,
    AlgebraicInfinityType.coe_embeddingCharacter_apply, TauCeti.Algebra.coe_normUnits,
    Units.coe_map, MonoidHom.coe_ofClass] using h.symm

variable (L) in
/-- **Base change of algebraic Hecke characters**, in the form used by
`MonoidHom.exists_pow_eq_prod_of_isOpen_ker`: if `θ` has open kernel and infinity type `n`, then
for every extension `L / K` of number fields the character `θ ∘ N_{L/K}` of the finite ideles of
`L` has open kernel, since the norm of finite ideles is continuous, and infinity type the base
change of `n`. -/
theorem isOpen_ker_comp_unitsMap_finiteAdeleNorm_and_coe_apply_unitEmbedding
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) {n : AlgebraicInfinityType K}
    (hθ : ∀ a : Kˣ, (θ (unitEmbedding (𝓞 K) K a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ)) :
    IsOpen ((θ.comp (Units.map (finiteAdeleNorm K L))).ker : Set (FiniteAdeleRing (𝓞 L) L)ˣ) ∧
      ∀ a : Lˣ, (θ.comp (Units.map (finiteAdeleNorm K L)) (unitEmbedding (𝓞 L) L a) : ℂ) =
        ∏ τ : L →+* ℂ, τ (a : L) ^ (-AlgebraicInfinityType.baseChange L n τ) :=
  ⟨hopen.preimage (Units.continuous_map (continuous_finiteAdeleNorm K L)),
    θ.coe_comp_unitsMap_finiteAdeleNorm_apply_unitEmbedding hθ⟩

end MonoidHom
