/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteExistence
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Characters of exponent `p` prescribed on an open subgroup of the finite ideles

Let `K` be a number field, `A` a divisible abelian group (such as `ℚ/ℤ`) and `ψ` a homomorphism
from the finite ideles `𝔸_{K,f}^×` to `A` with open kernel and `pψ = 0`. The existence theorem
(`TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`) needs `ψ` to be
trivial on `K^×`. Here `ψ` is only assumed trivial on the principal ideles inside an open subgroup
`U`, and the conclusion is a Galois character that agrees with `ψ` on `U`, still killed by `p`.
For this, `U` must contain the `p`-th powers of `U^T`, the finite ideles that are units outside a
set `T` of places with `K^× · U^T = 𝔸_{K,f}^×`. Such `T` exist by
`IsDedekindDomain.FiniteAdeleRing.exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top`.

## Main results

* `TauCeti.ClassFieldTheory.exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one`: under these
  hypotheses there is a homomorphism `μ : G_K^ab → A` with open kernel, killed by `p`, with
  `μ (Art_K a) = ψ a` for every `a ∈ U`.

The proof extends `ψ|_U` to a homomorphism `θ` on `𝔸_{K,f}^×` trivial on `K^×`, by injectivity
of divisible groups (`Module.Baer.of_divisible`). Its kernel contains `ker ψ ∩ U`, so it is open,
and `pθ` vanishes on `K^×` and on `U^T`, hence everywhere. The existence theorem is applied to `θ`
with values in the `p`-torsion of `A`, which gives `pμ = 0` without surjectivity of `Art_K`.

## Provenance

The statement follows the private lemma
`exists_nsmul_eq_zero_abelianLift_artinMap_eq_of_apply_principalIdele_eq_one` in
`src/Lib/ClassField/Grunwald.lean` of [lsernau/grh-lean][grh] at `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), for an arbitrary divisible target instead of `ℚ/ℤ`
and without its hypothesis that `K` is totally complex. The step through the `p`-torsion of `A`
replaces grh's use of the surjectivity of the Artin map.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Grunwald.lean
-/

public noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {A : Type*} [AddCommGroup A] [DivisibleBy A ℤ]

/-- A homomorphism `ψ` of the finite ideles to a divisible group that is trivial on the principal
ideles in a subgroup `U` agrees on `U` with a homomorphism trivial on all of `K^×`. -/
private theorem exists_eqOn_of_unitEmbedding_eq_one
    (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* Multiplicative A) (U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ)
    (hψ : ∀ x : Kˣ, FiniteAdeleRing.unitEmbedding (𝓞 K) K x ∈ U →
      ψ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    ∃ θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* Multiplicative A,
      (∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) ∧ ∀ a ∈ U, θ a = ψ a := by
  set R := (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range
  -- `ψ|_U` factors through the image `f.range` of `U` in `𝔸_{K,f}^× / K^×` ...
  let f : U →* (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ R := (QuotientGroup.mk' R).comp U.subtype
  have hf : f.rangeRestrict.ker ≤ (ψ.comp U.subtype).ker := by
    rintro ⟨a, ha⟩ hk
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hk
    obtain ⟨x, rfl⟩ := (QuotientGroup.eq_one_iff a).mp hk
    exact hψ x ha
  let g := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨_, hf⟩
  -- ... and extends from `f.range` to the quotient, as `A` is injective.
  obtain ⟨e, he⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    (M := Additive f.range) (N := Additive ((FiniteAdeleRing (𝓞 K) K)ˣ ⧸ R))
    (MonoidHom.toAdditive f.range.subtype) (fun _ _ h ↦
      Additive.toMul.injective (Subtype.val_injective (Additive.ofMul.injective h)))
    (MonoidHom.toAdditiveLeft g)
  refine ⟨(AddMonoidHom.toMultiplicativeRight e).comp (QuotientGroup.mk' R), fun x ↦ ?_,
    fun a ha ↦ ?_⟩
  · rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).mpr (MonoidHom.mem_range.mpr ⟨x, rfl⟩), map_one]
  · have h := DFunLike.congr_fun he (Additive.ofMul (f.rangeRestrict ⟨a, ha⟩))
    exact (congrArg Multiplicative.ofAdd h).trans
      (f.rangeRestrict.liftOfRightInverse_comp_apply _
        (Function.rightInverse_surjInv f.rangeRestrict_surjective) ⟨_, hf⟩ ⟨a, ha⟩)

/-- **Existence relative to an open subgroup.** Let `ψ` be a homomorphism from the finite ideles
of a number field `K` to a divisible abelian group `A`, with open kernel and killed by `p`. Let
`T` be a set of places such that `K^×` and the ideles that are units outside `T` generate the
finite ideles, and let `U` be an open subgroup containing the `p`-th powers of those units. If
`ψ` is trivial on the principal ideles in `U`, then some homomorphism `μ : G_K^ab → A` with open
kernel and killed by `p` satisfies `μ ∘ Art_K = ψ` on `U`. -/
theorem exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one {p : ℕ}
    (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* Multiplicative A)
    (hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) (hψ_pow : ∀ a, ψ a ^ p = 1)
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : FiniteAdeleRing.sIntegralUnits (𝓞 K) K T ⊔
      (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range = ⊤)
    {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU_open : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hU_pow : ∀ b ∈ FiniteAdeleRing.sIntegralUnits (𝓞 K) K T, b ^ p ∈ U)
    (hψU : ∀ x : Kˣ, FiniteAdeleRing.unitEmbedding (𝓞 K) K x ∈ U →
      ψ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    ∃ μ : Field.absoluteGaloisGroupAbelianization K →* Multiplicative A,
      IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization K)) ∧
        (∀ g, μ g ^ p = 1) ∧ Set.EqOn (μ ∘ finiteIdeleArtinMap K) ψ U := by
  obtain ⟨θ, hθK, hθU⟩ := exists_eqOn_of_unitEmbedding_eq_one ψ U hψU
  have hθ_open : IsOpen (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ U) (fun a ha ↦ (hθU a ha.2).trans ha.1)
      (hψ_open.inter hU_open)
  -- `pθ` vanishes on `U^T` and on `K^×`, which generate the finite ideles.
  let H := (powMonoidHom p : Multiplicative A →* Multiplicative A).ker
  have hθ_pow (a : (FiniteAdeleRing (𝓞 K) K)ˣ) : θ a ∈ H := by
    refine (sup_le (c := ((powMonoidHom p).comp θ).ker) (fun b hb ↦ ?_) (fun b hb ↦ ?_))
      (hT.ge (Subgroup.mem_top a))
    · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, ← map_pow,
        hθU _ (hU_pow b hb), map_pow, hψ_pow]
    · obtain ⟨x, rfl⟩ := hb
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hθK, powMonoidHom_apply, one_pow]
  obtain ⟨μ, hμ_open, hμ⟩ := exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker
    (θ.codRestrict H hθ_pow) (fun x ↦ Subtype.ext (hθK x))
    (by rwa [MonoidHom.ker_codRestrict])
  refine ⟨H.subtype.comp μ, Subgroup.isOpen_mono (fun g hg ↦ ?_) hμ_open, fun g ↦ (μ g).property,
    fun a ha ↦ ?_⟩
  · rw [MonoidHom.mem_ker] at hg ⊢
    rw [MonoidHom.comp_apply, hg, map_one]
  · exact (congrArg Subtype.val (DFunLike.congr_fun hμ a)).trans (hθU a ha)

end TauCeti.ClassFieldTheory
