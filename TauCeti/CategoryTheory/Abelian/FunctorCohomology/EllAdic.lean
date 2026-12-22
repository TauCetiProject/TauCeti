/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing
public import TauCeti.RingTheory.WittVector.LocallyConstant

/-!
# The coefficient `ℤ_ℓ` on test rings

Let `ℓ` be a prime. For a topological space `X`, the ring `W(LC(X, 𝔽_ℓ))` of `ℓ`-typical Witt
vectors of locally constant functions `X → 𝔽_ℓ` is a `ℤ_ℓ`-algebra without `ℓ`-torsion, whose
multiples of `ℓ ^ k` are the Witt vectors with vanishing first `k` coordinates
(`TauCeti.RingTheory.WittVector.LocallyConstant`).

The *coefficient `ℤ_ℓ` on test rings* (`TauCeti.TestRingCat.ellAdicCoeff ℓ`) sends a test ring `A`
to `W(LC_{𝔽_ℓ}(A))`, where `LC_{𝔽_ℓ}(A)` is the ring of locally constant functions
`Spec A → 𝔽_ℓ`. Its cohomology `Extⁿ(N, ℤ_ℓ)` is a `ℤ_ℓ`-module, and `ℓ`-adic cohomology on test
rings is `ℚ_ℓ` tensored with it.

## Main definitions

* `TauCeti.TestRingCat.ellAdicCoeff ℓ`: the coefficient `ℤ_ℓ` on test rings.
* `TauCeti.TestRingCat.ellAdicTruncate ℓ k`: the reduction `ℤ_ℓ → LC_{W_k(𝔽_ℓ)}`, truncating
  Witt vectors to length `k` pointwise on the spectrum.
* `TauCeti.TestRingCat.ellAdicConstantCoeff ℓ`: the reduction `ℤ_ℓ → LC_{𝔽_ℓ}`, the zeroth Witt
  coordinate.

## Main results

* `TauCeti.TestRingCat.modShortExact_ellAdicTruncate`: for every `k`, the sequence
  `0 → ℤ_ℓ → ℤ_ℓ → LC_{W_k(𝔽_ℓ)} → 0` of coefficients, whose first map is multiplication by
  `ℓ ^ k`, is short exact.
* `TauCeti.TestRingCat.modShortExact_ellAdicConstantCoeff`: the case `k = 1`, with last term
  `LC_{𝔽_ℓ}`.

## Provenance

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declarations `New.Variety.ellAdicCoeff`,
`New.Variety.exists_ellAdicCoeff_modShortExact_pow` and the first half of
`New.Variety.exists_ellAdicCoeff_modShortExact`); Apache 2.0, Copyright 2026 Anthropic, PBC.
The reductions are stated here as explicit maps rather than as existence statements.
-/

public section

open CategoryTheory WittVector

universe u v

namespace TauCeti.TestRingCat

open LocallyConstant

variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "𝕎" => WittVector ℓ

/-- **The coefficient `ℤ_ℓ` on test rings**: a test ring `A` goes to the `ℤ_ℓ`-module
`W(LC_{𝔽_ℓ}(A))` of Witt vectors of locally constant functions `Spec A → 𝔽_ℓ`, a map of test rings
acting by pulling back along the induced map of spectra. It stays exposed: the components of the
maps out of it (`ellAdicTruncate_app_apply`, `ellAdicConstantCoeff_app_apply`) are stated on
the Witt vectors themselves, which needs `(ellAdicCoeff ℓ).obj A` to be this module by definition.
-/
@[expose] noncomputable def ellAdicCoeff : TestRingCat.{u} ⥤ ModuleCat.{u} ℤ_[ℓ] where
  obj A := ModuleCat.of ℤ_[ℓ] (𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ)))
  map f := ModuleCat.ofHom
    (wittMap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩).toLinearMap
  map_id A := by
    ext x : 2
    -- pulling back along the identity of the spectrum fixes every coordinate
    exact WittVector.ext fun n ↦ LocallyConstant.ext fun a ↦ by simp
  map_comp f g := by
    ext x : 2
    -- the map of spectra of a composite is the composite of the maps of spectra
    exact WittVector.ext fun n ↦ LocallyConstant.ext fun a ↦ by simp

/-- The value of `ellAdicCoeff ℓ` at a test ring `A` is `W(LC_{𝔽_ℓ}(A))`. -/
theorem ellAdicCoeff_obj (A : TestRingCat.{u}) :
    (ellAdicCoeff ℓ).obj A =
      ModuleCat.of ℤ_[ℓ] (𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :=
  rfl

/-- A map of test rings acts on `ellAdicCoeff ℓ` by pulling back along the map of spectra. -/
@[simp]
theorem ellAdicCoeff_map_apply {A B : TestRingCat.{u}} (f : A ⟶ B)
    (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :
    (ellAdicCoeff ℓ).map f x =
      wittMap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩ x :=
  rfl

/-- The reduction `ℤ_ℓ → LC_{W_k(𝔽_ℓ)}` of coefficients on test rings: truncation of Witt vectors
to length `k`, pointwise on the spectrum. -/
noncomputable def ellAdicTruncate (k : ℕ) :
    Functor.moduleCoeff (ellAdicCoeff.{u} ℓ) ⟶
      locallyConstant.{0, u} (TruncatedWittVector ℓ k (ZMod ℓ)) where
  app A := AddCommGrpCat.ofHom (truncateWitt ℓ (PrimeSpectrum A.obj) k)
  naturality A B f := by
    ext (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) : 2
    refine LocallyConstant.ext fun a ↦ TruncatedWittVector.ext fun i ↦ ?_
    -- read both sides through `wittMap` and `truncateWitt`, whose coordinate lemmas finish
    change (truncateWitt ℓ (PrimeSpectrum B.obj) k
        (wittMap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩ x) a).coeff i =
      (truncateWitt ℓ (PrimeSpectrum A.obj) k x (PrimeSpectrum.comap f.hom.hom a)).coeff i
    simp

/-- The component of `ellAdicTruncate ℓ k` at a test ring `A` is `truncateWitt`. -/
theorem ellAdicTruncate_app_apply (k : ℕ) (A : TestRingCat.{u})
    (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :
    (ellAdicTruncate ℓ k).app A x = truncateWitt ℓ (PrimeSpectrum A.obj) k x :=
  (rfl)

/-- **Reduction modulo `ℓ ^ k`.** The sequence `0 → ℤ_ℓ → ℤ_ℓ → LC_{W_k(𝔽_ℓ)} → 0` of
coefficients on test rings, whose first map is multiplication by `ℓ ^ k` and whose second map is
`ellAdicTruncate ℓ k`, is short exact. -/
theorem modShortExact_ellAdicTruncate (k : ℕ) :
    ModShortExact ((ℓ : ℤ_[ℓ]) ^ k) (ellAdicTruncate.{u} ℓ k) :=
  modShortExact_of_isSMulRegular_of_isSMulReductionMod
    (fun _ ↦ WittVector.isSMulRegular_locallyConstant ℓ k)
    fun A ↦ isSMulReductionMod_truncateWitt ℓ (PrimeSpectrum A.obj) k

/-- The reduction `ℤ_ℓ → LC_{𝔽_ℓ}` of coefficients on test rings: the zeroth Witt coordinate. -/
noncomputable def ellAdicConstantCoeff :
    Functor.moduleCoeff (ellAdicCoeff.{u} ℓ) ⟶ locallyConstant.{0, u} (ZMod ℓ) where
  app A := AddCommGrpCat.ofHom (WittVector.constantCoeff (p := ℓ)
    (R := LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))).toAddMonoidHom
  naturality A B f := by
    ext (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) : 2
    change WittVector.constantCoeff
      (wittMap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩ x) = _
    rw [WittVector.constantCoeff_apply, coeff_wittMap]
    -- the zeroth coordinate of a pulled-back Witt vector is the pulled-back zeroth coordinate
    rfl

/-- The component of `ellAdicConstantCoeff ℓ` at a test ring `A` is the zeroth Witt
coordinate. -/
theorem ellAdicConstantCoeff_app_apply (A : TestRingCat.{u})
    (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :
    (ellAdicConstantCoeff ℓ).app A x = x.coeff 0 :=
  (rfl)

/-- **Reduction modulo `ℓ`.** The sequence `0 → ℤ_ℓ → ℤ_ℓ → LC_{𝔽_ℓ} → 0` of coefficients on test
rings, whose first map is multiplication by `ℓ` and whose second map is the zeroth Witt
coordinate, is short exact. -/
theorem modShortExact_ellAdicConstantCoeff :
    ModShortExact (ℓ : ℤ_[ℓ]) (ellAdicConstantCoeff.{u} ℓ) :=
  modShortExact_of_isSMulRegular_of_isSMulReductionMod
    (fun A ↦ pow_one (ℓ : ℤ_[ℓ]) ▸
      WittVector.isSMulRegular_locallyConstant (X := PrimeSpectrum A.obj) ℓ 1)
    fun _ ↦ WittVector.isSMulReductionMod_coeff_zero_locallyConstant ℓ

end TauCeti.TestRingCat
