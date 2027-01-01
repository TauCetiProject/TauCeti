/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TestRing
public import TauCeti.RingTheory.WittVector.LocallyConstant

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.Topology.LocallyConstant.Basic

import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Finiteness
import TauCeti.RingTheory.WittVector.Complete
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

* `TauCeti.TestRingCat.isDerivedComplete_ellAdicCoeff`: the coefficient is derived `ℓ`-complete
  at each test ring.

* `TauCeti.TestRingCat.modShortExact_ellAdicTruncate`: for every `k`, the sequence
  `0 → ℤ_ℓ → ℤ_ℓ → LC_{W_k(𝔽_ℓ)} → 0` of coefficients, whose first map is multiplication by
  `ℓ ^ k`, is short exact.
* `TauCeti.TestRingCat.modShortExact_ellAdicConstantCoeff`: the case `k = 1`, with last term
  `LC_{𝔽_ℓ}`.
* `TauCeti.TestRingCat.isDerivedComplete_ellAdicCoeff_obj`: the value of `ℤ_ℓ` on each test ring is
  derived `ℓ`-complete.
* `TauCeti.TestRingCat.isDerivedComplete_extWithAction_ellAdicCoeff`: cohomology with coefficients
  `ℤ_ℓ` is derived `ℓ`-complete in every degree.
* `TauCeti.TestRingCat.finite_extWithAction_ellAdicCoeff`: if cohomology with coefficients
  `LC_{𝔽_ℓ}` is finite in a given degree, the cohomology with coefficients `ℤ_ℓ` in that degree is a
  finitely generated `ℤ_ℓ`-module.
* `TauCeti.TestRingCat.isDerivedComplete_extWithAction_ellAdicCoeff_ulift` and
  `TauCeti.TestRingCat.finite_extWithAction_ellAdicCoeff_ulift` give the same conclusions when the
  coefficients are lifted to a larger universe, with finiteness of the lifted mod-`ℓ` cohomology
  as the hypothesis of the second theorem.

## Provenance

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declarations `New.Variety.ellAdicCoeff`,
`New.Variety.exists_ellAdicCoeff_modShortExact_pow`, the first half of
`New.Variety.exists_ellAdicCoeff_modShortExact` and `New.Variety.finite_H_ellAdicCoeff`);
Apache 2.0, Copyright 2026 Anthropic, PBC.
The reductions are stated here as explicit maps rather than as existence statements.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian WittVector

universe t u w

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
    (wittComap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩).toLinearMap
  map_id _ := ModuleCat.hom_ext (congrArg AlgHom.toLinearMap (wittComap_id ℓ))
  map_comp f g := ModuleCat.hom_ext (congrArg AlgHom.toLinearMap (wittComap_comp ℓ
    ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩
    ⟨PrimeSpectrum.comap g.hom.hom, PrimeSpectrum.continuous_comap _⟩))

/-- The value of `ellAdicCoeff ℓ` at a test ring `A` is `W(LC_{𝔽_ℓ}(A))`. -/
theorem ellAdicCoeff_obj (A : TestRingCat.{u}) :
    (ellAdicCoeff ℓ).obj A =
      ModuleCat.of ℤ_[ℓ] (𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :=
  rfl

/-- The `ℤ_ℓ` coefficient on a test ring is derived complete for the ideal generated by `ℓ`. -/
theorem isDerivedComplete_ellAdicCoeff (A : TestRingCat.{u}) :
    IsDerivedComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) ((ellAdicCoeff ℓ).obj A) := by
  rw [ellAdicCoeff_obj]
  let W := WittVector ℓ (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))
  -- Take the carrier of the explicit `ModuleCat.of` given by `ellAdicCoeff_obj`.
  change IsDerivedComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) W
  let : IsAdicComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) W := by
    rcases isEmpty_or_nonempty (PrimeSpectrum A.obj) with hA | hA
    · infer_instance
    · exact (IsAdicComplete.span_natCast_iff (R := ℤ_[ℓ]) (S := W) (M := W) ℓ).2
        WittVector.isAdicCompleteIdealSpanP
  exact IsDerivedComplete.of_isAdicComplete

/-- A map of test rings acts on `ellAdicCoeff ℓ` by pulling back along the map of spectra. -/
@[simp]
theorem ellAdicCoeff_map_apply {A B : TestRingCat.{u}} (f : A ⟶ B)
    (x : 𝕎 (LocallyConstant (PrimeSpectrum A.obj) (ZMod ℓ))) :
    (ellAdicCoeff ℓ).map f x =
      wittComap ℓ ⟨PrimeSpectrum.comap f.hom.hom, PrimeSpectrum.continuous_comap _⟩ x :=
  rfl

/-- The reduction `ℤ_ℓ → LC_{W_k(𝔽_ℓ)}` of coefficients on test rings: truncation of Witt vectors
to length `k`, pointwise on the spectrum. -/
noncomputable def ellAdicTruncate (k : ℕ) :
    Functor.moduleCoeff (ellAdicCoeff.{u} ℓ) ⟶
      locallyConstant.{0, u} (TruncatedWittVector ℓ k (ZMod ℓ)) where
  app A := AddCommGrpCat.ofHom (truncateWitt ℓ (PrimeSpectrum A.obj) k).toAddMonoidHom
  naturality A B f := by
    ext x : 2
    -- `x` lies in the carrier of `forget₂ (ModuleCat ℤ_[ℓ]) AddCommGrpCat`, where `simp` does not
    -- rewrite with `ellAdicCoeff_map_apply` or `AddCommGrpCat.hom_ofHom`; up to unfolding these
    -- wrappers, the goal is `truncateWitt_wittComap`
    exact truncateWitt_wittComap ℓ k _ x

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
    ext x : 2
    -- as for `ellAdicTruncate`: up to unfolding the same wrappers, the goal is `coeff_wittComap`
    exact coeff_wittComap ℓ _ x 0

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

section Cohomology

/-- Each test ring has a derived `ℓ`-complete module of Witt-vector coefficients. -/
theorem isDerivedComplete_ellAdicCoeff_obj (A : TestRingCat.{u}) :
    IsDerivedComplete (Ideal.span {(ℓ : ℤ_[ℓ])}) ((ellAdicCoeff ℓ).obj A) := by
  rw [ellAdicCoeff_obj]
  exact _root_.WittVector.isDerivedComplete_span_natCast ℤ_[ℓ]

/-- For a functor `N` from test rings to abelian groups and any degree `n`, its cohomology with
coefficients `ℤ_ℓ` is derived `ℓ`-complete. -/
theorem isDerivedComplete_extWithAction_ellAdicCoeff
    [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{u})]
    (N : TestRingCat.{u} ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    IsDerivedComplete (Ideal.span {(ℓ : ℤ_[ℓ])})
      (ExtWithAction.{t} (Functor.moduleScalarAction (ellAdicCoeff ℓ)) N n) :=
  Functor.isDerivedComplete_extWithAction (isDerivedComplete_ellAdicCoeff_obj ℓ) N n

/-- Let `N` be a functor from test rings to abelian groups. If its degree-`n` cohomology with
coefficients in locally constant `𝔽_ℓ`-valued functions is finite, then its degree-`n` cohomology
with coefficients `ℤ_ℓ` is a finitely generated `ℤ_ℓ`-module. -/
theorem finite_extWithAction_ellAdicCoeff [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{u})]
    {N : TestRingCat.{u} ⥤ AddCommGrpCat.{u}} {n : ℕ}
    (hfin : Finite (Ext.{t} N (locallyConstant (ZMod ℓ)) n)) :
    Module.Finite ℤ_[ℓ] (ExtWithAction.{t} (Functor.moduleScalarAction (ellAdicCoeff ℓ)) N n) :=
  (modShortExact_ellAdicConstantCoeff ℓ).finite_extWithAction_padicInt
    (isDerivedComplete_extWithAction_ellAdicCoeff ℓ N n) hfin

/-- For a functor `N` from test rings to abelian groups in universe `max u w` and any degree `n`,
its cohomology with the lifted `ℤ_ℓ` coefficient is derived `ℓ`-complete. -/
theorem isDerivedComplete_extWithAction_ellAdicCoeff_ulift
    [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max u w})]
    (N : TestRingCat.{u} ⥤ AddCommGrpCat.{max u w}) (n : ℕ) :
    IsDerivedComplete (Ideal.span {(ℓ : ℤ_[ℓ])})
      (ExtWithAction.{t}
        (Functor.moduleScalarAction (ellAdicCoeff ℓ ⋙ ModuleCat.uliftFunctor.{w} ℤ_[ℓ])) N n) := by
  refine Functor.isDerivedComplete_extWithAction (fun A ↦ ?_) N n
  rw [Functor.comp_obj, ModuleCat.uliftFunctor_obj]
  exact (isDerivedComplete_ellAdicCoeff_obj ℓ A).of_linearEquiv ULift.moduleEquiv.symm

/-- If the degree-`n` cohomology of a functor `N` from test rings to abelian groups in universe
`max u w` with lifted `LC_{𝔽_ℓ}` coefficients is finite, then the cohomology with the lifted `ℤ_ℓ`
coefficient in degree `n` is a finitely generated `ℤ_ℓ`-module. -/
theorem finite_extWithAction_ellAdicCoeff_ulift
    [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max u w})]
    {N : TestRingCat.{u} ⥤ AddCommGrpCat.{max u w}} {n : ℕ}
    (hfin : Finite (Ext.{t} N ((Functor.uliftCoeff.{w} TestRingCat.{u}).obj
      (locallyConstant (ZMod ℓ))) n)) :
    Module.Finite ℤ_[ℓ]
      (ExtWithAction.{t}
        (Functor.moduleScalarAction (ellAdicCoeff ℓ ⋙ ModuleCat.uliftFunctor.{w} ℤ_[ℓ])) N n) := by
  have hred : ModShortExact (Φ := ellAdicCoeff ℓ ⋙ ModuleCat.uliftFunctor.{w} ℤ_[ℓ]) (ℓ : ℤ_[ℓ])
      ((Functor.uliftCoeff.{w} TestRingCat.{u}).map (ellAdicConstantCoeff ℓ)) :=
    (modShortExact_ellAdicConstantCoeff ℓ).uliftCoeff
  exact hred.finite_extWithAction_padicInt
    (isDerivedComplete_extWithAction_ellAdicCoeff_ulift ℓ N n) hfin

end Cohomology

end TauCeti.TestRingCat
