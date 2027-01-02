/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.EllAdic
public import TauCeti.Algebra.Homology.Ext.EquivFor.Basic

import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.ExtEquivFor

/-!
# Mod-`ℓ` equivalences induce `ℓ`-adic equivalences on test rings

Let `ℓ` be a prime. A map `f : N' ⟶ N` of functors from test rings to abelian groups that induces
isomorphisms on cohomology with coefficients `LC_{𝔽_ℓ}` also induces isomorphisms on cohomology
with coefficients `ℤ_ℓ` (`TauCeti.TestRingCat.ellAdicCoeff ℓ`). This is the adic step: the
sequence `0 → ℤ_ℓ → ℤ_ℓ → LC_{𝔽_ℓ} → 0` whose first map is multiplication by `ℓ` is short exact,
and cohomology with coefficients `ℤ_ℓ` is derived `ℓ`-complete in every degree. Tensoring with
`ℚ_ℓ` over `ℤ_ℓ` gives the statement for `ℓ`-adic cohomology.

The tools are the adic step for comparisons,
`CategoryTheory.Functor.IsExtComparisonBijective.of_mod`, and the bridge
`CategoryTheory.Functor.isExtComparisonBijective_id_iff_isExtEquivFor`, which identifies
equivalences for a coefficient with bijective comparisons along the identity functor.

## Main results

* `CategoryTheory.IsExtEquivFor.of_mod`: let `0 → Φ → Φ → G → 0` be short exact with first map
  multiplication by `a`, and let the cohomology of `N` and `N'` with coefficients `Φ` be derived
  `a`-complete in every degree. Then an equivalence `N' ⟶ N` for `G` is an equivalence for `Φ`.
* `TauCeti.TestRingCat.isExtEquivFor_ellAdicCoeff`: an equivalence for `LC_{𝔽_ℓ}` is an
  equivalence for `ℤ_ℓ`.
* `TauCeti.TestRingCat.isExtEquivFor_ellAdicCoeff_ulift`: the same for coefficients lifted to a
  larger universe.
* `TauCeti.TestRingCat.IsCohomologyEquiv.bijective_moduleCohomologyMap_ellAdicCoeff`: an
  `𝔽_ℓ`-equivalence `u : X ⟶ Y` of functors on rings induces bijections
  `Hⁿ(Y, ℤ_ℓ) → Hⁿ(X, ℤ_ℓ)` for all `n`.
* `TauCeti.TestRingCat.IsCohomologyEquiv.bijective_lTensor_moduleCohomologyMap_ellAdicCoeff`:
  it also induces bijections `ℚ_ℓ ⊗ Hⁿ(Y, ℤ_ℓ) → ℚ_ℓ ⊗ Hⁿ(X, ℤ_ℓ)` for all `n`.

## Provenance

Adapted from `grh-lean`, https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`src/Lib/Cohomology/Etale/EllAdicCohomology.lean` (declaration
`New.Variety.IsCohomEquiv.bijective_ellAdicPull`); Apache 2.0, Copyright 2026 Anthropic, PBC.
Stated here also integrally and as `IsExtEquivFor`, with the proof through
`CategoryTheory.Functor.IsExtComparisonBijective.of_mod`.
-/

public section

open CategoryTheory Abelian TauCeti.Abelian

universe t u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {S : Type*} [CommRing S] {Φ : C ⥤ ModuleCat.{w} S} {G N N' : C ⥤ AddCommGrpCat.{w}}

/-- **Equivalences modulo `a`.** Let `0 → Φ → Φ → G → 0` be short exact with first map
multiplication by `a`, and let the cohomology of `N` and of `N'` with coefficients `Φ` be derived
`a`-complete in every degree. Then an equivalence `f : N' ⟶ N` for `G` is an equivalence
for `Φ`. -/
theorem IsExtEquivFor.of_mod {a : S} {q : Functor.moduleCoeff Φ ⟶ G} {f : N' ⟶ N}
    (hf : IsExtEquivFor.{t} G f) (h_exact : TauCeti.ModShortExact a q)
    (hN : ∀ n : ℕ, TauCeti.IsDerivedComplete (Ideal.span {a})
      (ExtWithAction.{t} (Functor.moduleScalarAction Φ) N n))
    (hN' : ∀ n : ℕ, TauCeti.IsDerivedComplete (Ideal.span {a})
      (ExtWithAction.{t} (Functor.moduleScalarAction Φ) N' n)) :
    IsExtEquivFor.{t} (Functor.moduleCoeff Φ) f := by
  rw [← Functor.isExtComparisonBijective_id_iff_isExtEquivFor] at hf ⊢
  -- `moduleCoeffMap` unfolds to a whiskering, and `𝟭 _ ⋙ Φ` is `Φ` by definition
  have hβ : Functor.moduleCoeffMap (φ := 𝟭 _) (𝟙 Φ) = 𝟙 (Functor.moduleCoeff Φ) :=
    Functor.whiskerRight_id _
  -- whiskering `q` by the identity functor gives it back by definition
  have hq : Functor.moduleCoeffMap (φ := 𝟭 _) (𝟙 Φ) ≫ q = (𝟭 _).whiskerLeft q ≫ 𝟙 _ := by
    rw [hβ]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h := Functor.IsExtComparisonBijective.of_mod (Φ := Φ) (Φ' := Φ) (φ := 𝟭 _)
    (β := 𝟙 Φ) (γ := 𝟙 _) h_exact h_exact hq (fun n _ ↦ hN n) hN' hf
  rwa [hβ] at h

end CategoryTheory

namespace TauCeti.TestRingCat

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Mod-`ℓ` equivalences are `ℓ`-adic equivalences.** A map of functors from test rings to
abelian groups that induces isomorphisms on cohomology with coefficients `LC_{𝔽_ℓ}` in every
degree induces isomorphisms on cohomology with coefficients `ℤ_ℓ` in every degree. -/
theorem isExtEquivFor_ellAdicCoeff [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{u})]
    {N N' : TestRingCat.{u} ⥤ AddCommGrpCat.{u}} {f : N' ⟶ N}
    (hf : IsExtEquivFor.{t} (locallyConstant (ZMod ℓ)) f) :
    IsExtEquivFor.{t} (Functor.moduleCoeff (ellAdicCoeff ℓ)) f :=
  hf.of_mod (modShortExact_ellAdicConstantCoeff ℓ)
    (isDerivedComplete_extWithAction_ellAdicCoeff ℓ N)
    (isDerivedComplete_extWithAction_ellAdicCoeff ℓ N')

/-- **Mod-`ℓ` equivalences are `ℓ`-adic equivalences, with lifted coefficients.** A map of
functors from test rings to abelian groups in universe `max u w` that induces isomorphisms on
cohomology with the lifted coefficients `LC_{𝔽_ℓ}` in every degree induces isomorphisms on
cohomology with the lifted coefficient `ℤ_ℓ` in every degree. -/
theorem isExtEquivFor_ellAdicCoeff_ulift [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max u w})]
    {N N' : TestRingCat.{u} ⥤ AddCommGrpCat.{max u w}} {f : N' ⟶ N}
    (hf : IsExtEquivFor.{t} ((Functor.uliftCoeff.{w} _).obj (locallyConstant (ZMod ℓ))) f) :
    IsExtEquivFor.{t}
      (Functor.moduleCoeff (ellAdicCoeff ℓ ⋙ ModuleCat.uliftFunctor.{w} ℤ_[ℓ])) f :=
  hf.of_mod (modShortExact_ellAdicConstantCoeff ℓ).uliftCoeff
    (isDerivedComplete_extWithAction_ellAdicCoeff_ulift ℓ N)
    (isDerivedComplete_extWithAction_ellAdicCoeff_ulift ℓ N')

variable {ℓ} [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{u})]
  {X Y : CommRingCat.{u} ⥤ Type u} {u : X ⟶ Y}

/-- An `𝔽_ℓ`-equivalence `u : X ⟶ Y` of functors on rings induces bijections
`Hⁿ(Y, ℤ_ℓ) → Hⁿ(X, ℤ_ℓ)` on cohomology with coefficients `ℤ_ℓ` in every degree `n`. -/
theorem IsCohomologyEquiv.bijective_moduleCohomologyMap_ellAdicCoeff
    (hu : IsCohomologyEquiv.{t} (ZMod ℓ) u) (n : ℕ) :
    Function.Bijective (moduleCohomologyMap.{t} (ellAdicCoeff ℓ) u n) := by
  rw [isCohomologyEquiv_iff_isExtEquivFor] at hu
  -- `toExt_moduleCohomologyMap` is stated with `Ext.comp`; `Ext.precomp` unfolds to
  -- `Ext.bilinearComp`, whose application is `Ext.comp` by definition
  have key : ⇑(ExtWithAction.toExt _) ∘ moduleCohomologyMap.{t} (ellAdicCoeff ℓ) u n =
      (Ext.mk₀ _).precomp _ (zero_add n) ∘ ExtWithAction.toExt _ :=
    funext fun x ↦ toExt_moduleCohomologyMap _ u n x
  rw [← (ExtWithAction.toExt _).bijective.of_comp_iff', key]
  exact ((isExtEquivFor_ellAdicCoeff ℓ hu).bijective n).comp (ExtWithAction.toExt _).bijective

/-- An `𝔽_ℓ`-equivalence `u : X ⟶ Y` of functors on rings induces bijections
`ℚ_ℓ ⊗ Hⁿ(Y, ℤ_ℓ) → ℚ_ℓ ⊗ Hⁿ(X, ℤ_ℓ)` on `ℓ`-adic cohomology in every degree `n`. -/
theorem IsCohomologyEquiv.bijective_lTensor_moduleCohomologyMap_ellAdicCoeff
    (hu : IsCohomologyEquiv.{t} (ZMod ℓ) u) (n : ℕ) :
    Function.Bijective
      (LinearMap.lTensor ℚ_[ℓ] (moduleCohomologyMap.{t} (ellAdicCoeff ℓ) u n)) :=
  -- the underlying map of `LinearEquiv.lTensor` is `LinearMap.lTensor` by definition
  -- (`LinearEquiv.coe_lTensor` is `rfl`)
  ((LinearEquiv.ofBijective _ (hu.bijective_moduleCohomologyMap_ellAdicCoeff n)).lTensor
    ℚ_[ℓ]).bijective

end TauCeti.TestRingCat
