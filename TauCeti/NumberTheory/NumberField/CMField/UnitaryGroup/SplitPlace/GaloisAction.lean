/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction

/-!
# The Galois action on the embeddings at split places

Let `E'/E` be CM fields, `σ ∈ Gal(E'/E)` and `u` a split finite place of `E'`, so that `σ⁻¹ • u`
is split as well (`IsDedekindDomain.HeightOneSpectrum.conjPlace_smul_ne`). Then `σ` extends to the
isomorphism `E'_{σ⁻¹ • u} ≃ E'_u` of completions
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionGaloisEquiv`), and through it the action of `σ`
on the finite adelic unitary group `G_f(E')` turns the embedding `ι_{σ⁻¹ • u}` into `ι_u`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.adicCompletionGaloisEquiv`: the isomorphism
  `E'_{σ⁻¹ • u} ≃ E'_u` of completions extending `σ`, built from
  `IsDedekindDomain.HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul`.
* `TauCeti.finiteAdelicUnitaryGroup.galoisAction_ofSplitPlace`: `σ (ι_{σ⁻¹ • u}(g)) = ι_u(σ g)`.

## Provenance

Adapted from `New.map_heckeSplit_comap` in `src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean`
of https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source
views `E'` as an extension of itself through `σ` and applies base change; here the transport of
the embeddings at split places is computed directly.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField Matrix TauCeti.GlobalNumberFields
open scoped Pointwise NumberField.AdeleRing

variable {E E' : Type*} [Field E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E']
  {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsDedekindDomain.HeightOneSpectrum

variable (E) in
/-- The isomorphism `E'_{σ⁻¹ • w} ≃ E'_w` of completions extending an automorphism `σ` of `E'`. -/
abbrev adicCompletionGaloisEquiv (σ : E' ≃ₐ[E] E') (w : HeightOneSpectrum (𝓞 E')) :
    (σ⁻¹ • w).adicCompletion E' ≃+* w.adicCompletion E' :=
  adicCompletionCongr (σ⁻¹ • w) w σ.toRingEquiv
    (valuation_apply_eq_of_asIdeal_eq_smul σ (by rw [asIdeal_smul, smul_inv_smul]))

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

/-- **The Galois action on `ι_u`.** For a split place `u`, `σ` carries `ι_{σ⁻¹ • u}(g)` to
`ι_u(σ g)`. -/
theorem galoisAction_ofSplitPlace (σ : E' ≃ₐ[E] E') {u : HeightOneSpectrum (𝓞 E')}
    (hu : u.conjPlace ≠ u) (g : GL ι ((σ⁻¹ • u).adicCompletion E')) :
    galoisAction E ι σ (ofSplitPlace E' ι (σ⁻¹ • u) (conjPlace_smul_ne σ⁻¹ hu) g) =
      ofSplitPlace E' ι u hu
        (GeneralLinearGroup.map (adicCompletionGaloisEquiv E σ u : _ →+* _) g) := by
  apply Subtype.ext
  have hstar (y : GL ι 𝔸ᶠ[E']) :
      GeneralLinearGroup.map (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) (star y) =
        star (GeneralLinearGroup.map
          (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) y) :=
    GeneralLinearGroup.ext fun i j ↦ by
      simp [GeneralLinearGroup.map_apply, Matrix.star_apply]
  rw [galoisAction_apply, coe_mapEquiv, coe_ofSplitPlace, coe_ofSplitPlace, map_mul, map_inv,
    hstar, map_finiteAdeleEquiv_ofAdicCompletionGL σ.toRingEquiv
      (valuation_apply_eq_of_asIdeal_eq_smul (w := σ⁻¹ • u) (w' := u) σ
        (by rw [asIdeal_smul, smul_inv_smul]))]

end TauCeti.finiteAdelicUnitaryGroup
