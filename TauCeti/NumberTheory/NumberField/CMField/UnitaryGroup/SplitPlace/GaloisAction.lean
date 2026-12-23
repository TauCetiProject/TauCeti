/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# The Galois action on the embeddings at split places

Let `E'/E` be CM fields, `σ ∈ Gal(E'/E)` and `u` a finite place of `E'`. Then `σ` carries the
`σ⁻¹ • u`-adic valuation of `E'` to the `u`-adic valuation, so it extends to an isomorphism
`E'_{σ⁻¹ • u} ≃ E'_u` of completions. Through it, the action of `σ` on the finite adelic unitary
group `G_f(E')` turns the embedding `ι_{σ⁻¹ • u}` at a split place into `ι_u`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.adicCompletionGaloisEquiv E σ u`: the isomorphism
  `E'_{σ⁻¹ • u} ≃ E'_u` extending `σ`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.valuation_algEquiv_apply`: `|σ x|_u = |x|_{σ⁻¹ • u}`.
* `IsDedekindDomain.HeightOneSpectrum.integralGL_eq_comap_map_adicCompletionGaloisEquiv`:
  `GL_n(𝒪_{σ⁻¹ • u})` is the preimage of `GL_n(𝒪_u)`.
* `TauCeti.finiteAdelicUnitaryGroup.map_finiteAdeleEquiv_ofAdicCompletionGL`: transport along `σ`
  of the element of `GL_n(𝔸ᶠ)` with component `g` at `σ⁻¹ • u` and `1` elsewhere.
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
  NumberField HeckeRing.GLn Matrix TauCeti.GlobalNumberFields
open scoped Pointwise NumberField.AdeleRing

variable {E E' : Type*} [Field E] [Field E'] [NumberField E'] [Algebra E E'] {n : ℕ}

namespace IsDedekindDomain.HeightOneSpectrum

/-- `σ` carries the `σ⁻¹ • u`-adic valuation to the `u`-adic valuation. -/
theorem valuation_algEquiv_apply (σ : E' ≃ₐ[E] E') (u : HeightOneSpectrum (𝓞 E')) (x : E') :
    u.valuation E' (σ.toRingEquiv x) = (σ⁻¹ • u).valuation E' x :=
  valuation_apply_eq_of_asIdeal_eq_smul σ (by rw [asIdeal_smul, smul_inv_smul]) x

variable (E) in
/-- The isomorphism `E'_{σ⁻¹ • u} ≃ E'_u` of completions extending `σ ∈ Gal(E'/E)`. -/
abbrev adicCompletionGaloisEquiv (σ : E' ≃ₐ[E] E') (u : HeightOneSpectrum (𝓞 E')) :
    (σ⁻¹ • u).adicCompletion E' ≃+* u.adicCompletion E' :=
  adicCompletionCongr (σ⁻¹ • u) u σ.toRingEquiv (valuation_algEquiv_apply σ u)

variable (n) in
/-- `GL_n(𝒪_{σ⁻¹ • u})` is the preimage of `GL_n(𝒪_u)` under `σ`. -/
theorem integralGL_eq_comap_map_adicCompletionGaloisEquiv (σ : E' ≃ₐ[E] E')
    (u : HeightOneSpectrum (𝓞 E')) :
    integralGL ((σ⁻¹ • u).adicCompletionIntegers E') ((σ⁻¹ • u).adicCompletion E') (Fin n) =
      (integralGL (u.adicCompletionIntegers E') (u.adicCompletion E') (Fin n)).comap
        (GeneralLinearGroup.map (adicCompletionGaloisEquiv E σ u : _ →+* _)) := by
  ext g
  rw [Subgroup.mem_comap]
  exact (GeneralLinearGroup.map_mem_range_map_subtype_iff
    (r := ((σ⁻¹ • u).adicCompletionIntegers E').toSubring)
    (s := (u.adicCompletionIntegers E').toSubring)
    (f := (adicCompletionGaloisEquiv E σ u : _ →+* _))
    (fun _ ↦ adicCompletionCongr_mem_adicCompletionIntegers_iff (valuation_algEquiv_apply σ u))
    (g := g)).symm

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

/-- Transport along `σ` of the element of `GL_n(𝔸ᶠ)` with component `g` at `σ⁻¹ • u` and `1`
elsewhere is the element with component `σ g` at `u` and `1` elsewhere. -/
theorem map_finiteAdeleEquiv_ofAdicCompletionGL (σ : E' ≃ₐ[E] E') (u : HeightOneSpectrum (𝓞 E'))
    (g : GL (Fin n) ((σ⁻¹ • u).adicCompletion E')) :
    GeneralLinearGroup.map (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'])
        (ofAdicCompletionGL E' (σ⁻¹ • u) g) =
      ofAdicCompletionGL E' u
        (GeneralLinearGroup.map (adicCompletionGaloisEquiv E σ u : _ →+* _) g) := by
  refine generalLinearGroup_ext fun v ↦ GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    ContinuousAlgHom.coe_coe, FiniteAdeleRing.proj_apply]
  rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr σ.toRingEquiv (valuation_algEquiv_apply σ v),
    apply_eq_map_proj_apply, apply_eq_map_proj_apply]
  by_cases huv : v = u
  · subst huv
    rw [map_proj_ofAdicCompletionGL_self, map_proj_ofAdicCompletionGL_self]
    rfl
  · have hne : σ⁻¹ • v ≠ σ⁻¹ • u := fun h ↦ huv (smul_left_cancel _ h)
    rw [map_proj_ofAdicCompletionGL_of_ne hne, map_proj_ofAdicCompletionGL_of_ne huv]
    by_cases hij : i = j <;> simp [hij]

/-- **The Galois action on `ι_u`.** `σ` carries `ι_{σ⁻¹ • u}(g)` to `ι_u(σ g)`, for split places
`u` and `σ⁻¹ • u`. -/
theorem galoisAction_ofSplitPlace [IsCMField E'] (σ : E' ≃ₐ[E] E') {u : HeightOneSpectrum (𝓞 E')}
    (hu : u.conjPlace ≠ u) (hu' : (σ⁻¹ • u).conjPlace ≠ σ⁻¹ • u)
    (g : GL (Fin n) ((σ⁻¹ • u).adicCompletion E')) :
    galoisAction E (Fin n) σ (ofSplitPlace E' (Fin n) (σ⁻¹ • u) hu' g) =
      ofSplitPlace E' (Fin n) u hu
        (GeneralLinearGroup.map (adicCompletionGaloisEquiv E σ u : _ →+* _) g) := by
  apply Subtype.ext
  have hstar (y : GL (Fin n) 𝔸ᶠ[E']) :
      GeneralLinearGroup.map (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) (star y) =
        star (GeneralLinearGroup.map
          (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) y) :=
    GeneralLinearGroup.ext fun i j ↦ by
      simp [GeneralLinearGroup.map_apply, Matrix.star_apply]
  rw [galoisAction_apply, coe_mapEquiv, coe_ofSplitPlace, coe_ofSplitPlace, map_mul, map_inv,
    hstar, map_finiteAdeleEquiv_ofAdicCompletionGL]

end TauCeti.finiteAdelicUnitaryGroup
