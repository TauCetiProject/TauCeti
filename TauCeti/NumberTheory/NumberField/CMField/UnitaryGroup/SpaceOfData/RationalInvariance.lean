/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Rational
import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.Transport
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Doubling
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.WeilRep

/-!
# Invariance of theta functionals under rational points

Let `V` be a hermitian space with an adelic frame over a CM field `E` containing primitive fourth
and seventh roots of unity. Every bounded form `θ` on the space of data `𝒮(V)` invariant under the
rational vectors of `V`, in particular every theta functional, is invariant under the rational
points: `θ(ω(γ) f) = θ(f)` for `γ ∈ Γ_V`. Hence the function `y ↦ θ(ϱ(y) f)` attached to `f`
transforms by substitution: `θ(ϱ(y) ω(γ) f) = θ(ϱ(γ⁻¹ y) f)`.

The proof doubles `V`. The space `V ⊕ V⁻` is split along the diagonal, so its theta functional
`Θ` is invariant under its rational points
(`IsotropicSplitting.apply_dataWeilRep_rationalEmbedding`), among them `diag(γ, 1)`. Products
factor as `Θ(f ⊠ y) = c θ_V(f) θ_{V⁻}(y)` with `|c| = 1`, so the theta functional `θ_V` of `V`
is invariant, and so is every multiple `θ` of it.

## Main results

* `TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_rationalEmbedding`:
  `θ(ω(γ) f) = θ(f)` for rational `γ`.
* `TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_of_mem_rationalPoints`: the same
  for `γ ∈ Γ_V`.
* `IsLatticeInvariant.apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints`:
  `θ(ϱ(y) ω(γ) f) = θ(ϱ(γ⁻¹ y) f)` for `γ ∈ Γ_V`.
* `TauCeti.ReproducingModel.IsLatticeInvariant.apply_dataWeilRep_eq_of_mapsTo_rationalVectors`:
  `θ(ω(g₁) f) = θ(ω(g₂) f)` whenever `g₁, g₂ ∈ G(s)` both carry `Λ_{V'}` into `Λ_V`.

## References

Ported from `New.Space.exists_theta_boxProd_eq_mul`, `New.Space.exists_theta_boxProd_ne_zero`,
`New.Space.theta_omega_ratEmbed` and `New.Space.omega_ratEmbed_apply` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). Here the invariance is stated for every
bounded form invariant under the rational vectors, and the factorisation of `Θ` on products is
`IsThetaFunctional.exists_norm_eq_one_apply_boxProd_sum`.

`apply_dataWeilRep_eq_of_mapsTo_rationalVectors` is adapted from
`New.Space.theta_omega_eq_of_mapsTo_ratVectors` in
`src/Lib/Weil/Construction/CanonicalTheta.lean` of the same repository and revision.
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.ReproducingModel.IsLatticeInvariant

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {V : FramedHermitianSpace E s} {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {θ : W.spaceOfData s →L[ℂ] ℂ} (hθ : IsLatticeInvariant V.rationalVectors θ)

include hθ in
/-- **Invariance under rational points**: a bounded form `θ` on `𝒮(V)` invariant under the
rational vectors of `V`, for instance a theta functional, satisfies `θ(ω(γ) f) = θ(f)` for every
rational point `γ ∈ U(J)(E⁺)`. Here `E` contains primitive fourth and seventh roots of unity. -/
theorem apply_dataWeilRep_rationalEmbedding (γ : unitaryGroupOf V.gram) (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θ f := by
  -- The negative `V⁻` of `V`, and theta functionals of `V`, `V⁻` and `V ⊕ V⁻` for
  -- right-invariant probability measures on the quotients.
  obtain ⟨c, hc⟩ := IsCMField.exists_star_mul_self_eq_neg_one h₄ h₇
  set V' := V.neg (IsCMField.coe_star_mul_self_eq_neg_one hc)
  obtain ⟨ν, θV, _, _, hθV⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V
  obtain ⟨ν', θ', _, _, hθ'⟩ := W.exists_isProbabilityMeasure_isThetaFunctional V'
  obtain ⟨ν'', Θ, _, _, hΘ⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.sum V')
  obtain ⟨k, hk, hΘk⟩ := hΘ.exists_norm_eq_one_apply_boxProd_sum hθV hθ'
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hθ'.ne_zero
  -- `diag(γ, 1)` is a rational point of the split space `V ⊕ V⁻`, so it fixes `Θ`.
  have hδ : fromBlocksGL ((γ : GL n E), (1 : GL n E)) ∈ unitaryGroupOf (V.sum V').gram := by
    rw [FramedHermitianSpace.gram_sum]
    exact fromBlocksGL_mem_unitaryGroupOf_iff.2 ⟨γ.property, one_mem _⟩
  have hg : ((V.sum V').rationalEmbedding ⟨_, hδ⟩ : GL (n ⊕ n) (InfiniteAdeleRing E) ×
      GL (n ⊕ n) 𝔸ᶠ[E]) = adelicUnitaryGroup.reindexEquiv E (Equiv.refl _) _
        (adelicUnitaryGroup.sumHom E s (-s) (V.rationalEmbedding γ, 1)) := by
    rw [FramedHermitianSpace.rationalEmbedding_sum V V' (γ' := 1) rfl, map_one,
      adelicUnitaryGroup.coe_reindexEquiv]
    simp only [Equiv.reindexGL_refl, MulEquiv.refl_apply]
  have hΘγ := IsotropicSplitting.apply_dataWeilRep_rationalEmbedding W h₄ h₇
    hΘ.isLatticeInvariant (V.doublingSplitting (IsCMField.coe_star_mul_self_eq_neg_one hc))
    ⟨_, hδ⟩ (W.boxProd (s := Sum.elim s (-s)) (e := Equiv.refl _) rfl f y)
  have hbox := dataWeilRep_boxProd W h₄ h₇ (s := Sum.elim s (-s)) (e := Equiv.refl _) rfl hg f y
  rw [hbox, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, hΘk, hΘk] at hΘγ
  -- Hence `θ_V` is invariant, and `θ` is a multiple of `θ_V`.
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hV : θV (W.dataWeilRep s h₄ h₇ (V.rationalEmbedding γ) f) = θV f :=
    mul_right_cancel₀ hy (mul_left_cancel₀ hk0 (by simpa only [mul_assoc] using hΘγ))
  rw [hθV.eq_smul (W.isSelfDualLattice_rationalVectors V) hθ]
  rw [_root_.smul_apply, _root_.smul_apply, hV]

include hθ in
/-- **Invariance under rational points**: a bounded form `θ` on `𝒮(V)` invariant under the
rational vectors of `V`, for instance a theta functional, satisfies `θ(ω(γ) f) = θ(f)` for every
`γ ∈ Γ_V`. Here `E` contains primitive fourth and seventh roots of unity. -/
theorem apply_dataWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ γ f) = θ f := by
  rw [FramedHermitianSpace.rationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hγ
  exact hθ.apply_dataWeilRep_rationalEmbedding W h₄ h₇ γ f

include hθ in
/-- **Rational points act by substitution**: for a bounded form `θ` on `𝒮(V)` invariant under
the rational vectors of `V` and `γ ∈ Γ_V`, the function `y ↦ θ(ϱ(y) f)` attached to `f`
transforms as `θ(ϱ(y) ω(γ) f) = θ(ϱ(γ⁻¹ y) f)`. Here `E` contains primitive fourth and seventh
roots of unity. -/
theorem apply_dataHeisenbergRep_dataWeilRep_of_mem_rationalPoints {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f : W.spaceOfData s) :
    θ (W.dataHeisenbergRep s y (W.dataWeilRep s h₄ h₇ γ f)) =
      θ (W.dataHeisenbergRep s (γ⁻¹ • y) f) := by
  rw [← hθ.apply_dataWeilRep_of_mem_rationalPoints W h₄ h₇ hγ (W.dataHeisenbergRep s _ f),
    dataWeilRep_dataHeisenbergRep, smul_inv_smul]

include hθ in
/-- Any `Λ_V`-invariant bounded form takes the same values on `ω_V(g₁) f` and `ω_V(g₂) f`
whenever `g₁, g₂ ∈ G(s)` both carry `Λ_{V'}` into `Λ_V`. -/
theorem apply_dataWeilRep_eq_of_mapsTo_rationalVectors {V' : FramedHermitianSpace E s}
    {g₁ g₂ : adelicUnitaryGroup E s}
    (hg₁ : Set.MapsTo (g₁ • ·)
      (V'.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range)
    (hg₂ : Set.MapsTo (g₂ • ·)
      (V'.rationalVectors.range : Set ((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])))
      V.rationalVectors.range)
    (f : W.spaceOfData s) :
    θ (W.dataWeilRep s h₄ h₇ g₁ f) = θ (W.dataWeilRep s h₄ h₇ g₂ f) := by
  have hmem : g₁ * g₂⁻¹ ∈ V.rationalPoints :=
    FramedHermitianSpace.mul_inv_mem_rationalPoints_of_mapsTo_rationalVectors hg₂ hg₁
  rw [← hθ.apply_dataWeilRep_of_mem_rationalPoints W h₄ h₇ hmem (W.dataWeilRep s h₄ h₇ g₂ f),
    ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]

end TauCeti.ReproducingModel.IsLatticeInvariant
