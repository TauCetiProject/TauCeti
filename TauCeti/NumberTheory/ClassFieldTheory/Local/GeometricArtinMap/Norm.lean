/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ConjugateSubgroups

/-!
# Norm functoriality of the geometric Artin map through any identification of closures

`TauCeti.ClassFieldTheory.geometricArtinMap_norm` reads norm functoriality through the map
`G_L → G_K` given by an embedding of `L` into the separable closure of `K`.
`TauCeti.ClassFieldTheory.geometricArtinMap_norm_of_intertwines` reads it through any ring
isomorphism `e : Lᵃˡᵍ ≃+* Kᵃˡᵍ` extending `K → L`: if `σ ∈ G_K` and `τ ∈ G_L` satisfy
`σ ∘ e = e ∘ τ` and `τ` represents the geometric Artin symbol of `y ∈ Lˣ`, then `σ` represents
the geometric Artin symbol of `N_{L/K} y`.

## Main results

* `TauCeti.ClassFieldTheory.geometricArtinMap_norm_of_intertwines`

Adapted from the use of `localArtin_localNorm` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [ValuativeRel K] [ValuativeRel L] [TopologicalSpace K]
  [TopologicalSpace L] [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L]

/-- **Norm functoriality through any identification of algebraic closures.** Let
`e : Lᵃˡᵍ ≃+* Kᵃˡᵍ` extend `K → L`, and let `σ ∈ G_K` and `τ ∈ G_L` satisfy `σ ∘ e = e ∘ τ`. If `τ`
represents the geometric Artin symbol of `y ∈ Lˣ`, then `σ` represents the geometric Artin
symbol of `N_{L/K} y`. -/
theorem geometricArtinMap_norm_of_intertwines
    (e : AlgebraicClosure L ≃+* AlgebraicClosure K)
    (he : ∀ x : K, e (algebraMap L (AlgebraicClosure L) (algebraMap K L x)) =
      algebraMap K (AlgebraicClosure K) x)
    (y : Lˣ) (τ : Field.absoluteGaloisGroup L) (σ : Field.absoluteGaloisGroup K)
    (hτσ : ∀ x, DFunLike.coe (F := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) σ (e x) =
      e (DFunLike.coe (F := AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) τ x))
    (hy : (τ : Field.absoluteGaloisGroupAbelianization L) = geometricArtinMap L y) :
    (σ : Field.absoluteGaloisGroupAbelianization K) =
      geometricArtinMap K (Algebra.normUnits K y) := by
  -- `e` restricted to `L` is a `K`-embedding into `Kᵃˡᵍ`; as `L/K` is separable, it lands in the
  -- separable closure.
  let f : L →ₐ[K] AlgebraicClosure K :=
    { toRingHom := e.toRingHom.comp (algebraMap L (AlgebraicClosure L))
      commutes' := he }
  let i : L →ₐ[K] SeparableClosure K :=
    f.codRestrict (separableClosure K (AlgebraicClosure K)).toSubalgebra fun x ↦
      (Algebra.IsSeparable.isSeparable K x).map f f.toRingHom.injective
  -- Two embeddings into `Kᵃˡᵍ` differ by an element of `G_K`, whose conjugation is trivial on the
  -- abelianization.
  obtain ⟨γ, -, hγ⟩ := exists_absoluteGaloisGroupExtend_eq_conj K L i e fun _ ↦ rfl
  rw [← geometricArtinMap_norm L i y τ hy, hγ τ σ (fun x ↦ (hτσ x).symm),
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_cancel_comm]

end TauCeti.ClassFieldTheory
