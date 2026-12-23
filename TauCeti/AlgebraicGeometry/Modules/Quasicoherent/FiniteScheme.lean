/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.RingTheory.Artinian.Finrank
import TauCeti.RingTheory.Length

/-!
# Global sections on a finite scheme over a field

The dimension of the global sections of a quasi-coherent module of finite type on a finite
scheme over a field is the sum of its stalk lengths weighted by residue degrees
(`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite`).
They form a finite-dimensional space
(`AlgebraicGeometry.Scheme.Modules.finite_globalSections_of_isFinite`).
The proof decomposes the module of global sections over the Artinian coordinate ring into
its localizations, identifies these with stalks, and computes their dimensions by length.

## References

* [The Stacks Project, Lemma 33.33.3](https://stacks.math.columbia.edu/tag/0AYT).
-/

public section

open CategoryTheory TopologicalSpace Module

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {Z : Scheme.{u}} [Z.Over (Spec (.of k))]

/-- On a scheme `Z` finite over a field `k`, the global sections of a quasi-coherent sheaf of finite
type form a finite-dimensional space over `k`. -/
theorem finite_globalSections_of_isFinite [IsFinite (Z ↘ Spec (.of k))]
    (G : Z.Modules) [G.IsQuasicoherent] [G.IsFiniteType] : Module.Finite k Γ(G, ⊤) := by
  -- The base action of `k` on `Γ(Z, G)` is, by definition, through `k → Γ(Z, ⊤)`.
  let : Algebra k Γ(Z, ⊤) := (baseRingToGlobalSections k Z).toAlgebra
  have : IsScalarTower k Γ(Z, ⊤) Γ(G, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsAffine Z := isAffine_of_isAffineHom (Z ↘ Spec (.of k))
  have : Module.Finite k Γ(Z, ⊤) := (Z ↘ Spec (.of k)).moduleFinite_appTop
    (RingHom.ext fun c ↦ baseRingToGlobalSections_apply k Z c)
  have : Module.Finite Γ(Z, ⊤) Γ(G, ⊤) := finite_sections_of_isAffineOpen G ⊤ (isAffineOpen_top Z)
  exact Module.Finite.trans Γ(Z, ⊤) Γ(G, ⊤)

/-- **Global sections on a finite scheme over a field.** Let `Z` be a scheme finite over a field
`k` and `G` a quasi-coherent sheaf of finite type on `Z`. Then
`dim_k Γ(Z, G) = Σ_z [κ(z) : k] · ℓ_{𝒪_{Z,z}}(G_z)`, the sum over the finitely many points of `Z`.
For the structure sheaf, this computes the rank of the structure morphism. -/
theorem finrank_globalSections_eq_finsum_of_isFinite [IsFinite (Z ↘ Spec (.of k))]
    (G : Z.Modules) [G.IsQuasicoherent] [G.IsFiniteType] :
    finrank k Γ(G, ⊤) = ∑ᶠ z : Z, (Z ↘ Spec (.of k)).residueDegree z *
      (Module.length (Z.presheaf.stalk z) (G.presheaf.stalk z)).toNat := by
  -- The base action of `k` on `Γ(Z, G)` is, by definition, through `k → Γ(Z, ⊤)`.
  let : Algebra k Γ(Z, ⊤) := (baseRingToGlobalSections k Z).toAlgebra
  have : IsScalarTower k Γ(Z, ⊤) Γ(G, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsAffine Z := isAffine_of_isAffineHom (Z ↘ Spec (.of k))
  have : Module.Finite k Γ(Z, ⊤) := (Z ↘ Spec (.of k)).moduleFinite_appTop
    (RingHom.ext fun c ↦ baseRingToGlobalSections_apply k Z c)
  have hU := isAffineOpen_top Z
  have : Module.Finite Γ(Z, ⊤) Γ(G, ⊤) := finite_sections_of_isAffineOpen G ⊤ hU
  -- `Γ(Z, G)` is the product of its localizations at the primes of the Artinian ring `Γ(Z, ⊤)`.
  rw [TauCeti.Module.finrank_eq_finsum_finrank_localization_tensorProduct k (A := Γ(Z, ⊤))
    Γ(G, ⊤)]
  -- The points of the affine scheme `Z` are the primes of `Γ(Z, ⊤)`.
  let e : Z ≃ PrimeSpectrum Γ(Z, ⊤) := (Scheme.homeoOfIso Z.isoSpec).toEquiv
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun z ↦ ?_
  let q := hU.primeIdealOf ⟨z, trivial⟩
  -- The canonical affine isomorphism sends `z` to its prime ideal.
  have he : e z = q := by
    -- The homeomorphism uses the underlying map of `Z.isoSpec.hom`.
    change Z.isoSpec.hom z = hU.primeIdealOf ⟨z, trivial⟩
    rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_apply, hU.primeIdealOf_eq_map_closedPoint]
    -- The global germ `Γgerm z` is the germ over the top open by definition.
    rfl
  rw [he]
  -- Both `A_𝔮 ⊗ Γ(Z, G)` and the stalk `G_z` are localizations of `Γ(Z, G)` at `𝔮`.
  let x : (⊤ : Z.Opens) := ⟨z, trivial⟩
  let := G.moduleSectionStalk x
  have := isLocalizedModule_germₗ G x hU
  have : IsLocalizedModule q.asIdeal.primeCompl
      (TensorProduct.mk Γ(Z, ⊤) (Localization.AtPrime q.asIdeal) Γ(G, ⊤) 1) :=
    (isLocalizedModule_iff_isBaseChange q.asIdeal.primeCompl _ _).mpr
      (TensorProduct.isBaseChange _ _ _)
  let φ := IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
    (TensorProduct.mk Γ(Z, ⊤) (Localization.AtPrime q.asIdeal) Γ(G, ⊤) 1) (G.germₗ x)
  -- Restrict scalars through the germ map, so both localization maps are `k`-linear.
  let : Algebra k (Z.presheaf.stalk z) :=
    ((Z.presheaf.germ ⊤ z trivial).hom.comp (algebraMap k Γ(Z, ⊤))).toAlgebra
  let : Module k (G.presheaf.stalk z) :=
    Module.compHom _ (algebraMap k (Z.presheaf.stalk z))
  have : IsScalarTower k (Z.presheaf.stalk z) (G.presheaf.stalk z) :=
    IsScalarTower.of_compHom _ _ _
  have : IsScalarTower k Γ(Z, ⊤) (G.presheaf.stalk z) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [(φ.restrictScalars k).finrank_eq]
  -- Over the local `k`-algebra, dimension is length times residue-field degree.
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField k (Z.presheaf.stalk z),
    (Z ↘ Spec (.of k)).finrank_residueField_stalk z, mul_comm]
  -- The stalk algebra map is the base structure map followed by the germ at `z`.
  exact RingHom.ext fun c ↦ congrArg _ (baseRingToGlobalSections_apply k Z c)

end AlgebraicGeometry.Scheme.Modules
