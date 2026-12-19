/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Modules.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Artinian.Finrank
import TauCeti.RingTheory.Length

/-!
# The Euler characteristic of a sheaf with finite support

Let `X` be a scheme locally of finite type over a field `k` and `M` a quasi-coherent sheaf of
finite type on `X` whose support `{x | M_x ≠ 0}` is finite. Then `M` has no cohomology in positive
degrees, and its Euler characteristic is a sum of local contributions:

`χ(X, M) = dim_k Γ(X, M) = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`

(`AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support` and
`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_finite_support`). Only the
finitely many points of the support contribute. No properness or dimension hypothesis is needed.

The sheaf `M` is the direct image of `G = ι^* M` along the inclusion `ι : Z ⟶ X` of its
scheme-theoretic support `Z = V(Ann M)`, which is finite over `k`
(`AlgebraicGeometry.Scheme.Modules.isFinite_subschemeι_annihilator_comp`). Direct image along a
closed immersion preserves cohomology, and on the affine scheme `Z` the sheaf `G` has no higher
cohomology. On `Z`, the ring `A = Γ(Z, 𝒪_Z)` is a finite `k`-algebra, hence the product of its
localizations, so the finite `A`-module `Γ(Z, G)` is the product of its localizations
`A_𝔮 ⊗_A Γ(Z, G) ≅ G_z` at the points `z` of `Z`; the `k`-dimension of the module `G_z` over the
local `k`-algebra `𝒪_{Z,z}` is `ℓ(G_z) · [κ(z) : k]`
(`AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite`). Finally, `ι`
identifies the stalk `G_z` with `M_{ι z}`, and lengths over `𝒪_{Z,z}` with lengths over
`𝒪_{X,ι z}` (`AlgebraicGeometry.Scheme.Modules.length_stalk_pushforward`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_isFinite`: on a scheme
  `Z` finite over `k`, `dim_k Γ(Z, G) = Σ_z [κ(z) : k] · ℓ(G_z)` for a coherent sheaf `G`.
* `AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`: a coherent
  sheaf with finite support has no cohomology in positive degrees.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finsum_of_finite_support`: the Euler
  characteristic of a coherent sheaf with finite support, truncated in any positive degree, is
  `Σ_x [κ(x) : k] · ℓ(M_x)`.
* `AlgebraicGeometry.Scheme.Modules.finrank_globalSections_eq_finsum_of_finite_support`: the same
  formula for `dim_k Γ(X, M)`.

## References

* [The Stacks Project, Lemma 33.33.3](https://stacks.math.columbia.edu/tag/0AYT): for a coherent
  sheaf `F` with zero-dimensional support, `H⁰(X, F) = ⊕_x F_x`, `Hⁱ(X, F) = 0` for `i > 0` and
  `χ(X, F) = dim_k H⁰(X, F)`.
-/

public section

open CategoryTheory TopologicalSpace Module TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {Z : Scheme.{u}} [Z.Over (Spec (.of k))]

/-- **Global sections on a finite scheme over a field.** Let `Z` be a scheme finite over a field
`k` and `G` a quasi-coherent sheaf of finite type on `Z`. Then
`dim_k Γ(Z, G) = Σ_z [κ(z) : k] · ℓ_{𝒪_{Z,z}}(G_z)`, the sum over the finitely many points of `Z`.
For `G = 𝒪_Z` this is `Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length`. -/
theorem finrank_globalSections_eq_finsum_of_isFinite [IsFinite (Z ↘ Spec (.of k))]
    (G : Z.Modules) [G.IsQuasicoherent] [G.IsFiniteType] :
    finrank k Γ(G, ⊤) = ∑ᶠ z : Z, (Z ↘ Spec (.of k)).residueDegree z *
      (Module.length (Z.presheaf.stalk z) (G.presheaf.stalk z)).toNat := by
  -- The base action of `k` on `Γ(Z, G)` is, by definition, through `k → Γ(Z, ⊤)`.
  let : Algebra k Γ(Z, ⊤) := (baseRingToGlobalSections k Z).toAlgebra
  have : IsScalarTower k Γ(Z, ⊤) Γ(G, ⊤) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsAffine Z := isAffine_of_isAffineHom (Z ↘ Spec (.of k))
  have hk : algebraMap k Γ(Z, ⊤) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Z ↘ Spec (.of k)).appTop).hom :=
    RingHom.ext fun c ↦ baseRingToGlobalSections_apply k Z c
  have : Module.Finite k Γ(Z, ⊤) := (Z ↘ Spec (.of k)).moduleFinite_appTop hk
  have hU := isAffineOpen_top Z
  have : Module.Finite Γ(Z, ⊤) Γ(G, ⊤) := finite_sections_of_isAffineOpen G ⊤ hU
  -- `Γ(Z, G)` is the product of its localizations at the primes of the Artinian ring `Γ(Z, ⊤)`.
  rw [TauCeti.Module.finrank_eq_finsum_finrank_localization_tensorProduct k (A := Γ(Z, ⊤))
    Γ(G, ⊤)]
  -- The points of the affine scheme `Z` are the primes of `Γ(Z, ⊤)`.
  let e : Z ≃ PrimeSpectrum Γ(Z, ⊤) :=
    { toFun := fun z ↦ hU.primeIdealOf ⟨z, trivial⟩
      invFun := hU.fromSpec
      left_inv := fun z ↦ hU.fromSpec_primeIdealOf ⟨z, trivial⟩
      right_inv := fun p ↦ hU.fromSpec.isOpenEmbedding.injective
        (hU.fromSpec_primeIdealOf ⟨hU.fromSpec p, trivial⟩) }
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun z ↦ ?_
  let q := hU.primeIdealOf ⟨z, trivial⟩
  -- `e` sends `z` to `q` by definition.
  rw [show e z = q from rfl]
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
  have : IsScalarTower k Γ(Z, ⊤) (G.presheaf.stalk z) :=
    IsScalarTower.of_algebraMap_smul fun c m ↦ by
      -- Both actions are through the germ at `z` of the image of `c` in `Γ(Z, ⊤)`.
      rw [base_smul_stalk_def, Scheme.baseRingToStalk_apply]
      rfl
  rw [(φ.restrictScalars k).finrank_eq]
  -- Over the local `k`-algebra `𝒪_{Z,z}`, `dim_k G_z = ℓ(G_z) · [κ(z) : k]`; the base action of
  -- `k` on `G_z` is, by definition, through `k → 𝒪_{Z,z}`.
  let : Algebra k (Z.presheaf.stalk z) := (Scheme.baseRingToStalk k Z z).toAlgebra
  have : IsScalarTower k (Z.presheaf.stalk z) (G.presheaf.stalk z) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  rw [TauCeti.finrank_eq_length_mul_finrank_residueField k (Z.presheaf.stalk z),
    (Z ↘ Spec (.of k)).finrank_residueField_stalk z, mul_comm]
  exact RingHom.ext fun c ↦ (Scheme.baseRingToStalk_apply k Z z c).trans
    (congrArg _ (baseRingToGlobalSections_apply k Z c))

variable {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- A quasi-coherent sheaf of finite type with finite support, on a scheme locally of finite type
over `k`, is the direct image of a quasi-coherent sheaf of finite type along a closed immersion
`ι : Z ⟶ X` over `k` with `Z` finite over `k` and image the support: its scheme-theoretic support
`V(Ann M)`, with the sheaf `ι^* M`. -/
private theorem exists_iso_pushforward_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    ∃ (Z : Scheme.{u}) (_ : Z.Over (Spec (.of k))) (ι : Z ⟶ X) (_ : IsClosedImmersion ι)
      (_ : ι.IsOver (Spec (.of k))) (_ : IsFinite (Z ↘ Spec (.of k))) (G : Z.Modules)
      (_ : G.IsQuasicoherent) (_ : G.IsFiniteType),
      Set.range ι = {x : X | Nontrivial (M.presheaf.stalk x)} ∧
        Nonempty (M ≅ (pushforward ι).obj G) := by
  have hM' (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M, U) :=
    finite_sections_of_isAffineOpen M U U.property
  let I := M.annihilator hM'
  have : IsLocallyArtinian (Spec (.of k)) := Scheme.isLocallyArtinianScheme_Spec.mpr inferInstance
  have := isIso_unit_app_of_ker_ideal_le_annihilator I.subschemeι M
    (fun U ↦ ((IdealSheafData.ker_subschemeι I).le U).trans (annihilator_ideal M hM' U).le)
  let : I.subscheme.Over (Spec (.of k)) := ⟨I.subschemeι ≫ X ↘ Spec (.of k)⟩
  refine ⟨I.subscheme, inferInstance, I.subschemeι, inferInstance, ⟨rfl⟩,
    isFinite_subschemeι_annihilator_comp M hM' (X ↘ Spec (.of k)) hM,
    (pullback I.subschemeι).obj M, inferInstance, inferInstance, ?_,
    ⟨asIso ((pullbackPushforwardAdjunction I.subschemeι).unit.app M)⟩⟩
  ext x
  rw [IdealSheafData.range_subschemeι, SetLike.mem_coe,
    mem_support_annihilator_iff_nontrivial_stalk M hM', Set.mem_ofPred_eq]

include k in
/-- **A sheaf with finite support has no higher cohomology.** On a scheme locally of finite type
over a field `k`, a quasi-coherent sheaf of finite type with finite support has `Hⁱ(X, M) = 0` for
all `i > 0`. -/
theorem subsingleton_cohomology_succ_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (i : ℕ) :
    Subsingleton (Cohomology M (i + 1)) := by
  obtain ⟨Z, _, ι, _, _, _, G, _, _, -, ⟨e⟩⟩ := exists_iso_pushforward_of_finite_support k M hM
  -- `Hⁱ(X, ι_* G) = Hⁱ(Z, G)`, which vanishes for `i > 0` on the affine scheme `Z`.
  have := subsingleton_cohomology_succ_of_isAffineHom (Z ↘ Spec (.of k)) G i
  exact ((cohomologyBaseLinearEquivOfIso k e (i + 1)).trans
    (ι.cohomologyPushforwardBaseLinearEquiv k G (i + 1))).toEquiv.subsingleton

/-- **The Euler characteristic of a sheaf with finite support is a sum of local lengths.** Let `X`
be a scheme locally of finite type over a field `k` and `M` a quasi-coherent sheaf of finite type
whose support `{x | M_x ≠ 0}` is finite. Then
`χ(X, M) = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`, the sum running over the finitely many points of
the support. Since `M` has no cohomology in positive degrees
(`Scheme.Modules.subsingleton_cohomology_succ_of_finite_support`), the truncation degree `n + 1`
may be any positive integer. -/
theorem eulerCharBelow_eq_finsum_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) (n : ℕ) :
    eulerCharBelow k X M (n + 1) = ((∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat : ℕ) : ℤ) := by
  have hχ : eulerCharBelow k X M (n + 1) = finrank k (Cohomology M 0) := by
    induction n with
    | zero => simp [eulerCharBelow_succ]
    | succ n ih =>
      have := subsingleton_cohomology_succ_of_finite_support k M hM n
      rw [eulerCharBelow_succ, ih, Module.finrank_zero_of_subsingleton (M := Cohomology M (n + 1)),
        Nat.cast_zero, mul_zero, add_zero]
  obtain ⟨Z, _, ι, _, _, _, G, _, _, hι, ⟨e⟩⟩ := exists_iso_pushforward_of_finite_support k M hM
  rw [hχ, finrank_cohomology_congr k e 0, ι.finrank_cohomology_pushforward k G 0,
    finrank_cohomology_zero_eq_finrank_globalSections,
    finrank_globalSections_eq_finsum_of_isFinite k G]
  congr 1
  -- Reindex the sum over `Z` by the points of `X`; the points off `Z` have `M_x = 0`.
  refine (finsum_congr fun z ↦ ?_).trans
    (TauCeti.finsum_comp_eq_of_injective ι.isClosedEmbedding.injective
      (fun x ↦ (X ↘ Spec (.of k)).residueDegree x *
        (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat) (fun x hx ↦ ?_))
  · rw [← comp_over ι (Spec (.of k)), Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks ι, mul_one,
      ← length_stalk_pushforward ι G z]
    let ε : M.presheaf.stalk (ι z) ≃ₗ[X.presheaf.stalk (ι z)]
        ((pushforward ι).obj G).presheaf.stalk (ι z) :=
      .ofLinearMap (e.hom.stalkₗ _) (e.inv.stalkₗ _)
        (by rw [← Hom.stalkₗ_comp, e.inv_hom_id, Hom.stalkₗ_id])
        (by rw [← Hom.stalkₗ_comp, e.hom_inv_id, Hom.stalkₗ_id])
    rw [ε.length_eq]
  · have : Subsingleton (M.presheaf.stalk x) := by
      rw [hι] at hx
      exact not_nontrivial_iff_subsingleton.mp hx
    simp [Module.length_eq_zero]

/-- **The global sections of a sheaf with finite support.** Let `X` be a scheme locally of finite
type over a field `k` and `M` a quasi-coherent sheaf of finite type with finite support. Then
`dim_k Γ(X, M) = Σ_x [κ(x) : k] · ℓ_{𝒪_{X,x}}(M_x)`. -/
theorem finrank_globalSections_eq_finsum_of_finite_support (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : {x : X | Nontrivial (M.presheaf.stalk x)}.Finite) :
    finrank k Γ(M, ⊤) = ∑ᶠ x : X, (X ↘ Spec (.of k)).residueDegree x *
      (Module.length (X.presheaf.stalk x) (M.presheaf.stalk x)).toNat := by
  have h := eulerCharBelow_eq_finsum_of_finite_support k M hM 0
  rw [eulerCharBelow_succ, eulerCharBelow_zero, pow_zero, one_mul, zero_add,
    finrank_cohomology_zero_eq_finrank_globalSections] at h
  exact_mod_cast h

end AlgebraicGeometry.Scheme.Modules
