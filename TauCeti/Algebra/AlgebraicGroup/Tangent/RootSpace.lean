/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Weight.Basic
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Etale
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Span.Independent

/-!
# Weight spaces of the adjoint representation

Let `G = Spec H` be an affine group scheme over `R` whose augmentation cotangent space is finite
projective, so that its Lie algebra is the single `R`-module
`Module.Dual R (Bialgebra.CotangentSpace R H)` carrying the adjoint comodule of
`TauCeti.Algebra.AlgebraicGroup.Tangent.Representation`. Let `π : H →ₐc[R] R[M]` be a morphism of
coordinate bialgebras, that is, a homomorphism `D(M) → G` of affine group schemes out of the
diagonalizable group on a commutative group `M` written multiplicatively.

Restricting the adjoint representation along `π` decomposes the Lie algebra into weight
submodules, indexed by `M`. This file names them: `adjointWeightSpace π α` is the `α`-weight
submodule `𝔤_α`, `nontrivialAdjointWeights π` is the set of nontrivial characters whose weight
submodule is nonzero, and the Lie algebra is spanned by `𝔤_1` together with the `𝔤_α` for
`α ∈ nontrivialAdjointWeights π`. A point of `D(M)` acts on `𝔤_α` by the value of `α` at that
point, and the Lie bracket sends `𝔤_α × 𝔤_β` into `𝔤_{αβ}`.

Nothing here asserts that `π` is a closed immersion, that `D(M)` is a torus, let alone a maximal
one, or that `G` is reductive. When `π` does exhibit a split maximal torus `T` in a reductive `G`,
`nontrivialAdjointWeights π` is the set of roots of the split pair `(G, T)`. The character and
cocharacter lattices of the root datum `(X*(T), Φ, X_*(T), Φ^∨)`, with their pairing, are in
`TauCeti.Algebra.AlgebraicGroup.Cocharacter`; this file supplies the weight decomposition from
which `Φ` is read off.

## Main definitions

* `Derivation.adjointWeightSpace`: the `α`-weight submodule `𝔤_α` of the Lie algebra of
  `G` under a homomorphism from a diagonalizable group.
* `Derivation.nontrivialAdjointWeights`: the nontrivial characters whose adjoint weight
  submodule is nonzero.

## Main results

* `BialgHom.adjointWeightSpace_eq_cocharacterWeightSpace`: for a cocharacter, the adjoint
  weight spaces are the integer weight spaces of the adjoint comodule.
* `Derivation.isInternal_adjointWeightSpace`: **the Lie algebra of `G` is the internal
  direct sum of its weight submodules.**
* `Derivation.adjointWeightSpace_mapDomainBialgHom_comp`: restricting along `D(N) → D(M)` for
  `q : M →* N`, the `n`-weight space is the sum of the `m`-weight spaces with `q m = n`.
* `Derivation.adjointWeightSpace_mapDomainBialgHom_comp_of_injective`: if `q` is injective, then the
  `q m`-weight space is the `m`-weight space.
* `Derivation.sup_iSup_adjointWeightSpace_eq_top`: the trivial weight submodule together
  with the submodules indexed by `nontrivialAdjointWeights π` exhaust the Lie algebra.
* `Derivation.iSup_adjointWeightSpace_eq_top_iff`: a sum of weight submodules over a predicate is
  the whole Lie algebra exactly when the weight submodules off the predicate vanish.
* `Derivation.mem_iSup_adjointWeightSpace_iff_of_mem`: a nonzero vector of weight `α` lies in a sum
  of weight submodules over a predicate exactly when `α` satisfies the predicate.
* `Derivation.nontrivialAdjointWeights_eq_empty_iff`: there are no nontrivial adjoint weights
  exactly when the trivial weight submodule is the whole Lie algebra.
* `Derivation.iSup_adjointWeightSpace_eq_sup_iSup`: when the nontrivial weights are in the range
  of `f`, a sum of weight submodules over a predicate is a sum over the trivial weight and `f`.
* `BialgHom.isCompl_adjointWeightSpace`: each weight submodule is a direct summand of the Lie
  algebra, hence finite projective.
* `Derivation.finite_nontrivialAdjointWeights`: **the set of nontrivial adjoint weights is
  finite.**
* `Derivation.adjointWeightSpace_ofAdd_map_root_pow_eq_bot`: proper multiples of a root are not
  adjoint weights, if the nontrivial adjoint weights are roots of a reduced root datum.
* `Derivation.endOfPoint_tmul_of_mem_adjointWeightSpace`: a point of `D(M)` acts on the
  `α`-weight submodule by the value of `α` at that point; for the adjoint action on derivations this
  is `Derivation.adDerivation_tmul_of_mem_adjointWeightSpace`.
* `Derivation.basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace`: a rational point `t` of
  `D(M)` acts on `𝔤_α` itself by the unit `α(t)`.
* `BialgHom.mem_adjointWeightSpace_iff_adDerivation`: weight-space membership can be tested
  using the adjoint action of the universal point of `D(M)` on derivations.
* `Derivation.mem_adjointWeightSpace_iff_universalPointAction`: the same test for the action on the
  scalar extension of `Lie G`.
* `Derivation.lie_mem_adjointWeightSpace_mul`: the adjoint weight decomposition is a Lie
  grading: `[𝔤_α, 𝔤_β] ⊆ 𝔤_{αβ}`. `Derivation.lie_mem_adjointWeightSpace_ofAdd` is its form for
  characters written additively.
* `Derivation.image_nontrivialAdjointWeights`: inverse conjugation by a normalizing rational
  point permutes the nontrivial adjoint weights, hence the roots of a split reductive pair.
* `Derivation.image_nontrivialAdjointWeights_normalizerCharacterHom`: the actual character
  action of the scheme normalizer preserves the nontrivial adjoint weights.
* `BialgHom.normalizerAdjointWeightSpaceEquiv`: the adjoint action of a normalizing rational
  point, as a linear equivalence `𝔤_α ≃ 𝔤_{wα}`.
* `BialgHom.projection_dualCotangentMap`: the differential of a homomorphism commutes with the
  projections onto the weight spaces.
* `Derivation.dualCotangentMap_mem_adjointWeightSpace_iff`: the differential of a closed
  immersion `Spec L → Spec H` detects the adjoint weight spaces of a diagonalizable subgroup of
  `Spec L`.
* `BialgHom.dualCotangentMap_mem_adjointWeightSpace_iff_of_injective`: more generally, an
  injective differential detects these weight spaces.
* `BialgHom.dualCotangentMap_injective_iff_forall_injOn`: a differential is injective exactly when
  it is injective on every adjoint weight space.
* `BialgHom.nontrivialAdjointWeights_subset_comp_of_injOn`: a differential that is injective on the
  nontrivial weight spaces preserves the nontrivial adjoint weights. So those of a closed subgroup
  are among those of the whole group.
* `BialgHom.map_dualCotangentMap_adjointWeightSpace_eq_inf_range`: a differential maps the weight
  submodules onto the intersections of its range with those of the target.
* `BialgHom.mem_nontrivialAdjointWeights_iff_of_range_eq`: the nontrivial weights of the source of
  an injective differential whose range is a sum of weight submodules.
* `BialgHom.map_dualCotangentMap_adjointWeightSpace_of_surjective`: a surjective differential maps
  the weight submodules onto those of the target.
* `BialgHom.adjointWeightSpaceEquivOfBijective`: a bijective differential identifies
  corresponding weight spaces over a commutative base ring.
* `Derivation.map_dualCotangentMap_adjointWeightSpace` and `Derivation.adjointWeightSpaceEquiv`:
  the differential of an isomorphism carries each weight space onto the corresponding weight
  space for the transported diagonalizable subgroup.
* `Derivation.adjointWeightSpace_comp_bialgEquiv_eq_bot_iff_of_characterEquiv`: a weight space
  vanishes exactly when its transport along a bialgebra equivalence does, for a character group
  in any universe.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.1 (the roots of a split reductive group).
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.2.
* B. Conrad, *Reductive Group Schemes* (SGA3 exposition), §3.2.
-/

public section

open CategoryTheory WithConv
open scoped DirectSum TensorProduct

namespace Derivation

open TauCeti

attribute [local instance] Classical.decEq
attribute [local instance] adjointComodule

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {M : Type w} [CommGroup M]

/-- The `α`-weight submodule `𝔤_α` of the Lie algebra of `G = Spec H` under a homomorphism
`D(M) → G` with coordinate morphism `π`: the part of the Lie algebra on which `D(M)` acts through
the character `α`. -/
noncomputable def adjointWeightSpace (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    Submodule R (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
  letI : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  DiagonalizableGroup.weightSpace (Module.Dual R (Bialgebra.CotangentSpace R H))
    π.toCoalgHom α

/-- The adjoint weight submodule is the weight submodule of the adjoint representation. -/
theorem adjointWeightSpace_eq_weightSpace (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    adjointWeightSpace π α =
      DiagonalizableGroup.weightSpace (Module.Dual R (Bialgebra.CotangentSpace R H))
        π.toCoalgHom α :=
  (rfl)

/-- For a cocharacter, the adjoint weight space of the character `t ↦ tᵐ` is the weight-`m`
space of the adjoint comodule. -/
theorem _root_.BialgHom.adjointWeightSpace_eq_cocharacterWeightSpace
    (l : H →ₐc[R] LaurentPolynomial R) (m : ℤ) :
    adjointWeightSpace ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd m) =
      l.cocharacterWeightSpace (Module.Dual R (Bialgebra.CotangentSpace R H)) m := by
  rw [adjointWeightSpace_eq_weightSpace, BialgHom.cocharacterWeightSpace_def]

/-- Membership in the `α`-weight submodule, in terms of the adjoint coaction: pushing the adjoint
coaction of `x` through `π` must give `x ⊗ α`. -/
@[simp]
theorem mem_adjointWeightSpace {π : H →ₐc[R] MonoidAlgebra R M} {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} :
    x ∈ adjointWeightSpace π α ↔
      TensorProduct.map LinearMap.id π.toCoalgHom.toLinearMap
          (Comodule.coact (R := R) (C := H)
            (M := Module.Dual R (Bialgebra.CotangentSpace R H)) x) =
        x ⊗ₜ[R] MonoidAlgebra.single α (1 : R) :=
  letI : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  DiagonalizableGroup.mem_weightSpace

/-- Relabelling the character group by an equivalence preserves each adjoint weight space. -/
theorem adjointWeightSpace_domCongr {N : Type*} [CommGroup N] (e : M ≃* N)
    (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    adjointWeightSpace ((MonoidAlgebra.domCongrBialgEquiv R R e).toBialgHom.comp π) (e α) =
      adjointWeightSpace π α := by
  ext x
  rw [mem_adjointWeightSpace, mem_adjointWeightSpace]
  let V := Module.Dual R (Bialgebra.CotangentSpace R H)
  let E := MonoidAlgebra.domCongrBialgEquiv R R e
  let T := TensorProduct.congr (LinearEquiv.refl R V) E.toAlgEquiv.toLinearEquiv
  have hcomp (z : V ⊗[R] H) :
      T (TensorProduct.map LinearMap.id π.toCoalgHom.toLinearMap z) =
      TensorProduct.map LinearMap.id
        (E.toBialgHom.comp π).toCoalgHom.toLinearMap z := by
    -- TensorProduct.congr acts by the tensor map of the underlying linear equivalences.
    change TensorProduct.map LinearMap.id E.toAlgEquiv.toLinearMap
      (TensorProduct.map LinearMap.id π.toCoalgHom.toLinearMap z) = _
    rw [TensorProduct.map_map]
    rfl
  have hsingle : T (x ⊗ₜ[R] MonoidAlgebra.single α 1) =
      x ⊗ₜ[R] MonoidAlgebra.single (e α) 1 := by
    rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    congr 1
    simp only [E, MonoidAlgebra.domCongrBialgEquiv]
    exact MonoidAlgebra.domCongr_single (R := R) (A := R) e α 1
  rw [← hcomp, ← hsingle]
  exact T.injective.eq_iff

/-- **Pushing the characters forward along a homomorphism `q : M →* N` collects adjoint weight
spaces.** The `n`-weight space for `D(N) → D(M) → G` is the sum of the `m`-weight spaces for
`D(M) → G` over the characters `m` with `q m = n`. -/
theorem adjointWeightSpace_mapDomainBialgHom_comp {N : Type*} [CommGroup N]
    (π : H →ₐc[R] MonoidAlgebra R M) (q : M →* N) (n : N) :
    adjointWeightSpace ((MonoidAlgebra.mapDomainBialgHom R q).comp π) n =
      ⨆ m ∈ q ⁻¹' {n}, adjointWeightSpace π m := by
  simp only [adjointWeightSpace, BialgHom.comp_toCoalgHom]
  exact DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp _ π.toCoalgHom
    q n

/-- Restricting along `D(N) → D(M)` for an injective `q : M →* N` does not change the adjoint weight
spaces: the `q m`-weight space for `D(N) → D(M) → G` is the `m`-weight space for `D(M) → G`. -/
theorem adjointWeightSpace_mapDomainBialgHom_comp_of_injective {N : Type*} [CommGroup N]
    (π : H →ₐc[R] MonoidAlgebra R M) {q : M →* N} (hq : Function.Injective q) (m : M) :
    adjointWeightSpace ((MonoidAlgebra.mapDomainBialgHom R q).comp π) (q m) =
      adjointWeightSpace π m := by
  simp only [adjointWeightSpace, BialgHom.comp_toCoalgHom]
  exact DiagonalizableGroup.weightSpace_mapDomainBialgHom_comp_of_injective _ π.toCoalgHom hq m

/-- A tangent vector `x` has weight `α` exactly when the adjoint action of the universal point of
`D(M)` on `R[M]`-valued derivations multiplies the derivation of `x` by the group-algebra basis
element `[α]`. -/
theorem _root_.BialgHom.mem_adjointWeightSpace_iff_adDerivation
    (π : H →ₐc[R] MonoidAlgebra R M) (α : M)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    x ∈ adjointWeightSpace π α ↔
      adDerivation (MonoidAlgebra R M)
          (pointInCounitAlgebra (MonoidAlgebra R M) (toConv π.toAlgHom))
          (mapValue (Algebra.ofId R (MonoidAlgebra R M)) (cotangentLinearEquiv (B := R) x)) =
        MonoidAlgebra.single α (1 : R) •
          mapValue (Algebra.ofId R (MonoidAlgebra R M)) (cotangentLinearEquiv (B := R) x) := by
  let := adjointComodule (R := R) (H := H)
  rw [adjointWeightSpace_eq_weightSpace, DiagonalizableGroup.mem_weightSpace_iff_endOfPoint,
    ← (tangentScalarExtensionEquiv (R := R) (A := H) (B := MonoidAlgebra R M)).injective.eq_iff]
  -- The point action of the adjoint comodule on tangent vectors is `adDerivation`.
  rw [← ofConv_toConv π.toAlgHom,
    tangentScalarExtensionEquiv_adjointComodule_endOfPoint (.of R (MonoidAlgebra R M)),
    tangentScalarExtensionEquiv_tmul, tangentScalarExtensionEquiv_tmul, one_smul]

/-- Membership in an adjoint weight space can be tested on the universal point of the
diagonalizable group. The universal point acts on a weight vector of weight `alpha` by the
group-algebra basis element `[alpha]`.

This is the converse to `endOfPoint_tmul_of_mem_adjointWeightSpace` at the universal point. -/
theorem mem_adjointWeightSpace_iff_universalPointAction
    {R H : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    {M : Type u} [CommGroup M]
    (pi : H →ₐc[R] MonoidAlgebra R M) (alpha : M)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    x ∈ adjointWeightSpace pi alpha ↔
      (adjointAction (CommAlgCat.of R (MonoidAlgebra R M))
          (toConv (pi : H →ₐ[R] MonoidAlgebra R M))).val (1 ⊗ₜ[R] x) =
        MonoidAlgebra.single alpha (1 : R) ⊗ₜ[R] x := by
  rw [BialgHom.mem_adjointWeightSpace_iff_adDerivation,
    ← (tangentScalarExtensionEquiv (R := R) (A := H) (B := MonoidAlgebra R M)).injective.eq_iff,
    hom_adjointAction,
    tangentScalarExtensionEquiv_adjointActionHom (.of R (MonoidAlgebra R M)) (toConv pi.toAlgHom)]
  rw [tangentScalarExtensionEquiv_tmul, tangentScalarExtensionEquiv_tmul, one_smul]

/-- **The Lie algebra of `G` is the internal direct sum of its weight submodules under a
homomorphism from a diagonalizable group.** -/
theorem isInternal_adjointWeightSpace (π : H →ₐc[R] MonoidAlgebra R M) :
    DirectSum.IsInternal (adjointWeightSpace π) :=
  letI : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  DiagonalizableGroup.isInternal_weightSpace (Module.Dual R (Bialgebra.CotangentSpace R H))
    π.toCoalgHom

/-- Each adjoint weight submodule is a direct summand of the Lie algebra, complemented by the sum of
the other weight submodules. -/
theorem _root_.BialgHom.isCompl_adjointWeightSpace (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    IsCompl (adjointWeightSpace π α) (⨆ (β) (_ : β ≠ α), adjointWeightSpace π β) := by
  simp only [adjointWeightSpace_eq_weightSpace]
  exact DiagonalizableGroup.isCompl_weightSpace _ π.toCoalgHom α

/-- The adjoint weight submodules are projective, as direct summands of the Lie algebra. -/
instance _root_.BialgHom.projective_adjointWeightSpace (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    Module.Projective R (adjointWeightSpace π α) := by
  rw [adjointWeightSpace_eq_weightSpace]
  infer_instance

/-- The adjoint weight submodules are finitely generated, as direct summands of the Lie algebra. -/
instance _root_.BialgHom.finite_adjointWeightSpace (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    Module.Finite R (adjointWeightSpace π α) := by
  rw [adjointWeightSpace_eq_weightSpace]
  infer_instance

/-- The nontrivial characters of `D(M)` whose adjoint weight submodule in the Lie algebra of `G`
is nonzero. When `π` exhibits a split maximal torus `T` in a reductive `G`, these are the roots of
the split pair `(G, T)`. -/
def nontrivialAdjointWeights (π : H →ₐc[R] MonoidAlgebra R M) : Set M :=
  {α | α ≠ 1 ∧ adjointWeightSpace π α ≠ ⊥}

@[simp]
theorem mem_nontrivialAdjointWeights {π : H →ₐc[R] MonoidAlgebra R M} {α : M} :
    α ∈ nontrivialAdjointWeights π ↔ α ≠ 1 ∧ adjointWeightSpace π α ≠ ⊥ :=
  Iff.rfl

/-- Relabelling the character group preserves membership in the nontrivial adjoint weights. -/
@[simp↓]
theorem _root_.MulEquiv.mem_nontrivialAdjointWeights_domCongr_iff {N : Type*} [CommGroup N]
    (e : M ≃* N) (π : H →ₐc[R] MonoidAlgebra R M) (α : M) :
    e α ∈ nontrivialAdjointWeights ((MonoidAlgebra.domCongrBialgEquiv R R e).toBialgHom.comp π) ↔
      α ∈ nontrivialAdjointWeights π := by
  rw [mem_nontrivialAdjointWeights, mem_nontrivialAdjointWeights, adjointWeightSpace_domCongr]
  exact and_congr (not_congr e.map_eq_one_iff) Iff.rfl

/-- A family of nonidentity characters with nontrivial weight spaces consists of nontrivial
adjoint weights. -/
theorem range_subset_nontrivialAdjointWeights {ι : Type*} {χ : ι → M}
    {π : H →ₐc[R] MonoidAlgebra R M} (hne : ∀ i, χ i ≠ 1)
    (hspace : ∀ i, Nontrivial (adjointWeightSpace π (χ i))) :
    Set.range χ ⊆ nontrivialAdjointWeights π :=
  Set.range_subset_iff.mpr fun i ↦ mem_nontrivialAdjointWeights.mpr
    ⟨hne i, Submodule.nontrivial_iff_ne_bot.mp (hspace i)⟩

/-- A rational point conjugating one homomorphism from a diagonalizable group to another, for
instance a normalizing one, matches their nontrivial adjoint weights, by pullback along inverse
conjugation. For a split reductive pair these are the roots. -/
theorem mem_nontrivialAdjointWeights_apply_iff {N : Type*} [CommGroup N]
    (π : H →ₐc[R] MonoidAlgebra R M) {ρ : H →ₐc[R] MonoidAlgebra R N}
    (g : WithConv (H →ₐ[R] R)) (w : M ≃* N)
    (hg : ρ.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) (α : M) :
    w α ∈ nontrivialAdjointWeights ρ ↔ α ∈ nontrivialAdjointWeights π := by
  rw [mem_nontrivialAdjointWeights, mem_nontrivialAdjointWeights]
  have hbot : adjointWeightSpace ρ (w α) ≠ ⊥ ↔ adjointWeightSpace π α ≠ ⊥ := by
    unfold adjointWeightSpace
    exact DiagonalizableGroup.weightSpace_apply_ne_bot_iff π g w hg α
  exact and_congr (not_congr w.map_eq_one_iff) hbot

/-- The character automorphism induced by inverse conjugation by a normalizing rational point
permutes the nontrivial adjoint weights. This supplies the preservation of roots needed for
the normalizer action of a split reductive pair. -/
theorem image_nontrivialAdjointWeights
    (π : H →ₐc[R] MonoidAlgebra R M) (g : WithConv (H →ₐ[R] R)) (w : M ≃* M)
    (hg : π.toAlgHom.comp (HopfAlgebra.pointConjugationAlgHom g⁻¹) =
      (MonoidAlgebra.domCongr R R w).toAlgHom.comp π.toAlgHom) :
    w '' nontrivialAdjointWeights π = nontrivialAdjointWeights π := by
  apply (Set.eq_preimage_iff_image_eq w.bijective).mp
  exact Set.ext fun α ↦ (mem_nontrivialAdjointWeights_apply_iff π g w hg α).symm

/-- The induced character action of the scheme normalizer permutes the nontrivial adjoint
weights. For a split reductive pair, this is its action on the roots. -/
theorem image_nontrivialAdjointWeights_normalizerCharacterHom
    [ConnectedSpace (PrimeSpectrum R)]
    (π : H →ₐc[R] MonoidAlgebra R M) (hπ : Function.Surjective π)
    (g : π.normalizerPoints hπ) :
    π.normalizerCharacterHom hπ g '' nontrivialAdjointWeights π =
      nontrivialAdjointWeights π :=
  image_nontrivialAdjointWeights π g (π.normalizerCharacterHom hπ g)
    (π.normalizerCharacterHom_comp hπ g)

/-- The **adjoint action of a normalizing rational point** identifies the weight space `𝔤_α` with
`𝔤_{wα}`, where `w` is the induced automorphism of the character group. -/
noncomputable def _root_.BialgHom.normalizerAdjointWeightSpaceEquiv
    [ConnectedSpace (PrimeSpectrum R)]
    (π : H →ₐc[R] MonoidAlgebra R M) (hπ : Function.Surjective π)
    (g : π.normalizerPoints hπ) (α : M) :
    adjointWeightSpace π α ≃ₗ[R] adjointWeightSpace π (π.normalizerCharacterHom hπ g α) :=
  DiagonalizableGroup.weightSpaceEquivOfConj π g _ (π.normalizerCharacterHom_comp hπ g) α

@[simp]
theorem _root_.BialgHom.coe_normalizerAdjointWeightSpaceEquiv_apply
    [ConnectedSpace (PrimeSpectrum R)]
    (π : H →ₐc[R] MonoidAlgebra R M) (hπ : Function.Surjective π)
    (g : π.normalizerPoints hπ) (α : M) (x : adjointWeightSpace π α) :
    (π.normalizerAdjointWeightSpaceEquiv hπ g α x : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      Comodule.basePointsRepresentation (H := H) (Module.Dual R (Bialgebra.CotangentSpace R H))
        (g : WithConv (H →ₐ[R] R)) x :=
  DiagonalizableGroup.coe_weightSpaceEquivOfConj_apply π g _
    (π.normalizerCharacterHom_comp hπ g) α x

/-- Off the nontrivial adjoint weights and the trivial character the weight submodule vanishes. -/
theorem adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights
    {π : H →ₐc[R] MonoidAlgebra R M} {α : M} (hα : α ≠ 1)
    (h : α ∉ nontrivialAdjointWeights π) : adjointWeightSpace π α = ⊥ := by
  by_contra hbot
  exact h ⟨hα, hbot⟩

/-- **Proper multiples of a root are not weights.** Let `P` be a reduced root datum whose weight
lattice is embedded into the characters of `D(L)` by `f`, such that the nontrivial adjoint weights
are among the images of the roots. Then the image of `n α_i` with `n ≥ 2` is not an adjoint
weight. -/
theorem adjointWeightSpace_ofAdd_map_root_pow_eq_bot {ι X Y L : Type*} [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup L] {π : H →ₐc[R] MonoidAlgebra R (Multiplicative L)}
    {P : RootDatum ι X Y} [P.IsReduced] {f : X →+ L} (hf : Function.Injective f)
    (hroot : nontrivialAdjointWeights π ⊆
      Set.range fun i ↦ Multiplicative.ofAdd (f (P.root i))) (i : ι) {n : ℕ} (hn : 2 ≤ n) :
    adjointWeightSpace π (.ofAdd (f (P.root i)) ^ n) = ⊥ := by
  have : n.AtLeastTwo := ⟨hn⟩
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv X := Module.isTorsionFree_int_iff_hasUniqueDiv.mp inferInstance
  rw [← ofAdd_nsmul, ← map_nsmul]
  refine adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights (fun h ↦ ?_) fun h ↦ ?_
  · rw [ofAdd_eq_one, map_eq_zero_iff f hf, smul_eq_zero_iff_right (by lia)] at h
    exact P.ne_zero i h
  · obtain ⟨j, hj⟩ := hroot h
    exact P.nsmul_notMem_range_root (n := n) (i := i) ⟨j, hf (Multiplicative.ofAdd.injective hj)⟩

/-- **The set of nontrivial adjoint weights is finite.** The Lie algebra is finitely generated, so
only finitely many weight submodules are nonzero. -/
theorem finite_nontrivialAdjointWeights (π : H →ₐc[R] MonoidAlgebra R M) :
    (nontrivialAdjointWeights π).Finite :=
  letI : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  Set.Finite.subset
    (DiagonalizableGroup.finite_setOf_weightSpace_ne_bot
      (Module.Dual R (Bialgebra.CotangentSpace R H)) π.toCoalgHom)
    fun _ hα => hα.2

/-- **The Lie algebra is spanned by the trivial weight submodule together with the submodules
indexed by the nontrivial adjoint weights.** -/
theorem sup_iSup_adjointWeightSpace_eq_top (π : H →ₐc[R] MonoidAlgebra R M) :
    (adjointWeightSpace π 1 ⊔
      ⨆ α ∈ nontrivialAdjointWeights π, adjointWeightSpace π α) = ⊤ := by
  refine top_unique ?_
  rw [← (isInternal_adjointWeightSpace π).submodule_iSup_eq_top]
  refine iSup_le fun α => ?_
  by_cases hα : α = 1
  · subst hα
    exact le_sup_left
  · by_cases hbot : adjointWeightSpace π α = ⊥
    · rw [hbot]
      exact bot_le
    · exact le_sup_of_le_right
        (le_iSup₂ (f := fun β (_ : β ∈ nontrivialAdjointWeights π) => adjointWeightSpace π β)
          α ⟨hα, hbot⟩)

/-- **A sum of weight submodules over a predicate is the whole Lie algebra exactly when every
weight submodule off the predicate vanishes.** -/
theorem iSup_adjointWeightSpace_eq_top_iff (π : H →ₐc[R] MonoidAlgebra R M) (p : M → Prop) :
    ⨆ (χ) (_ : p χ), adjointWeightSpace π χ = ⊤ ↔ ∀ χ, ¬p χ → adjointWeightSpace π χ = ⊥ := by
  refine ⟨fun h χ hχ ↦ by_contra fun hne ↦ hχ ?_, fun h ↦ ?_⟩
  · exact (isInternal_adjointWeightSpace π).submodule_iSupIndep.mem_of_biSup_eq_top
      (s := {χ | p χ}) h hne
  · rw [eq_top_iff, ← (isInternal_adjointWeightSpace π).submodule_iSup_eq_top]
    refine iSup_le fun χ ↦ ?_
    by_cases hχ : p χ
    · exact le_iSup₂_of_le χ hχ le_rfl
    · rw [h χ hχ]
      exact bot_le

/-- A nonzero vector of weight `α` lies in the sum of the weight submodules for the characters with
the property `p` exactly when `α` has this property. -/
theorem mem_iSup_adjointWeightSpace_iff_of_mem {π : H →ₐc[R] MonoidAlgebra R M} {p : M → Prop}
    {α : M} {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α)
    (hx₀ : x ≠ 0) : x ∈ ⨆ (χ) (_ : p χ), adjointWeightSpace π χ ↔ p α :=
  (isInternal_adjointWeightSpace π).submodule_iSupIndep.mem_biSup_iff_of_mem hx hx₀

/-- **There are no nontrivial adjoint weights exactly when the trivial weight submodule is the
whole Lie algebra**, that is, when `D(M)` acts trivially on the Lie algebra of `G`. -/
theorem nontrivialAdjointWeights_eq_empty_iff (π : H →ₐc[R] MonoidAlgebra R M) :
    nontrivialAdjointWeights π = ∅ ↔ adjointWeightSpace π 1 = ⊤ := by
  have h := iSup_adjointWeightSpace_eq_top_iff π (· = 1)
  rw [iSup_iSup_eq_left] at h
  rw [h, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun χ ↦ by rw [mem_nontrivialAdjointWeights, not_and, not_not]

/-- **A sum of weight submodules over a predicate, through a parametrization of the nontrivial
weights.** When every nontrivial adjoint weight is in the range of `f`, the sum of the weight
submodules over the characters satisfying `p` is the trivial weight submodule, if `p` holds there,
together with the weight submodules of the `f i` satisfying `p`. -/
theorem iSup_adjointWeightSpace_eq_sup_iSup {ι : Type*} (π : H →ₐc[R] MonoidAlgebra R M)
    {f : ι → M} (hf : nontrivialAdjointWeights π ⊆ Set.range f) (p : M → Prop) :
    ⨆ (χ) (_ : p χ), adjointWeightSpace π χ =
      (⨆ _ : p 1, adjointWeightSpace π 1) ⊔
        ⨆ (i) (_ : p (f i)), adjointWeightSpace π (f i) := by
  refine le_antisymm (iSup₂_le fun χ hχ ↦ ?_)
    (sup_le (iSup_le fun h ↦ le_iSup₂_of_le 1 h le_rfl)
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le (f i) hi le_rfl))
  by_cases h1 : χ = 1
  · subst h1
    exact le_sup_of_le_left (le_iSup_of_le hχ le_rfl)
  by_cases hχ' : χ ∈ nontrivialAdjointWeights π
  · obtain ⟨i, rfl⟩ := hf hχ'
    exact le_sup_of_le_right
      (le_iSup₂_of_le (f := fun i (_ : p (f i)) ↦ adjointWeightSpace π (f i)) i hχ le_rfl)
  · rw [adjointWeightSpace_eq_bot_of_notMem_nontrivialAdjointWeights h1 hχ']
    exact bot_le

/-- **A point of `D(M)` acts on the `α`-weight submodule `𝔤_α` by the value of the character
`α` at that point.** -/
theorem endOfPoint_tmul_of_mem_adjointWeightSpace {A : Type*} [CommSemiring A] [Algebra R A]
    (π : H →ₐc[R] MonoidAlgebra R M) (f : MonoidAlgebra R M →ₐ[R] A) (a : A) {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    Comodule.endOfPoint (Module.Dual R (Bialgebra.CotangentSpace R H))
        (f.comp (π : H →ₐ[R] MonoidAlgebra R M)) (a ⊗ₜ[R] x) =
      (a * f (MonoidAlgebra.single α (1 : R))) ⊗ₜ[R] x :=
  letI : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  DiagonalizableGroup.endOfPoint_tmul_of_mem_weightSpace
    (Module.Dual R (Bialgebra.CotangentSpace R H)) π f a hx

/-- **A point `p` of `D(M)` acts on the tangent vectors `a ⊗ x` with `x ∈ 𝔤_α` by the value `p(α)`
of the character `α`**, for the adjoint action on derivations. -/
theorem adDerivation_tmul_of_mem_adjointWeightSpace {A : Type*} [CommRing A] [Algebra R A]
    (π : H →ₐc[R] MonoidAlgebra R M) (p : WithConv (MonoidAlgebra R M →ₐ[R] A)) (a : A) {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    adDerivation A ((Bialgebra.CounitAlgebra.pointsMulEquiv R H A).symm (BialgHom.mapDomain π p))
        (tangentScalarExtensionEquiv (a ⊗ₜ[R] x)) =
      tangentScalarExtensionEquiv ((a * p.ofConv (MonoidAlgebra.single α (1 : R))) ⊗ₜ[R] x) := by
  rw [adDerivation_pointsMulEquiv_symm_tangentScalarExtensionEquiv, BialgHom.mapDomain_apply,
    WithConv.ofConv_toConv, endOfPoint_tmul_of_mem_adjointWeightSpace π p.ofConv a hx]

/-- **A rational point `t` of `D(M)` acts on `𝔤_α` by the unit `α(t)`**, for the adjoint action on
the Lie algebra itself, without scalar extension. -/
theorem basePointsRepresentation_mapDomain_of_mem_adjointWeightSpace
    (π : H →ₐc[R] MonoidAlgebra R M) (t : WithConv (MonoidAlgebra R M →ₐ[R] R)) {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) :
    Comodule.basePointsRepresentation (H := H) (Module.Dual R (Bialgebra.CotangentSpace R H))
        (BialgHom.mapDomain π t) x =
      DiagonalizableGroup.charOfPoint t.ofConv α • x :=
  DiagonalizableGroup.basePointsRepresentation_mapDomain_of_mem_weightSpace π t hx

private theorem map_universalAdjointAction_eq_single_of_mem_adjointWeightSpace
    {π : H →ₐc[R] MonoidAlgebra R M} {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ adjointWeightSpace π α) :
    TensorProduct.map
        (π.toCoalgHom.toLinearMap ∘ₗ
          (ULift.algEquiv (R := R) : ULift.{max u v} H ≃ₐ[R] H).toLinearMap)
        LinearMap.id
        ((adjointAction (CommAlgCat.of R (ULift.{max u v} H))
          (WithConv.toConv (ULift.algEquiv (R := R)).symm.toAlgHom)).val
            (1 ⊗ₜ[R] x)) =
      MonoidAlgebra.single α 1 ⊗ₜ[R] x := by
  let : Comodule R H (Module.Dual R (Bialgebra.CotangentSpace R H)) :=
    adjointComodule (R := R) (H := H)
  have h := endOfPoint_tmul_of_mem_adjointWeightSpace π
    (AlgHom.id R (MonoidAlgebra R M)) 1 hx
  rw [Comodule.endOfPoint_tmul] at h
  simp only [one_smul] at h
  rw [adjointComodule_coact_apply, adjointPointRepresentation_action] at h
  rw [LinearMap.lTensor_def, ← TensorProduct.map_comm] at h
  simp only [AlgHom.id_comp, AlgHom.id_apply, one_mul, TensorProduct.comm_comm,
    TensorProduct.map_map, LinearMap.comp_id] at h
  rw [← BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap] at h
  exact h

/-- **The bracket of an `α`-weight vector and a `β`-weight vector has weight `α * β`.**

For a split pair this is the root-space grading relation
`[𝔤_α, 𝔤_β] ⊆ 𝔤_{αβ}` (with characters written multiplicatively). -/
theorem lie_mem_adjointWeightSpace_mul {π : H →ₐc[R] MonoidAlgebra R M} {α β : M}
    {x y : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ adjointWeightSpace π α) (hy : y ∈ adjointWeightSpace π β) :
    ⁅x, y⁆ ∈ adjointWeightSpace π (α * β) := by
  rw [mem_adjointWeightSpace]
  let U := ULift.{max u v} H
  let A := CommAlgCat.of R U
  let g : HopfAlgebra.points (H := H) A :=
    WithConv.toConv (ULift.algEquiv (R := R)).symm.toAlgHom
  let q : U →ₐ[R] MonoidAlgebra R M :=
    (π : H →ₐ[R] MonoidAlgebra R M).comp
      (ULift.algEquiv (R := R) : U ≃ₐ[R] H).toAlgHom
  have hq : q.toLinearMap =
      (π.toCoalgHom.toLinearMap ∘ₗ
        (ULift.algEquiv (R := R) : U ≃ₐ[R] H).toLinearMap) := by
    rw [BialgHom.toCoalgHom_toLinearMap_eq_toAlgHom_toLinearMap]
    exact AlgHom.comp_toLinearMap _ _
  have key : ∀ {a : M} {z : Module.Dual R (Bialgebra.CotangentSpace R H)},
      z ∈ adjointWeightSpace π a →
        TensorProduct.map q.toLinearMap LinearMap.id
            ((adjointAction A g).val (1 ⊗ₜ[R] z)) = MonoidAlgebra.single a 1 ⊗ₜ[R] z :=
    fun hz ↦ by
      rw [hq]
      exact map_universalAdjointAction_eq_single_of_mem_adjointWeightSpace hz
  have hbracket := adjointActionHom_bracket A g (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)
  rw [← hom_adjointAction (H := H) A] at hbracket
  have hmapped := congrArg
    (LieAlgebra.ExtendScalars.map q
      (LieHom.id : Module.Dual R (Bialgebra.CotangentSpace R H) →ₗ⁅R⁆
        Module.Dual R (Bialgebra.CotangentSpace R H))) hbracket
  rw [LieHom.map_lie] at hmapped
  simp only [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at hmapped
  -- `ExtendScalars.map` exposes this tensor map only through its `LieHom` coercion.
  change
    TensorProduct.map q.toLinearMap LinearMap.id
        ((adjointAction A g).val (1 ⊗ₜ[R] ⁅x, y⁆)) =
      ⁅TensorProduct.map q.toLinearMap LinearMap.id
          ((adjointAction A g).val (1 ⊗ₜ[R] x)),
        TensorProduct.map q.toLinearMap LinearMap.id
          ((adjointAction A g).val (1 ⊗ₜ[R] y))⁆ at hmapped
  rw [key hx, key hy] at hmapped
  simp only [LieAlgebra.ExtendScalars.bracket_tmul,
    MonoidAlgebra.single_mul_single, one_mul] at hmapped
  rw [adjointComodule_coact_apply, adjointPointRepresentation_action]
  apply (TensorProduct.comm R (Module.Dual R (Bialgebra.CotangentSpace R H))
    (MonoidAlgebra R M)).injective
  rw [← TensorProduct.map_comm]
  simp only [TensorProduct.comm_comm, TensorProduct.map_map,
    LinearMap.comp_id, TensorProduct.comm_tmul]
  rw [hq] at hmapped
  exact hmapped

/-- The adjoint weight decomposition is a Lie grading, for characters written additively:
`[𝔤_α, 𝔤_β] ⊆ 𝔤_γ` when `α + β = γ`. -/
theorem lie_mem_adjointWeightSpace_ofAdd {A : Type*} [AddCommGroup A]
    {π : H →ₐc[R] MonoidAlgebra R (Multiplicative A)} {α β γ : A} (h : α + β = γ)
    {x y : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ adjointWeightSpace π (Multiplicative.ofAdd α))
    (hy : y ∈ adjointWeightSpace π (Multiplicative.ofAdd β)) :
    ⁅x, y⁆ ∈ adjointWeightSpace π (Multiplicative.ofAdd γ) := by
  rw [← h, ofAdd_add]
  exact lie_mem_adjointWeightSpace_mul hx hy

section Functoriality

/-! ### Functoriality along homomorphisms -/

variable {L : Type*} [CommRing L] [HopfAlgebra R L]
  [Module.Finite R (Bialgebra.CotangentSpace R L)]
  [Module.Projective R (Bialgebra.CotangentSpace R L)]

/-- The differential of a group homomorphism carries an adjoint weight vector to a vector
of the same weight, after restricting along the same diagonalizable group in the source. -/
theorem _root_.BialgHom.dualCotangentMap_mem_adjointWeightSpace (φ : H →ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M)
    {y : Module.Dual R (Bialgebra.CotangentSpace R L)}
    (hy : y ∈ adjointWeightSpace π α) :
    dualCotangentMap φ y ∈ adjointWeightSpace (π.comp φ) α := by
  rw [adjointWeightSpace_eq_weightSpace, DiagonalizableGroup.mem_weightSpace_iff_endOfPoint] at hy ⊢
  have h := φ.lTensor_dualCotangentMap_endOfPoint (toConv π.toAlgHom) (1 ⊗ₜ[R] y)
  rw [ofConv_toConv, hy, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    BialgHom.mapDomain_apply, ofConv_toConv, ← BialgHom.comp_toAlgHom] at h
  exact h.symm

/-- **The differential of a homomorphism `Spec L → Spec H` commutes with the projections onto the
weight spaces** of a diagonalizable group `D(M)` mapping to `Spec L`. -/
theorem _root_.BialgHom.projection_dualCotangentMap (φ : H →ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M) (y : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    (adjointWeightSpace (π.comp φ) α).projection _ ((π.comp φ).isCompl_adjointWeightSpace α)
        (dualCotangentMap φ y) =
      dualCotangentMap φ ((adjointWeightSpace π α).projection _
        (π.isCompl_adjointWeightSpace α) y) := by
  have h (β : M) : adjointWeightSpace π β ≤
      (adjointWeightSpace (π.comp φ) β).comap (dualCotangentMap φ) := fun _ hx ↦
    φ.dualCotangentMap_mem_adjointWeightSpace π β hx
  have hne : ⨆ (β) (_ : β ≠ α), adjointWeightSpace π β ≤
      (⨆ (β) (_ : β ≠ α), adjointWeightSpace (π.comp φ) β).comap (dualCotangentMap φ) :=
    iSup₂_le fun β hβ ↦ (h β).trans (Submodule.comap_mono
      (le_iSup₂ (f := fun β (_ : β ≠ α) ↦ adjointWeightSpace (π.comp φ) β) β hβ))
  exact Submodule.projection_map_apply_of_mem _ _ (dualCotangentMap φ).toAddMonoidHom
    (fun _ hx ↦ h α hx) (fun _ hx ↦ hne hx) y

/-- **Injectivity of a differential can be tested on the weight spaces.** Let `D(M) → K → G` be
homomorphisms. The differential `Lie K → Lie G` is injective exactly when it is injective on every
weight space of `D(M)` on `Lie K`. Only the cotangent space of `K` has to be finite projective. -/
theorem _root_.BialgHom.dualCotangentMap_injective_iff_forall_injOn {H' : Type*}
    [CommRing H'] [HopfAlgebra R H'] (φ : H' →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R M) :
    Function.Injective (dualCotangentMap φ) ↔
      ∀ α, Set.InjOn (dualCotangentMap φ) (adjointWeightSpace π α) := by
  classical
  refine ⟨fun h _ ↦ h.injOn, fun h ↦ (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (isInternal_adjointWeightSpace π).2 x
  -- `d α` is the image in `Lie G` of the component of weight `α`, and these images add up to zero.
  let d (α : M) := derivationComp φ (cotangentLinearEquiv (B := R) (y α).val)
  have hd : ∑ α ∈ y.support, d α = 0 := by
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hx
    simpa only [map_sum, cotangentLinearEquiv_dualCotangentMap, map_zero] using
      congrArg (cotangentLinearEquiv (B := R)) hx
  -- The differential commutes with the adjoint action, so the image in `G` of the universal point
  -- of `D(M)` multiplies `d α` by the basis element `[α]` of `R[M]`.
  let ρ := adjointRepresentation R H' (MonoidAlgebra R M)
    (BialgHom.mapDomain φ (toConv π.toAlgHom))
  have hρ (α : M) : ρ (mapValue (Algebra.ofId R _) (d α)) =
      MonoidAlgebra.single α (1 : R) • mapValue (Algebra.ofId R _) (d α) := by
    rw [mapValue_derivationComp, ← derivationComp_adjointRepresentation,
      adjointRepresentation_apply,
      (π.mem_adjointWeightSpace_iff_adDerivation α _).mp (y α).property,
      ← derivationCompLieHom_apply, _root_.map_smul, derivationCompLieHom_apply]
  -- Applying this action to the sum of the `d α` separates the weights.
  have hsum : ∑ α ∈ y.support, MonoidAlgebra.single α (1 : R) •
      mapValue (Algebra.ofId R (MonoidAlgebra R M)) (d α) = 0 := by
    simpa only [map_sum, hρ, map_zero] using
      congrArg (fun z ↦ ρ (mapValue (Algebra.ofId R (MonoidAlgebra R M)) z)) hd
  have hcoeff (α β : M) : mapValueLinear (Comodule.monoidCoeff R M β)
      (MonoidAlgebra.single α (1 : R) • mapValue (Algebra.ofId R (MonoidAlgebra R M)) (d α)) =
        if α = β then d α else 0 := by
    rcases eq_or_ne α β with rfl | hαβ
    · simp
    · ext
      simp [hαβ, hαβ.symm]
  suffices y = 0 by rw [this, map_zero]
  refine DFinsupp.ext fun β ↦ Subtype.ext (h β (y β).property (zero_mem _) ?_)
  rw [DFinsupp.zero_apply, ZeroMemClass.coe_zero, map_zero]
  refine (cotangentLinearEquiv (B := R)).injective ?_
  rw [cotangentLinearEquiv_dualCotangentMap, map_zero]
  have hβ := congrArg (mapValueLinear (Comodule.monoidCoeff R M β)) hsum
  simp only [map_sum, hcoeff, Finset.sum_ite_eq', map_zero, DFinsupp.mem_support_toFun] at hβ
  by_cases hy : y β = 0
  · rw [hy, ZeroMemClass.coe_zero, map_zero, map_zero]
  · rwa [ite_eq_left hy] at hβ

/-- **The image of a weight space under a differential.** The differential of a homomorphism
`Spec L → Spec H` carries each adjoint weight space of `D(M)` onto the intersection of its range
with the weight space of the same character for the composite `D(M) → Spec H`. -/
theorem _root_.BialgHom.map_dualCotangentMap_adjointWeightSpace_eq_inf_range (φ : H →ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M) :
    (adjointWeightSpace π α).map (dualCotangentMap φ) =
      adjointWeightSpace (π.comp φ) α ⊓ LinearMap.range (dualCotangentMap φ) := by
  refine le_antisymm (le_inf (Submodule.map_le_iff_le_comap.mpr fun _ ↦
    φ.dualCotangentMap_mem_adjointWeightSpace π α) LinearMap.map_le_range) ?_
  rintro _ ⟨hx, y, rfl⟩
  -- The differential commutes with the projections, so the component of `y` has the same image.
  refine ⟨_, Submodule.projection_apply_mem (π.isCompl_adjointWeightSpace α) y, ?_⟩
  rw [← φ.projection_dualCotangentMap, Submodule.projection_eq_self_iff]
  exact hx

/-- A surjective differential carries each adjoint weight space onto the weight space of the
same character for the composite diagonalizable-group homomorphism. -/
theorem _root_.BialgHom.map_dualCotangentMap_adjointWeightSpace_of_surjective (φ : H →ₐc[R] L)
    (hφ : Function.Surjective (dualCotangentMap φ))
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M) :
    (adjointWeightSpace π α).map (dualCotangentMap φ) = adjointWeightSpace (π.comp φ) α := by
  rw [φ.map_dualCotangentMap_adjointWeightSpace_eq_inf_range,
    LinearMap.range_eq_top.mpr hφ, inf_top_eq]

/-- If the differential is injective and its range is the sum of the weight spaces of the target for
the characters with the property `p`, then the nontrivial adjoint weights of the source are those of
the target with this property. -/
theorem _root_.BialgHom.mem_nontrivialAdjointWeights_iff_of_range_eq (φ : H →ₐc[R] L)
    (hφ : Function.Injective (dualCotangentMap φ)) (π : L →ₐc[R] MonoidAlgebra R M) {p : M → Prop}
    (hp : LinearMap.range (dualCotangentMap φ) =
      ⨆ (β) (_ : p β), adjointWeightSpace (π.comp φ) β) {α : M} :
    α ∈ nontrivialAdjointWeights π ↔ α ∈ nontrivialAdjointWeights (π.comp φ) ∧ p α := by
  rw [mem_nontrivialAdjointWeights, mem_nontrivialAdjointWeights,
    ← (Submodule.map_injective_of_injective hφ).ne_iff, Submodule.map_bot,
    φ.map_dualCotangentMap_adjointWeightSpace_eq_inf_range, hp, and_assoc, Submodule.ne_bot_iff,
    Submodule.ne_bot_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx, hxp⟩, hx₀⟩
    exact ⟨⟨x, hx, hx₀⟩, (mem_iSup_adjointWeightSpace_iff_of_mem hx hx₀).mp hxp⟩
  · rintro ⟨⟨x, hx, hx₀⟩, hα⟩
    exact ⟨x, ⟨hx, (mem_iSup_adjointWeightSpace_iff_of_mem hx hx₀).mpr hα⟩, hx₀⟩

/-- A bijective differential preserves nontrivial adjoint weights, indexed by the characters
of the same diagonalizable group in its source. -/
theorem _root_.BialgHom.nontrivialAdjointWeights_comp_of_bijective (φ : H →ₐc[R] L)
    (hφ : Function.Bijective (dualCotangentMap φ)) (π : L →ₐc[R] MonoidAlgebra R M) :
    nontrivialAdjointWeights (π.comp φ) = nontrivialAdjointWeights π := by
  have hp : LinearMap.range (dualCotangentMap φ) =
      ⨆ (β) (_ : True), adjointWeightSpace (π.comp φ) β :=
    (LinearMap.range_eq_top.mpr hφ.surjective).trans
      ((iSup_adjointWeightSpace_eq_top_iff _ _).mpr fun _ h ↦ (h trivial).elim).symm
  ext α
  rw [φ.mem_nontrivialAdjointWeights_iff_of_range_eq hφ.injective π hp, and_true]

end Functoriality

section Transport

/-! ### Transport along homomorphisms with injective or bijective differential -/

variable {R H L M : Type u} [CommRing R] [CommRing H] [CommRing L] [HopfAlgebra R H]
  [HopfAlgebra R L] [CommGroup M]

-- Identify the linear map underlying `ofBijective` through its public application lemma.
private lemma ofBijective_dualCotangentMap_toLinearMap (φ : H →ₐc[R] L)
    (hφ : Function.Bijective (dualCotangentMap φ)) :
    (LinearEquiv.ofBijective (dualCotangentMap φ) hφ).toLinearMap = dualCotangentMap φ :=
  LinearMap.ext fun _ ↦ LinearEquiv.ofBijective_apply ..

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite R (Bialgebra.CotangentSpace R L)]
  [Module.Projective R (Bialgebra.CotangentSpace R L)]

/-- A homomorphism with injective differential detects adjoint weights for any homomorphism
from a diagonalizable group into its source. No injectivity of the coordinate map is needed. -/
theorem _root_.BialgHom.dualCotangentMap_mem_adjointWeightSpace_iff_of_injective (φ : H →ₐc[R] L)
    (hφ : Function.Injective (dualCotangentMap φ))
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M)
    (y : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    dualCotangentMap φ y ∈ adjointWeightSpace (π.comp φ) α ↔ y ∈ adjointWeightSpace π α := by
  refine ⟨?_, φ.dualCotangentMap_mem_adjointWeightSpace π α⟩
  intro hy
  let A := CommAlgCat.of R (MonoidAlgebra R M)
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := A)
    (dualCotangentMap φ) hφ
  apply (mem_adjointWeightSpace_iff_universalPointAction π α y).mpr
  apply hinj
  rw [BialgHom.lTensor_dualCotangentMap_adjointAction]
  simpa [A] using
    (mem_adjointWeightSpace_iff_universalPointAction (π.comp φ) α _).mp hy

/-- **The differential of a closed immersion detects adjoint weight spaces.** Let
`φ : H →ₐc[R] L` be surjective, so that it represents a closed immersion `Spec L → Spec H`, and let
`π` represent a homomorphism `D(M) → Spec L`. A tangent vector of `Spec L` has weight `α` exactly
when its image under the differential of `φ` has weight `α` for the composite `D(M) → Spec H`. -/
theorem dualCotangentMap_mem_adjointWeightSpace_iff (φ : H →ₐc[R] L)
    (hφ : Function.Surjective φ) (π : L →ₐc[R] MonoidAlgebra R M) (α : M)
    (y : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    dualCotangentMap φ y ∈ adjointWeightSpace (π.comp φ) α ↔ y ∈ adjointWeightSpace π α :=
  φ.dualCotangentMap_mem_adjointWeightSpace_iff_of_injective
    (φ.dualCotangentMap_injective_of_surjective hφ) π α y

/-- A homomorphism whose differential is injective on every nontrivial adjoint weight space
preserves the nontrivial adjoint weights of its source, indexed by the characters of the same
diagonalizable group. For a closed immersion the whole differential is injective, so the roots of a
closed subgroup are weights of the adjoint representation of the whole group. -/
theorem _root_.BialgHom.nontrivialAdjointWeights_subset_comp_of_injOn (φ : H →ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M)
    (hφ : ∀ α ≠ 1, Set.InjOn (dualCotangentMap φ) (adjointWeightSpace π α)) :
    nontrivialAdjointWeights π ⊆ nontrivialAdjointWeights (π.comp φ) := by
  intro α hα
  rw [mem_nontrivialAdjointWeights, Submodule.ne_bot_iff] at hα ⊢
  obtain ⟨hα, y, hy, hy0⟩ := hα
  exact ⟨hα, dualCotangentMap φ y, φ.dualCotangentMap_mem_adjointWeightSpace π α hy,
    fun h ↦ hy0 (hφ α hα hy (zero_mem _) (h.trans (map_zero _).symm))⟩

/-- A bijective differential restricts to a linear equivalence of corresponding adjoint
weight spaces. -/
noncomputable def _root_.BialgHom.adjointWeightSpaceEquivOfBijective (φ : H →ₐc[R] L)
    (hφ : Function.Bijective (dualCotangentMap φ)) (π : L →ₐc[R] MonoidAlgebra R M) (α : M) :
    adjointWeightSpace π α ≃ₗ[R] adjointWeightSpace (π.comp φ) α :=
  ((LinearEquiv.ofBijective (dualCotangentMap φ) hφ).submoduleMap
    (adjointWeightSpace π α)).trans
      (LinearEquiv.ofEq _ _ (by
        rw [ofBijective_dualCotangentMap_toLinearMap φ hφ]
        exact φ.map_dualCotangentMap_adjointWeightSpace_of_surjective hφ.surjective π α))

/-- The restricted equivalence acts by the differential on weight vectors. -/
@[simp]
theorem _root_.BialgHom.coe_adjointWeightSpaceEquivOfBijective_apply (φ : H →ₐc[R] L)
    (hφ : Function.Bijective (dualCotangentMap φ)) (π : L →ₐc[R] MonoidAlgebra R M)
    (α : M) (y : adjointWeightSpace π α) :
    (φ.adjointWeightSpaceEquivOfBijective hφ π α y :
        Module.Dual R (Bialgebra.CotangentSpace R H)) = dualCotangentMap φ y := by
  rw [BialgHom.adjointWeightSpaceEquivOfBijective, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.submoduleMap_apply, LinearEquiv.ofBijective_apply]

/-- The differential of a bialgebra equivalence carries each adjoint weight space onto the
weight space of the same character for the transported diagonalizable subgroup. -/
theorem map_dualCotangentMap_adjointWeightSpace (e : H ≃ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M) :
    (adjointWeightSpace π α).map (dualCotangentMap e.toBialgHom) =
      adjointWeightSpace (π.comp e.toBialgHom) α :=
  BialgHom.map_dualCotangentMap_adjointWeightSpace_of_surjective _
    e.dualCotangentMap_bijective.surjective π α

/-- Transport along a bialgebra equivalence preserves the nontrivial adjoint weights. -/
@[simp]
theorem nontrivialAdjointWeights_comp_bialgEquiv (e : H ≃ₐc[R] L)
    (π : L →ₐc[R] MonoidAlgebra R M) :
    nontrivialAdjointWeights (π.comp e.toBialgHom) = nontrivialAdjointWeights π :=
  BialgHom.nontrivialAdjointWeights_comp_of_bijective _
    e.dualCotangentMap_bijective π

/-- The differential of a bialgebra equivalence, restricted to an adjoint weight space. -/
noncomputable def adjointWeightSpaceEquiv (e : H ≃ₐc[R] L) (π : L →ₐc[R] MonoidAlgebra R M)
    (α : M) :
    adjointWeightSpace π α ≃ₗ[R] adjointWeightSpace (π.comp e.toBialgHom) α :=
  BialgHom.adjointWeightSpaceEquivOfBijective _
    e.dualCotangentMap_bijective π α

/-- The weight-space equivalence is the differential of the bialgebra equivalence. -/
@[simp]
theorem coe_adjointWeightSpaceEquiv_apply (e : H ≃ₐc[R] L) (π : L →ₐc[R] MonoidAlgebra R M)
    (α : M) (y : adjointWeightSpace π α) :
    (adjointWeightSpaceEquiv e π α y : Module.Dual R (Bialgebra.CotangentSpace R H)) =
      dualCotangentMap e.toBialgHom y := by
  exact BialgHom.coe_adjointWeightSpaceEquivOfBijective_apply _ _ π α y

end Transport

/-- A character equivalence into the coefficient-ring universe lets the differential of a
closed immersion detect adjoint weights without restricting the original character universe. -/
theorem dualCotangentMap_mem_adjointWeightSpace_iff_of_characterEquiv
    {R H L N : Type u} {M : Type v} [CommRing R] [CommRing H] [CommRing L]
    [HopfAlgebra R H] [HopfAlgebra R L] [CommGroup M] [CommGroup N]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    [Module.Finite R (Bialgebra.CotangentSpace R L)]
    [Module.Projective R (Bialgebra.CotangentSpace R L)]
    (e : M ≃* N) (φ : H →ₐc[R] L) (hφ : Function.Surjective φ)
    (π : L →ₐc[R] MonoidAlgebra R M) (α : M)
    (x : Module.Dual R (Bialgebra.CotangentSpace R L)) :
    dualCotangentMap φ x ∈ adjointWeightSpace (π.comp φ) α ↔
      x ∈ adjointWeightSpace π α := by
  rw [← adjointWeightSpace_domCongr e π α,
    ← adjointWeightSpace_domCongr e (π.comp φ) α, ← BialgHom.comp_assoc]
  exact dualCotangentMap_mem_adjointWeightSpace_iff φ hφ _ _ x

/-- An adjoint weight space vanishes exactly when the weight space of the same character for the
diagonalizable subgroup transported along a bialgebra equivalence vanishes. As in
`dualCotangentMap_mem_adjointWeightSpace_iff_of_characterEquiv`, a character equivalence into the
coefficient-ring universe lets the character group lie in any universe. -/
theorem adjointWeightSpace_comp_bialgEquiv_eq_bot_iff_of_characterEquiv
    {R H L N : Type u} {M : Type v} [CommRing R] [CommRing H] [CommRing L]
    [HopfAlgebra R H] [HopfAlgebra R L] [CommGroup M] [CommGroup N]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    [Module.Finite R (Bialgebra.CotangentSpace R L)]
    [Module.Projective R (Bialgebra.CotangentSpace R L)]
    (eM : M ≃* N) (e : H ≃ₐc[R] L) (π : L →ₐc[R] MonoidAlgebra R M) (α : M) :
    adjointWeightSpace (π.comp e.toBialgHom) α = ⊥ ↔ adjointWeightSpace π α = ⊥ := by
  rw [← adjointWeightSpace_domCongr eM π α,
    ← adjointWeightSpace_domCongr eM (π.comp e.toBialgHom) α, ← BialgHom.comp_assoc,
    ← map_dualCotangentMap_adjointWeightSpace e,
    ← ofBijective_dualCotangentMap_toLinearMap _ e.dualCotangentMap_bijective]
  exact Submodule.map_eq_bot_iff

end Derivation

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [Field k] {H K : _root_.CommHopfAlgCat.{u} k}
  [Module.Finite k (Bialgebra.CotangentSpace k H)] [Module.Finite k (Bialgebra.CotangentSpace k K)]
  {f : H ⟶ K} {M : Type u} [CommGroup M]

/-- The differential of a homomorphism with étale kernel detects adjoint weight vectors.
Both weights are indexed by the characters of the diagonalizable group in the source. -/
theorem dualCotangentMap_mem_adjointWeightSpace_iff_of_etaleKernel
    (hker : Algebra.Etale k (K ⧸ (kernelHopfIdeal f).toIdeal))
    (π : K →ₐc[k] MonoidAlgebra k M) (α : M)
    (x : Module.Dual k (Bialgebra.CotangentSpace k K)) :
    Derivation.dualCotangentMap f.hom x ∈ Derivation.adjointWeightSpace (π.comp f.hom) α ↔
      x ∈ Derivation.adjointWeightSpace π α :=
  f.hom.dualCotangentMap_mem_adjointWeightSpace_iff_of_injective
    (f.algebraEtale_quotient_kernelHopfIdeal_iff_dualCotangentMap_injective.mp hker) π α x

end TauCeti.CommHopfAlgCat
