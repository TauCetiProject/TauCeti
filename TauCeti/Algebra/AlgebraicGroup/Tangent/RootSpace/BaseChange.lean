/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.RingTheory.Flat.FaithfullyFlat.Connected

/-!
# Base change of adjoint weight spaces and roots

Let `G = Spec H` be an affine group over `R` with finite projective cotangent space, let
`π : H → R[M]` be the coordinate morphism of a homomorphism `D(M) → G`, and let `S` be a
commutative `R`-algebra. Base change gives `G_S = Spec (S ⊗[R] H)` and a homomorphism
`πS : S ⊗[R] H → S[M]` agreeing with `π` on `1 ⊗ h`. The Lie algebra of `G_S` is the scalar
extension of that of `G` (`Derivation.cotangentDualBaseChangeEquiv`), compatibly with the
adjoint representations (`Derivation.map_coact_cotangentDualBaseChangeEquiv`).

This file deduces that **the adjoint weight spaces and the roots commute with base change**:

* every weight space `𝔤_{S,α}` of `G_S` is the image of the base change of `𝔤_α`, with no flatness
  assumption;
* `S ⊗[R] 𝔤_α ≃ₗ[S] 𝔤_{S,α}`, again without flatness since `𝔤_α` is a direct summand, so a free
  root space keeps its rank;
* when `R → S` is injective, for instance faithfully flat, `G_S` and `G` have the same nontrivial
  adjoint weights: the Lie algebra is projective, so its scalar extension along `R → S` is
  injective;
* the same holds when the spectrum of `R` is connected and `S` is any nonzero `R`-algebra, for
  instance along `ℤ → 𝔽_p`: each weight space is finite projective, so over a connected base it
  vanishes as soon as one of its fibres does.

For a chosen split maximal torus `T` (`TauCeti.SplitMaximalTorus`) and its base change
`T.baseChange S` these specialize to the root spaces and the roots of the split pair `(G, T)`:
`TauCeti.SplitMaximalTorus.adjointWeightSpace_baseChange` and
`TauCeti.SplitMaximalTorus.nontrivialAdjointWeights_baseChange`.

## Main results

* `Derivation.adjointWeightSpace_eq_map_weightSpace`: for every homomorphism `D(M) → G_S`, the
  weight spaces of the Lie algebra of `G_S` are those of the scalar extension of `𝔤`.
* `Derivation.adjointWeightSpace_baseChange`: `𝔤_{S,α}` is the image of `(𝔤_α).baseChange S`.
* `Derivation.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace`: scalar extension carries
  vectors of weight `α` to vectors of weight `α`.
* `Derivation.adjointWeightSpaceBaseChangeEquiv`: the linear equivalence
  `S ⊗[R] 𝔤_α ≃ₗ[S] 𝔤_{S,α}`.
* `Derivation.finrank_adjointWeightSpace_baseChange`: a free weight space keeps its rank.
* `Derivation.nontrivialAdjointWeights_baseChange`: along an injective map `R → S`, the nontrivial
  adjoint weights are unchanged.
* `BialgHom.nontrivialAdjointWeights_baseChange_of_preconnectedSpace`: over a base with connected
  spectrum, the nontrivial adjoint weights are unchanged by base change to any nonzero ring.
* `Derivation.apply_mem_nontrivialAdjointWeights_iff_of_baseChange`: the invariance along an
  injective map when the characters are relabelled along an isomorphism `M ≃* N`.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_baseChange`,
  `TauCeti.SplitMaximalTorus.finrank_adjointWeightSpace_baseChange`,
  `TauCeti.SplitMaximalTorus.nontrivialAdjointWeights_baseChange` and
  `TauCeti.SplitMaximalTorus.nontrivialAdjointWeights_baseChange_of_preconnectedSpace`: the
  root spaces, their dimensions and the roots of a chosen split maximal torus commute with base
  change.
* `TauCeti.SplitMaximalTorus.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace`: scalar
  extension carries root vectors to root vectors of the base-changed torus.
* `TauCeti.SplitMaximalTorus.adjointWeightSpace_reindex` and
  `TauCeti.SplitMaximalTorus.mem_nontrivialAdjointWeights_reindex_iff`: the root spaces and the
  roots of a reparametrized split maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), §21.a (the roots of a split reductive group).
-/

public section

open scoped TensorProduct

namespace Derivation

open TauCeti

universe u v

variable {R S : Type u} {H : Type v} [CommRing R] [CommRing S] [Algebra R S] [CommRing H]
  [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
variable {M : Type*} [CommGroup M]

/-- **Weight spaces of the Lie algebra of a base change.** For a homomorphism `D(M) → G_S` that
need not be defined over `R`, with coordinate map `πS`, the `α`-weight space of the Lie algebra of
`G_S` is the image of the `α`-weight space of the scalar extension `S ⊗[R] Lie G` of the adjoint
representation. -/
theorem adjointWeightSpace_eq_map_weightSpace (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M) (α : M) :
    letI := adjointComodule (R := R) (H := H)
    letI := Comodule.baseChange (R := R) (H := H)
      (M := Module.Dual R (Bialgebra.CotangentSpace R H)) S
    adjointWeightSpace πS α =
      (DiagonalizableGroup.weightSpace (S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))
        πS.toCoalgHom α).map (cotangentDualBaseChangeEquiv R S H).toLinearMap := by
  let _ := adjointComodule (R := R) (H := H)
  let _ := adjointComodule (R := S) (H := S ⊗[R] H)
  let _ := Comodule.baseChange (R := R) (H := H)
    (M := Module.Dual R (Bialgebra.CotangentSpace R H)) S
  -- The comparison of Lie algebras is a surjective comodule morphism.
  let e : Comodule.Hom S (S ⊗[R] H) (S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))
      (Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H))) :=
    { toLinearMap := (cotangentDualBaseChangeEquiv R S H).toLinearMap
      map_coact := map_coact_cotangentDualBaseChangeEquiv }
  rw [adjointWeightSpace_eq_weightSpace]
  exact DiagonalizableGroup.weightSpace_eq_map_of_surjective πS.toCoalgHom e
    (cotangentDualBaseChangeEquiv R S H).surjective α

/-- **Adjoint weight spaces commute with base change.** If `πS : S ⊗[R] H → S[M]` agrees with
`π : H → R[M]` on `1 ⊗ h`, then the `α`-weight space of the Lie algebra of `Spec (S ⊗[R] H)` is
the image of the base change of the `α`-weight space of the Lie algebra of `Spec H`.

No flatness of `S` over `R` is assumed. -/
theorem adjointWeightSpace_baseChange (π : H →ₐc[R] MonoidAlgebra R M)
    (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) (α : M) :
    adjointWeightSpace πS α =
      ((adjointWeightSpace π α).baseChange S).map
        (cotangentDualBaseChangeEquiv R S H).toLinearMap := by
  let _ := adjointComodule (R := R) (H := H)
  rw [adjointWeightSpace_eq_map_weightSpace, adjointWeightSpace_eq_weightSpace,
    DiagonalizableGroup.weightSpace_baseChange (Module.Dual R (Bialgebra.CotangentSpace R H))
      π.toCoalgHom πS.toCoalgHom (by simp [hπ, Algebra.ofId_apply]) α]

/-- The multiples `s ⊗ x` of the scalar extension of a vector `x` of weight `α` have weight `α`
after base change. -/
theorem cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace {π : H →ₐc[R] MonoidAlgebra R M}
    {πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M}
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) {α : M}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)} (hx : x ∈ adjointWeightSpace π α) (s : S) :
    cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x) ∈ adjointWeightSpace πS α := by
  rw [adjointWeightSpace_baseChange π πS hπ]
  exact Submodule.mem_map_of_mem (Submodule.tmul_mem_baseChange_of_mem s hx)

/-- The scalar extension of the adjoint weight space `𝔤_α` is the adjoint weight space of the
base change, through the comparison of Lie algebras. No flatness is needed, since `𝔤_α` is a
direct summand of the Lie algebra. -/
noncomputable def adjointWeightSpaceBaseChangeEquiv (π : H →ₐc[R] MonoidAlgebra R M)
    (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) (α : M) :
    S ⊗[R] adjointWeightSpace π α ≃ₗ[S] adjointWeightSpace πS α := by
  classical
  exact (isInternal_adjointWeightSpace π).summandBaseChangeEquiv
    (cotangentDualBaseChangeEquiv R S H) (adjointWeightSpace_baseChange π πS hπ α).symm

/-- The equivalence `S ⊗[R] 𝔤_α ≃ₗ[S] 𝔤_{S,α}` is the comparison of Lie algebras. -/
@[simp]
theorem coe_adjointWeightSpaceBaseChangeEquiv_tmul (π : H →ₐc[R] MonoidAlgebra R M)
    (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) (α : M)
    (s : S) (x : adjointWeightSpace π α) :
    (adjointWeightSpaceBaseChangeEquiv π πS hπ α (s ⊗ₜ x) :
        Module.Dual S (Bialgebra.CotangentSpace S (S ⊗[R] H))) =
      cotangentDualBaseChangeEquiv R S H (s ⊗ₜ (x : Module.Dual R
        (Bialgebra.CotangentSpace R H))) := by
  simp only [adjointWeightSpaceBaseChangeEquiv,
    DirectSum.IsInternal.coe_summandBaseChangeEquiv_tmul]

/-- **A free adjoint weight space keeps its rank under base change** to a nontrivial ring. In
particular the dimension of a root space does not change under extension of the base field. -/
theorem finrank_adjointWeightSpace_baseChange [Nontrivial S]
    (π : H →ₐc[R] MonoidAlgebra R M) (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) (α : M)
    [Module.Free R (adjointWeightSpace π α)] :
    Module.finrank S (adjointWeightSpace πS α) = Module.finrank R (adjointWeightSpace π α) := by
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  rw [← (adjointWeightSpaceBaseChangeEquiv π πS hπ α).finrank_eq, Module.finrank_baseChange]

section PreconnectedSpace

variable [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S]

/-- Over a base `R` with connected spectrum, an adjoint weight space vanishes after base change to
one nonzero ring exactly when it vanishes. The map `R → S` need not be injective. -/
theorem _root_.BialgHom.adjointWeightSpace_baseChange_eq_bot_iff_of_preconnectedSpace
    (π : H →ₐc[R] MonoidAlgebra R M) (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) (α : M) :
    adjointWeightSpace πS α = ⊥ ↔ adjointWeightSpace π α = ⊥ := by
  have := Module.finitePresentation_of_projective R (adjointWeightSpace π α)
  rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← (adjointWeightSpaceBaseChangeEquiv π πS hπ α).toEquiv.subsingleton_congr,
    Module.subsingleton_tensorProduct_iff_of_preconnectedSpace]

/-- **Over a base with connected spectrum, the nontrivial adjoint weights are invariant under base
change to every nonzero ring**, for instance along `ℤ → 𝔽_p`. Connectedness cannot be dropped: over
`k × k` a weight space can be supported on one of the two factors. -/
theorem _root_.BialgHom.nontrivialAdjointWeights_baseChange_of_preconnectedSpace
    (π : H →ₐc[R] MonoidAlgebra R M) (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) :
    nontrivialAdjointWeights πS = nontrivialAdjointWeights π := by
  ext α
  simp only [mem_nontrivialAdjointWeights, ne_eq,
    π.adjointWeightSpace_baseChange_eq_bot_iff_of_preconnectedSpace πS hπ α]

end PreconnectedSpace

section FaithfulSMul

variable [FaithfulSMul R S]

/-- Along an injective scalar map `R → S`, for instance a faithfully flat one, an adjoint weight
space vanishes after base change exactly when the original one does. -/
theorem adjointWeightSpace_baseChange_eq_bot_iff (π : H →ₐc[R] MonoidAlgebra R M)
    (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) (α : M) :
    adjointWeightSpace πS α = ⊥ ↔ adjointWeightSpace π α = ⊥ := by
  -- The Lie algebra is projective, hence flat, so `x ↦ 1 ⊗ x` is injective along `R → S`.
  rw [adjointWeightSpace_baseChange π πS hπ α,
    Submodule.map_eq_bot_iff (e := cotangentDualBaseChangeEquiv R S H), ← le_bot_iff,
    Submodule.baseChange_le_iff_le_comap, Submodule.restrictScalars_bot, ← LinearMap.ker,
    LinearMap.ker_eq_bot.mpr (Module.Flat.tensorProduct_mk_injective R
      (Module.Dual R (Bialgebra.CotangentSpace R H)) S), le_bot_iff]

/-- **The nontrivial adjoint weights are invariant under base change along an injective scalar
map**, in particular under every faithfully flat base change, every field extension and the map
from `ℤ` to a ring of characteristic zero. For a split maximal torus of a reductive group these
are the roots. -/
theorem nontrivialAdjointWeights_baseChange (π : H →ₐc[R] MonoidAlgebra R M)
    (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S M)
    (hπ : ∀ h, πS (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)) :
    nontrivialAdjointWeights πS = nontrivialAdjointWeights π := by
  ext α
  simp only [mem_nontrivialAdjointWeights, ne_eq,
    adjointWeightSpace_baseChange_eq_bot_iff π πS hπ α]

/-- **The nontrivial adjoint weights under base change along an injective map and relabelling of
the characters.** If `πS` is the base change of `π` with its characters relabelled along `e`, then
`e α` is a nontrivial adjoint weight of `πS` exactly when `α` is one of `π`. The relabelling is
needed for a diagonalizable subgroup whose characters over `S` are taken to be the group-like
elements of its coordinate ring, not literally the elements of `M`. -/
theorem apply_mem_nontrivialAdjointWeights_iff_of_baseChange {N : Type*} [CommGroup N]
    (π : H →ₐc[R] MonoidAlgebra R M) (πS : S ⊗[R] H →ₐc[S] MonoidAlgebra S N) (e : M ≃* N)
    (hπ : ∀ h, πS (1 ⊗ₜ h) =
      MonoidAlgebra.domCongr S S e (MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h)))
    {α : M} : e α ∈ nontrivialAdjointWeights πS ↔ α ∈ nontrivialAdjointWeights π := by
  let π' := (MonoidAlgebra.domCongrBialgEquiv S S e.symm).toBialgHom.comp πS
  -- Relabelling the characters along `e` and back is the identity.
  have he (y : MonoidAlgebra S M) :
      MonoidAlgebra.domCongrBialgEquiv S S e.symm (MonoidAlgebra.domCongr S S e y) = y := by
    -- `domCongrBialgEquiv` is by definition `domCongr` with its coalgebra compatibility.
    change MonoidAlgebra.domCongr S S e.symm (MonoidAlgebra.domCongr S S e y) = y
    rw [← MonoidAlgebra.domCongr_symm, AlgEquiv.symm_apply_apply]
  have hπ' (h : H) : π' (1 ⊗ₜ h) = MonoidAlgebra.mapAlgHom M (Algebra.ofId R S) (π h) := by
    simp only [π', BialgHom.comp_apply, BialgEquiv.coe_toBialgHom, hπ, he]
  have hspace : adjointWeightSpace π' α = adjointWeightSpace πS (e α) := by
    simpa only [MulEquiv.symm_apply_apply] using adjointWeightSpace_domCongr e.symm πS (e α)
  rw [← nontrivialAdjointWeights_baseChange π π' hπ', mem_nontrivialAdjointWeights,
    mem_nontrivialAdjointWeights, hspace]
  exact and_congr_left' (not_congr e.map_eq_one_iff)

end FaithfulSMul

end Derivation

namespace TauCeti.SplitMaximalTorus

universe u

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ}
variable (S : Type u) [CommRing S] [Algebra R S]

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The root spaces of a chosen split maximal torus commute with base change**: each weight space
of the base-changed torus on the Lie algebra of the base-changed group is the image of the base
change of the corresponding weight space. -/
theorem adjointWeightSpace_baseChange (T : SplitMaximalTorus R H r)
    (α : SplitTorus.characterGroup (ULift.{u} (Fin r))) :
    Derivation.adjointWeightSpace (T.baseChange S).coordinateMap.hom α =
      ((Derivation.adjointWeightSpace T.coordinateMap.hom α).baseChange S).map
        (Derivation.cotangentDualBaseChangeEquiv R S H).toLinearMap :=
  Derivation.adjointWeightSpace_baseChange _ _ (baseChange_coordinateMap_hom_one_tmul S T) α

/-- The multiples `s ⊗ x` of the scalar extension of a vector `x` of weight `α` have weight `α` for
the base-changed torus. -/
theorem cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace (T : SplitMaximalTorus R H r)
    {α : SplitTorus.characterGroup (ULift.{u} (Fin r))}
    {x : Module.Dual R (Bialgebra.CotangentSpace R H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom α) (s : S) :
    Derivation.cotangentDualBaseChangeEquiv R S H (s ⊗ₜ x) ∈
      Derivation.adjointWeightSpace (T.baseChange S).coordinateMap.hom α :=
  Derivation.cotangentDualBaseChangeEquiv_tmul_mem_adjointWeightSpace
    (baseChange_coordinateMap_hom_one_tmul S T) hx s

/-- **The roots of a chosen split maximal torus are invariant under base change along an injective
scalar map**, in particular under every faithfully flat base change, every field extension and the
map from `ℤ` to a ring of characteristic zero. -/
theorem nontrivialAdjointWeights_baseChange [FaithfulSMul R S]
    (T : SplitMaximalTorus R H r) :
    Derivation.nontrivialAdjointWeights (T.baseChange S).coordinateMap.hom =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
  Derivation.nontrivialAdjointWeights_baseChange _ _ (baseChange_coordinateMap_hom_one_tmul S T)

/-- **Over a base with connected spectrum, the roots of a chosen split maximal torus are invariant
under base change to every nonzero ring**, for instance along `ℤ → 𝔽_p`. -/
theorem nontrivialAdjointWeights_baseChange_of_preconnectedSpace
    [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S] (T : SplitMaximalTorus R H r) :
    Derivation.nontrivialAdjointWeights (T.baseChange S).coordinateMap.hom =
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
  BialgHom.nontrivialAdjointWeights_baseChange_of_preconnectedSpace _ _
    (baseChange_coordinateMap_hom_one_tmul S T)

/-- **The dimension of a free root space of a chosen split maximal torus is unchanged by base
change** to a nontrivial ring, in particular by every field extension. -/
theorem finrank_adjointWeightSpace_baseChange [Nontrivial S]
    (T : SplitMaximalTorus R H r) (α : SplitTorus.characterGroup (ULift.{u} (Fin r)))
    [Module.Free R (Derivation.adjointWeightSpace T.coordinateMap.hom α)] :
    Module.finrank S (Derivation.adjointWeightSpace (T.baseChange S).coordinateMap.hom α) =
      Module.finrank R (Derivation.adjointWeightSpace T.coordinateMap.hom α) :=
  Derivation.finrank_adjointWeightSpace_baseChange _ _
    (baseChange_coordinateMap_hom_one_tmul S T) α

section Reindex

variable (T : SplitMaximalTorus R H r)
  (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

/-- The weight space at `α` for the reparametrized torus is the original weight space at
`φ.symm α`. -/
@[simp↓]
theorem adjointWeightSpace_reindex (α : ULift.{u} (Fin r) →₀ ℤ) :
    Derivation.adjointWeightSpace (T.reindex φ).coordinateMap.hom (Multiplicative.ofAdd α) =
      Derivation.adjointWeightSpace T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α)) := by
  have h := Derivation.adjointWeightSpace_domCongr (AddEquiv.toMultiplicative φ)
    T.coordinateMap.hom (Multiplicative.ofAdd (φ.symm α))
  have hα : AddEquiv.toMultiplicative φ (Multiplicative.ofAdd (φ.symm α)) =
      Multiplicative.ofAdd α := by
    rw [AddEquiv.toMultiplicative_apply_apply, toAdd_ofAdd, φ.apply_symm_apply]
  rw [hα] at h
  rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom]
  exact h

/-- The nontrivial adjoint weights of the reparametrized torus are the images under `φ` of the
original ones. -/
@[simp↓]
theorem mem_nontrivialAdjointWeights_reindex_iff (α : ULift.{u} (Fin r) →₀ ℤ) :
    Multiplicative.ofAdd α ∈
        Derivation.nontrivialAdjointWeights (T.reindex φ).coordinateMap.hom ↔
      Multiplicative.ofAdd (φ.symm α) ∈
        Derivation.nontrivialAdjointWeights T.coordinateMap.hom := by
  have hα : Multiplicative.ofAdd α = 1 ↔ Multiplicative.ofAdd (φ.symm α) = 1 := by
    rw [ofAdd_eq_one, ofAdd_eq_one, EmbeddingLike.map_eq_zero_iff]
  exact Derivation.mem_nontrivialAdjointWeights.trans
    ((and_congr (not_congr hα) (not_congr (Eq.congr_left (T.adjointWeightSpace_reindex φ α)))).trans
      Derivation.mem_nontrivialAdjointWeights.symm)

end Reindex

end TauCeti.SplitMaximalTorus
