/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Map
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split

/-!
# Maximal tori at all embeddings inducing an infinite place

At an infinite place, choose a parametrized maximal
torus of the complex group at each embedding inducing the place. The
character lattice of the product has one factor per embedding. In
particular we keep both summands at a complex place, even when the
two weights are different. Both the tangent dimension and the rank of
the integral weight lattice are the rank of a single torus times the
multiplicity of the place.

See GaloisParametersForLAlgebraicRepresentations §2.2 and
AutomorphicFormsOnReductiveGroups §5.1.
-/

public section

noncomputable section

open NumberField
open scoped TensorProduct

namespace TauCeti.AdelicPoints

open TauCeti.Bialgebra

variable {K : Type} [Field K] (H : Type) [CommRing H] [HopfAlgebra K H]

/-- The geometric tangent space at the identity in the indicated embedding. -/
abbrev GeometricTangent {w : InfinitePlace K} (σ : w.EmbeddingAt) :=
  letI := σ.val.toAlgebra
  Derivation ℂ (ℂ ⊗[K] H) (CounitAlgebra ℂ (ℂ ⊗[K] H) ℂ)

variable [Algebra.FiniteType K H]

/-- A choice of maximal tori, one for each embedding inducing the place. -/
structure ArchimedeanTori (w : InfinitePlace K) where
  /-- The absolute rank. -/
  rank : ℕ
  /-- The torus in the corresponding complex group. -/
  torus : ∀ σ : w.EmbeddingAt,
    letI := σ.val.toAlgebra
    SplitMaximalTorus ℂ (CommHopfAlgCat.baseChange (K := ℂ) (_root_.CommHopfAlgCat.of K H)) rank

namespace ArchimedeanTori

instance instNonempty (w : InfinitePlace K) : Nonempty (ArchimedeanTori H w) := by
  obtain ⟨r, h⟩ := SplitMaximalTorus.exists_rank_baseChange
    (H := _root_.CommHopfAlgCat.of K H)
  exact ⟨r, fun σ ↦
    letI := σ.val.toAlgebra
    Classical.choice (h ℂ IsAlgClosed.lift)⟩

variable {H} {w : InfinitePlace K} (T : ArchimedeanTori H w)

local notation "J" => (ULift (Fin T.rank) : Type)
local notation "A" => MonoidAlgebra ℂ (Multiplicative (J →₀ ℤ))

/-- The tangent space of the torus in one summand. -/
abbrev LocalTangent := Derivation ℂ A (CounitAlgebra ℂ A ℂ)

/-- The tangent space of the product of the chosen tori. -/
abbrev Tangent := w.EmbeddingAt → T.LocalTangent

/-- Integral weights with their separate embedding labels. -/
abbrev Weight := w.EmbeddingAt → J →₀ ℤ

/-- The inclusion of each torus on tangent spaces. -/
def inclusion (σ : w.EmbeddingAt) : T.LocalTangent →ₗ[ℂ] GeometricTangent H σ :=
  letI := σ.val.toAlgebra
  (derivationCompLieHom (B := ℂ) (T.torus σ).coordinateMap.hom).toLinearMap

theorem inclusion_apply (σ : w.EmbeddingAt) (X : T.LocalTangent) :
    letI := σ.val.toAlgebra
    T.inclusion σ X =
      derivationCompLieHom (B := ℂ) (T.torus σ).coordinateMap.hom X :=
  (rfl)

/-- The comparison on the Cartan subalgebra, when it exists, is forced by
the differential into the ambient algebraic group. -/
theorem inclusion_injective (σ : w.EmbeddingAt) : Function.Injective (T.inclusion σ) :=
  letI := σ.val.toAlgebra
  derivationCompLieHom_injective_of_surjective (B := ℂ)
    (T.torus σ).coordinateMap.hom (T.torus σ).surjective

/-- A complex place contributes two independent copies of the integral character lattice. -/
theorem finrank_weight : Module.finrank ℤ T.Weight = w.mult * T.rank := by
  let : Finite w.EmbeddingAt :=
    Nat.finite_of_card_ne_zero (by rw [w.natCard_embeddingAt]; exact InfinitePlace.mult_ne_zero)
  let := Fintype.ofFinite w.EmbeddingAt
  rw [Module.finrank_pi_fintype ℤ (M := fun _ : w.EmbeddingAt ↦ (J →₀ ℤ))]
  simp [← Nat.card_eq_fintype_card, Nat.card_fin, w.natCard_embeddingAt]

/-- The dimension of the direct sum of the tangent spaces counts all embeddings above the place. -/
theorem finrank_tangent : Module.finrank ℂ T.Tangent = w.mult * T.rank := by
  let : Finite w.EmbeddingAt :=
    Nat.finite_of_card_ne_zero (by rw [w.natCard_embeddingAt]; exact InfinitePlace.mult_ne_zero)
  let := Fintype.ofFinite w.EmbeddingAt
  let e : T.LocalTangent ≃ₗ[ℂ] (J → ℂ) := SplitTorus.tangentLinearEquiv
  have : Module.Finite ℂ T.LocalTangent := Module.Finite.equiv e.symm
  rw [Module.finrank_pi_fintype ℂ (M := fun _ : w.EmbeddingAt ↦ T.LocalTangent)]
  simp [e.finrank_eq, ← Nat.card_eq_fintype_card, Nat.card_fin, w.natCard_embeddingAt]

end ArchimedeanTori

end TauCeti.AdelicPoints
