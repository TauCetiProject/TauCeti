/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.CohenMacaulay
import TauCeti.LinearAlgebra.SymmetricAlgebra.KrullDimension
import TauCeti.LinearAlgebra.SymmetricAlgebra.Regular
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Macaulay's theorem for symmetric algebras

Let `M` be a finite-dimensional vector space over a field `k`. The symmetric algebra `Sym M` is a
polynomial ring in `finrank k M` variables, so it is a regular ring and its localization at the
irrelevant ideal `S₊` is a regular local ring of dimension `finrank k M`, hence Cohen–Macaulay.

Specializing Macaulay's theorem (`TauCeti.GradedAlgebra`) to `Sym M`, any family of at most
`finrank k M` positive-degree homogeneous elements over which `Sym M` is module-finite is
algebraically independent, forms a regular sequence, and makes `Sym M` a free module (with a
homogeneous basis) over the polynomial subalgebra they generate.

## Main results

* `TauCeti.SymmetricAlgebra.isCohenMacaulay_localization_irrelevant`: `Sym M` localized at its
  irrelevant ideal is Cohen–Macaulay.
* `TauCeti.SymmetricAlgebra.free_localization_of_moduleFinite`: `Sym M` localized at `P₊` is free
  over `k[X_σ]_{P₊}` whenever `Sym M` is finite over `k[X_σ]` via at most `finrank k M`
  positive-degree homogeneous elements.
* `TauCeti.SymmetricAlgebra.exists_homogeneous_basis_of_moduleFinite`,
  `TauCeti.SymmetricAlgebra.free_of_moduleFinite`,
  `TauCeti.SymmetricAlgebra.exists_homogeneous_basis_adjoin_of_moduleFinite`,
  `TauCeti.SymmetricAlgebra.free_adjoin_of_moduleFinite`: `Sym M` is free with a finite homogeneous
  basis over `k[X_σ]` and over `Algebra.adjoin k (Set.range θ)`.
* `TauCeti.SymmetricAlgebra.algebraicIndependent_of_moduleFinite`,
  `TauCeti.SymmetricAlgebra.isRegular_map_of_moduleFinite`,
  `TauCeti.SymmetricAlgebra.isRegular_ofFn_of_moduleFinite`: such homogeneous parameters are
  algebraically independent and form a regular sequence in `Sym M`.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge Univ. Press (1916).
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Univ. Press (1993), § 2.1.
* L. Smith, *Polynomial Invariants of Finite Groups*, A K Peters (1995), § 6.2.
-/

public section

open RingTheory.Sequence TauCeti.GradedAlgebra

namespace TauCeti.SymmetricAlgebra

variable {k M σ : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]

omit [FiniteDimensional k M] in
private theorem nontrivial_symmetricAlgebra : Nontrivial (_root_.SymmetricAlgebra k M) :=
  (_root_.SymmetricAlgebra.algebraMap_leftInverse M).injective.nontrivial

omit [FiniteDimensional k M] in
private theorem grading_zero_le_bot :
    ∀ x ∈ homogeneousSubmodule k M 0, x ∈ (⊥ : Subalgebra k (_root_.SymmetricAlgebra k M)) := by
  intro x hx
  exact Algebra.mem_bot.2
    ⟨homogeneousSubmoduleZeroEquiv k M ⟨x, hx⟩,
      algebraMap_homogeneousSubmoduleZeroEquiv_apply k M _⟩

private theorem card_le_ringKrullDim_irrelevant (hcard : Nat.card σ ≤ Module.finrank k M) :
    (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime
        (HomogeneousIdeal.irrelevant (homogeneousSubmodule k M)).toIdeal) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule k M)).toIdeal,
    Ideal.height_symmetricAlgebra_eq_finrank_of_isMaximal]
  exact_mod_cast hcard

/-- The localization of the symmetric algebra of a finite-dimensional vector space at its
irrelevant ideal is Cohen–Macaulay. -/
theorem isCohenMacaulay_localization_irrelevant :
    Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant (homogeneousSubmodule k M)).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant (homogeneousSubmodule k M)).toIdeal) :=
  TauCeti.IsRegularLocalRing.isCohenMacaulay

section Macaulay

variable [Finite σ] {d : σ → ℕ} (hd : ∀ i, 0 < d i) {θ : σ → _root_.SymmetricAlgebra k M}
  (hθ : ∀ i, θ i ∈ homogeneousSubmodule k M (d i))
  (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
  (hcard : Nat.card σ ≤ Module.finrank k M)

include hd hθ hfin hcard

/-- **Macaulay's theorem for `Sym M` (local freeness at `P₊`).** If `Sym M` is finite over
`k[X_σ]` via at most `finrank k M` positive-degree homogeneous elements, then its localization at
`P₊` is a free `k[X_σ]_{P₊}`-module. -/
theorem free_localization_of_moduleFinite :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (Localization.AtPrime (MvPolynomial.idealOfVars σ k))
      (LocalizedModule (MvPolynomial.idealOfVars σ k).primeCompl
        (_root_.SymmetricAlgebra k M)) :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  free_localization_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant (card_le_ringKrullDim_irrelevant hcard)

/-- **Macaulay's theorem for `Sym M` (homogeneous basis over `k[X_σ]`).** Under the hypotheses of
`free_localization_of_moduleFinite`, `Sym M` admits a finite `k[X_σ]`-basis of homogeneous
elements. -/
theorem exists_homogeneous_basis_of_moduleFinite :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) (_root_.SymmetricAlgebra k M)),
      ∀ i, ∃ e, b i ∈ homogeneousSubmodule k M e :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  exists_homogeneous_basis_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant (card_le_ringKrullDim_irrelevant hcard)

/-- **Macaulay's theorem for `Sym M` (freeness over `k[X_σ]`).** Under the hypotheses of
`free_localization_of_moduleFinite`, `Sym M` is a free `k[X_σ]`-module. -/
theorem free_of_moduleFinite :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (MvPolynomial σ k) (_root_.SymmetricAlgebra k M) :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  free_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant (card_le_ringKrullDim_irrelevant hcard)

/-- **Macaulay's theorem for `Sym M` (algebraic independence).** Any family of at most
`finrank k M` positive-degree homogeneous elements making `Sym M` module-finite is algebraically
independent over `k`. -/
theorem algebraicIndependent_of_moduleFinite :
    AlgebraicIndependent k θ :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  algebraicIndependent_of_moduleFinite_of_isCohenMacaulay (homogeneousSubmodule k M)
    grading_zero_le_bot hd hθ hfin isCohenMacaulay_localization_irrelevant
    (card_le_ringKrullDim_irrelevant hcard)

/-- **Macaulay's theorem for `Sym M` (homogeneous basis over `k[θ]`).** Under the hypotheses of
`free_localization_of_moduleFinite`, `Sym M` admits a finite homogeneous basis over
`Algebra.adjoin k (Set.range θ)`. -/
theorem exists_homogeneous_basis_adjoin_of_moduleFinite :
    ∃ (n : ℕ)
      (b : Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) (_root_.SymmetricAlgebra k M)),
      ∀ i, ∃ e, b i ∈ homogeneousSubmodule k M e :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  exists_homogeneous_basis_adjoin_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant (card_le_ringKrullDim_irrelevant hcard)

/-- **Macaulay's theorem for `Sym M` (freeness over `k[θ]`).** Under the hypotheses of
`free_localization_of_moduleFinite`, `Sym M` is free over `Algebra.adjoin k (Set.range θ)`. -/
theorem free_adjoin_of_moduleFinite :
    Module.Free (Algebra.adjoin k (Set.range θ)) (_root_.SymmetricAlgebra k M) :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  free_adjoin_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant (card_le_ringKrullDim_irrelevant hcard)

/-- **Macaulay's theorem for `Sym M` (regular sequence).** Any duplicate-free list from a family
of at most `finrank k M` positive-degree homogeneous parameters making `Sym M` module-finite is a
regular sequence in `Sym M`. -/
theorem isRegular_map_of_moduleFinite {l : List σ} (hl : l.Nodup) :
    IsRegular (_root_.SymmetricAlgebra k M) (l.map θ) :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  isRegular_map_of_moduleFinite_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant (card_le_ringKrullDim_irrelevant hcard) hl

end Macaulay

/-- A `Fin n`-indexed family of at most `finrank k M` positive-degree homogeneous parameters making
`Sym M` module-finite forms a regular sequence `List.ofFn θ` in `Sym M`. -/
theorem isRegular_ofFn_of_moduleFinite {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 0 < d i)
    {θ : Fin n → _root_.SymmetricAlgebra k M}
    (hθ : ∀ i, θ i ∈ homogeneousSubmodule k M (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite) (hn : n ≤ Module.finrank k M) :
    IsRegular (_root_.SymmetricAlgebra k M) (List.ofFn θ) :=
  have := nontrivial_symmetricAlgebra (k := k) (M := M)
  isRegular_ofFn_of_moduleFinite_of_isCohenMacaulay (homogeneousSubmodule k M) grading_zero_le_bot
    hd hθ hfin isCohenMacaulay_localization_irrelevant
    (by simpa using card_le_ringKrullDim_irrelevant (σ := Fin n) (by simpa using hn))

end TauCeti.SymmetricAlgebra
