/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.RepresentationTheory.Smooth.Admissible

import TauCeti.RepresentationTheory.Coinduced.Admissible

/-!
# Admissibility of algebraic modular forms

Let `X` be a hermitian space with an adelic frame for which the quotient of the finite adelic
unitary group by the rational points of `X` is compact. The algebraic modular forms on `X` are the
smooth vectors of a representation coinduced from the rational points, so for noetherian
coefficients the right-translation representation on them is admissible: it is smooth, and its
invariants under every compact open subgroup are finitely generated.

The main application is to definite spaces, those of signs `(1, …, 1)`. There the compactness
hypothesis is the instance `TauCeti.FramedHermitianSpace.compactSpace_quotient_finiteRationalPoints`
of `TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient`.

## Main results

* `TauCeti.FramedHermitianSpace.isAdmissible_algebraicModularForms`: when the finite adelic
  quotient is compact, the representation on algebraic modular forms with noetherian coefficients
  is admissible.

## References

* B. H. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999), §§4–6.
* The statement generalizes the finite-level argument in
  `src/Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean` of the community Riemann Hypothesis
  repository at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E ι k V : Type*} [Field E] [NumberField E] [IsCMField E]
    [Fintype ι] [DecidableEq ι] [CommRing k] [AddCommGroup V] [Module k V]

/-- If the quotient of the finite adelic unitary group by the rational points of `X` is compact,
then the right-translation representation on the algebraic modular forms on `X`, with noetherian
coefficients, is admissible. This applies in particular to definite `X`. -/
instance isAdmissible_algebraicModularForms {s : ι → ℤˣ} (X : FramedHermitianSpace E s)
    [CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ X.finiteRationalPoints)] [IsNoetherian k V]
    (R : Representation k (infiniteAdelicUnitaryGroup E s) V) :
    IsAdmissible (V := (X.algebraicModularForms R).toSubmodule)
      (X.algebraicModularForms R).toRepresentation := by
  have : CompactSpace (finiteAdelicUnitaryGroup E ι ⧸ X.finiteRationalEmbedding.range) := by
    rw [← finiteRationalPoints_def]
    infer_instance
  rw [algebraicModularForms_def]
  infer_instance

end TauCeti.FramedHermitianSpace
