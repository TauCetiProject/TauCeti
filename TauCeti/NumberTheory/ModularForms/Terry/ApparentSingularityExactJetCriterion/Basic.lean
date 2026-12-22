/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Core
public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Analytic

/-!
# Exact jet criterion for an apparent scalar singularity

This umbrella module supplies the local analytic input for the apparent singularities in
`ModularFormsPartII`, §7.8 (accepted Roadmap PR #2434): the apparent singularities of the minimal
operator are points where all local solutions are holomorphic.  The imported submodules prove the
exact Wronskian order, the indicial polynomial, the punctured-disc solution space and the
removability criterion for an adapted analytic basis on a disc in `ℂ`.
-/
