/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Core
public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Analytic
public import TauCeti.NumberTheory.ModularForms.Terry.ApparentSingularityExactJetCriterion.Serre

/-!
# Exact jet criterion for an apparent scalar singularity

This umbrella module supplies the local analytic lemma required by the apparent-singularity
warning in `ModularFormsPartII`, §7.8 (accepted TauCeti PR #2434). Its regular-domain comparison
is also the local input anticipated by Layer 4 of
`TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md` (accepted Roadmap PR #5007,
packet `a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`). Layer 4 itself does
not assert existence on a punctured disc or trivial monodromy; those conclusions are proved
locally from the adapted analytic basis and ODE uniqueness in the imported submodules.
-/
