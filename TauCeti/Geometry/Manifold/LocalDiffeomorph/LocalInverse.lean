/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Local inverses of local diffeomorphisms

The chosen local inverse is smooth on its source and is a local diffeomorphism there.
-/

public section

open scoped Manifold ContDiff

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EE : Type*} [NormedAddCommGroup EE] [NormedSpace 𝕜 EE] {HE : Type*} [TopologicalSpace HE]
  {IE : ModelWithCorners 𝕜 EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB}
  {E X : Type*} [TopologicalSpace E] [ChartedSpace HE E] [TopologicalSpace X] [ChartedSpace HB X]
  {n : ℕ∞ω}

/-- If a map is a `C^n` local diffeomorphism, each of its chosen local inverses is `C^n` on
its source. -/
theorem contMDiffOn_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : IsLocalDiffeomorph IE IB n p) (e : E) :
    ContMDiffOn IB IE n (hp.localInverseAt e) (hp.localInverseAt e).source :=
  (hpd.comp_contMDiffOn_iff (hp.localInverseAt e).continuousOn).1 <|
    contMDiffOn_id.congr fun _ hx ↦ hp.apply_localInverseAt_of_mem hx

/-- Each chosen local inverse of a `C^n` local diffeomorphism is a local diffeomorphism at
every point of its source. -/
theorem isLocalDiffeomorphAt_localInverseAt {p : E → X}
    (hp : IsLocalHomeomorph p) (hpd : IsLocalDiffeomorph IE IB n p) (e : E) {x : X}
    (hx : x ∈ (hp.localInverseAt e).source) :
    IsLocalDiffeomorphAt IB IE n (hp.localInverseAt e) x :=
  (hp.localInverseAt e).isLocalDiffeomorphAt_of_contMDiffOn
    (hp.contMDiffOn_localInverseAt hpd e)
    (by simpa only [hp.localInverseAt_symm] using hpd.contMDiff.contMDiffOn) hx

end IsLocalHomeomorph
