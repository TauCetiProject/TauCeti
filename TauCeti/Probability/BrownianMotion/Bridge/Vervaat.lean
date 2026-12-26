/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Vervaat

import TauCeti.Probability.BrownianMotion.Bridge.Minimum

/-!
# Vervaat transforms of random càdlàg paths converging to the Brownian bridge

Let `b` be a Brownian bridge, seen as a random path of the Skorokhod space `D([0,1]; ℝ)`. Almost
surely, it attains its minimum at a single time, so the first minimum time
`TauCeti.CadlagUnit.vervaatTime` and the Vervaat transform `TauCeti.CadlagUnit.vervaat` are
continuous for the J1 topology at almost every path of `b`. Hence, if random càdlàg paths converge
in law to `b`, then their first minimum times converge in law to that of `b`, and their Vervaat
transforms to that of `b`. The approximating paths need be neither continuous nor loops; for
instance, they can be step paths of random walks.

## Main results

In the namespace `TauCeti.IsBrownianBridge`:

* `ae_continuousAt_vervaat_ofContinuous`: the Vervaat transform on `D([0,1]; ℝ)` is J1 continuous
  at almost every path of a Brownian bridge.
* `ae_vervaat_ofContinuous`: this transform is almost surely `ContinuousMap.vervaat` of the bridge.
* `tendstoInDistribution_vervaatTime`, `tendstoInDistribution_vervaat`: convergence in law of the
  first minimum times and of the Vervaat transforms.

## References

* W. Vervaat, *A relation between Brownian bridge and Brownian excursion*, Ann. Probab. 7 (1979),
  143-149.
-/

public section

open Filter MeasureTheory
open scoped unitInterval

namespace TauCeti.IsBrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {b : Ω → C(I, ℝ)} {P : Measure Ω}

/-- The Vervaat transform on `D([0,1]; ℝ)` is J1 continuous at almost every path of a Brownian
bridge. -/
theorem ae_continuousAt_vervaat_ofContinuous (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, ContinuousAt CadlagUnit.vervaat (.ofContinuous (b ω)) :=
  hb.ae_existsUnique_argmin.mono fun _ h ↦
    CadlagUnit.continuousAt_vervaat_ofContinuous fun _ hs _ ht ↦ h.unique hs ht

/-- Almost surely, the Vervaat transform on `D([0,1]; ℝ)` of a Brownian bridge is its Vervaat
transform as a continuous path. -/
theorem ae_vervaat_ofContinuous (hb : IsBrownianBridge b P) :
    ∀ᵐ ω ∂P, CadlagUnit.vervaat (.ofContinuous (b ω)) = .ofContinuous (b ω).vervaat := by
  filter_upwards [hb.ae_eval_zero, hb.ae_eval_one] with ω h0 h1
  exact CadlagUnit.vervaat_ofContinuous (h0.trans h1.symm)

variable {ι : Type*} {Ω' : ι → Type*} {_ : ∀ i, MeasurableSpace (Ω' i)} {μ : ∀ i, Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (μ i)] [IsProbabilityMeasure P] {l : Filter ι}
  {X : ∀ i, Ω' i → CadlagUnit ℝ}

/-- If random càdlàg paths converge in law to a Brownian bridge for the J1 topology, then the first
times at which they reach their infimum, as a value or as a left limit, converge in law to the
minimum time of the bridge. -/
theorem tendstoInDistribution_vervaatTime (hb : IsBrownianBridge b P)
    (hX : TendstoInDistribution X l (fun ω ↦ .ofContinuous (b ω)) μ P) :
    TendstoInDistribution (fun i ω ↦ (X i ω).vervaatTime) l (fun ω ↦ (b ω).firstArgmin) μ P := by
  simpa using hX.cadlagUnit_vervaatTime <| hb.ae_existsUnique_argmin.mono fun _ h _ hs _ ht ↦
    h.unique (CadlagUnit.min_leftLim_ofContinuous_eq_iInf_iff.1 hs)
      (CadlagUnit.min_leftLim_ofContinuous_eq_iInf_iff.1 ht)

/-- If random càdlàg paths converge in law to a Brownian bridge for the J1 topology, then their
Vervaat transforms converge in law to the Vervaat transform of the bridge, a continuous path. -/
theorem tendstoInDistribution_vervaat (hb : IsBrownianBridge b P)
    (hX : TendstoInDistribution X l (fun ω ↦ .ofContinuous (b ω)) μ P) :
    TendstoInDistribution (fun i ω ↦ (X i ω).vervaat) l (fun ω ↦ .ofContinuous (b ω).vervaat)
      μ P :=
  (hX.cadlagUnit_vervaat hb.ae_continuousAt_vervaat_ofContinuous).congr (fun _ ↦ .rfl)
    hb.ae_vervaat_ofContinuous

end TauCeti.IsBrownianBridge
