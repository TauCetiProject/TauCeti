/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.AsymptoticSpectrum.Graph
public import TauCeti.Algebra.Order.AsymptoticSpectrum.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Cohomomorphism
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.StrongProduct
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sum

/-!
# The Lovász theta function is a point of the asymptotic spectrum of graphs

Finite graphs are added by disjoint union, multiplied by the strong product and compared by
`TauCeti.cohomLE`, the existence of a homomorphism between the complements. The Lovász theta
function is additive, multiplicative, monotone, and equal to `1` at the one-vertex graph, so it
is a point of the asymptotic spectrum of this relation.

## Main statements

* `TauCeti.lovaszTheta_mem_asymptoticSpectrum`: `G ↦ ϑ(G)` lies in `asymptoticSpectrum cohomLE`.

## References

* J. Zuiddam, *The asymptotic spectrum of graphs and the Shannon capacity*, Combinatorica 39
  (2019), arXiv:1807.00169, §5.1.
-/

public section

namespace TauCeti

/-- **Zuiddam.** The Lovász theta function is a point of the asymptotic spectrum of graphs: it is
additive under disjoint union, multiplicative under the strong product, monotone under
cohomomorphisms, and equal to `1` at the one-vertex graph. -/
theorem lovaszTheta_mem_asymptoticSpectrum :
    (fun G : FinGraph ↦ G.G.lovaszTheta) ∈ asymptoticSpectrum cohomLE :=
  mem_asymptoticSpectrum_iff.2 ⟨fun G H ↦ G.G.lovaszTheta_sum H.G,
    fun G H ↦ G.G.lovaszTheta_strongProd H.G,
    (SimpleGraph.lovaszTheta_bot (V := Fin 1)).trans (by simp), fun _ _ h ↦
      let ⟨f⟩ := cohomLE_iff.1 h; f.lovaszTheta_le⟩

end TauCeti
