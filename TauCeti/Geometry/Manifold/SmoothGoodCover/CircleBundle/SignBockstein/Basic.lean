/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.CircleBundle.SignBockstein.RP2

/-!
# Integral Chern class and marked monodromy of actual sign character lines

For an actual marked quotient double cover, the native sign line has integral first Chern
class equal to the Bockstein of the same cover independent singular deck class. The class
pairs with each original loop as its actual lifted ordered deck product. The actual
antipodal sphere cover and disconnected trivial double cover provide the sheet switch
and zero controls. The modules below this entry point retain the coefficient, orientation
and opposite action identifications on the same base and cover.

## References

* L. I. Nicolaescu, Lectures on the Geometry of Manifolds, 2026-02-21, section 8.2,
  Remark 8.2.2, printed pages 350–351.
* J. P. May, A Concise Course in Algebraic Topology, Chapter 22, section 5, printed page 185.
* A. Hatcher, Algebraic Topology, section 1.3, Proposition 1.40, printed page 72.
-/
