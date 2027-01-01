/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Level
public import TauCeti.Geometry.Shimura.ShimuraData.PointTopology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Basic

/-!
# The analytic points of a Shimura variety at finite level

Let `(G, X)` be a pure Shimura datum and `K` a subgroup of `G(𝔸_f)`. The rational points `G(ℚ)` act
diagonally on `X × G(𝔸_f)/K`, by conjugation on `X` and by left multiplication on `G(𝔸_f)/K`. This
file defines the orbit space

`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)`

with its quotient topology, where `X` has the topology of a homogeneous space of `G(ℝ)`. The case of
interest is that of a compact open `K`, for which `G(𝔸_f)/K` is discrete. No complex structure is
constructed here.

The space is the arithmetic locally symmetric space
`TauCeti.AdelicPoints.LocallySymmetricSpace X K` of `G` with archimedean factor `X`, and its API is
that of such spaces. In particular:

* `TauCeti.AdelicPoints.LocallySymmetricSpace.mk K x a` is the class `[x, a]_K` of `(x, a)`. Two
  classes `[x, a]_K` and `[y, b]_K` agree exactly when `y = q x` and `b = q a k` for some `q ∈ G(ℚ)`
  and `k ∈ K` (`TauCeti.AdelicPoints.LocallySymmetricSpace.mk_eq_mk_iff`).
* `TauCeti.AdelicPoints.LocallySymmetricSpace.levelMap` is the change-of-level map
  `Sh_{K'}(G, X) → Sh_K(G, X)`, `[x, a]_{K'} ↦ [x, a]_K`, for `K' ≤ K`. It is proper when `K'` has
  finite index in `K` (`TauCeti.AdelicPoints.LocallySymmetricSpace.isProperMap_levelMap`). When `K'`
  is normal in `K`, its fibres are the orbits of an action of `K / K'`
  (`TauCeti.AdelicPoints.LocallySymmetricSpace.levelAction`).
* `TauCeti.AdelicPoints.LocallySymmetricSpace.rightTranslation` is right translation
  `Sh_K(G, X) → Sh_{K'}(G, X)`, `[x, a]_K ↦ [x, a g]_{K'}`, for `g⁻¹ K g ≤ K'`, and
  `TauCeti.AdelicPoints.LocallySymmetricSpace.translate` is the homeomorphism that it gives for
  `K' = g⁻¹ K g`.
* `TauCeti.AdelicPoints.LocallySymmetricSpace.toClassSet` is the projection
  `Sh_K(G, X) → G(ℚ)\G(𝔸_f)/K`, `[x, a]_K ↦ G(ℚ) a K`. Its fibre over the double coset of `a` is
  `Γ_a\X`, for the arithmetic group `Γ_a = G(ℚ) ∩ a K a⁻¹`, and for open `K` the space `Sh_K(G, X)`
  is the disjoint union of these fibres
  (`TauCeti.AdelicPoints.LocallySymmetricSpace.sigmaFiberHomeomorph`).

## Main definitions

* `TauCeti.Shimura.AnalyticPoints D K`: the space `Sh_K(G, X)`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–59.
-/

public section

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

/-- **The analytic points of a Shimura variety at level `K`**: the orbit space
`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)` of the diagonal action of the rational points, with the quotient
topology. -/
abbrev AnalyticPoints (D : PureDatum) (K : Subgroup D.FiniteAdelicPoints) : Type :=
  AdelicPoints.LocallySymmetricSpace D.Point K

end

end TauCeti.Shimura
