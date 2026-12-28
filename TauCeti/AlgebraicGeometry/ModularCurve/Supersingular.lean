/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Supersingular.FrobeniusKernel
public import TauCeti.AlgebraicGeometry.ModularCurve.FullLevel
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Basic

/-!
# Level structures on a supersingular elliptic curve

Let `E` be an elliptic curve over a field such that `E[N]` is connected, with `N ≠ 0`; for instance
`N = p ^ n` and `E` is supersingular at `p`. Then `E` has exactly one level structure of each of the
types `[Γ(N)]`, `[Γ₁(N)]` and `[Γ₀(N)]`: the zero homomorphism `(ℤ/Nℤ)² →* E(K)`, the zero section,
and the divisor `N [0]`. These are values of the moduli problems on `Ell/B`, for an arbitrary
structure morphism from the spectrum of the field to `B`. The field need not be perfect.

The conclusion is special to Drinfeld level structures: for `N ≠ 1` there is no naive level
structure of level `N` on `E`, because `E[N]` has a single geometric point.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.nonempty_unique_gamma_obj`,
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.nonempty_unique_gammaOne_obj` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular.nonempty_unique_gammaZero_obj`: the
  set of level structures of level `N` on `E` has exactly one element if `E[N]` is connected.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 5.3.1.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular

open ModuliProblem

variable {B : Scheme.{u}} {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
  (s : Spec (.of K) ⟶ B) {N : ℕ} [NeZero N]

/-- **If `E[N]` is connected, `E` has exactly one `[Γ(N)]`-structure.** The corresponding Drinfeld
basis is identified in `IsSupersingular.isDrinfeldBasis_iff_eq_one`. For `N = p ^ n`, connectedness
of `E[N]` follows from that of `E[p]` (`IsSupersingular.pow`). -/
theorem nonempty_unique_gamma_obj (h : E.IsSupersingular N) :
    Nonempty (Unique ((gamma B N).obj (op ⟨Spec (.of K), s, E⟩))) :=
  ⟨((gammaEquiv _).trans (.subtypeEquivRight fun _ ↦ h.isDrinfeldBasis_iff_eq_one)).unique⟩

/-- **If `E[N]` is connected, `E` has exactly one `[Γ₁(N)]`-structure.** The corresponding point is
identified in `IsSupersingular.isOfExactOrder_iff_eq_one`. -/
theorem nonempty_unique_gammaOne_obj (h : E.IsSupersingular N) :
    Nonempty (Unique ((gammaOne B N).obj (op ⟨Spec (.of K), s, E⟩))) :=
  ⟨((gammaOneEquiv _).trans (.subtypeEquivRight fun _ ↦ h.isOfExactOrder_iff_eq_one)).unique⟩

/-- **If `E[N]` is connected, `E` has exactly one `[Γ₀(N)]`-structure.** The corresponding subgroup
is identified in `IsSupersingular.isCyclicSubgroup_iff_eq_ker_zero_pow`. -/
theorem nonempty_unique_gammaZero_obj (h : E.IsSupersingular N) :
    Nonempty (Unique ((gammaZero B N).obj (op ⟨Spec (.of K), s, E⟩))) :=
  ⟨((gammaZeroEquiv _).trans
    (.subtypeEquivRight fun _ ↦ h.isCyclicSubgroup_iff_eq_ker_zero_pow)).unique⟩

end TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsSupersingular
