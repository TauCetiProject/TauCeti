/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Reduction
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Smooth.Regular
import TauCeti.RingTheory.Spectrum.Prime.Homeomorph
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Connected affine groups are irreducible

Let `H` be a finite-type commutative Hopf algebra over a perfect field `k`. If the prime spectrum
of `H` is connected, it is irreducible.

Over a perfect field the reduced quotient `H ⧸ nilradical H` is again a Hopf algebra
(`TauCeti.HopfIdeal.reduction`): its tensor square is reduced. It is geometrically reduced, hence
smooth over `k` (`TauCeti.smoothCommHopfAlgProperty_of_geometricallyReduced`), so it is a regular
ring and the local rings of its spectrum are regular local rings, in particular domains. A
connected Noetherian scheme whose local rings are domains is irreducible
(`TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk`). Finally, the
quotient map by the nilradical induces a homeomorphism of prime spectra, which carries both
connectedness and irreducibility across.

Perfectness of `k` is used twice: to make the nilradical a Hopf ideal and to make the reduced
quotient geometrically reduced. It holds in particular over an algebraically closed field.

Over an arbitrary field, geometric connectedness suffices: a geometrically connected
finite-type commutative Hopf algebra has irreducible prime spectrum, with no perfectness
hypothesis. Since geometric connectedness survives extension of the base field, the spectrum
stays irreducible after every field extension: a geometrically connected affine group of finite
type is geometrically irreducible.

## Main declarations

* `CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace`: a finite-type commutative
  Hopf algebra over a perfect field with connected prime spectrum has irreducible prime spectrum.
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.irreducibleSpace`: a geometrically connected
  finite-type commutative Hopf algebra over any field has irreducible prime spectrum.
* `CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace`: a reduced finite-type commutative Hopf
  algebra over any field with connected prime spectrum is a domain. In particular this holds for a
  smooth one (`CommHopfAlgCat.isDomain_of_smooth_of_connectedSpace`).
* `TauCeti.geometricallyConnectedCommHopfAlgProperty.irreducibleSpace_tensorProduct`: it keeps
  irreducible prime spectrum after every extension of the base field.
* `TauCeti.HopfAlgebra.isDomain_tensorProduct_of_smooth_of_connectedSpace`: the coordinate algebra
  of a smooth connected affine group is a domain after every extension of the base field.

## References

* M. Brion, *Some structure theorems for algebraic groups*, Proc. Sympos. Pure Math. 94 (2017),
  Theorem 2.4.1(3) and Proposition 2.1.12.
-/

public section

open scoped TensorProduct

universe u v w

namespace CommHopfAlgCat

open TauCeti

/-- A finite-type commutative Hopf algebra over a perfect field whose prime spectrum is connected
has irreducible prime spectrum: a connected affine group of finite type over a perfect field is
irreducible. -/
theorem irreducibleSpace_primeSpectrum_of_connectedSpace (k : Type u) [Field k] [PerfectField k]
    (H : CommHopfAlgCat.{v} k) [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] : IrreducibleSpace (PrimeSpectrum H) := by
  let I := HopfIdeal.reduction k H
  have hI : I.toIdeal = nilradical H := HopfIdeal.reduction_toIdeal k H
  let e := (PrimeSpectrum.isHomeomorph_comap_of_surjective_of_ker_le_nilradical
    Ideal.Quotient.mk_surjective (Ideal.mk_ker.trans_le hI.le)).homeomorph
  -- The points of the scheme `Spec` are by definition those of `PrimeSpectrum`.
  have : ConnectedSpace (AlgebraicGeometry.Spec (.of (H ⧸ I.toIdeal))) :=
    e.connectedSpace_iff.mpr ‹_›
  have hsmooth : smoothCommHopfAlgProperty k (_root_.CommHopfAlgCat.quotient H I) :=
    smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _
  have : Algebra.Smooth k (H ⧸ I.toIdeal) := (smoothCommHopfAlgProperty_iff _).mp hsmooth
  have : IsRegularRing (H ⧸ I.toIdeal) := IsRegularRing.of_smooth (R := k)
  have : IrreducibleSpace (AlgebraicGeometry.Spec (.of (H ⧸ I.toIdeal))) :=
    AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk _ fun _ ↦ inferInstance
  exact e.irreducibleSpace_iff.mp this

end CommHopfAlgCat

namespace TauCeti

/-- A geometrically connected finite-type commutative Hopf algebra over any field has irreducible
prime spectrum. -/
theorem geometricallyConnectedCommHopfAlgProperty.irreducibleSpace (k : Type u) [Field k]
    (H : CommHopfAlgCat.{v} k) [Algebra.FiniteType k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k H) : IrreducibleSpace (PrimeSpectrum H) := by
  -- Apply the perfect-field theorem to `AlgebraicClosure k ⊗[k] H`, whose spectrum is connected by
  -- geometric connectedness, then descend: the map `H → H ⊗[k] AlgebraicClosure k` is faithfully
  -- flat, so it induces a continuous surjection of spectra, and irreducibility passes to images.
  let K := AlgebraicClosure k
  let e := PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.comm k H K).toRingEquiv
  have : ConnectedSpace (PrimeSpectrum (K ⊗[k] H)) :=
    e.connectedSpace_iff.mp ((geometricallyConnectedCommHopfAlgProperty_iff k H).mp hH K)
  have : IrreducibleSpace (PrimeSpectrum (K ⊗[k] H)) :=
    _root_.CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace K
      (CommHopfAlgCat.baseChange (K := K) H)
  have : IrreducibleSpace (PrimeSpectrum (H ⊗[k] K)) := e.irreducibleSpace_iff.mpr this
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat.irreducibleSpace
    (PrimeSpectrum.continuous_comap (algebraMap H (H ⊗[k] K)))

/-- **A geometrically connected affine group of finite type is geometrically irreducible**: for
a geometrically connected finite-type commutative Hopf algebra `H` over any field `k`, the prime
spectrum of `H ⊗[k] K` is irreducible for every field extension `K / k`, in any universe. -/
theorem geometricallyConnectedCommHopfAlgProperty.irreducibleSpace_tensorProduct (k : Type u)
    (K : Type w) [Field k] [Field K] [Algebra k K] (H : CommHopfAlgCat.{v} k)
    [Algebra.FiniteType k H] (hH : geometricallyConnectedCommHopfAlgProperty k H) :
    IrreducibleSpace (PrimeSpectrum ((H : Type v) ⊗[k] K)) := by
  -- `K ⊗[k] H` is a geometrically connected finite-type Hopf algebra over `K`.
  have : IrreducibleSpace (PrimeSpectrum (K ⊗[k] (H : Type v))) :=
    (hH.baseChange k K H).irreducibleSpace K (CommHopfAlgCat.baseChange (K := K) H)
  exact (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k H K).toRingEquiv).irreducibleSpace_iff.mpr this

/-- **A smooth connected affine group is geometrically integral**: its coordinate algebra is a
domain after every extension of the base field, in any universe. -/
theorem HopfAlgebra.isDomain_tensorProduct_of_smooth_of_connectedSpace (k : Type u) (K : Type w)
    (H : Type v) [Field k] [Field K] [Algebra k K] [CommRing H] [_root_.HopfAlgebra k H]
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] : IsDomain (K ⊗[k] H) := by
  have : IrreducibleSpace (PrimeSpectrum (K ⊗[k] H)) :=
    ((geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k
      (CommHopfAlgCat.of k H)).baseChange k K _).irreducibleSpace K
        (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.of k H))
  have := isReduced_of_smooth K (K ⊗[k] H)
  exact PrimeSpectrum.isDomain_of_isReduced_of_irreducibleSpace _

end TauCeti

/-- **A reduced connected affine group of finite type over a field is integral**: its coordinate
algebra is a domain. The field need not be perfect, since a connected affine group is geometrically
connected. -/
theorem CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace (k : Type u) [Field k]
    (H : CommHopfAlgCat.{v} k) [Algebra.FiniteType k H] [IsReduced H]
    [ConnectedSpace (PrimeSpectrum H)] : IsDomain H :=
  have := TauCeti.geometricallyConnectedCommHopfAlgProperty.irreducibleSpace k H
    (.of_connectedSpace k H)
  PrimeSpectrum.isDomain_of_isReduced_of_irreducibleSpace H

/-- **A smooth connected affine group over a field is integral**: its coordinate algebra is a
domain. -/
theorem CommHopfAlgCat.isDomain_of_smooth_of_connectedSpace (k : Type u) [Field k]
    (H : CommHopfAlgCat.{v} k) [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] :
    IsDomain H :=
  have : IsReduced H := TauCeti.isReduced_of_smooth k H
  isDomain_of_isReduced_of_connectedSpace k H
