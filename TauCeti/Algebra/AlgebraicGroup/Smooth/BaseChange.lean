/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CommHopfAlgCat
import Mathlib.RingTheory.Etale.Descent

/-!
# Smoothness of affine groups and closed subgroups under base change

Smoothness of a bundled finite-type coordinate Hopf algebra after base change gives smoothness of
its underlying tensor-product algebra (`FiniteTypeCommHopfAlgCat.smooth_baseChange_obj`), matching
the hypothesis of faithfully flat smoothness descent.

Likewise, a closed subgroup cut out by a Hopf ideal `J` is smooth exactly when the closed subgroup
cut out by its base change `J_K` along a faithfully flat extension `k → K` is smooth. The
coordinate quotient of `J_K` is identified with the base change of the coordinate quotient of `J`
by `CommHopfAlgCat.quotientBaseChangeIso`. Smoothness is preserved by base change, and descends
along the faithfully flat extension by Mathlib's
`Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`.

## Main declarations

* `TauCeti.CommHopfAlgCat.smooth_baseChange_iff`: smoothness of an affine group is equivalent to
  smoothness of its faithfully flat base change.
* `TauCeti.CommHopfAlgCat.smooth_quotient_baseChangeHopfIdeal`: the base change of a smooth closed
  subgroup is smooth.
* `TauCeti.smoothCommHopfAlgProperty_quotient_baseChange_iff`: smoothness of a closed subgroup is
  equivalent to smoothness of its faithfully flat base change.
* `TauCeti.FiniteTypeCommHopfAlgCat.smooth_baseChange_obj`: smoothness of `baseChange H` gives
  smoothness of `K ⊗[k] H.obj`.
* `TauCeti.FiniteTypeCommHopfAlgCat.smooth_baseChange_of_obj`: conversely, smoothness of
  `K ⊗[k] H.obj` gives smoothness of `baseChange H`.
* `TauCeti.FiniteTypeCommHopfAlgCat.smooth_baseChange_iff`: smoothness of a finite-type affine
  group scheme is equivalent to smoothness of its faithfully flat base change.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.g.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

section Quotient

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]
variable {H : _root_.CommHopfAlgCat.{v} k}

/-- Smoothness of an affine group is preserved and reflected by faithfully flat extension of the
base ring. The version for bundled finite-type coordinate rings is
`FiniteTypeCommHopfAlgCat.smooth_baseChange_iff`. -/
theorem CommHopfAlgCat.smooth_baseChange_iff [Module.FaithfullyFlat k K] :
    Algebra.Smooth K (CommHopfAlgCat.baseChange (K := K) H) ↔ Algebra.Smooth k H :=
  ⟨fun h ↦ have : Algebra.Smooth K (K ⊗[k] H) := h
    Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K, fun _ ↦ inferInstance⟩

/-- The base change of a smooth closed subgroup is smooth. -/
instance CommHopfAlgCat.smooth_quotient_baseChangeHopfIdeal (J : HopfIdeal k H)
    [Algebra.Smooth k (CommHopfAlgCat.quotient H J)] :
    Algebra.Smooth K (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J)) :=
  Algebra.Smooth.of_equiv
    (_root_.CommHopfAlgCat.ofIso (CommHopfAlgCat.quotientBaseChangeIso (K := K) J)).toAlgEquiv.symm

/-- Along a faithfully flat extension `k → K`, the closed subgroup cut out by a Hopf ideal `J` is
smooth exactly when the closed subgroup cut out by its base change `J_K` is smooth. -/
theorem smoothCommHopfAlgProperty_quotient_baseChange_iff [Module.FaithfullyFlat k K]
    (J : HopfIdeal k H) :
    smoothCommHopfAlgProperty K
        (CommHopfAlgCat.quotient (CommHopfAlgCat.baseChange (K := K) H)
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J)) ↔
      smoothCommHopfAlgProperty k (CommHopfAlgCat.quotient H J) := by
  let qIso := CommHopfAlgCat.quotientBaseChangeIso (K := K) J
  constructor
  · intro hJ
    have hsmooth := (smoothCommHopfAlgProperty K).prop_of_iso qIso hJ
    let _ : Algebra.Smooth K
        (CommHopfAlgCat.baseChange (K := K) (CommHopfAlgCat.quotient H J)) :=
      (smoothCommHopfAlgProperty_iff _).mp hsmooth
    rw [smoothCommHopfAlgProperty_iff]
    exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K
  · intro hJ
    let _ : Algebra.Smooth k (CommHopfAlgCat.quotient H J) :=
      (smoothCommHopfAlgProperty_iff _).mp hJ
    exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance

end Quotient

namespace FiniteTypeCommHopfAlgCat

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

/-- Smoothness of the bundled finite-type base change `K ⊗[k] H` gives smoothness of the underlying
tensor-product `K`-algebra `K ⊗[k] H.obj`. -/
theorem smooth_baseChange_obj {H : FiniteTypeCommHopfAlgCat.{u, v} k}
    (hH : Algebra.Smooth K (baseChange (K := K) H)) :
    Algebra.Smooth K (K ⊗[k] H.obj) := by
  let _ : Algebra.Smooth K (CommHopfAlgCat.baseChange (K := K) H.obj) := hH
  exact Algebra.Smooth.of_equiv (CommHopfAlgCat.baseChangeAlgEquiv (K := K) H.obj)

/-- Smoothness of the underlying tensor-product `K`-algebra `K ⊗[k] H.obj` gives smoothness of the
bundled finite-type base change `K ⊗[k] H`. -/
theorem smooth_baseChange_of_obj {H : FiniteTypeCommHopfAlgCat.{u, v} k}
    (hH : Algebra.Smooth K (K ⊗[k] H.obj)) :
    Algebra.Smooth K (baseChange (K := K) H) := by
  let _ : Algebra.Smooth K (K ⊗[k] H.obj) := hH
  exact Algebra.Smooth.of_equiv (CommHopfAlgCat.baseChangeAlgEquiv (K := K) H.obj).symm

/-- Smoothness of a finite-type affine group scheme is preserved and reflected by faithfully flat
extension of the base ring, in particular by every extension of a base field. -/
theorem smooth_baseChange_iff [Module.FaithfullyFlat k K] {H : FiniteTypeCommHopfAlgCat.{u, v} k} :
    Algebra.Smooth K (baseChange (K := K) H) ↔ Algebra.Smooth k H := by
  refine ⟨fun hH ↦ ?_, fun _ ↦ smooth_baseChange_of_obj (Algebra.Smooth.baseChange k H.obj K)⟩
  let _ : Algebra.Smooth K (K ⊗[k] H.obj) := smooth_baseChange_obj hH
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat (R := k) (S := H.obj) K

end FiniteTypeCommHopfAlgCat

end TauCeti
