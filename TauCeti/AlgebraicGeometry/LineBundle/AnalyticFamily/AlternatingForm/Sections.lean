/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.AlternatingForm
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.AnalyticFamily.Sections

/-!
# Computing the alternating form of a line bundle on sections

Let `e : V → A(ℂ)` be a uniformisation of the complex points of a group scheme `A`, with kernel `L`,
and let `M` be a line bundle on `A`. The form of `M` on `L`
(`TauCeti.SchemePointTopology.IsUniformization.lineBundleForm`) is defined by the factor of
automorphy of a holomorphic trivialization of the pull-back of `M` to `V`. This file computes it
from a family of sections of `M` instead: if the sections `q i`, without common zero, have the
values `w i z` in the fibres of `M` at the points `e z`, up to one factor for each `z`, and if
`w i (z + l) = K l z * w i z` for a holomorphic factor of automorphy `K`, then the form of `M` is
the alternating form of `K`.

## Main results

* `TauCeti.SchemePointTopology.IsUniformization.lineBundleForm_eq_alternatingForm_of_family`: the
  form of a line bundle computed on a family of sections.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 4.1.
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing Multiplicative
open TauCeti.AutomorphicBundles

namespace TauCeti.SchemePointTopology.IsUniformization

variable {k : Type} [CommRing k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}

/-- **The form of a line bundle computed on a family of sections.** Let `q i` be sections of `M`
over opens `U i`, not all vanishing at any point `e z`, and let `w i` be functions on `V`,
holomorphic at the `z` with `e z ∈ U i`, such that at every `z` the values of the sections `q i` in
a holomorphic trivialization `T` are one multiple of the numbers `w i z`. If
`w i (z + l) = K l z * w i z` for a holomorphic factor of automorphy `K`, then the form of `M` is
the alternating form of `K`. -/
theorem lineBundleForm_eq_alternatingForm_of_family (h : IsUniformization e)
    (hL : e.ker = L.toAddSubgroup) {M : A.left.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible A.left M]
    (T : AnalyticTrivialization M fun z ↦ (e z).toMul) {ι : Type*} {U : ι → A.left.Opens}
    (q : ∀ i, Γ(M, U i)) {w : ι → V → ℂ}
    (hw : ∀ i z, (e z).toMul.val (closedPoint ℂ) ∈ U i → AnalyticAt ℂ (w i) z)
    (hq : ∀ z, ∃ i, (e z).toMul.val (closedPoint ℂ) ∈ M.nonvanishingLocus (q i))
    (hc : ∀ z, ∃ c : ℂ, ∀ i, (e z).toMul.val (closedPoint ℂ) ∈ U i →
      T.value (q i) z = c * w i z)
    {K : AutomorphyFactor (Multiplicative L) V ℂˣ} (hK : ∀ g, Differentiable ℂ fun z ↦ (K g z : ℂ))
    (hwK : ∀ (l : L) i z, (e z).toMul.val (closedPoint ℂ) ∈ U i →
      w i (z + l) = K (ofAdd l) z * w i z) :
    h.lineBundleForm hL M = K.alternatingForm fun g ↦ (hK g).continuous := by
  have hφ := h.isAnalyticFamilyAt_toMul
  obtain ⟨J, hJ, hT⟩ := T.exists_automorphyFactor hφ (fun _ hl ↦ toMul_add_of_mem hL hl)
  have hq₀ (z : V) : ∃ i, T.value (q i) z ≠ 0 :=
    (hq z).imp fun i ↦ T.value_ne_zero_of_mem_nonvanishingLocus (q i)
  obtain ⟨u, hu, hTu⟩ := T.exists_differentiable_value_eq_mul_of_family hφ q hw hq₀ hc
  -- The factor of `T` is the change of frame of `K` by `u`.
  have hJu : J = K.changeFrame u :=
    T.eq_changeFrame_of_family q hq₀ hTu (fun l i z ↦ hT l (q i) z) hwK
  rw [h.lineBundleForm_eq_alternatingForm hL T hJ hT]
  subst hJu
  exact AutomorphyFactor.alternatingForm_changeFrame _ hu.continuous _

end TauCeti.SchemePointTopology.IsUniformization
