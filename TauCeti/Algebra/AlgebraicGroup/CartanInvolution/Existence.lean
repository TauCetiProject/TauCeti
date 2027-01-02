/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.CartanInvolution.ClosedOrbit
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Reductive.CompleteReducibility
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Closed
import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.GeneralLinear
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Existence of Cartan involutions of reductive groups

Every reductive group `G` over `ℝ` has a Cartan involution (`TauCeti.IsCartanInvolution.exists`).
The theorem holds for all linearly reductive groups of finite type, connected or not
(`TauCeti.IsCartanInvolution.exists_of_isLinearlyReductive`).

To prove it, embed `G` in some `GLₙ`. As `G` is linearly reductive, it is the stabilizer of a vector
with closed orbit in a representation of `GLₙ`
(`exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range`, in the namespace
`TauCeti.GeneralLinear.ClosedImmersion`), and such stabilizers have Cartan involutions by the
theorem of Kempf and Ness
(`TauCeti.GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal`).

## Main results

* `TauCeti.IsCartanInvolution.exists`: a reductive group over `ℝ` has a Cartan involution.
* `TauCeti.IsCartanInvolution.exists_of_isLinearlyReductive`: so does a linearly reductive group of
  finite type.

## References

* G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55.
* A. Borel and Harish-Chandra, *Arithmetic subgroups of algebraic groups*, Ann. of Math. 75 (1962),
  485–535, §§1–3.
* G. Kempf and L. Ness, *The length of vectors in representation spaces*, in Algebraic Geometry
  (Copenhagen 1978), Lecture Notes in Math. 732, Springer, 1979, 233–243.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

/-- **A linearly reductive group over `ℝ` has a Cartan involution.** The group is affine of finite
type and need not be connected. -/
theorem IsCartanInvolution.exists_of_isLinearlyReductive (H : CommHopfAlgCat.{0} ℝ)
    [Algebra.FiniteType ℝ H] (hH : Coalgebra.IsLinearlyReductive.{0, 0, 0} ℝ H) :
    ∃ θ : H ≅ H, IsCartanInvolution θ := by
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℝ H) := inferInstance
  obtain ⟨m, φ, w, hker, hcl⟩ :=
    e.exists_ker_coord_eq_stabilizerHopfIdeal_and_isClosed_range hH
  let _ := GeneralLinear.corestrictStandardComodule ℝ m φ
  let _ : TopologicalSpace (ℂ ⊗[ℝ] (Fin m → ℝ)) := moduleTopology ℂ _
  have : IsModuleTopology ℂ (ℂ ⊗[ℝ] (Fin m → ℝ)) := ⟨rfl⟩
  have hw : HopfIdeal.kerOfSurjective e.coord e.surjective =
      Comodule.stabilizerHopfIdeal ℝ (GeneralLinear.coordinateHopfAlgebra ℝ e.dim) w := by
    ext x
    rw [HopfIdeal.mem_kerOfSurjective, ← HopfIdeal.mem_toIdeal, ← hker, RingHom.mem_ker,
      RingHom.coe_coe]
  obtain ⟨θ, hθ⟩ := GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal
    (Comodule.isClosed_range_endOfPoint_tmul (K := ℂ) hcl)
  let i := _root_.CommHopfAlgCat.isoMk
    (HopfIdeal.kerLiftBialgEquivOfEq e.coord e.surjective hw)
  exact ⟨_, (isCartanInvolution_conj_iff i).2 hθ⟩

/-- **Every reductive group over `ℝ` has a Cartan involution.** -/
theorem IsCartanInvolution.exists (H : FiniteTypeCommHopfAlgCat.{0, 0} ℝ)
    (hH : reductiveCommHopfAlgProperty ℝ H) : ∃ θ : H.obj ≅ H.obj, IsCartanInvolution θ :=
  have : Algebra.FiniteType ℝ H.obj := H.property
  IsCartanInvolution.exists_of_isLinearlyReductive H.obj
    ((linearlyReductiveCommHopfAlgProperty_iff ℝ H.obj).1 hH.linearlyReductive)

end TauCeti
