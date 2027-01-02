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
(`exists_kerOfSurjective_eq_stabilizerHopfIdeal_and_isClosed_range`, in the namespace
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

namespace TauCeti

universe u v

open scoped PointTopology in
/-- A Cartan involution transports along an equivalence of coordinate Hopf algebras in possibly
different universes. -/
private theorem IsCartanInvolution.exists_of_bialgEquiv {H : CommHopfAlgCat.{u} ℝ}
    {K : CommHopfAlgCat.{v} ℝ} {θ : H ≅ H} (hθ : IsCartanInvolution θ) (e : H ≃ₐc[ℝ] K) :
    ∃ ψ : K ≅ K, IsCartanInvolution ψ := by
  let ψ : K ≅ K :=
    _root_.CommHopfAlgCat.isoMk ((e.symm.trans (_root_.CommHopfAlgCat.ofIso θ)).trans e)
  have hψ (x : H) : ψ.hom.hom (e x) = e (θ.hom.hom x) := by
    simp [ψ, _root_.CommHopfAlgCat.ofIso_apply]
  have hpoints :
      twistedRealPoints ψ = e.toAlgEquiv.pointComapHomeomorph (R := ℂ) ⁻¹' twistedRealPoints θ := by
    ext p
    rw [Set.mem_preimage, AlgEquiv.coe_pointComapHomeomorph]
    exact mem_twistedRealPoints_iff_comp_of_surjective (f := e.toAlgEquiv.toAlgHom) e.surjective hψ
  refine ⟨ψ, isCartanInvolution_iff_isCompact.2 ⟨?_, ?_⟩⟩
  · ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    have hθx : θ.hom.hom (θ.hom.hom x) = x := ConcreteCategory.congr_hom hθ.hom_comp_self x
    simp [hψ, hθx]
  · rw [hpoints, Homeomorph.isCompact_preimage]
    exact (isCartanInvolution_iff_isCompact.1 hθ).2

/-- **A linearly reductive group over `ℝ` has a Cartan involution.** The group is affine of finite
type and need not be connected. -/
theorem IsCartanInvolution.exists_of_isLinearlyReductive (H : CommHopfAlgCat.{v} ℝ)
    [Algebra.FiniteType ℝ H] (hH : Coalgebra.IsLinearlyReductive.{0, v, 0} ℝ H) :
    ∃ θ : H ≅ H, IsCartanInvolution θ := by
  obtain ⟨e⟩ : Nonempty (GeneralLinear.ClosedImmersion ℝ H) := inferInstance
  obtain ⟨V, _, _, _, _, _, _, v, hker, hcl⟩ :=
    e.exists_kerOfSurjective_eq_stabilizerHopfIdeal_and_isClosed_range hH ℂ
  obtain ⟨θ, hθ⟩ := GeneralLinear.exists_isCartanInvolution_quotient_stabilizerHopfIdeal hcl
  exact hθ.exists_of_bialgEquiv (HopfIdeal.kerLiftBialgEquivOfEq e.coord e.surjective hker)

/-- **Every reductive group over `ℝ` has a Cartan involution.** The coordinate algebra lies in
`Type`, as in the definition of `TauCeti.reductiveCommHopfAlgProperty`. -/
theorem IsCartanInvolution.exists (H : FiniteTypeCommHopfAlgCat.{0, 0} ℝ)
    (hH : reductiveCommHopfAlgProperty ℝ H) : ∃ θ : H.obj ≅ H.obj, IsCartanInvolution θ :=
  have : Algebra.FiniteType ℝ H.obj := H.property
  IsCartanInvolution.exists_of_isLinearlyReductive H.obj
    ((linearlyReductiveCommHopfAlgProperty_iff ℝ H.obj).1 hH.linearlyReductive)

end TauCeti
