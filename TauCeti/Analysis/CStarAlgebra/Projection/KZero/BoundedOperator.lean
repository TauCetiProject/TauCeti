/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Cancellation
public import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.UnitalComparison
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.HilbertSum
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Shift
import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.Swindle
import TauCeti.LinearAlgebra.Matrix.ProjectionMonoid.TracePairing

/-!
# The projection monoid and K₀ of bounded operators

For an infinite-dimensional Hilbert space `H`, the identity class in `V(B(H))` is nonzero
and satisfies `[1] + [1] = [1]`. Thus cancellation fails. In the Grothendieck group every
class vanishes, including classes of finite-rank projections. This vanishing is one input to
the index isomorphism for the extension by compact operators.

The countable amplification `lp.ampliationStarAlgHom` splits into the original operator on
the first coordinate and the same amplification on the tail. Transporting this splitting to
`H` gives the shift argument of B. Blackadar, *K-Theory for Operator Algebras*, second edition,
Proposition 12.2.1 and Corollary 12.2.3. In positive finite dimension the ordinary trace detects
the identity class.
-/

public section

open scoped lp
open Algebra

namespace TauCeti

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- On a zero or infinite-dimensional Hilbert space there is a unital star endomorphism
of bounded operators which splits as the identity and itself in orthogonal isometric corners. -/
theorem exists_starAlgHom_continuousLinearMap_eq_add
    (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) :
    ∃ (φ : (H →L[𝕜] H) →⋆ₐ[𝕜] (H →L[𝕜] H)) (s t : H →L[𝕜] H),
      star s * s = 1 ∧ star t * t = 1 ∧ star s * t = 0 ∧
      ∀ a, φ a = s * a * star s + t * φ a * star t := by
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_lp_nat_self_iff.mpr hH
  let s : H →L[𝕜] H := (e.symm : ℓ²(ℕ, H) →L[𝕜] H) ∘L
    lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ ↦ H) 2 0
  let t := e.symm.conjStarAlgEquiv (lp.rightShift 𝕜 H 2)
  let φ := e.symm.conjStarAlgEquiv.toStarAlgHom.comp (lp.ampliationStarAlgHom ℕ 𝕜 H)
  have hs (x : H) : s x = e.symm (lp.single 2 0 x) := by simp [s]
  have hs' : star s = lp.evalCLM 𝕜 (fun _ : ℕ ↦ H) 2 0 ∘L (e : H →L[𝕜] ℓ²(ℕ, H)) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      lp.adjoint_singleContinuousLinearMap (E := fun _ ↦ H), LinearIsometryEquiv.adjoint_eq_symm,
      e.symm_symm]
  have ht' : star t = e.symm.conjStarAlgEquiv (lp.leftShift 𝕜 H 2) := by
    rw [← lp.star_rightShift, map_star]
  refine ⟨φ, s, t, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [hs', hs]
  · rw [ht', ← map_mul, lp.leftShift_mul_rightShift, map_one]
  · ext x
    simp [hs', t]
  · intro a
    ext x
    apply e.injective
    ext i
    cases i <;> simp [φ, hs', hs, ht', t, lp.ampliationStarAlgHom_apply, lp.single_apply]

/-- In zero or infinite dimension, the identity matrix of any finite size over `B(H)` has
the same projection class as its double. -/
theorem ProjectionMonoid.mk_one_add_mk_one_continuousLinearMap
    {m : Type*} [Fintype m] [DecidableEq m] (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) :
    mk (1 : Matrix m m (H →L[𝕜] H)) (.one _) +
        mk (1 : Matrix m m (H →L[𝕜] H)) (.one _) =
      mk (1 : Matrix m m (H →L[𝕜] H)) (.one _) := by
  obtain ⟨φ, s, t, hs, ht, hst, hφ⟩ :=
    exists_starAlgHom_continuousLinearMap_eq_add hH
  have h := add_map_eq_of_isometries (φ := NonUnitalStarRingHom.ofClass φ)
    hs ht hst hφ (mk (1 : Matrix m m (H →L[𝕜] H)) (.one _))
  simpa only [map_mk, NonUnitalStarRingHom.coe_ofClass, Matrix.map_one _ (map_zero φ)
    (map_one φ)] using h

/-- Bounded operators on an infinite-dimensional Hilbert space fail projection cancellation. -/
theorem not_hasProjectionCancellation_continuousLinearMap (hH : ¬ FiniteDimensional 𝕜 H) :
    ¬ HasProjectionCancellation (H →L[𝕜] H) := by
  have : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun _ ↦ hH inferInstance
  intro hc
  have := hasProjectionCancellation_iff_isCancelAdd.mp hc
  have h := ProjectionMonoid.mk_one_add_mk_one_continuousLinearMap (m := Fin 1) (.inr hH)
  exact one_ne_zero ((ProjectionMonoid.mk_eq_zero_iff _).mp
    (add_right_cancel (h.trans (zero_add _).symm)))

/-- The projection `K₀` of bounded operators vanishes exactly in zero or infinite dimension. -/
theorem ProjectionKZero.subsingleton_continuousLinearMap_iff :
    Subsingleton (ProjectionKZero (H →L[𝕜] H)) ↔ Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hn hfin ↦ ?_
    have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hn
    let f : (H →L[𝕜] H) →+ 𝕜 := (LinearMap.trace 𝕜 H).toAddMonoidHom.comp
      ContinuousLinearMap.toLinearMapRingHom.toAddMonoidHom
    have hf (a b) : f (a * b) = f (b * a) := by
      simpa [f] using LinearMap.trace_mul_comm 𝕜 a.toLinearMap b.toLinearMap
    have hz := tracePairing_of_mk f hf
      (IsStarProjection.one (Matrix (Fin 1) (Fin 1) (H →L[𝕜] H)))
    rw [h.elim (GrothendieckAddGroup.of _) 0, map_zero] at hz
    simpa [f, LinearMap.trace_one, Module.finrank_pos.ne'] using hz.symm
  · intro hH
    obtain ⟨φ, s, t, hs, ht, hst, hφ⟩ :=
      exists_starAlgHom_continuousLinearMap_eq_add hH
    exact subsingleton_of_isometries (φ := NonUnitalStarRingHom.ofClass φ) hs ht hst hφ

/-- The same vanishing criterion for operator `K₀` defined through the forced unitization. -/
theorem UnitizationKZero.subsingleton_continuousLinearMap_iff :
    Subsingleton (UnitizationKZero 𝕜 (H →L[𝕜] H)) ↔ Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H :=
  (unitalEquiv 𝕜 (H →L[𝕜] H)).toEquiv.subsingleton_congr.trans
    ProjectionKZero.subsingleton_continuousLinearMap_iff

end TauCeti
