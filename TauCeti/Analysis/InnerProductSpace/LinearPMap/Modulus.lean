/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Halvdansson
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp.Core
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SquareRoot.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.Graph.Core

/-!
# The modulus of a closed densely defined operator

For a closed densely defined operator between complex Hilbert spaces, the positive
square root of its adjoint product has the same domain and output norms as the operator.
The domain of the adjoint product is a graph core for both operators.

## References

* Konrad Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, GTM 265 (2012),
  §7.1, Lemma 7.1, pp. 137–138. The proof compares the graph norms on the common core.
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : H →ₗ.[ℂ] K) (hc : T.IsClosed) (hd : Dense (T.domain : Set H))

/-- The modulus of a closed densely defined operator, given by the positive square root of
its adjoint product. -/
noncomputable def modulus : H →ₗ.[ℂ] H :=
  T.adjointComp.sqrtPosPart (T.isSelfAdjoint_adjointComp hc hd)

/-- The modulus is the spectral square root of the adjoint product. -/
theorem modulus_def : T.modulus hc hd =
    T.adjointComp.sqrtPosPart (T.isSelfAdjoint_adjointComp hc hd) := (rfl)

variable {T}

/-- The modulus is self-adjoint. -/
theorem isSelfAdjoint_modulus : IsSelfAdjoint (T.modulus hc hd) :=
  (T.isSelfAdjoint_adjointComp hc hd).isSelfAdjoint_sqrtPosPart

/-- The quadratic form of the modulus is nonnegative. -/
theorem re_inner_modulus_apply_nonneg (x : (T.modulus hc hd).domain) :
    0 ≤ (inner ℂ (T.modulus hc hd x) (x : H)).re :=
  (T.isSelfAdjoint_adjointComp hc hd).re_inner_sqrtPosPart_apply_nonneg x

/-- The adjoint product of the modulus recovers the adjoint product of the original operator. -/
@[simp] theorem adjointComp_modulus : (T.modulus hc hd).adjointComp = T.adjointComp :=
  (T.isSelfAdjoint_adjointComp hc hd).adjointComp_sqrtPosPart (re_inner_adjointComp_nonneg hd)

/-- The modulus is the unique positive self-adjoint operator with the same adjoint product
as the original operator. -/
theorem modulus_eq_of_adjointComp_eq {Q : H →ₗ.[ℂ] H} (hQ : IsSelfAdjoint Q)
    (hpos : ∀ x : Q.domain, 0 ≤ (inner ℂ (Q x) (x : H)).re)
    (hsq : Q.adjointComp = T.adjointComp) : T.modulus hc hd = Q := by
  rw [T.modulus_def hc hd]
  exact (T.isSelfAdjoint_adjointComp hc hd).sqrtPosPart_eq_of_adjointComp_eq hQ hpos hsq

/-- The domain of the adjoint product is a graph core for the modulus. -/
theorem modulus_hasCore_adjointComp_domain : (T.modulus hc hd).HasCore T.adjointComp.domain := by
  simpa only [adjointComp_modulus] using (isSelfAdjoint_modulus hc hd).hasCore_adjointComp_domain

private theorem norm_eq_modulus_on_core (x : T.adjointComp.domain) :
    ‖T ⟨x, hc.hasCore_adjointComp_domain.le_domain x.property⟩‖ =
      ‖T.modulus hc hd ⟨x, (modulus_hasCore_adjointComp_domain hc hd).le_domain x.property⟩‖ := by
  have h := (T.isSelfAdjoint_adjointComp hc hd).norm_sq_sqrtPosPart_apply_eq_re_inner
    (re_inner_adjointComp_nonneg hd) x
  rw [inner_adjointComp hd x (hc.hasCore_adjointComp_domain.le_domain x.property)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((norm_sq_eq_re_inner (𝕜 := ℂ) _).trans h.symm)

/-- The modulus has exactly the domain of the original operator. -/
@[simp] theorem modulus_domain : (T.modulus hc hd).domain = T.domain := by
  have hT := hc.hasCore_adjointComp_domain
  have hC := modulus_hasCore_adjointComp_domain hc hd
  exact le_antisymm (hC.domain_le_of_norm_le hc hT.le_domain
    fun x ↦ (norm_eq_modulus_on_core hc hd x).le)
    (hT.domain_le_of_norm_le (isSelfAdjoint_modulus hc hd).isClosed hC.le_domain
      fun x ↦ (norm_eq_modulus_on_core hc hd x).ge)

/-- On the full domain of the original operator, its modulus preserves its output norm. -/
@[simp] theorem norm_modulus_apply (x : (T.modulus hc hd).domain) :
    ‖T.modulus hc hd x‖ = ‖T ⟨x, modulus_domain hc hd ▸ x.property⟩‖ :=
  (hc.hasCore_adjointComp_domain.norm_apply_eq_of_norm_eq (isSelfAdjoint_modulus hc hd).isClosed
    (modulus_hasCore_adjointComp_domain hc hd).le_domain (norm_eq_modulus_on_core hc hd)
    ⟨x, modulus_domain hc hd ▸ x.property⟩).symm

end LinearPMap
