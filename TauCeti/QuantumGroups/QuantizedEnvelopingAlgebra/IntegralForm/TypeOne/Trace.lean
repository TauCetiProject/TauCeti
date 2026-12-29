/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Graded
import Mathlib.Algebra.DirectSum.LinearMap
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Reflection

/-!
# Traces on type-1 modules and the Weyl group

Let `f` be a `U_k`-linear endomorphism of a finite-dimensional type-1 module `M` over the
specialized integral form `U_k`, over a field `k` and at an arbitrary `q ∈ kˣ`, so that roots of
unity are included. It preserves the weight spaces `M_μ`, and the trace of `f` on `M_(uμ)` equals
its trace on `M_μ` for every `u` in the Weyl group. For a simple reflection this holds because the
isomorphism `M_μ ≃ M_(sᵢμ)` is a sum of products of divided powers, so it commutes with `f`.
Consequently `tr(K_(uy) f) = tr(K_y f)` for every coweight `y`.

For `f = 1` the traces on the weight spaces are the images in `k` of the coefficients of the
character. The Cartan datum need not be of finite type, and `k` need not be algebraically closed.

## Main results

* `SatisfiesWeightLaws.trace_restrict_weightAction`: `tr(f | M_(uμ)) = tr(f | M_μ)`.
* `SatisfiesWeightLaws.trace_specializedK_comp`: `tr(K_y f) = ∑_μ q^⟨μ, y⟩ tr(f | M_μ)`.
* `SatisfiesWeightLaws.trace_specializedK_weylGroup_comp`: `tr(K_(uy) f) = tr(K_y f)`.

All are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

## References

* G. Lusztig, *Introduction to quantum groups*, Birkhäuser (1993), Chapters 5 and 31.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M]

variable [DecidableEq X] {G : InternalGrading k M X}

/-- A `U_k`-linear endomorphism preserves the weight spaces. -/
theorem SatisfiesWeightLaws.mapsTo_piece (h : SatisfiesWeightLaws D M G.piece)
    (f : M →ₗ[IntegralFormBaseChange D k] M) (μ : X) :
    Set.MapsTo (f.restrictScalars k) (G.piece μ) (G.piece μ) :=
  fun _ hm => h.map_mem_piece h f hm

variable [Module.Finite k M]

/-- The trace of a `U_k`-linear endomorphism on `M_(sᵢμ)` is its trace on `M_μ`. -/
private theorem SatisfiesWeightLaws.trace_restrict_reflection
    (h : SatisfiesWeightLaws D M G.piece) (f : M →ₗ[IntegralFormBaseChange D k] M) (i : ι) (μ : X) :
    LinearMap.trace k _ ((f.restrictScalars k).restrict (h.mapsTo_piece f (D.reflection i μ))) =
      LinearMap.trace k _ ((f.restrictScalars k).restrict (h.mapsTo_piece f μ)) := by
  have hx (x : M) : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  have hE x := h.exists_forall_dividedE_smul_eq_zero G.finite_piece_ne_bot i (hx x)
  have hF x := h.exists_forall_dividedF_smul_eq_zero G.finite_piece_ne_bot i (hx x)
  rw [← LinearMap.trace_conj' _ (h.reflectionEquiv i hE hF μ)]
  congr 1
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (h.reflectionEquiv i hE hF μ).surjective x
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact Subtype.ext (h.map_reflectionEquiv hE hF h hE hF f x (h.mapsTo_piece f μ x.property))

/-- **The trace of a `U_k`-linear endomorphism on the weight spaces is invariant under the Weyl
group**: `tr(f | M_(uμ)) = tr(f | M_μ)`. -/
theorem SatisfiesWeightLaws.trace_restrict_weightAction
    (h : SatisfiesWeightLaws D M G.piece) (f : M →ₗ[IntegralFormBaseChange D k] M)
    (u : D.weylGroup) (μ : X) :
    LinearMap.trace k _ ((f.restrictScalars k).restrict (h.mapsTo_piece f (D.weightAction u μ))) =
      LinearMap.trace k _ ((f.restrictScalars k).restrict (h.mapsTo_piece f μ)) := by
  induction u using D.weylCoxeterSystem.simple_induction_left with
  | one =>
    rw [map_one]
    -- The two sides differ only in the weight, which is `1 μ` on the left and `μ` on the right.
    rfl
  | mul_simple_left u i ih =>
    rw [← ih, map_mul, D.weightAction_weylCoxeterSystem_simple]
    exact h.trace_restrict_reflection f i _

/-- For a `U_k`-linear endomorphism `f` of a finite-dimensional type-1 module,
`tr(K_y f) = ∑_μ q^⟨μ, y⟩ tr(f | M_μ)`. -/
theorem SatisfiesWeightLaws.trace_specializedK_comp
    (h : SatisfiesWeightLaws D M G.piece) (f : M →ₗ[IntegralFormBaseChange D k] M) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y) ∘ₗ f.restrictScalars k) =
      ∑ᶠ μ, laurentParameter k ^ D.pairing μ y *
        LinearMap.trace k _ ((f.restrictScalars k).restrict (h.mapsTo_piece f μ)) := by
  have hmaps (μ : X) : Set.MapsTo
      (Algebra.lsmul k k M (specializedK D k y) ∘ₗ f.restrictScalars k)
      (G.piece μ) (G.piece μ) := fun m hm => by
    have hm' := h.mapsTo_piece f μ hm
    have := Submodule.smul_mem (G.piece μ) (laurentParameter k ^ D.pairing μ y) hm'
    rwa [← h.k_smul hm' y] at this
  rw [LinearMap.trace_eq_sum_trace_restrict' G.isInternal G.finite_piece_ne_bot hmaps,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext m
    exact h.k_smul (h.mapsTo_piece f μ m.property) y
  · intro μ hμ
    rw [Set.Finite.coe_toFinset]
    intro hbot
    have : Subsingleton (G.piece μ) := by rw [hbot]; infer_instance
    have h0 : (f.restrictScalars k).restrict (h.mapsTo_piece f μ) = 0 := Subsingleton.elim _ _
    exact hμ (by simp only [h0, map_zero, mul_zero])

/-- **`tr(K_(uy) f) = tr(K_y f)`** for `u` in the Weyl group and a `U_k`-linear endomorphism `f` of
a finite-dimensional type-1 module. -/
theorem SatisfiesWeightLaws.trace_specializedK_weylGroup_comp
    (h : SatisfiesWeightLaws D M G.piece) (f : M →ₗ[IntegralFormBaseChange D k] M)
    (u : D.weylGroup) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k ((u : Y ≃ₗ[ℤ] Y) y)) ∘ₗ
        f.restrictScalars k) =
      LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y) ∘ₗ f.restrictScalars k) := by
  rw [h.trace_specializedK_comp, h.trace_specializedK_comp,
    ← finsum_comp_equiv (D.weightAction u).toEquiv]
  refine finsum_congr fun μ => ?_
  rw [LinearEquiv.coe_toEquiv, D.pairing_weightAction, h.trace_restrict_weightAction]

end QuantizedEnvelopingAlgebra

end TauCeti
