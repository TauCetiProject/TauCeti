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
import TauCeti.LinearAlgebra.Trace.Basic
import TauCeti.LinearAlgebra.Trace.Semilinear
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.Reflection

/-!
# Traces on type-1 modules and the Weyl group

Let `f` be a `U_k`-linear endomorphism of a type-1 module `M` over the specialized integral form
`U_k`, over a field `k` and at an arbitrary `q ∈ kˣ`, so that roots of unity are included. It
preserves the weight spaces `M_μ`. If the divided powers of the `Eᵢ` and `Fᵢ` act locally
nilpotently, as they do on every finite-dimensional `M`, the trace of `f` on `M_(uμ)` equals its
trace on `M_μ` for every `u` in the Weyl group. For a simple reflection this holds because the
isomorphism `M_μ ≃ M_(sᵢμ)` is a sum of products of divided powers, so it commutes with `f`.
Consequently `tr(K_(uy) f) = tr(K_y f)` for every coweight `y`.

For finite-dimensional `M` and `f = 1` the traces on the weight spaces are the images in `k` of the
coefficients of the character. The Cartan datum need not be of finite type, and `k` need not be
algebraically closed.

## Main results

* `SatisfiesWeightLaws.trace_restrict_weightAction`: `tr(f | M_(uμ)) = tr(f | M_μ)`.
* `SatisfiesWeightLaws.trace_specializedK_comp`: `tr(K_y f) = ∑_μ q^⟨μ, y⟩ tr(f | M_μ)`, for every
  `k`-linear `f` that preserves the weight spaces of a finite-dimensional `M`.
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

section LocallyNilpotent

variable {w : X → Submodule k M}

/-- The trace of a `U_k`-linear endomorphism on `M_(sᵢμ)` is its trace on `M_μ`. -/
private theorem SatisfiesWeightLaws.trace_restrict_reflection (h : SatisfiesWeightLaws D M w)
    {i : ι} (hE : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0)
    {f : M →ₗ[IntegralFormBaseChange D k] M}
    (hf : LinearMap.IsHomogeneous (f.restrictScalars k) w w 0) (μ : X) :
    LinearMap.trace k _ (hf.restrict (D.reflection i μ)) =
      LinearMap.trace k _ (hf.restrict μ) := by
  refine ((h.reflectionEquiv i hE hF μ).trace_eq_map_trace fun x => Subtype.ext ?_).trans
    (RingHom.id_apply _)
  have hx : f x ∈ w μ := by simpa using (hf.restrict μ x).property
  have hfx : hf.restrict μ x = ⟨f x, hx⟩ := Subtype.ext (hf.coe_restrict_apply μ x)
  rw [hf.coe_restrict_apply, hfx]
  exact h.map_reflectionEquiv hE hF h hE hF f x hx

/-- **The trace of a `U_k`-linear endomorphism on the weight spaces is invariant under the Weyl
group**: `tr(f | M_(uμ)) = tr(f | M_μ)`, if the divided powers of all `Eᵢ` and `Fᵢ` act locally
nilpotently. The `M_μ = w μ` may be any subspaces that satisfy the weight laws and are preserved by
`f`; for the weight spaces of a type-1 module, `hf` is `h.isHomogeneous h f`. They may be
infinite-dimensional: then `M_(uμ)` is so too, and both traces are `0` by the convention of
`LinearMap.trace`. -/
theorem SatisfiesWeightLaws.trace_restrict_weightAction (h : SatisfiesWeightLaws D M w)
    (hE : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedE D k i r • x = 0)
    (hF : ∀ i, ∀ x : M, ∃ B, ∀ r, B ≤ r → specializedDividedF D k i r • x = 0)
    {f : M →ₗ[IntegralFormBaseChange D k] M}
    (hf : LinearMap.IsHomogeneous (f.restrictScalars k) w w 0) (u : D.weylGroup) (μ : X) :
    LinearMap.trace k _ (hf.restrict (D.weightAction u μ)) =
      LinearMap.trace k _ (hf.restrict μ) := by
  induction u using D.weylCoxeterSystem.simple_induction_left with
  | one => rw [map_one, FunLike.coe_one_eq_id, id_eq]
  | mul_simple_left u i ih =>
    rw [← ih, map_mul, D.weightAction_weylCoxeterSystem_simple]
    exact h.trace_restrict_reflection (hE i) (hF i) hf _

end LocallyNilpotent

variable [DecidableEq X] {G : InternalGrading k M X}

/-- For a `k`-linear endomorphism `f` of a finite-dimensional type-1 module that preserves the
weight spaces, `tr(K_y f) = ∑_μ q^⟨μ, y⟩ tr(f | M_μ)`. For a `U_k`-linear `f`, the hypothesis `hf`
is `h.isHomogeneous h f`. -/
theorem SatisfiesWeightLaws.trace_specializedK_comp [Module.Finite k M]
    (h : SatisfiesWeightLaws D M G.piece) {f : M →ₗ[k] M}
    (hf : LinearMap.IsHomogeneous f G.piece G.piece 0) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y) ∘ₗ f) =
      ∑ᶠ μ, laurentParameter k ^ D.pairing μ y * LinearMap.trace k _ (hf.restrict μ) := by
  have hK {μ : X} (m : G.piece μ) : specializedK D k y • f m =
      ((laurentParameter k ^ D.pairing μ y • hf.restrict μ) m : G.piece μ) := by
    rw [← hf.coe_restrict_apply μ m, h.k_smul (hf.restrict μ m).property y, LinearMap.smul_apply,
      Submodule.coe_smul]
  have hmaps (μ : X) : Set.MapsTo (Algebra.lsmul k k M (specializedK D k y) ∘ₗ f)
      (G.piece μ) (G.piece μ) := fun m hm => by
    rw [LinearMap.comp_apply, Algebra.lsmul_apply, hK ⟨m, hm⟩]
    exact Subtype.property _
  rw [LinearMap.trace_eq_sum_trace_restrict' G.isInternal G.finite_piece_ne_bot hmaps,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_eq_mul, ← map_smul]
    exact congrArg _ (LinearMap.ext fun m => Subtype.ext (hK m))
  · intro μ hμ
    rw [Set.Finite.coe_toFinset]
    intro hbot
    have : Subsingleton (G.piece μ) := by rw [hbot]; infer_instance
    exact hμ (mul_eq_zero_of_right _ (LinearMap.trace_eq_zero_of_subsingleton _))

/-- **`tr(K_(uy) f) = tr(K_y f)`** for `u` in the Weyl group and a `U_k`-linear endomorphism `f` of
a type-1 module. If the module is infinite-dimensional, both traces are `0` by the convention of
`LinearMap.trace`. -/
theorem SatisfiesWeightLaws.trace_specializedK_weylGroup_comp
    (h : SatisfiesWeightLaws D M G.piece) (f : M →ₗ[IntegralFormBaseChange D k] M)
    (u : D.weylGroup) (y : Y) :
    LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k ((u : Y ≃ₗ[ℤ] Y) y)) ∘ₗ
        f.restrictScalars k) =
      LinearMap.trace k M (Algebra.lsmul k k M (specializedK D k y) ∘ₗ f.restrictScalars k) := by
  by_cases hM : Module.Finite k M
  · have hx (x : M) : x ∈ ⨆ μ, G.piece μ := G.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
    have hf := h.isHomogeneous h f
    rw [h.trace_specializedK_comp hf, h.trace_specializedK_comp hf,
      ← finsum_comp_equiv (D.weightAction u).toEquiv]
    refine finsum_congr fun μ => ?_
    rw [LinearEquiv.coe_toEquiv, D.pairing_weightAction, h.trace_restrict_weightAction
      (fun i x => h.exists_forall_dividedE_smul_eq_zero G.finite_piece_ne_bot i (hx x))
      (fun i x => h.exists_forall_dividedF_smul_eq_zero G.finite_piece_ne_bot i (hx x)) hf]
  · rw [LinearMap.trace_eq_zero_of_not_finite hM, LinearMap.zero_apply, LinearMap.zero_apply]

end QuantizedEnvelopingAlgebra

end TauCeti
