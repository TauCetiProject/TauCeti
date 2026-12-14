/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.RingTheory.MvPolynomial.Map

/-!
# A Jacobian minor of polynomial relations that is nonzero at every conjugate

Let `K` be a number field of degree `n`, `x : σ → K` a tuple and `E : κ → MvPolynomial σ R` a
family of polynomials, for instance integer relations satisfied by `x`. For each complex
embedding `τ : K →+* ℂ`, the gradients of the `E a` at the conjugate point `τ ∘ x` are the vectors
`(τ (∂(E a)/∂X_j (x)))_j ∈ ℂ^σ`; taken together over the `n` embeddings they are vectors in
`Π_τ ℂ^σ`.

Suppose these joint gradient vectors span a subspace that contains the image of a subspace `W`
of codimension less than `n` under a surjective linear map onto `Π_τ ℂ^σ`. Then one embedding
block is entirely covered (`Submodule.exists_map_proj_comp_eq_top_of_rank_quotient_lt`): the
gradients at that conjugate span `ℂ^σ`. Selecting `|σ|` of the equations whose gradients there
are independent gives a square subsystem whose Jacobian determinant at `x` is a nonzero element of
`K` (`TauCeti.exists_map_aeval_jacobian_comp_ne_zero`). Since field embeddings are injective, the
same determinant is then nonzero at every conjugate of `x`; no normality of `K` is needed.

In Couveignes' construction of small models of number fields, `V` is the space of complex
polynomials of total degree at most `d` vanishing at every conjugate point of `x`, and the
surjection is the map taking such a polynomial to its gradients at all conjugate points. It is onto
when the conjugate points are well poised in degree `d`, that is, when values and first partial
derivatives at them can be prescribed (`TauCeti.WellPoised.firstJetDerivMap_surjective`); `V` then
has dimension `M - n`, where `M = (d + |σ| choose |σ|)`. For `W` one takes the complex span of
integer polynomials of total degree at most `d` vanishing at `x` and linearly independent over `ℤ`,
for instance the shortest such relations; independent over `ℤ`, they stay independent over `ℂ`
(`MvPolynomial.linearIndependent_map_algebraMap`). If there are more than `M - 2n` of them, `W` has
codimension less than `n` (`TauCeti.NumberField.exists_aeval_jacobian_comp_ne_zero_of_wellPoised`).
The selected subsystem has the same number of equations as variables, vanishes at `x`, and has
nonzero Jacobian there, as required to present `K` as a factor of the Jacobian-open algebra of the
subsystem.

## Main results

* `TauCeti.NumberField.exists_aeval_jacobian_comp_ne_zero_of_rank_quotient_lt`: some `|σ|` of
  the equations have Jacobian determinant at `x` nonzero in `K`.
* `TauCeti.NumberField.exists_aeval_jacobian_comp_ne_zero_of_wellPoised`: the same for integer
  relations of total degree at most `d`, linearly independent over `ℤ` and spanning a subspace of
  codimension less than `n` among the relations at conjugate points well poised in degree `d`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), 487–497, §3,
  pp. 494–495.
-/

public section

open MvPolynomial

namespace TauCeti.NumberField

variable {K R σ κ : Type*} [Field K] [NumberField K] [CommRing R] [Algebra R K] [Fintype σ]
  [DecidableEq σ]

/-- **A common nonzero Jacobian minor.** Let `x : σ → K` be a tuple in a number field `K` of
degree `n`, and `E` a family of polynomials. Let `g` be a surjective linear map from a complex
vector space `V` onto `Π_τ ℂ^σ`, indexed by the complex embeddings `τ` of `K`, and `W` a subspace
of `V` of codimension less than `n` whose image under `g` lies in the span of the joint gradient
vectors `(τ (∂(E a)/∂X_j (x)))_{τ, j}` of the `E a`. Then some `|σ|` of the equations, selected by
`e : σ ↪ κ`, have Jacobian determinant at `x` nonzero in `K`, so its image under every embedding
`K →+* ℂ` is nonzero too. -/
theorem exists_aeval_jacobian_comp_ne_zero_of_rank_quotient_lt (x : σ → K)
    (E : κ → MvPolynomial σ R) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {g : V →ₗ[ℂ] (K →+* ℂ) → σ → ℂ} (hg : Function.Surjective g) {W : Submodule ℂ V}
    (hW : Module.rank ℂ (V ⧸ W) < Module.finrank ℚ K)
    (hWE : W.map g ≤ Submodule.span ℂ (Set.range fun a τ j ↦ τ (aeval x (pderiv j (E a))))) :
    ∃ e : σ ↪ κ, aeval x (jacobian (E ∘ e)) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := W.exists_map_proj_comp_eq_top_of_rank_quotient_lt hg
    (by rwa [_root_.NumberField.Embeddings.card K ℂ])
  -- The gradients at the conjugate point `τ ∘ x` span `ℂ^σ`.
  have hspan : Submodule.span ℂ (Set.range fun a j ↦ τ (aeval x (pderiv j (E a)))) = ⊤ := by
    rw [eq_top_iff, ← hτ, Submodule.map_comp]
    refine (Submodule.map_mono hWE).trans ?_
    simp [Submodule.map_span, ← Set.range_comp, Function.comp_def]
  obtain ⟨e, he⟩ := exists_map_aeval_jacobian_comp_ne_zero τ x E hspan
  exact ⟨e, fun h ↦ he (by rw [h, map_zero])⟩

/-- **A common nonzero Jacobian minor of integer relations.** Let `x : σ → K` be a tuple in a
number field `K` of degree `n` whose conjugate points `(τ (x j))_j`, `τ : K →+* ℂ`, are well poised
in degree `d`, and let `M = (d + |σ| choose |σ|)`. The complex polynomials of total degree at most
`d` vanishing at every conjugate point then form a space of dimension `M - n`, onto whose gradients
at all conjugate points `Π_τ ℂ^σ` it maps. Let `F` be a finite family of integer polynomials of
total degree at most `d` vanishing at `x`, linearly independent over `ℤ`, with `M - n < |κ| + n`,
so that they span a subspace of that space of codimension less than `n`. Then some `|σ|` of them,
selected by `e : σ ↪ κ`, have Jacobian determinant at `x` nonzero in `K`, so its image under every
embedding `K →+* ℂ` is nonzero too. -/
theorem exists_aeval_jacobian_comp_ne_zero_of_wellPoised [Fintype κ] {x : σ → K} {d : ℕ}
    (hx : WellPoised (fun (τ : K →+* ℂ) j ↦ τ (x j)) d) {F : κ → MvPolynomial σ ℤ}
    (hF : LinearIndependent ℤ F) (hdeg : ∀ a, (F a).totalDegree ≤ d)
    (hzero : ∀ a, aeval x (F a) = 0)
    (hcard : (d + Fintype.card σ).choose (Fintype.card σ) - Module.finrank ℚ K <
      Fintype.card κ + Module.finrank ℚ K) :
    ∃ e : σ ↪ κ, aeval x (jacobian (F ∘ e)) ≠ 0 := by
  set P : (K →+* ℂ) → σ → ℂ := fun τ j ↦ τ (x j)
  -- Evaluating an integer polynomial at the conjugate point `P τ` conjugates its value at `x`.
  have heval (f : MvPolynomial σ ℤ) (τ : K →+* ℂ) :
      eval (P τ) (map (algebraMap ℤ ℂ) f) = τ (aeval x f) := by
    rw [eval_map, aeval_def, hom_eval₂, Subsingleton.elim (τ.comp (algebraMap ℤ K))
      (algebraMap ℤ ℂ)]
  -- The relations `F a`, as complex polynomials vanishing at every conjugate point.
  -- The total degree is the largest degree in the support, and `map` shrinks the support.
  have hmem (a) : map (algebraMap ℤ ℂ) (F a) ∈ restrictTotalDegree σ ℂ d :=
    (mem_restrictTotalDegree σ d _).2 ((Finset.sup_mono (support_map_subset _ _)).trans (hdeg a))
  have hker (a) : (⟨_, hmem a⟩ : restrictTotalDegree σ ℂ d) ∈
      LinearMap.ker (firstJetValueMap P d) :=
    (mem_ker_firstJetValueMap P d).2 fun τ ↦ (heval _ τ).trans (by rw [hzero, map_zero])
  let v (a) : LinearMap.ker (firstJetValueMap P d) := ⟨⟨_, hmem a⟩, hker a⟩
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp
      ((restrictTotalDegree σ ℂ d).subtype ∘ₗ (LinearMap.ker (firstJetValueMap P d)).subtype)
      (linearIndependent_map_algebraMap hF)
  -- The space of all relations has dimension `M - n`, as the value map onto `ℂ ^ n` is onto.
  have hV : Module.finrank ℂ (LinearMap.ker (firstJetValueMap P d)) =
      (d + Fintype.card σ).choose (Fintype.card σ) - Module.finrank ℚ K := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (firstJetValueMap P d)
    rw [LinearMap.range_eq_top.2 hx.firstJetValueMap_surjective, finrank_top,
      Module.finrank_fintype_fun_eq_card, _root_.NumberField.Embeddings.card K ℂ,
      finrank_restrictTotalDegree] at hrank
    omega
  refine exists_aeval_jacobian_comp_ne_zero_of_rank_quotient_lt x F hx.firstJetDerivMap_surjective
    (W := Submodule.span ℂ (Set.range v)) ?_ ?_
  · have hquot := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ (Set.range v))
    rw [finrank_span_eq_card hv, hV] at hquot
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : _ < Module.finrank ℚ K)
  · -- The derivatives of the relations at the conjugate points are their joint gradients.
    rw [Submodule.map_span, ← Set.range_comp]
    refine Submodule.span_mono
      (Set.range_subset_iff.2 fun a ↦ ⟨a, funext fun τ ↦ funext fun j ↦ ?_⟩)
    rw [Function.comp_apply, firstJetDerivMap_apply]
    exact ((congrArg (eval (P τ)) pderiv_map).trans (heval _ τ)).symm

end TauCeti.NumberField
