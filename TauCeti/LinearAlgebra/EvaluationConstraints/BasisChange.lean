/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.EvaluationConstraints
public import TauCeti.LinearAlgebra.Matrix.IntegralShear

/-!
# Constant changes of basis of evaluation constraint modules

Let `E` be a field, `R` an `E`-algebra and `ev : ι → R →ₐ[E] E` a family of evaluations. A scalar
matrix `M` over `E` acts on rows over `R` through `algebraMap E R`, and this action commutes with
every evaluation: `ev j ∘ (F M) = (ev j ∘ F) M`. Hence multiplying the rows of the evaluation
constraint module `TauCeti.evaluationConstraints ev V J` on the right by an invertible `M` gives the
constraint module for the subspaces `V j M`, and the preimage of a constraint module under `M` is
the constraint module for the preimages of the `V j`.

Lei, Loeffler and Zerbes use such a constant change of basis for the Coleman maps of a
two-dimensional crystalline representation. Each character component of the image is a constraint
module in rank two whose subspaces `V j` are lines, and a coordinate of it can be a proper ideal
when some `V j` is a coordinate axis. After right multiplication by an integral shear
`TauCeti.integralShear e₁ e₂ = !![1, e₂; e₁, 1]` with `e₁, e₂` chosen in an infinite ideal of the
coefficient ring `O ⊆ E` contained in its Jacobson radical, no transformed subspace lies in a
coordinate axis. Both coordinate projections of the transformed module are then all of `R`, and the
shear is invertible over `O`. For `R = 𝒪_E[[X]][1/ϖ]` this is surjectivity after inverting `ϖ`;
nothing is claimed about the integral module over `𝒪_E[[X]]`.

## Main results

* `TauCeti.comap_vecMulLinear_evaluationConstraints`: the preimage of a constraint module under a
  scalar matrix `M` is the constraint module for the preimages of the `V j` under `M`.
* `TauCeti.map_vecMulLinear_evaluationConstraints`: for an invertible scalar matrix `M`, the image
  of a constraint module under `M` is the constraint module for the images of the `V j` under `M`.
* `TauCeti.exists_integralShear_map_proj_map_vecMulLinear_evaluationConstraints_eq_top`: in
  rank two with every constraining subspace nonzero, there is an integral shear, invertible over
  `O`, after which both coordinate projections of the constraint module are surjective.

## References

* A. Lei, D. Loeffler and S. L. Zerbes, *Coleman maps and the p-adic regulator*, Algebra & Number
  Theory 5 (2011), no. 8, 1095–1131, §4A, Lemma 4.3, and §5C, Proposition 5.11 and Remark 5.12.
-/

public section

open Finset

open scoped Matrix

namespace TauCeti

section Transport

variable {E R ι κ κ' : Type*} [CommSemiring E] [Semiring R] [Algebra E R] [Fintype κ]
  {ev : ι → R →ₐ[E] E}

/-- The preimage of the evaluation constraint module for subspaces `V j ⊆ κ' → E` under right
multiplication by a scalar matrix `M` is the evaluation constraint module for the preimages of the
`V j` under `M`. -/
@[simp]
theorem comap_vecMulLinear_evaluationConstraints (V : ι → Submodule E (κ' → E))
    (M : Matrix κ κ' E) (J : Finset ι) :
    (evaluationConstraints ev V J).comap (M.map (algebraMap E R)).vecMulLinear =
      evaluationConstraints ev (fun j => (V j).comap M.vecMulLinear) J := by
  -- Every evaluation commutes with right multiplication by a scalar matrix.
  have hev (j : ι) (F : κ → R) : ev j ∘ (F ᵥ* M.map (algebraMap E R)) = (ev j ∘ F) ᵥ* M := by
    ext k
    simpa [Matrix.map_map, Function.comp_def] using
      RingHom.map_vecMul (ev j : R →+* E) (M.map (algebraMap E R)) F k
  ext F
  simp [hev]

variable [DecidableEq κ]

/-- The image of the evaluation constraint module under right multiplication by an invertible
scalar matrix `M` is the evaluation constraint module for the images of the `V j` under `M`. -/
theorem map_vecMulLinear_evaluationConstraints (V : ι → Submodule E (κ → E)) {M : Matrix κ κ E}
    (hM : IsUnit M) (J : Finset ι) :
    (evaluationConstraints ev V J).map (M.map (algebraMap E R)).vecMulLinear =
      evaluationConstraints ev (fun j => (V j).map M.vecMulLinear) J := by
  obtain ⟨u, rfl⟩ := hM
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 ?_) fun F hF => ?_
  · rw [comap_vecMulLinear_evaluationConstraints]
    exact evaluationConstraints_mono fun j _ => Submodule.le_comap_map _ _
  · -- `F` is the image of `F u⁻¹`, which satisfies the constraints because `V j u u⁻¹ = V j`.
    have hV (j : ι) : (V j).map (u : Matrix κ κ E).vecMulLinear ≤
        (V j).comap (↑u⁻¹ : Matrix κ κ E).vecMulLinear := by
      rintro _ ⟨w, hw, rfl⟩
      simpa [Matrix.vecMul_vecMul] using hw
    refine ⟨F ᵥ* (↑u⁻¹ : Matrix κ κ E).map (algebraMap E R), ?_, ?_⟩
    · have h := evaluationConstraints_mono (fun j _ => hV j) hF
      rwa [← comap_vecMulLinear_evaluationConstraints] at h
    · simp [Matrix.vecMul_vecMul, ← Matrix.map_mul]

end Transport

/-! ### Both projections surjective after an integral shear -/

variable {E R O ι : Type*} [Field E] [CommRing R] [Algebra E R] [CommRing O] [Algebra O E]
  [Algebra O R] [IsScalarTower O E R]

/-- **Rational surjectivity after an integral shear.** Let `O ⊆ E` and let `I` be an infinite
ideal of `O` contained in its Jacobson radical, such as the maximal ideal of a local domain that is
not a field. Consider rows in `R²` constrained at finitely many evaluations `ev j`, `j ∈ J`, with
`ev j t = x j` for pairwise distinct `x j`, and suppose every constraining subspace `V j` is
nonzero. Then there are `e₁, e₂ ∈ I`, with `A(e₁, e₂) = !![1, e₂; e₁, 1]` invertible over `O`,
such that both coordinate projections of the image of the constraint module under right
multiplication by `A(e₁, e₂)` are all of `R`. -/
theorem exists_integralShear_map_proj_map_vecMulLinear_evaluationConstraints_eq_top
    (hinj : Function.Injective (algebraMap O E)) {I : Ideal O} (hI : (I : Set O).Infinite)
    (hIJ : I ≤ Ring.jacobson O) {ev : ι → R →ₐ[E] E} {t : R} {x : ι → E}
    {V : ι → Submodule E (Fin 2 → E)} {J : Finset ι} (hx : Set.InjOn x J)
    (hev : ∀ j ∈ J, ev j t = x j) (hV : ∀ j ∈ J, V j ≠ ⊥) :
    ∃ e₁ ∈ I, ∃ e₂ ∈ I, IsUnit (integralShear e₁ e₂).det ∧ ∀ k : Fin 2,
      ((evaluationConstraints ev V J).map
        (integralShear (algebraMap O R e₁) (algebraMap O R e₂)).vecMulLinear).map
          (LinearMap.proj k) = ⊤ := by
  classical
  -- A nonzero vector in each constraining subspace; the shear moves all of them off the axes.
  choose! v hvV hv0 using fun j hj => Submodule.exists_mem_ne_zero_of_ne_bot (hV j hj)
  obtain ⟨e₁, he₁, e₂, he₂, hdet, hne⟩ := exists_integralShear_vecMul_ne_zero hinj hI hIJ
    (J.image v) (by simpa using hv0)
  refine ⟨e₁, he₁, e₂, he₂, hdet, fun k => ?_⟩
  have hA : IsUnit (integralShear (algebraMap O E e₁) (algebraMap O E e₂)) := by
    simpa [Matrix.isUnit_iff_isUnit_det] using hdet.map (algebraMap O E)
  set A := integralShear (algebraMap O E e₁) (algebraMap O E e₂)
  have hAR : integralShear (algebraMap O R e₁) (algebraMap O R e₂) = A.map (algebraMap E R) := by
    simp [A, IsScalarTower.algebraMap_apply O E R]
  rw [hAR, map_vecMulLinear_evaluationConstraints V hA]
  exact map_proj_evaluationConstraints_eq_top hx hev fun j hj =>
    ⟨v j ᵥ* A, Submodule.mem_map_of_mem (hvV j hj), hne _ (mem_image_of_mem v hj) k⟩

end TauCeti
