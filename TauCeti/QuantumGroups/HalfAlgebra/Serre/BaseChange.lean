/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.Grading

import Mathlib.LinearAlgebra.TensorProduct.Decomposition

/-!
# Scalar extension of the Serre presentation

The positive Serre presentation commutes with scalar extension along any map of
commutative rings, with the power coefficients mapped along the same map. The algebra
equivalence preserves the simple generators and restricts to each multidegree.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SerrePresentation

open Algebra.TensorProduct QuantizedEnvelopingAlgebra

variable {I X Y R S : Type*} [AddCommGroup X] [AddCommGroup Y]
  [CommRing R] [CommRing S] [Algebra R S]
variable (D : CartanDatum I X Y) (c : I → ℕ → R) (c' : I → ℕ → S)
variable (hc : ∀ i n, algebraMap R S (c i n) = c' i n)

private def specialize : HalfSerre D c →ₐ[R] HalfSerre D c' :=
  lift D c (generator D c') fun i j hij => by
    rw [serreSumWithCoefficients_algebraMap S]
    simpa only [hc] using serreSumWithCoefficients_generator D c' hij

private def specializeInv : HalfSerre D c' →ₐ[S] S ⊗[R] HalfSerre D c :=
  lift D c' (fun i => (1 : S) ⊗ₜ[R] generator D c i) fun i j hij => by
    have h := congrArg (Algebra.TensorProduct.includeRight :
        HalfSerre D c →ₐ[R] S ⊗[R] HalfSerre D c) (serreSumWithCoefficients_generator D c hij)
    rw [map_serreSumWithCoefficients, map_zero, serreSumWithCoefficients_algebraMap S] at h
    simpa only [hc, includeRight_apply] using h

/-- The `S`-algebra equivalence `S ⊗[R] HalfSerre D c ≃ₐ[S] HalfSerre D c'` sending
`a ⊗ θᵢ` to `a • θᵢ`, where the power coefficients `c'` are the images of `c` under the algebra
map. The pointwise identity `hc` allows the target coefficients to be given in a different
expression. -/
def baseChangeEquiv : S ⊗[R] HalfSerre D c ≃ₐ[S] HalfSerre D c' :=
  AlgEquiv.ofAlgHom (AlgHom.liftEquiv R S _ _ (specialize D c c' hc)) (specializeInv D c c' hc)
    (by
      apply algHom_ext
      intro i
      simp [specializeInv, specialize])
    (by
      apply Algebra.TensorProduct.ext_ring
      apply algHom_ext
      intro i
      simp [specializeInv, specialize])

/-- The comparison sends a pure tensor of a simple generator to the corresponding scaled
generator. -/
@[simp]
theorem baseChangeEquiv_tmul_generator (a : S) (i : I) :
    baseChangeEquiv D c c' hc (a ⊗ₜ[R] generator D c i) = a • generator D c' i := by
  simp [baseChangeEquiv, specialize]

/-- The inverse comparison sends a simple generator to the scalar extension of the
corresponding source generator. -/
@[simp]
theorem baseChangeEquiv_symm_generator (i : I) :
    (baseChangeEquiv D c c' hc).symm (generator D c' i) = (1 : S) ⊗ₜ[R] generator D c i := by
  apply (baseChangeEquiv D c c' hc).injective
  simp

private theorem baseChangeEquiv_word (l : List I) :
    baseChangeEquiv D c c' hc ((1 : S) ⊗ₜ[R] (l.map (generator D c)).prod) =
      (l.map (generator D c')).prod := by
  let f : HalfSerre D c →ₐ[R] HalfSerre D c' :=
    ((baseChangeEquiv D c c' hc).toAlgHom.restrictScalars R).comp includeRight
  have hf (i : I) : f (generator D c i) = generator D c' i := by simp [f]
  exact (map_list_prod f _).trans (by simp only [List.map_map, Function.comp_def, hf])

/-- The scalar extension of each word span maps onto the corresponding target word span. -/
theorem map_baseChange_gradedPiece (ν : I →₀ ℕ) :
    ((gradedPiece D c ν).baseChange S).map
      (AlgEquiv.toLinearMap (R := S) (A₁ := S ⊗[R] HalfSerre D c) (A₂ := HalfSerre D c')
        (baseChangeEquiv D c c' hc)) =
      gradedPiece D c' ν := by
  simp only [gradedPiece, GradedAlgebra.wordSpan_def, Submodule.baseChange_span,
    Submodule.map_span, Set.image_image]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, (baseChangeEquiv_word D c c' hc l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, baseChangeEquiv_word D c c' hc l⟩

/-- Scalar extension commutes with each multidegree piece of the Serre presentation. -/
def gradedPieceBaseChangeEquiv (ν : I →₀ ℕ) :
    S ⊗[R] gradedPiece D c ν ≃ₗ[S] gradedPiece D c' ν := by
  classical
  let e := AlgEquiv.toLinearEquiv (R := S) (A₁ := S ⊗[R] HalfSerre D c) (A₂ := HalfSerre D c')
    (baseChangeEquiv D c c' hc)
  exact (LinearEquiv.ofBijective ((gradedPiece D c ν).toBaseChange S)
    (DirectSum.IsInternal.toBaseChange_bijective (gradedPiece D c)
      (isInternal_gradedPiece D c) ν)).trans
    (e.ofSubmodules _ _ (map_baseChange_gradedPiece D c c' hc ν))

/-- The degreewise comparison agrees with the algebra comparison on homogeneous pure tensors. -/
@[simp]
theorem gradedPieceBaseChangeEquiv_tmul {ν : I →₀ ℕ}
    (a : S) (x : gradedPiece D c ν) :
    (gradedPieceBaseChangeEquiv D c c' hc ν (a ⊗ₜ[R] x) : HalfSerre D c') =
      baseChangeEquiv D c c' hc (a ⊗ₜ[R] (x : HalfSerre D c)) := by
  simp only [gradedPieceBaseChangeEquiv, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply, LinearEquiv.ofSubmodules_apply,
    Submodule.coe_toBaseChange_tmul, AlgEquiv.toLinearEquiv_apply]

end TauCeti.SerrePresentation
