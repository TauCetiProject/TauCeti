/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map

/-!
# Tensoring a classical symbol with an identity

A classical symbol `a` with values in operators `V → V'` tensored with the identity of a space `G`
is the classical symbol `a ⊗ 1` with values in operators `V ⊗ G → V' ⊗ G` between projective
tensor products (`TauCeti.ClassicalSymbol.rTensor`), and likewise `1 ⊗ a`
(`TauCeti.ClassicalSymbol.lTensor`). Both are images of `a` under a continuous linear map of the
coefficient spaces (`TauCeti.ClassicalSymbol.map`), so they are classical of the same order, with
principal symbols `σ(a) ⊗ 1` and `1 ⊗ σ(a)`. They are the fibrewise coefficients `a ⊗ 1` and
`1 ⊗ a` on the model fibres. Their lifts along the coordinate projections `P₁`, `P₂` of a product
chart give the chart terms of the amplified operators `P ⊗ 1` and `1 ⊗ Q` on a product, but those
lifts are not themselves symbols on the product
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

namespace TauCeti

namespace ClassicalSymbol

variable {n : ℕ} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] {m : ℝ} (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The classical symbol `a ⊗ 1 : V ⊗ G → V' ⊗ G` of a classical symbol `a : V → V'`, with
values in operators between projective tensor products. -/
def rTensor (a : ClassicalSymbol n V V' m) :
    ClassicalSymbol n (ProjectiveTensor ℂ V G) (ProjectiveTensor ℂ V' G) m :=
  a.map (((ProjectiveTensor.mapLBilinear ℂ V V' G G).flip
    (ContinuousLinearMap.id ℂ G)).restrictScalars ℝ)

/-- The classical symbol `1 ⊗ a : G ⊗ V → G ⊗ V'` of a classical symbol `a : V → V'`, with
values in operators between projective tensor products. -/
def lTensor (a : ClassicalSymbol n V V' m) :
    ClassicalSymbol n (ProjectiveTensor ℂ G V) (ProjectiveTensor ℂ G V') m :=
  a.map ((ProjectiveTensor.mapLBilinear ℂ G G V V' (ContinuousLinearMap.id ℂ G)).restrictScalars
    ℝ)

variable {G}

/-- The coefficient of `a ⊗ 1` is `a(x, ξ) ⊗ 1`. -/
@[simp]
theorem coefficient_rTensor (a : ClassicalSymbol n V V' m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.rTensor G).toSymbol.coefficient p =
      ProjectiveTensor.mapL (a.toSymbol.coefficient p) (ContinuousLinearMap.id ℂ G) := by
  simp [rTensor]

/-- The coefficient of `1 ⊗ a` is `1 ⊗ a(x, ξ)`. -/
@[simp]
theorem coefficient_lTensor (a : ClassicalSymbol n V V' m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.lTensor G).toSymbol.coefficient p =
      ProjectiveTensor.mapL (ContinuousLinearMap.id ℂ G) (a.toSymbol.coefficient p) := by
  simp [lTensor]

/-- The homogeneous term `(a ⊗ 1)_{m-j}` is `a_{m-j}(x, ξ) ⊗ 1`. -/
@[simp]
theorem coefficient_term_rTensor (a : ClassicalSymbol n V V' m) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ((a.rTensor G).term j).coefficient p =
      ProjectiveTensor.mapL ((a.term j).coefficient p) (ContinuousLinearMap.id ℂ G) := by
  simp [rTensor]

/-- The homogeneous term `(1 ⊗ a)_{m-j}` is `1 ⊗ a_{m-j}(x, ξ)`. -/
@[simp]
theorem coefficient_term_lTensor (a : ClassicalSymbol n V V' m) (j : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ((a.lTensor G).term j).coefficient p =
      ProjectiveTensor.mapL (ContinuousLinearMap.id ℂ G) ((a.term j).coefficient p) := by
  simp [lTensor]

/-- The principal symbol of `a ⊗ 1` is `σ(a)(x, ξ) ⊗ 1`. -/
@[simp]
theorem coefficient_principal_rTensor (a : ClassicalSymbol n V V' m)
    (q : CoordinateSpace n × CoordinateSpace n) :
    (a.rTensor G).principal.coefficient q =
      ProjectiveTensor.mapL (a.principal.coefficient q) (ContinuousLinearMap.id ℂ G) := by
  simp [rTensor]

/-- The principal symbol of `1 ⊗ a` is `1 ⊗ σ(a)(x, ξ)`. -/
@[simp]
theorem coefficient_principal_lTensor (a : ClassicalSymbol n V V' m)
    (q : CoordinateSpace n × CoordinateSpace n) :
    (a.lTensor G).principal.coefficient q =
      ProjectiveTensor.mapL (ContinuousLinearMap.id ℂ G) (a.principal.coefficient q) := by
  simp [lTensor]

end ClassicalSymbol

end TauCeti
