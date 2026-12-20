/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Vertex.Conformal.SelfProduct
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra

/-!
# CFT-type construction from graded self products

A graded formal vertex algebra, finite-dimensional integer grading pieces,
the prescribed conformal self products and the degree action assemble a CFT-type
vertex operator algebra through the existing graded constructor. The resulting
object retains the supplied formal vertex data, conformal state and integer
grading. On a nontrivial carrier it also retains the supplied central charge.

The conformal-mode and grading conventions are compared with Kac,
arXiv:1512.00821v2, Definition 3.2 and Proposition 3.5, pages 19–20,
and Frenkel, Vertex Algebras and Algebraic Curves, arXiv:math/0007054v4,
Definition 2.1 and its following remark, pages 875-03–04. The signed grading
and finite-piece constructor conditions are explicit project data. Frenkel's
Definition 3.1, page 875-12, requires a nonzero conformal vector; this native
constructor also permits normalized zero cases.
-/

public section
noncomputable section
open scoped VertexOperator
namespace TauCeti.CFTTypeVertexOperatorAlgebraAxioms
open TauCeti TauCeti.FormalVertexAxioms
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The complete self OPE and degree action build the actual native CFT-type object. -/
def ofGradedSelfProduct (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hG : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (w : V) (c : K)
    (hself : ∀ j : ℕ, ((B.field w)[[j]]) w = if j = 0 then B.translation w else
      if j = 1 then (2 : K) • w else
        if j = 3 then (algebraMap ℚ K (1 / 2) * c) • B.vacuum else 0)
    (hLzero : ∀ {d : ℤ} {v : V}, v ∈ G d → ((B.field w)[[1]]) v = (d : K) • v) :
    CFTTypeVertexOperatorAlgebraAxioms K V :=
  CFTTypeVertexOperatorAlgebraAxioms.ofGraded B G hG hfinite w c
    (by
      intro m n
      have h := (TauCeti.FormalVertexAxioms.virasoro_iff_self_product
        B.toFormalVertexAxioms w c).mpr hself m n
      simpa only [map_div₀, map_mul, map_inv₀, map_one, map_ofNat,
        div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using h) hLzero

/-- The self-OPE constructor preserves the actual formal vertex algebra. -/
@[simp]
theorem ofGradedSelfProduct_toFormalVertexAxioms (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hG : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (w : V) (c : K) (hself hLzero) :
    (ofGradedSelfProduct B G hG hfinite w c hself hLzero).toFormalVertexAxioms =
      B.toFormalVertexAxioms := by
  unfold ofGradedSelfProduct
  exact CFTTypeVertexOperatorAlgebraAxioms.ofGraded_toFormalVertexAxioms _ _ _ _ _ _ _ _

/-- The constructed conformal state is exactly the supplied state. -/
@[simp]
theorem ofGradedSelfProduct_conformalVector (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hG : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (w : V) (c : K) (hself hLzero) :
    (ofGradedSelfProduct B G hG hfinite w c hself hLzero).conformalVector = w := by
  unfold ofGradedSelfProduct
  exact CFTTypeVertexOperatorAlgebraAxioms.ofGraded_conformalVector _ _ _ _ _ _ _ _

/-- Nontrivial carriers retain the supplied central scalar. -/
@[simp]
theorem ofGradedSelfProduct_centralCharge_of_nontrivial [Nontrivial V]
    (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hG : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (w : V) (c : K) (hself hLzero) :
    (ofGradedSelfProduct B G hG hfinite w c hself hLzero).centralCharge = c := by
  unfold ofGradedSelfProduct
  exact CFTTypeVertexOperatorAlgebraAxioms.ofGraded_centralCharge_of_nontrivial _ _ _ _ _ _ _ _

/-- The self-OPE assembly preserves every supplied integer grading piece. -/
@[simp]
theorem ofGradedSelfProduct_grading (B : GradedFormalVertexAxioms K V)
    (G : ℤ → Submodule K V) (hG : ∀ n : ℕ, B.grading n = G (n : ℤ))
    (hfinite : ∀ d, FiniteDimensional K (G d)) (w : V) (c : K) (hself hLzero) (d : ℤ) :
    (ofGradedSelfProduct B G hG hfinite w c hself hLzero).grading d = G d := by
  unfold ofGradedSelfProduct
  exact CFTTypeVertexOperatorAlgebraAxioms.ofGraded_grading ..

end TauCeti.CFTTypeVertexOperatorAlgebraAxioms

