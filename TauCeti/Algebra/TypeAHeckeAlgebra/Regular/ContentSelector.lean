/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.JucysMurphy.Content
public import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.JucysMurphy
public import TauCeti.Topology.Algebra.Polynomial.Lagrange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# One-box content selection on the regular Hecke carrier

For a preceding Young diagram, `CoxeterSystem.additiveContentSelectorMatrix` evaluates
`Lagrange.basis` for its addable-box contents at `s ^ 2` on the fixed-carrier additive
Jucys–Murphy matrix at `s`. For `Q > 0`, at `s = √Q` it fixes eigenvectors of the chosen
content and kills those of the other addable contents, by
`YoungDiagram.injOn_additiveContent_cellContent`. The selectors are symmetric and commute
with preceding path projections that commute with their Jucys–Murphy matrix. The real
family is continuous on `Q > 0` by `Lagrange.continuousOn_aeval_basis`.

## References

* H. Wenzl, *Hecke algebras of type Aₙ and subfactors*, Invent. Math. 92 (1988), 349–383.
-/

public section

open Matrix Polynomial TauCeti.TypeAHeckeAlgebra

namespace CoxeterSystem

variable {K W : Type*} [Field K] [Group W] [Fintype W] [DecidableEq W] {n : ℕ}
variable (cs : CoxeterSystem (CoxeterMatrix.A n) W)

/-- The Lagrange selector at an addable box `c` of `μ` evaluates the basis polynomial
for additive contents at `s ^ 2` on the additive Jucys–Murphy matrix of strand `i` at `s`.
Over the reals the formula is defined at `s = √Q` for every `Q`; the positive-real selection
guarantee is `additiveContentSelectorMatrix_sqrt_mulVec`. -/
noncomputable def additiveContentSelectorMatrix (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) (s : K) : Matrix W W K :=
  aeval (cs.additiveJucysMurphyMatrix s i)
    (Lagrange.basis μ.addables
      (fun d => additiveContent (s ^ 2) (YoungDiagram.cellContent d)) c.val)

/-- The one-box selector is the evaluation of the Lagrange basis polynomial on the
additive Jucys–Murphy matrix. Use this rewrite to expand the selector explicitly. -/
theorem additiveContentSelectorMatrix_eq_aeval (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) (s : K) :
    cs.additiveContentSelectorMatrix i c s =
      aeval (cs.additiveJucysMurphyMatrix s i)
        (Lagrange.basis μ.addables (fun d => additiveContent (s ^ 2) (YoungDiagram.cellContent d))
          c.val) :=
  by rfl

/-- If the chosen additive content differs from the other addable contents, the selector
fixes vectors of the chosen content and kills vectors of the other addable contents. -/
theorem additiveContentSelectorMatrix_mulVec (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {s : K}
    (hsep : ∀ e, μ.IsAddable e → e ≠ c.val →
      additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) ≠
        additiveContent (s ^ 2) (YoungDiagram.cellContent e))
    {d : ℕ × ℕ} (hd : μ.IsAddable d) {v : W → K}
    (hv : cs.additiveJucysMurphyMatrix s i *ᵥ v =
      additiveContent (s ^ 2) (YoungDiagram.cellContent d) • v) :
    cs.additiveContentSelectorMatrix i c s *ᵥ v = if c.val = d then v else 0 := by
  let f := fun e => additiveContent (s ^ 2) (YoungDiagram.cellContent e)
  have hvec : Matrix.toLinAlgEquiv' (cs.additiveJucysMurphyMatrix s i) v = f d • v := by
    rw [Matrix.toLinAlgEquiv'_apply]
    exact hv
  rw [additiveContentSelectorMatrix_eq_aeval, ← Matrix.toLinAlgEquiv'_apply,
    ← aeval_algHom_apply Matrix.toLinAlgEquiv', Module.End.aeval_apply_of_mem_apply_eq_smul hvec]
  by_cases h : c.val = d
  · subst d
    have hval : (Lagrange.basis μ.addables f c.val).eval (f c.val) = 1 := by
      refine Lagrange.eval_basis_self_of_ne fun e he => ?_
      obtain ⟨hne, he⟩ := Finset.mem_erase.mp he
      exact hsep e (YoungDiagram.mem_addables.mp he) hne
    rw [ite_eq_left rfl, hval, one_smul]
  · rw [ite_eq_right h, Lagrange.eval_basis_of_ne h (YoungDiagram.mem_addables.mpr hd), zero_smul]

/-- Under separation of the chosen content, the selector fixes its own additive
Jucys–Murphy eigenvectors. In the specialization `s = √Q`, separation holds for `Q > 0`. -/
@[simp↓]
theorem additiveContentSelectorMatrix_mulVec_self (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {s : K}
    (hsep : ∀ e, μ.IsAddable e → e ≠ c.val →
      additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) ≠
        additiveContent (s ^ 2) (YoungDiagram.cellContent e))
    {v : W → K}
    (hv : cs.additiveJucysMurphyMatrix s i *ᵥ v =
      additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) • v) :
    cs.additiveContentSelectorMatrix i c s *ᵥ v = v := by
  rw [additiveContentSelectorMatrix_mulVec cs i c hsep c.property hv, ite_eq_left rfl]

/-- At a unit parameter `q`, the selector is left multiplication by the corresponding
polynomial in the additive Jucys–Murphy element, in `basisTw` coordinates. -/
theorem additiveContentSelectorMatrix_eq_leftMulMatrix (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) (q : Kˣ) :
    cs.additiveContentSelectorMatrix i c (q : K) =
      Algebra.leftMulMatrix (basisTw (n := n + 1) q cs) (aeval (additiveJucysMurphy q i)
        (Lagrange.basis μ.addables
          (fun d => additiveContent ((q : K) ^ 2) (YoungDiagram.cellContent d)) c.val)) := by
  rw [additiveContentSelectorMatrix_eq_aeval, cs.additiveJucysMurphyMatrix_eq_leftMulMatrix,
    aeval_algHom_apply]
/-- The one-box selector is symmetric on the permutation-indexed regular carrier. -/
@[simp↓]
theorem transpose_additiveContentSelectorMatrix (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) (s : K) :
    (cs.additiveContentSelectorMatrix i c s)ᵀ = cs.additiveContentSelectorMatrix i c s := by
  rw [additiveContentSelectorMatrix_eq_aeval, ← Matrix.aeval_transpose,
    transpose_additiveJucysMurphyMatrix]

/-- A matrix commuting with the strand's additive Jucys–Murphy matrix also commutes with
its one-box selector. -/
theorem commute_additiveContentSelectorMatrix (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {s : K} {M : Matrix W W K}
    (hM : Commute M (cs.additiveJucysMurphyMatrix s i)) :
    Commute M (cs.additiveContentSelectorMatrix i c s) := by
  rw [additiveContentSelectorMatrix_eq_aeval]
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute
    (Polynomial.aeval_mem_adjoin_singleton K _) hM

/-- For `Q > 0`, the selector at `√Q` fixes vectors of the chosen additive content at `Q`
and kills vectors of the other addable contents. -/
theorem additiveContentSelectorMatrix_sqrt_mulVec (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {d : ℕ × ℕ} (hd : μ.IsAddable d) {Q : ℝ} (hQ : 0 < Q)
    {v : W → ℝ}
    (hv : cs.additiveJucysMurphyMatrix (√Q) i *ᵥ v =
      additiveContent Q (YoungDiagram.cellContent d) • v) :
    cs.additiveContentSelectorMatrix i c (√Q) *ᵥ v = if c.val = d then v else 0 := by
  refine cs.additiveContentSelectorMatrix_mulVec i c ?_ hd ?_
  · rw [Real.sq_sqrt hQ.le]
    exact fun e he hne h => hne (μ.injOn_additiveContent_cellContent hQ c.property he h).symm
  · rwa [Real.sq_sqrt hQ.le]

/-- Evaluated at `√Q`, the Lagrange selector is continuous on `Q > 0`,
including at `Q = 1`. The formula uses no division by `Q - 1`. -/
@[fun_prop]
theorem continuousOn_additiveContentSelectorMatrix (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) :
    ContinuousOn (fun Q : ℝ => cs.additiveContentSelectorMatrix i c (√Q)) (Set.Ioi 0) := by
  refine (Lagrange.continuousOn_aeval_basis (s := μ.addables) c.val
    (v := fun Q d => additiveContent Q (YoungDiagram.cellContent d))
    (cs.continuousOn_additiveJucysMurphyMatrix_sqrt i)
    (continuousOn_additiveContent_pos _)
    (fun j _ => continuousOn_additiveContent_pos _) ?_).congr ?_
  · intro Q hQ j hj h
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact hne (μ.injOn_additiveContent_cellContent hQ c.property
      (YoungDiagram.mem_addables.mp hj) h).symm
  · intro Q hQ
    simp only [additiveContentSelectorMatrix_eq_aeval, Real.sq_sqrt hQ.le]

end CoxeterSystem
