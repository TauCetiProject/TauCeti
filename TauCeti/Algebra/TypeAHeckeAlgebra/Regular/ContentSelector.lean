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
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Transpose

/-!
# One-box content selection on the regular Hecke carrier

For a preceding Young diagram, `CoxeterSystem.additiveContentSelectorMatrix` evaluates
`Lagrange.basis` for its addable-box contents at `s ^ 2` on the fixed-carrier additive
Jucys–Murphy matrix at `s`. For `Q > 0`, at `s = √Q` it fixes eigenvectors of the chosen
content and kills those of the other addable contents, by
`YoungDiagram.injOn_additiveContent_cellContent`. The selectors are symmetric and commute
with preceding path projections that commute with their Jucys–Murphy matrix.
`CoxeterSystem.continuousOn_additiveContentSelectorMatrix_of_separated` uses
`Lagrange.continuousOn_aeval_basis` to prove continuity on the separated nonzero locus;
the positive-real family follows by composing with `Real.sqrt`.

## References

* H. Wenzl, *Hecke algebras of type Aₙ and subfactors*, Invent. Math. 92 (1988), 349–383.
-/

public section

open Matrix Polynomial TauCeti.TypeAHeckeAlgebra

namespace YoungDiagram

/-- At `Q > 0`, the additive content of a chosen addable cell differs from
that of every other cell in `μ.addables.erase c.val`. -/
theorem additiveContent_ne_of_mem_erase {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {μ : YoungDiagram} (c : {c // μ.IsAddable c})
    {Q : R} (hQ : 0 < Q) :
    ∀ d ∈ μ.addables.erase c.val,
      additiveContent Q (cellContent c.val) ≠ additiveContent Q (cellContent d) := by
  intro d hd h
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
  exact hne (μ.injOn_additiveContent_cellContent hQ c.property
    (mem_addables.mp hd) h).symm

end YoungDiagram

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

/-- On an eigenvector the selector acts by evaluating its basis polynomial at the eigenvalue. -/
theorem additiveContentSelectorMatrix_mulVec_eq_eval_smul (i : Fin (n + 1))
    {μ : YoungDiagram} (c : {c // μ.IsAddable c}) {s a : K} {v : W → K}
    (hv : cs.additiveJucysMurphyMatrix s i *ᵥ v = a • v) :
    cs.additiveContentSelectorMatrix i c s *ᵥ v =
      (Lagrange.basis μ.addables
        (fun d => additiveContent (s ^ 2) (YoungDiagram.cellContent d)) c.val).eval a • v := by
  have hvec : Matrix.toLinAlgEquiv' (cs.additiveJucysMurphyMatrix s i) v = a • v := by
    rwa [Matrix.toLinAlgEquiv'_apply]
  rw [additiveContentSelectorMatrix_eq_aeval, ← Matrix.toLinAlgEquiv'_apply,
    ← aeval_algHom_apply Matrix.toLinAlgEquiv', Module.End.aeval_apply_of_mem_apply_eq_smul hvec]

/-- The selector kills eigenvectors of any other addable box, whether or not the
chosen content is separated from the other contents. -/
theorem additiveContentSelectorMatrix_mulVec_of_ne (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {s : K}
    {d : ℕ × ℕ} (hd : μ.IsAddable d) (hne : c.val ≠ d) {v : W → K}
    (hv : cs.additiveJucysMurphyMatrix s i *ᵥ v =
      additiveContent (s ^ 2) (YoungDiagram.cellContent d) • v) :
    cs.additiveContentSelectorMatrix i c s *ᵥ v = 0 := by
  rw [cs.additiveContentSelectorMatrix_mulVec_eq_eval_smul i c hv,
    Lagrange.eval_basis_of_ne (v := fun d => additiveContent (s ^ 2) (YoungDiagram.cellContent d))
      hne (YoungDiagram.mem_addables.mpr hd), zero_smul]

/-- Under separation of the chosen content, the selector fixes its own additive
Jucys–Murphy eigenvectors. In the specialization `s = √Q`, separation holds for `Q > 0`. -/
@[simp↓]
theorem additiveContentSelectorMatrix_mulVec_self (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {s : K}
    (hsep : ∀ d ∈ μ.addables.erase c.val,
      additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) ≠
        additiveContent (s ^ 2) (YoungDiagram.cellContent d))
    {v : W → K}
    (hv : cs.additiveJucysMurphyMatrix s i *ᵥ v =
      additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) • v) :
    cs.additiveContentSelectorMatrix i c s *ᵥ v = v := by
  rw [cs.additiveContentSelectorMatrix_mulVec_eq_eval_smul i c hv,
    Lagrange.eval_basis_self_of_ne
      (v := fun d => additiveContent (s ^ 2) (YoungDiagram.cellContent d)), one_smul]
  exact hsep

/-- If the chosen additive content differs from the other addable contents, the selector
fixes vectors of the chosen content and kills vectors of the other addable contents. -/
theorem additiveContentSelectorMatrix_mulVec (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) {s : K}
    (hsep : ∀ d ∈ μ.addables.erase c.val,
      additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) ≠
        additiveContent (s ^ 2) (YoungDiagram.cellContent d))
    {d : ℕ × ℕ} (hd : μ.IsAddable d) {v : W → K}
    (hv : cs.additiveJucysMurphyMatrix s i *ᵥ v =
      additiveContent (s ^ 2) (YoungDiagram.cellContent d) • v) :
    cs.additiveContentSelectorMatrix i c s *ᵥ v = if c.val = d then v else 0 := by
  by_cases h : c.val = d
  · subst d
    rw [ite_eq_left rfl, cs.additiveContentSelectorMatrix_mulVec_self i c hsep hv]
  · rw [ite_eq_right h, cs.additiveContentSelectorMatrix_mulVec_of_ne i c hd h hv]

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
  refine cs.additiveContentSelectorMatrix_mulVec i c
    (by simpa only [Real.sq_sqrt hQ.le] using
      YoungDiagram.additiveContent_ne_of_mem_erase c hQ) hd ?_
  rwa [Real.sq_sqrt hQ.le]

/-- Over a topological field, the selector is continuous at nonzero parameters where
the chosen additive content is separated from those of the other addable boxes. -/
theorem continuousOn_additiveContentSelectorMatrix_of_separated [TopologicalSpace K]
    [IsTopologicalDivisionRing K] (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) :
    ContinuousOn (fun s : K => cs.additiveContentSelectorMatrix i c s)
      {s | s ≠ 0 ∧ ∀ d ∈ μ.addables.erase c.val,
        additiveContent (s ^ 2) (YoungDiagram.cellContent c.val) ≠
          additiveContent (s ^ 2) (YoungDiagram.cellContent d)} := by
  simp only [additiveContentSelectorMatrix_eq_aeval]
  have hcontent (d : ℕ × ℕ) :
      ContinuousOn (fun s : K => additiveContent (s ^ 2) (YoungDiagram.cellContent d))
        {s | s ≠ 0} :=
    (continuousOn_additiveContent _).comp (continuous_id.pow 2).continuousOn
      (fun _ hs => pow_ne_zero _ hs)
  exact Lagrange.continuousOn_aeval_basis c.val
    ((cs.continuousOn_additiveJucysMurphyMatrix i).mono fun _ hs => hs.1)
    ((hcontent c.val).mono fun _ hs => hs.1) (fun d _ => (hcontent d).mono fun _ hs => hs.1)
    (fun _ hs => hs.2)

/-- Evaluated at `√Q`, the Lagrange selector is continuous on `Q > 0`,
including at `Q = 1`. The formula uses no division by `Q - 1`. -/
@[fun_prop]
theorem continuousOn_additiveContentSelectorMatrix_sqrt (i : Fin (n + 1)) {μ : YoungDiagram}
    (c : {c // μ.IsAddable c}) :
    ContinuousOn (fun Q : ℝ => cs.additiveContentSelectorMatrix i c (√Q)) (Set.Ioi 0) := by
  refine (cs.continuousOn_additiveContentSelectorMatrix_of_separated (K := ℝ) i c).comp
    Real.continuous_sqrt.continuousOn ?_
  intro Q hQ
  exact ⟨(Real.sqrt_pos.2 hQ).ne', by simpa only [Real.sq_sqrt hQ.le] using
    YoungDiagram.additiveContent_ne_of_mem_erase c hQ⟩

end CoxeterSystem
