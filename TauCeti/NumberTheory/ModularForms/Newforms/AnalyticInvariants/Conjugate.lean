/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Conjugate
public import TauCeti.NumberTheory.ModularForms.Newforms.AnalyticInvariants
import TauCeti.Analysis.Meromorphic.Conj

/-!
# Analytic rank under conjugation

Reflection across the real axis preserves the multiplicities of zeros of the entire
L-function of a cusp form when one conjugates the form. The central point is real,
so conjugate newforms have the same analytic rank.
-/

public section

open UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Pointwise

namespace CuspForm

/-- Conjugating a cusp form reflects the zeros of its L-function with multiplicity. -/
theorem analyticOrderAt_L_conj {Γ Γ' : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ} (hk : 0 < k)
    (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : CuspForm Γ k) (s : ℂ) :
    analyticOrderAt (ModularForm.L hk (CuspForm.conj hJ f)) s =
      analyticOrderAt (ModularForm.L hk f) (conj s) := by
  have heq : ModularForm.L hk (CuspForm.conj hJ f) =
      conj ∘ ModularForm.L hk f ∘ conj := funext (L_conj hk hJ f)
  have hm : meromorphicOrderAt (ModularForm.L hk (CuspForm.conj hJ f)) s =
      meromorphicOrderAt (ModularForm.L hk f) (conj s) := by
    rw [heq, TauCeti.meromorphicOrderAt_conj_conj]
  rw [((differentiable_L hk (CuspForm.conj hJ f)).analyticAt s).meromorphicOrderAt_eq,
    ((differentiable_L hk f).analyticAt (conj s)).meromorphicOrderAt_eq] at hm
  exact ENat.map_natCast_injective hm

end CuspForm

namespace HeckeRing.GL2.Newform

/-- A newform and its conjugate have the same analytic rank. -/
@[simp] theorem analyticRank_conj {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) (hk : 0 < k) :
    f.conj.analyticRank hk = f.analyticRank hk := by
  simp only [analyticRank_def, analyticOrderNatAt, toCuspForm_conj, CuspForm.analyticOrderAt_L_conj]
  simp [map_ofNat]

end HeckeRing.GL2.Newform
