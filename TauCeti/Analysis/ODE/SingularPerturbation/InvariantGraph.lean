/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.InvariantGraph

/-!
# The invariance equation of a singularly perturbed system

For the singularly perturbed system `x' = f (x, y, ε)`, `ε y' = g (x, y, ε)` with `ε ≠ 0`, whose
field is `slowFastField f g ε`, the tangency condition of `LocallyLipschitz.isInvariantGraph_iff`
for a graph `y = k x` is the invariance equation `ε Dk(x) f (x, k x, ε) = g (x, k x, ε)`
(Shchepakina–Sobolev–Mortell, Definition 4 and (2.4), §2.1, pp. 25–26). So, for complete spaces
`E` and `F`, locally Lipschitz `f` and `g` and a `C¹` map `k`, the graph of `k` is invariant
exactly when `k` solves the invariance equation.

## Main definitions

* `TauCeti.slowFastField f g ε`: the field `(x, y) ↦ (f (x, y, ε), ε⁻¹ • g (x, y, ε))`.

## Main results

* `LocallyLipschitz.slowFastField`: the field of locally Lipschitz data is locally Lipschitz.
* `LocallyLipschitz.isInvariantGraph_slowFastField_iff`: the invariance equation for `ε ≠ 0`.

## References

* E. Shchepakina, V. Sobolev and M. P. Mortell, *Singular Perturbations: Introduction to System
  Order Reduction Methods with Applications*, Lecture Notes in Mathematics 2114, Springer, 2014.
-/

public section

noncomputable section

namespace TauCeti

section Definitions

variable {E F : Type*}

/-- The singularly perturbed vector field `(x, y) ↦ (f (x, y, ε), ε⁻¹ • g (x, y, ε))` of the
system `x' = f (x, y, ε)`, `ε y' = g (x, y, ε)`. At `ε = 0` its second component is
`0 • g (x, y, 0)`, since `0⁻¹ = 0` in `ℝ`. -/
def slowFastField [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ) (p : E × F) :
    E × F :=
  (f (p.1, p.2, ε), ε⁻¹ • g (p.1, p.2, ε))

theorem slowFastField_def [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ)
    (p : E × F) : slowFastField f g ε p = (f (p.1, p.2, ε), ε⁻¹ • g (p.1, p.2, ε)) :=
  (rfl)

@[simp]
theorem slowFastField_fst [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ)
    (p : E × F) : (slowFastField f g ε p).1 = f (p.1, p.2, ε) :=
  (rfl)

@[simp]
theorem slowFastField_snd [SMul ℝ F] (f : E × F × ℝ → E) (g : E × F × ℝ → F) (ε : ℝ)
    (p : E × F) : (slowFastField f g ε p).2 = ε⁻¹ • g (p.1, p.2, ε) :=
  (rfl)

end Definitions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : E → F}

omit [NormedSpace ℝ E] in
/-- The field `slowFastField f g ε` is locally Lipschitz when `f` and `g` are. -/
theorem _root_.LocallyLipschitz.slowFastField {f : E × F × ℝ → E} {g : E × F × ℝ → F}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) (ε : ℝ) :
    LocallyLipschitz (slowFastField f g ε) := by
  have hι : LocallyLipschitz fun p : E × F => (p.1, p.2, ε) :=
    LocallyLipschitz.prodMk (LipschitzWith.prod_fst.locallyLipschitz)
      ((LipschitzWith.prod_snd.locallyLipschitz).prodMk (LocallyLipschitz.const ε))
  exact (hf.comp hι).prodMk ((lipschitzWith_smul ε⁻¹).locallyLipschitz.comp (hg.comp hι))

/-- **The invariance equation.** For complete spaces `E` and `F`, locally Lipschitz `f` and `g`, a
`C¹` map `k` and `ε ≠ 0`, the graph `y = k x` is invariant under the singularly perturbed system
`x' = f (x, y, ε)`, `ε y' = g (x, y, ε)` if and only if `ε Dk(x) f (x, k x, ε) = g (x, k x, ε)`
for every `x`
(Shchepakina–Sobolev–Mortell, Definition 4 and (2.4), §2.1). -/
theorem _root_.LocallyLipschitz.isInvariantGraph_slowFastField_iff [CompleteSpace E]
    [CompleteSpace F] {f : E × F × ℝ → E} {g : E × F × ℝ → F} {ε : ℝ} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) (hk : ContDiff ℝ 1 k) (hε : ε ≠ 0) :
    IsInvariantGraph (slowFastField f g ε) k ↔
      ∀ x, ε • fderiv ℝ k x (f (x, k x, ε)) = g (x, k x, ε) := by
  simp only [(hf.slowFastField hg ε).isInvariantGraph_iff hk, slowFastField_fst,
    slowFastField_snd, eq_inv_smul_iff₀ hε]

end TauCeti
