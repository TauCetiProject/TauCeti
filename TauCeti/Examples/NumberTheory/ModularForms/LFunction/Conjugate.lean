/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.LFunction.Conjugate
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate

/-!
# Values of conjugate newform L-functions

At a real argument a newform and its conjugate have conjugate L-values. This pairs their zeros
at the center of the functional equation. The discriminant newform is self-conjugate, so its
values on the real axis are real.
-/

open HeckeRing.GL2 TauCeti
open scoped ComplexConjugate

namespace TauCeti.Examples

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- Conjugation reflects the argument of the continued newform L-function across the real axis. -/
example (f : Newform N k) (hk : 0 < k) (s : ℂ) :
    ModularForm.L hk f.conj.toCuspForm s = conj (ModularForm.L hk f.toCuspForm (conj s)) := by
  rw [f.toCuspForm_conj, CuspForm.L_conj]

/-- At a real argument the L-values of a newform and its conjugate are conjugates. -/
example (f : Newform N k) (hk : 0 < k) (x : ℝ) :
    ModularForm.L hk f.conj.toCuspForm x = conj (ModularForm.L hk f.toCuspForm x) := by
  rw [f.toCuspForm_conj, CuspForm.L_conj, Complex.conj_ofReal]

/-- The two central values vanish together. -/
example (f : Newform N k) (hk : 0 < k) :
    ModularForm.L hk f.conj.toCuspForm ((k : ℂ) / 2) = 0 ↔
      ModularForm.L hk f.toCuspForm ((k : ℂ) / 2) = 0 := by
  simp [map_ofNat]

/-- The L-function of the discriminant form takes real values on the real axis. -/
example (x : ℝ) :
    (ModularForm.L (by decide : 0 < (12 : ℤ)) discriminantNewform.toCuspForm x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h := CuspForm.L_conj (by decide : 0 < (12 : ℤ))
    (Gamma1_map_le_conjAct_inv_J 1) discriminantNewform.toCuspForm (x : ℂ)
  simpa only [← discriminantNewform.toCuspForm_conj,
    discriminantNewform.conj_eq_self_of_χ_eq_one discriminantNewform_χ, Complex.conj_ofReal] using
    h.symm

end TauCeti.Examples
