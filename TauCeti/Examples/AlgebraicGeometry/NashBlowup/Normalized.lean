/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized

/-!
# Checks for the normalized Nash blowup

* The normalization map of the normalized Nash blowup is finite and surjective, for every scheme
  locally of finite type over a field and every `d`. No hypothesis on `X` is needed.
* The normalized Nash blowup of `Spec k` in dimension `0` is `Spec k`.
* The normalized Nash blowup of `Spec k` in dimension `1` is empty.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NormalizedNashBlowupExample

variable (k : Type u) [Field k]

-- **Check.** The normalization map is finite and surjective.
example (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (d : ℕ) :
    IsFinite (normalizedNashBlowupToNashBlowup k X d) ∧
      Surjective (normalizedNashBlowupToNashBlowup k X d) :=
  ⟨inferInstance, inferInstance⟩

/-- `Spec k` as a scheme over itself. -/
noncomputable local instance overSelf : (Spec (.of k)).Over (Spec (.of k)) := ⟨𝟙 _⟩

/-- `Spec k` is étale over itself. -/
local instance etale_overSelf : Etale (Spec (.of k) ↘ Spec (.of k)) :=
  inferInstanceAs (Etale (𝟙 (Spec (.of k))))

-- **Check.** The normalized Nash blowup of `Spec k` in dimension `0` is `Spec k`.
example : IsIso (normalizedNashBlowupHom k (Spec (.of k)) 0) :=
  inferInstance

-- **Check.** The normalized Nash blowup of `Spec k` in dimension `1` is empty.
example : IsEmpty (normalizedNashBlowup k (Spec (.of k)) 1) :=
  isEmpty_normalizedNashBlowup k _ 1 one_ne_zero

end TauCeti.NormalizedNashBlowupExample
