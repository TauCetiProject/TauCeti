/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized

/-!
# Checks for the normalized Nash blowup

* The normalized Nash blowup is normal, its normalization map is finite and surjective, and its map
  to `X` is proper, for every scheme `X` locally of finite type over a field and every `d`. No other
  hypothesis on `X` is needed.
* If the Nash blowup is reduced, the normalization map is a modification.
* The normalization map is an isomorphism exactly over the normal locus of the Nash blowup.
* The normalized Nash blowup of `Spec k` in dimension `0` is `Spec k`.
* The normalized Nash blowup of `Spec k` in dimension `1` is empty.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.NormalizedNashBlowupExample

variable (k : Type u) [Field k]

section General

variable (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] (d : ℕ)

-- **Check.** The normalized Nash blowup is normal.
example : IsNormalScheme (normalizedNashBlowup k X d) :=
  inferInstance

-- **Check.** The normalization map is finite and surjective.
example : IsFinite (normalizedNashBlowupToNashBlowup k X d) ∧
    Surjective (normalizedNashBlowupToNashBlowup k X d) :=
  ⟨inferInstance, inferInstance⟩

-- **Check.** The map from the normalized Nash blowup to `X` is proper.
example : IsProper (normalizedNashBlowupHom k X d) :=
  inferInstance

-- **Check.** If the Nash blowup is reduced, the normalization map is a modification.
example [IsReduced (nashBlowup k X d)] : IsModification (normalizedNashBlowupToNashBlowup k X d) :=
  inferInstance

-- **Check.** The normalization map is an isomorphism exactly over the normal locus.
example {x : nashBlowup k X d} :
    x ∈ (normalizedNashBlowupToNashBlowup k X d).isoLocus ↔
      IsDomain ((nashBlowup k X d).presheaf.stalk x) ∧
        IsIntegrallyClosed ((nashBlowup k X d).presheaf.stalk x) :=
  (nashBlowup k X d).mem_isoLocus_fromNormalization_fromGenericPointScheme_iff

end General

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
