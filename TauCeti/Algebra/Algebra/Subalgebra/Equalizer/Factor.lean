/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-!
# Fixed subalgebras of two factored endomorphisms

If `ι : A →ₐ[R] B` and `ψ : B →ₐ[R] A` have composites `φA = ψ ∘ ι` and `φB = ι ∘ ψ`, then they
restrict to inverse isomorphisms between the subalgebras fixed by `φA` and `φB`
(`AlgHom.equalizerIdEquivOfFactor`), and `ι` maps the first onto the second
(`AlgHom.map_equalizer_id_eq_of_factor`). The version for the fixed subrings of ring
endomorphisms is `RingHom.eqLocusIdEquivOfFactor`.

These results are not in `TauCeti/Algebra/Algebra/Subalgebra/Equalizer.lean` because more than 2700
modules import that file, directly or indirectly, and only the comparison of period rings uses them.
-/

public section

namespace AlgHom

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A] [Algebra R B]
  (ι : A →ₐ[R] B) (ψ : B →ₐ[R] A) {φA : A →ₐ[R] A} {φB : B →ₐ[R] B}
  (hB : ∀ y, ι (ψ y) = φB y) (hA : ∀ x, ψ (ι x) = φA x)

/-- If `ι : A →ₐ[R] B` and `ψ : B →ₐ[R] A` factor two endomorphisms as `φB = ι ∘ ψ` and
`φA = ψ ∘ ι`, then `ι` and `ψ` restrict to inverse isomorphisms between the subalgebras fixed by
`φA` and `φB`. The version for ring homomorphisms is `RingHom.eqLocusIdEquivOfFactor`. -/
def equalizerIdEquivOfFactor : equalizer φA (.id R A) ≃ₐ[R] equalizer φB (.id R B) :=
  .ofAlgHom
    ((ι.comp (Subalgebra.val _)).codRestrict _ fun x ↦ by
      have hx : φA x = x := x.property
      simp [← hB, hA, hx])
    ((ψ.comp (Subalgebra.val _)).codRestrict _ fun y ↦ by
      have hy : φB y = y := y.property
      simp [← hA, hB, hy])
    (ext fun y ↦ Subtype.ext ((hB y).trans y.property))
    (ext fun x ↦ Subtype.ext ((hA x).trans x.property))

@[simp]
theorem coe_equalizerIdEquivOfFactor_apply (x : equalizer φA (.id R A)) :
    (equalizerIdEquivOfFactor ι ψ hB hA x : B) = ι x := (rfl)

@[simp]
theorem coe_equalizerIdEquivOfFactor_symm_apply (y : equalizer φB (.id R B)) :
    ((equalizerIdEquivOfFactor ι ψ hB hA).symm y : A) = ψ y := (rfl)

include hA hB in
/-- The image under `ι` of the subalgebra fixed by `φA = ψ ∘ ι` is the subalgebra fixed by
`φB = ι ∘ ψ`. -/
theorem map_equalizer_id_eq_of_factor :
    (equalizer φA (.id R A)).map ι = equalizer φB (.id R B) := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (equalizerIdEquivOfFactor ι ψ hB hA ⟨x, hx⟩).property
  · exact ⟨ψ y, ((equalizerIdEquivOfFactor ι ψ hB hA).symm ⟨y, hy⟩).property, (hB y).trans hy⟩

end AlgHom
