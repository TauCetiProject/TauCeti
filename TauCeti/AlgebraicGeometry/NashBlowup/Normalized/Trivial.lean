/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NashBlowup.Normalized
public import TauCeti.AlgebraicGeometry.NashBlowup.Trivial
import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# When the normalized Nash blowup is trivial

Let `X` be a scheme locally of finite type over a Noetherian ring. The map
`η ≫ ν : (X*)^ν ⟶ X` from the normalized Nash blowup is an isomorphism if and only if `X` is normal
and the projection `ν : X* ⟶ X` of the Nash blowup is an isomorphism
(`TauCeti.AlgebraicGeometry.isIso_normalizedNashBlowupHom_iff`). If `η ≫ ν` is an isomorphism, its
inverse followed by the surjective map `η` is a dominant section of the separated morphism `ν`, so
`ν` is an isomorphism because `X*` is reduced, as `X` is.

Over a perfect field `k`, for `X` pure of dimension `d`, it follows that `η ≫ ν` is an isomorphism
if and only if `X` is smooth over `k`. No normality or reducedness of `X` is assumed. The perfect
fields include the fields of characteristic zero.

The normality of `X` in the criterion cannot be dropped: for the cusp `y² = x³` in characteristic
`2`, `ν` is an isomorphism and `η ≫ ν` is not.

## Main results

* `TauCeti.AlgebraicGeometry.isIso_normalizedNashBlowupHom_iff`: the triviality criterion.
* `TauCeti.AlgebraicGeometry.isIso_normalizedNashBlowupHom_iff_smooth`: over a perfect field, the
  normalized Nash blowup is trivial exactly for smooth schemes.

## References

* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 6.
* [Stacks Project, Lemma 29.55.9](https://stacks.math.columbia.edu/tag/0H7D), for normalization as
  the identity on normal schemes.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

section Noetherian

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (X : Scheme.{u})
  [X.Over (Spec (.of R))] [LocallyOfFiniteType (X ↘ Spec (.of R))] (d : ℕ)

/-- **When the normalized Nash blowup is trivial.** For a scheme `X` locally of finite type over a
Noetherian ring, such as a field, the map from the normalized Nash blowup to `X` is an
isomorphism if and only if `X` is normal and the projection of the Nash blowup is an
isomorphism. -/
theorem isIso_normalizedNashBlowupHom_iff :
    IsIso (normalizedNashBlowupHom R X d) ↔ IsNormalScheme X ∧ IsIso (nashBlowupHom R X d) := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ ?_⟩
  · have hX : IsNormalScheme X := .of_isOpenImmersion (inv (normalizedNashBlowupHom R X d))
    exact ⟨hX, isIso_of_isDominant_of_comp_eq_id
      (s := inv (normalizedNashBlowupHom R X d) ≫ normalizedNashBlowupToNashBlowup R X d)
      (by rw [Category.assoc, IsIso.inv_hom_id])⟩
  · have : IsNormalScheme (nashBlowup R X d) := .of_isOpenImmersion (nashBlowupHom R X d)
    infer_instance

end Noetherian

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

/-- **The normalized Nash blowup is trivial exactly for smooth schemes** over a perfect field. Let
`X` be a scheme, locally of finite type and pure of dimension `d` over a perfect field `k`. The map
from the normalized Nash blowup to `X` is an isomorphism if and only if `X` is smooth over `k`. -/
theorem isIso_normalizedNashBlowupHom_iff_smooth [PerfectField k] (hd : IsPureDimensional d X) :
    IsIso (normalizedNashBlowupHom k X d) ↔ Smooth (X ↘ Spec (.of k)) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨_, hν⟩ := (isIso_normalizedNashBlowupHom_iff k X d).mp h
    exact (isIso_nashBlowupHom_iff_smooth_of_isNormalScheme hd).mp hν
  · have := smoothOfRelativeDimension_of_isPureDimensional k hd
    infer_instance

end Field

end TauCeti.AlgebraicGeometry
