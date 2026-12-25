/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.DegreeThree
import TauCeti.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Cyclic decomposition groups and the third cohomology of the units

For a finite Galois extension `K/F` of number fields with group `G`, this file gives a test for the
failure of surjectivity of `H²(G, I_K) → H²(G, C_K)`, which shows that a class of `H²(G, C_K)`
does not lift to the ideles, and so that `H³(G, Kˣ)` is nonzero. The decomposition groups at the
unramified finite places and at the infinite places are cyclic. If the decomposition groups at the
ramified finite places are cyclic too, every local degree divides the exponent of `G`. Thus the map
is not surjective when `[K : F]` does not divide this exponent. An example is `ℚ(√13, √17)/ℚ`, with
`G = (ℤ/2)²`.

## Main results

* `TauCeti.ClassFieldTheory.not_surjective_map_idelesToIdeleClass_of_isCyclic_stabilizer`: if the
  decomposition group of every ramified finite place is cyclic and `[K : F]` does not divide the
  exponent of `G`, then `H²(G, I_K) → H²(G, C_K)` is not surjective.
* `nontrivial_groupCohomology_three_ofAlgebraAutOnUnits_of_isCyclic_stabilizer`: under the same
  assumptions, `H³(G, Kˣ)` is nonzero.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §§5–8.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
-/

public section

open IsDedekindDomain NumberField groupCohomology TauCeti.GlobalNumberFields
open scoped Pointwise

namespace TauCeti.ClassFieldTheory

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- **A class of `H²(G, C_K)` that does not lift to the ideles.** Let `K/F` be a finite Galois
extension of number fields with group `G`. Assume that the decomposition group of every finite
place of `K` that is ramified over `F` is cyclic, and that `[K : F]` does not divide the exponent
of `G`. Then `H²(G, I_K) → H²(G, C_K)` is not surjective. -/
theorem not_surjective_map_idelesToIdeleClass_of_isCyclic_stabilizer
    (h : ∀ w : HeightOneSpectrum (𝓞 K), ¬ Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal →
      IsCyclic (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal))
    (hG : ¬ Module.finrank F K ∣ Monoid.exponent (K ≃ₐ[F] K)) :
    ¬ Function.Surjective
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) := by
  have hdvd (H : Subgroup (K ≃ₐ[F] K)) [IsCyclic H] :
      Nat.card H ∣ Monoid.exponent (K ≃ₐ[F] K) := by
    rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective
  refine fun hs ↦
    hG ((surjective_map_idelesToIdeleClass_iff F K).mp hs _ (fun w ↦ ?_) fun w ↦ ?_)
  · by_cases hw : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal
    · have := Ideal.isCyclic_stabilizer_of_isUnramifiedAt (K := F) w.asIdeal w.ne_bot
      exact hdvd _
    · have := h w hw
      exact hdvd _
  · have := w.isCyclic_stabilizer F
    exact hdvd _

/-- **A nonzero `H³(G, Kˣ)`.** Let `K/F` be a finite Galois extension of number fields with group
`G`. Assume that the decomposition group of every finite place of `K` that is ramified over `F` is
cyclic, and that `[K : F]` does not divide the exponent of `G`. Then `H³(G, Kˣ)` is nonzero. -/
theorem nontrivial_groupCohomology_three_ofAlgebraAutOnUnits_of_isCyclic_stabilizer
    (h : ∀ w : HeightOneSpectrum (𝓞 K), ¬ Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal →
      IsCyclic (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal))
    (hG : ¬ Module.finrank F K ∣ Monoid.exponent (K ≃ₐ[F] K)) :
    Nontrivial (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) :=
  not_subsingleton_iff_nontrivial.1 fun hs ↦
    not_surjective_map_idelesToIdeleClass_of_isCyclic_stabilizer F K h hG
      ((subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective F K).1 hs)

end TauCeti.ClassFieldTheory
