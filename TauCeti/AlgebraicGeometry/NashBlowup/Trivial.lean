/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.Basic
public import TauCeti.AlgebraicGeometry.NashBlowup.Iterate
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.CharZero
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFreeQuotient.PerfectField

/-!
# When the Nash blowup is trivial

Let `X` be a reduced scheme locally of finite presentation over `Spec R` whose smooth locus of
dimension `d` is dense. The projection `ν : X* ⟶ X` of its Nash blowup in dimension `d` is an
isomorphism if and only if `Ω_{X/R}` has a locally free quotient of rank `d`
(`TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff`). If `ν` is an isomorphism, the Nash cotangent
bundle on `X* ≅ X` is such a quotient. Conversely, a locally free quotient of rank `d` defines a
section of the relative Grassmannian over `X`, whose image is a closed subscheme containing the
copy of the smooth locus that the Nash blowup is the closure of.

Over a field `k`, let `X` be pure of dimension `d`. With the differential smoothness criteria this
gives two theorems:

* in characteristic zero, the projection `ν` is an isomorphism if and only if `X` is smooth over `k`
  (Nobile);
* for perfect `k` and normal `X`, the projection `ν` is an isomorphism if and only if `X` is smooth
  over `k` (Duarte and Núñez-Betancourt, in prime characteristic).

In these two theorems the field need not be algebraically closed, and no density of the smooth locus
is assumed. In characteristic zero reducedness of `X` is not assumed either: `X*` is always reduced,
so `X` is reduced if `ν` is an isomorphism. For the cusp `y² = x³` in characteristic `2`, which is
reduced but not normal, `ν` is an isomorphism although the cusp is not smooth.

Let again `X` be reduced with dense smooth locus of dimension `d`, now locally of finite type over a
Noetherian ring `R`. If `Ω_{X/R}` has a locally free quotient of rank `d`, all Nash iterates of `X`
in dimension `d` are isomorphic to `X`, since the quotient passes to each of them.

## Main results

* `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff`: the triviality criterion.
* `TauCeti.AlgebraicGeometry.HasLocallyFreeQuotientOfDifferentials.isIso_nashIterateHom`: over a
  Noetherian ring, all Nash iterates of a reduced `X` with dense smooth locus of dimension `d` are
  isomorphic to `X` if `Ω_{X/R}` has a locally free quotient of rank `d`.
* `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff_of_isPureDimensional`: the criterion over a
  field, for `X` pure of dimension `d` with dense smooth locus.
* `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff_smooth_of_charZero`: Nobile's theorem.
* `TauCeti.AlgebraicGeometry.isIso_nashBlowupHom_iff_smooth_of_isNormalScheme`: the theorem of
  Duarte and Núñez-Betancourt.

## References

* A. Nobile, *Some properties of the Nash blowing-up*, Pacific J. Math. 60 (1975), 297–305,
  Theorem 2.
* A. Nobile, *Notes on Nash modification*, arXiv:2404.09102, Section 2.
* D. Duarte and L. Núñez-Betancourt, *Nash blowups in prime characteristic*, Rev. Mat. Iberoam. 38
  (2022), Lemma 2.4 and Theorem 3.10.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

section Ring

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [LocallyOfFinitePresentation (X ↘ Spec (.of R))] (d : ℕ)

/-- If the projection of the Nash blowup in dimension `d` is an isomorphism, then `Ω_{X/R}` has a
locally free quotient of rank `d`, the Nash cotangent bundle on `X* ≅ X`. -/
theorem hasLocallyFreeQuotientOfDifferentials_of_isIso_nashBlowupHom [IsIso (nashBlowupHom R X d)] :
    HasLocallyFreeQuotientOfDifferentials R X d :=
  (hasLocallyFreeQuotientOfDifferentials_iff R X d).mpr
    (Scheme.Modules.exists_epi_fixedRank_of_isIso_nashModificationToBase
      (X.relativeDifferentials R) d (smoothLocusOfDim R X d) _ _)

variable {R X d}

/-- If `Ω_{X/R}` has a locally free quotient of rank `d`, the projection of the Nash blowup in
dimension `d` is a closed immersion. No density of the smooth locus is needed. -/
theorem HasLocallyFreeQuotientOfDifferentials.isClosedImmersion_nashBlowupHom
    (h : HasLocallyFreeQuotientOfDifferentials R X d) :
    IsClosedImmersion (nashBlowupHom R X d) := by
  obtain ⟨E, q, _⟩ := (hasLocallyFreeQuotientOfDifferentials_iff R X d).mp h
  exact Scheme.Modules.isClosedImmersion_nashModificationToBase_of_section _ _ _ _ _
    (q.grassmannianSection_toBase E.rank_apply)

/-- **When the Nash blowup is trivial.** Let `X` be a reduced scheme locally of finite presentation
over `Spec R` whose smooth locus of dimension `d` is dense. The projection of the Nash blowup in
dimension `d` is an isomorphism if and only if `Ω_{X/R}` has a locally free quotient of rank
`d`. -/
theorem isIso_nashBlowupHom_iff [IsReduced X] (hX : Dense (smoothLocusOfDim R X d : Set X)) :
    IsIso (nashBlowupHom R X d) ↔ HasLocallyFreeQuotientOfDifferentials R X d :=
  (Scheme.Modules.isIso_nashModificationToBase_iff_of_dense _ _ _ _ _ hX).trans
    (hasLocallyFreeQuotientOfDifferentials_iff R X d).symm

/-- **When the Nash iteration is stationary from the start.** Let `X` be a reduced scheme locally of
finite type over a Noetherian ring `R` whose smooth locus of dimension `d` is dense. If `Ω_{X/R}`
has a locally free quotient of rank `d`, every Nash iterate of `X` in dimension `d` maps
isomorphically to `X`. -/
theorem HasLocallyFreeQuotientOfDifferentials.isIso_nashIterateHom [IsNoetherianRing R]
    [IsReduced X] (h : HasLocallyFreeQuotientOfDifferentials R X d)
    (hX : Dense (smoothLocusOfDim R X d : Set X)) (i : ℕ) : IsIso (nashIterateHom R X d i) := by
  refine nashIterateHom_mem (MorphismProperty.isomorphisms Scheme) (fun i hi ↦ ?_) i
  have : IsIso (nashIterateHom R X d i) := hi
  exact (isIso_nashBlowupHom_iff (dense_smoothLocusOfDim_nashIterate fun _ ↦ hX)).mpr
    (h.of_isOpenImmersion (nashIterateHom R X d i))

end Ring

section Field

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {d : ℕ}

/-- **When the Nash blowup is trivial**, over a field: for a reduced scheme `X` pure of dimension
`d` with dense smooth locus, the projection of the Nash blowup is an isomorphism if and only if
`Ω_{X/k}` has a locally free quotient of rank `d`. -/
theorem isIso_nashBlowupHom_iff_of_isPureDimensional [IsReduced X] (hd : IsPureDimensional d X)
    (hX : Dense ((X ↘ Spec (.of k)).smoothLocus : Set X)) :
    IsIso (nashBlowupHom k X d) ↔ HasLocallyFreeQuotientOfDifferentials k X d :=
  isIso_nashBlowupHom_iff (by rwa [smoothLocusOfDim_eq_smoothLocus hd])

/-- The Nash blowup of a smooth scheme pure of dimension `d` over a field is trivial. -/
theorem isIso_nashBlowupHom_of_smooth [Smooth (X ↘ Spec (.of k))] (hd : IsPureDimensional d X) :
    IsIso (nashBlowupHom k X d) :=
  have := smoothOfRelativeDimension_of_isPureDimensional k hd
  inferInstance

/-- **Nobile's theorem.** Let `X` be a scheme, locally of finite type and pure of dimension `d` over
a field `k` of characteristic zero. The projection of the Nash blowup of `X` is an isomorphism if
and only if `X` is smooth over `k`. -/
theorem isIso_nashBlowupHom_iff_smooth_of_charZero [CharZero k] (hd : IsPureDimensional d X) :
    IsIso (nashBlowupHom k X d) ↔ Smooth (X ↘ Spec (.of k)) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ isIso_nashBlowupHom_of_smooth hd⟩
  have : IsReduced X := isReduced_of_isOpenImmersion (inv (nashBlowupHom k X d))
  exact (hasLocallyFreeQuotientOfDifferentials_of_isIso_nashBlowupHom k X d).smooth_of_charZero hd

/-- **The theorem of Duarte and Núñez-Betancourt.** Let `X` be a normal scheme, locally of finite
type and pure of dimension `d` over a perfect field `k`. The projection of the Nash blowup of `X` is
an isomorphism if and only if `X` is smooth over `k`. -/
theorem isIso_nashBlowupHom_iff_smooth_of_isNormalScheme [PerfectField k] [IsNormalScheme X]
    (hd : IsPureDimensional d X) :
    IsIso (nashBlowupHom k X d) ↔ Smooth (X ↘ Spec (.of k)) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpp | rfl
  · have : Fact p.Prime := ⟨hpp⟩
    exact ⟨fun _ ↦ (hasLocallyFreeQuotientOfDifferentials_of_isIso_nashBlowupHom k X d
      ).smooth_of_isNormalScheme p hd, fun _ ↦ isIso_nashBlowupHom_of_smooth hd⟩
  · have : CharZero k := CharP.charP_to_charZero k
    exact isIso_nashBlowupHom_iff_smooth_of_charZero hd

end Field

end TauCeti.AlgebraicGeometry
