/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.HarderNarasimhan.Polygon
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic
import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.FiberClass
import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Colimits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Extension.Flat

/-!
# Specialization of Harder–Narasimhan polygons

Let `f : X ⟶ S` be a morphism whose fibres are curves over the residue fields of `S`, and let `E` be
a coherent sheaf on `X`. Every fibre `E_s` has a Harder–Narasimhan type
`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.fiberHNType f E s` over the residue field of `s`.
If `f` is proper and flat and `E` is flat over `S`, then the total class of this type, that is, the
rank and degree of `E_s`, is locally constant in `s`. The type itself is not.

Let now `S` be the spectrum of a discrete valuation ring `R`, or more generally of a Dedekind domain
with finitely many primes, with generic point `η`, and let `f` be proper and flat. This file proves
that the Harder–Narasimhan polygon of a flat family `E` can only rise under specialization: the
polygon of `E_η` lies on or below that of `E_s` for each point `s`
(`TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.polygon_fiberHNType_genericPoint_le`). In
particular `E_η` is semistable if `E_s` is. For example, the trivial bundle of rank two on the
projective line specializes to `O(1) ⊕ O(-1)`.

The proof extends quotients. A coherent quotient `Q` of `E_η` extends to a quotient of `E` which is
flat over `R`, whose restriction to `E_s` is a quotient of the same rank and degree as `Q`. If `E`
is flat, it follows by taking kernels that for every coherent subsheaf of `E_η` there is one of
`E_s` of the same rank and degree. So the largest value of `deg G - t rk G` for the coherent
subsheaves `G` of `E_s` is at least that for `E_η`. This value is the excess of the type over `t`,
and the excesses over all `t` determine the order of the polygons.

The fibres are the scheme-theoretic fibres, over the residue fields. Their Harder–Narasimhan types
are not compared here with those of the geometric fibres.

## Main definitions

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.fiberHNType`: the Harder–Narasimhan type of the
  restriction of a coherent sheaf to a fibre.

## Main results

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isLocallyConstant_total_fiberHNType`: the total
  class is locally constant in a flat family.
* `exists_epi_pullback_fiberι_curveSheafClass_eq` and
  `exists_mono_pullback_fiberι_curveSheafClass_eq`, in the namespace
  `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf`: specialization of quotients and of subsheaves.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.polygon_fiberHNType_genericPoint_le`: the
  polygon rises under specialization.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.forall_le_slope_fiberHNType_genericPoint`: a
  lower bound for the slopes of the type at `s` holds at the generic point.
* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.isSemistable_pullback_fiberι_genericPoint`:
  semistability passes from `E_s` to `E_η`.

## References

* S. S. Shatz, *The decomposition and specialization of algebraic families of vector bundles*,
  Compositio Math. 35 (1977), §4, Theorem 3.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

section FiberType

variable {X S : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ S)
  [∀ s, letI := f.fiberOverSpecResidueField s; (f.fiber s).IsCurveOver (S.residueField s)]

/-- The **Harder–Narasimhan type of a fibre**: for a morphism `f : X ⟶ S` whose fibres are curves
over the residue fields and a coherent sheaf `E` on `X`, the Harder–Narasimhan type of the
restriction of `E` to the fibre over `s`, over the residue field of `s`. -/
noncomputable def fiberHNType (E : FinitelyPresentedSheaf X) (s : S) : CurveSheafClass.HNType :=
  letI := f.fiberOverSpecResidueField s
  hnType (S.residueField s) ((pullback (f.fiberι s)).obj E)

/-- The type of the fibre over `s` is the Harder–Narasimhan type of the pullback to the fibre. -/
theorem fiberHNType_def (E : FinitelyPresentedSheaf X) (s : S) :
    fiberHNType f E s =
      letI := f.fiberOverSpecResidueField s
      hnType (S.residueField s) ((pullback (f.fiberι s)).obj E) :=
  (rfl)

/-- Isomorphic coherent sheaves have the same Harder–Narasimhan types on the fibres. -/
theorem fiberHNType_congr {E F : FinitelyPresentedSheaf X} (e : E ≅ F) (s : S) :
    fiberHNType f E s = fiberHNType f F s := by
  let _ := f.fiberOverSpecResidueField s
  rw [fiberHNType_def, fiberHNType_def, hnType_congr _ ((pullback (f.fiberι s)).mapIso e)]

/-- The total class of the type of a fibre is the class of the restriction to the fibre. -/
theorem total_fiberHNType (E : FinitelyPresentedSheaf X) (s : S) :
    (fiberHNType f E s).total =
      letI := f.fiberOverSpecResidueField s
      curveSheafClass (S.residueField s) ((pullback (f.fiberι s)).obj E) := by
  rw [fiberHNType_def, total_hnType]

/-- **Rank and degree are locally constant in a flat family.** Let `f : X ⟶ S` be proper and flat
over a locally Noetherian scheme, with curves over the residue fields as fibres. If the coherent
sheaf `E` is flat over `S`, the total class of the Harder–Narasimhan type of its fibres is locally
constant. -/
theorem isLocallyConstant_total_fiberHNType [IsLocallyNoetherian S] [IsProper f] [Flat f]
    {E : FinitelyPresentedSheaf X} (hE : ((toModules X).obj E).IsFlatOver f) :
    IsLocallyConstant fun s ↦ (fiberHNType f E s).total := by
  have : RelativeDimensionLE 1 f := ⟨fun s ↦
    letI := f.fiberOverSpecResidueField s
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := f.fiber s) (S.residueField s)).le⟩
  have (s : S) : IsIntegral (f.fiber s) :=
    letI := f.fiberOverSpecResidueField s
    Scheme.IsCurveOver.toIsIntegral (S.residueField s)
  simpa only [total_fiberHNType, curveSheafClass_def, toModules_obj_pullback_obj] using
    f.isLocallyConstant_curveSheafClass_fiber ((toModules X).obj E) hE

end FiberType

/-! ### Specialization over a Dedekind domain with finitely many primes

In this section `R` is a Dedekind domain with finitely many primes, for instance a discrete
valuation ring. So the generic fibre of a scheme over `R` is open. -/

section Specialization

variable {R : Type u} [CommRing R] [IsDedekindDomain R] [Finite (PrimeSpectrum R)]
  {X : Scheme.{u}} [IsLocallyNoetherian X] (f : X ⟶ Spec (.of R)) [IsProper f] [Flat f]
  [∀ s, letI := f.fiberOverSpecResidueField s
    (f.fiber s).IsCurveOver ((Spec (.of R)).residueField s)]

omit [Finite (PrimeSpectrum R)] [IsLocallyNoetherian X] in
variable {f} in
/-- All fibres of a flat family over a Dedekind domain have the same class. -/
private lemma curveSheafClass_pullback_fiberι_eq {E : FinitelyPresentedSheaf X}
    (hE : ((toModules X).obj E).IsFlatOver f) (s t : Spec (.of R)) :
    letI := fun s ↦ f.fiberOverSpecResidueField s
    curveSheafClass ((Spec (.of R)).residueField s) ((pullback (f.fiberι s)).obj E) =
      curveSheafClass ((Spec (.of R)).residueField t) ((pullback (f.fiberι t)).obj E) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  rw [← total_fiberHNType, ← total_fiberHNType]
  exact (isLocallyConstant_total_fiberHNType f hE).apply_eq_of_preconnectedSpace s t

omit [IsLocallyNoetherian X] in
/-- **Specialization of quotients.** Let `X` be a proper flat family of curves over a Dedekind
domain `R` with finitely many primes and `E` a coherent sheaf on `X`. For every coherent quotient
`Q` of the generic fibre of `E` and every point `s`, the fibre `E_s` has a coherent quotient of the
same rank and degree as `Q`. Here `E` need not be flat over the base. -/
theorem exists_epi_pullback_fiberι_curveSheafClass_eq (E : FinitelyPresentedSheaf X)
    {Q : FinitelyPresentedSheaf (f.fiber (genericPoint (Spec (.of R))))}
    (q : (pullback (f.fiberι (genericPoint (Spec (.of R))))).obj E ⟶ Q) [Epi q]
    (s : Spec (.of R)) :
    letI := fun s ↦ f.fiberOverSpecResidueField s
    ∃ (Q₀ : FinitelyPresentedSheaf (f.fiber s)) (p : (pullback (f.fiberι s)).obj E ⟶ Q₀), Epi p ∧
      curveSheafClass ((Spec (.of R)).residueField s) Q₀ =
        curveSheafClass ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) Q := by
  let _ := fun s ↦ f.fiberOverSpecResidueField s
  have := LocallyOfFiniteType.isLocallyNoetherian f
  let q' : (Scheme.Modules.pullback (f.fiberι _)).obj ((toModules X).obj E) ⟶ (toModules _).obj Q :=
    (toModules _).map q
  have : Epi q' := inferInstanceAs (Epi ((toModules _).map q))
  obtain ⟨G₀, _, p, _, e, hG₀, -⟩ :=
    Scheme.Modules.exists_epi_isFlatOver_pullback_fiberι_iso f q'
  let F : FinitelyPresentedSheaf X := ⟨G₀, ‹_›⟩
  let p' : E ⟶ F := ObjectProperty.homMk p
  have : Epi p' := (toModules X).epi_of_epi_map ‹Epi p›
  refine ⟨(pullback (f.fiberι s)).obj F, (pullback (f.fiberι s)).map p', inferInstance, ?_⟩
  rw [curveSheafClass_pullback_fiberι_eq (E := F) hG₀ s (genericPoint (Spec (.of R)))]
  exact curveSheafClass_congr _ (ObjectProperty.isoMk _ e)

variable {f} {E : FinitelyPresentedSheaf X} (hE : ((toModules X).obj E).IsFlatOver f)

omit [IsLocallyNoetherian X] in
include hE in
/-- **Specialization of subsheaves.** Let `X` be a proper flat family of curves over a Dedekind
domain `R` with finitely many primes and `E` a coherent sheaf on `X` which is flat over the base.
For every coherent subsheaf `G` of the generic fibre of `E` and every point `s`, the fibre `E_s` has
a coherent subsheaf of the same rank and degree as `G`. -/
theorem exists_mono_pullback_fiberι_curveSheafClass_eq
    {G : FinitelyPresentedSheaf (f.fiber (genericPoint (Spec (.of R))))}
    (i : G ⟶ (pullback (f.fiberι (genericPoint (Spec (.of R))))).obj E) [Mono i]
    (s : Spec (.of R)) :
    letI := fun s ↦ f.fiberOverSpecResidueField s
    ∃ (G₀ : FinitelyPresentedSheaf (f.fiber s)) (j : G₀ ⟶ (pullback (f.fiberι s)).obj E), Mono j ∧
      curveSheafClass ((Spec (.of R)).residueField s) G₀ =
        curveSheafClass ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) G := by
  let _ := fun s ↦ f.fiberOverSpecResidueField s
  have := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨Q₀, p, _, hp⟩ := exists_epi_pullback_fiberι_curveSheafClass_eq f E (cokernel.π i) s
  refine ⟨kernel p, kernel.ι p, inferInstance, ?_⟩
  have h₁ := curveSheafClass_eq_of_kernel_add ((Spec (.of R)).residueField s) p
  have h₂ := curveSheafClass_eq_add_of_cokernel
    ((Spec (.of R)).residueField (genericPoint (Spec (.of R)))) i
  rw [hp, curveSheafClass_pullback_fiberι_eq hE s (genericPoint (Spec (.of R)))] at h₁
  exact add_right_cancel (h₁.symm.trans h₂)

variable (f E) in
/-- **Lower slope bounds generize.** Let `X` be a proper flat family of curves over a Dedekind
domain `R` with finitely many primes and `E` a coherent sheaf on `X`. If all slopes of the
Harder–Narasimhan type of `E_s` are at least `t`, so are those of the generic fibre of `E`. The
sheaf `E` need not be flat over the base. -/
theorem forall_le_slope_fiberHNType_genericPoint (s : Spec (.of R)) {t : WithTop ℚ}
    (h : ∀ c ∈ (fiberHNType f E s).classes, t ≤ c.slope) :
    ∀ c ∈ (fiberHNType f E (genericPoint (Spec (.of R)))).classes, t ≤ c.slope := by
  let _ := fun s ↦ f.fiberOverSpecResidueField s
  rw [fiberHNType_def, forall_le_slope_hnType_iff] at h ⊢
  intro Q q _ hQ
  obtain ⟨Q₀, p, _, hp⟩ := exists_epi_pullback_fiberι_curveSheafClass_eq f E q s
  have hQ₀ : ¬ IsZero Q₀ :=
    (isNonzeroEffective_curveSheafClass_iff ((Spec (.of R)).residueField s)).1
      (hp ▸ (isNonzeroEffective_curveSheafClass_iff ((Spec (.of R)).residueField _)).2 hQ)
  refine (h p hQ₀).trans_eq ?_
  rw [slope_def, slope_def, hp]

include hE in
/-- **The excess rises under specialization.** In a flat family of coherent sheaves on a proper flat
family of curves over a Dedekind domain `R` with finitely many primes, the excess of the
Harder–Narasimhan type of the generic fibre over every slope is at most that of the fibre over any
point `s`. -/
theorem excess_fiberHNType_genericPoint_le (s : Spec (.of R)) :
    (fiberHNType f E (genericPoint (Spec (.of R)))).excess ≤ (fiberHNType f E s).excess := by
  let _ := fun s ↦ f.fiberOverSpecResidueField s
  intro t
  have key (s : Spec (.of R)) := isGreatest_excess_hnType ((Spec (.of R)).residueField s)
    ((pullback (f.fiberι s)).obj E) t
  simp only [← fiberHNType_def] at key
  obtain ⟨G, i, _, hG⟩ := (key (genericPoint (Spec (.of R)))).1
  obtain ⟨G₀, j, _, hj⟩ := exists_mono_pullback_fiberι_curveSheafClass_eq hE i s
  rw [← hG, ← hj]
  exact (key s).2 ⟨G₀, j, inferInstance, rfl⟩

include hE in
/-- **The Harder–Narasimhan polygon rises under specialization** (Shatz). In a flat family `E` of
coherent sheaves on a proper flat family of curves over a Dedekind domain `R` with finitely many
primes, the Harder–Narasimhan polygon of the generic fibre lies on or below that of the fibre over
any point `s`. The two polygons end at the same point, since rank and degree are constant; their
starting points are the torsion degrees of the two types, which can differ. -/
theorem polygon_fiberHNType_genericPoint_le (s : Spec (.of R)) :
    (fiberHNType f E (genericPoint (Spec (.of R)))).polygon ≤ (fiberHNType f E s).polygon :=
  (CurveSheafClass.HNType.polygon_le_polygon_iff (congrArg CurveSheafClass.rank
    ((isLocallyConstant_total_fiberHNType f hE).apply_eq_of_preconnectedSpace _ s))).2
    (excess_fiberHNType_genericPoint_le hE s)

omit [IsLocallyNoetherian X] in
include hE in
/-- **Semistability generizes.** In a flat family `E` of coherent sheaves on a proper flat family of
curves over a Dedekind domain `R` with finitely many primes, the generic fibre of `E` is semistable
if the fibre over some point `s` is. -/
theorem isSemistable_pullback_fiberι_genericPoint (s : Spec (.of R))
    (h : letI := f.fiberOverSpecResidueField s
      IsSemistable ((Spec (.of R)).residueField s) ((pullback (f.fiberι s)).obj E)) :
    letI := f.fiberOverSpecResidueField (genericPoint (Spec (.of R)))
    IsSemistable ((Spec (.of R)).residueField (genericPoint (Spec (.of R))))
      ((pullback (f.fiberι (genericPoint (Spec (.of R))))).obj E) := by
  let _ := fun s ↦ f.fiberOverSpecResidueField s
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have hc := curveSheafClass_pullback_fiberι_eq hE s (genericPoint (Spec (.of R)))
  refine (isSemistable_iff_quotients ((Spec (.of R)).residueField _)).2
    ⟨?_, (forall_le_slope_hnType_iff ((Spec (.of R)).residueField _)).1 ?_⟩
  · exact (isNonzeroEffective_curveSheafClass_iff ((Spec (.of R)).residueField _)).1
      (hc ▸ (isNonzeroEffective_curveSheafClass_iff ((Spec (.of R)).residueField s)).2 h.not_isZero)
  · have key := forall_le_slope_fiberHNType_genericPoint f E s
      (t := slope ((Spec (.of R)).residueField s) ((pullback (f.fiberι s)).obj E))
      (by simp [fiberHNType_def, slope_def,
        (classes_hnType_eq_singleton_iff ((Spec (.of R)).residueField s)).2 h])
    rwa [fiberHNType_def, slope_def, hc, ← slope_def] at key

end Specialization

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
