/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.SpecialFiber.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
import TauCeti.AlgebraicGeometry.PuncturedSpectrum
import TauCeti.Topology.Sober

/-!
# Irreducible components and multiplicities of the special fibre

Let `R` be a local ring, for instance a discrete valuation ring, and let `X → Spec R` be a scheme
over `R`. The special fibre of `X` is the fibre over the closed point of `Spec R`. Every point of
the special fibre lies on an irreducible component of it. When `R` has Krull dimension at most one
(`Ring.KrullDimLE 1 R`), `X` is irreducible and locally Noetherian, and its generic point does not
lie over the closed point, as when `R` is a domain which is not a field and `X → Spec R` is flat,
the irreducible components of the special fibre are the closures of the codimension-one points of
`X` lying over the closed point.

The results about an arbitrary nonzero element `π` of the maximal ideal of `R`, for instance a
uniformizer, and the finiteness of the set of components use the stronger hypothesis that every
nonzero prime of `R` is maximal (`Ring.DimensionLEOne R`). The special fibre is then the zero locus
of the pullback of `π` to `X`: a point of `X` lies over the closed point exactly when `π` vanishes
there, because the only prime of `R` containing `π` is the maximal ideal. For `X` integral and
Noetherian with generic point outside the special fibre there are finitely many components, and the
divisor of the pullback of `π` is an effective Weil divisor on `X` supported exactly on them, so
that

`div_X(π) = ∑ᵢ mᵢ [Cᵢ]`, with `mᵢ = ord_{Cᵢ}(π) > 0`

the coefficient of the component `Cᵢ` in the divisor of `π`. When `R` is a discrete valuation
ring and `π` is a uniformizer, this divisor is the special fibre `X_s` and `mᵢ` is the
multiplicity of `Cᵢ` in `X_s`; these multiplicities and the finite component set are the first
invariants of the numerical type of a regular model of a curve over a discrete valuation ring.
For a general nonzero `π` in the maximal ideal the coefficients depend on `π`: replacing `π` by
`π ^ 2` doubles them.

The statements are phrased for an explicit structure morphism `toBase : X ⟶ Spec R` rather than
for a bundled model, so that they apply to the total space `M.total` of any
`TauCeti.Model` through `M.toBase`, whose flatness is an instance. For a discrete valuation
ring the hypothesis `maximalIdeal R ≠ ⊥` is `IsDiscreteValuationRing.not_a_field R`, and both
dimension hypotheses are found by instance search, `Ring.DimensionLEOne R` from
`Ring.DimensionLEOne.principal_ideal_ring`. The results about `toBase` are stated in the namespace
`AlgebraicGeometry.Scheme.Hom`, so they are available by dot notation on the structure morphism.

## Main results

* `TauCeti.range_specialFiberι` and `TauCeti.specialFiberHomeomorph`: the special fibre of a
  scheme over a local ring is homeomorphic to the preimage of the closed point, and is nonempty
  whenever `X` is nonempty and universally closed over `R`
  (`TauCeti.nonempty_specialFiber`, `TauCeti.connectedSpace_specialFiber_iff_isPreconnected`);
* `TauCeti.ker_specialFiberι_le_vanishingIdeal_iff`: a closed subset lies in the special fibre
  exactly when its reduced induced closed subscheme is a closed subscheme of the special fibre, as
  for the closure of a point of the special fibre
  (`AlgebraicGeometry.Scheme.Hom.ker_specialFiberι_le_vanishingIdeal_closure_singleton`);
* `AlgebraicGeometry.Scheme.Hom.maximalIdeal_ne_bot_of_base_ne_closedPoint`: a local ring over
  which some point of a scheme lies away from the closed point is not a field;
* `AlgebraicGeometry.Scheme.Hom.ne_zero_of_base_ne_closedPoint`: under the same hypothesis, a
  generator of the maximal ideal is nonzero;
* `PrimeSpectrum.mem_asIdeal_iff_eq_closedPoint`: in a local ring whose nonzero primes are
  maximal, a nonzero element of the maximal ideal lies in a prime exactly when that prime is the
  maximal ideal;
* `AlgebraicGeometry.Scheme.Hom.base_eq_closedPoint_iff_mem_zeroLocus` and
  `AlgebraicGeometry.Scheme.Hom.preimage_closedPoint_eq_zeroLocus`: the special fibre is the zero
  locus of the pullback of a nonzero element of the maximal ideal;
* `AlgebraicGeometry.Scheme.Hom.base_genericPoint_ne_closedPoint`: the generic point of an
  irreducible scheme flat over `R` does not lie in the special fibre;
* `AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_iff`: the generic points of the
  irreducible components of the special fibre are the codimension-one points of `X` lying in it;
  one direction, `AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_of_coheight_eq_one`,
  uses neither the dimension bound nor a Noetherian hypothesis;
* `AlgebraicGeometry.Scheme.Hom.exists_maximal_base_eq_closedPoint_specializes`: every point of
  the special fibre lies on an irreducible component of it;
* `AlgebraicGeometry.Scheme.Hom.biUnion_closure_eq_preimage_closedPoint`: the special fibre is
  the union of its irreducible components;
* `AlgebraicGeometry.Scheme.Hom.nonempty_setOf_base_eq_closedPoint`: a nonempty special
  fibre has an irreducible component of codimension one;
* `AlgebraicGeometry.Scheme.Hom.finite_setOf_base_eq_closedPoint`: the special fibre of a
  Noetherian integral scheme has finitely many irreducible components;
* `AlgebraicGeometry.Scheme.Hom.ord_germToFunctionField_appTop_pos_iff`: the order of the
  pullback of `π` at a codimension-one point is positive exactly when the point lies in the special
  fibre;
* `AlgebraicGeometry.Scheme.Hom.mem_support_principalDivisor_appTop`: the divisor of the pullback
  of `π` is supported exactly on the components of the special fibre.

## References

* [The Stacks Project, Section 55.9 (Tag 0C5Y)](https://stacks.math.columbia.edu/tag/0C5Y), the
  geometry of a regular model, in particular the description of the special fibre as the divisor of
  a uniformizer.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 8.3, on models of curves and the
  multiplicities of the components of their special fibres.
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Order TauCeti.AlgebraicGeometry

namespace TauCeti

universe u

section LocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

variable {R toBase} in
/-- A closed subset of `X` lies in the special fibre exactly when its vanishing ideal, the ideal
sheaf of its reduced induced closed subscheme, contains the ideal sheaf of the special fibre. -/
theorem ker_specialFiberι_le_vanishingIdeal_iff {Z : TopologicalSpace.Closeds X} :
    (specialFiberι R toBase).ker ≤ Scheme.IdealSheafData.vanishingIdeal Z ↔
      (Z : Set X) ⊆ toBase ⁻¹' {closedPoint R} := by
  rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal, ← SetLike.coe_subset_coe,
    Scheme.Hom.support_ker, range_specialFiberι, IsClosed.closure_eq]
  exact (isClosed_singleton_closedPoint R).preimage toBase.continuous

variable {R} in
/-- The closure of a point of the special fibre, with its reduced structure, is a closed subscheme
of the special fibre. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_specialFiberι_le_vanishingIdeal_closure_singleton
    {x : X} (hx : toBase x = closedPoint R) :
    (specialFiberι R toBase).ker ≤
      Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩ :=
  ker_specialFiberι_le_vanishingIdeal_iff.mpr
    (toBase.closure_singleton_subset_preimage_closedPoint hx)

variable {R} in
/-- If some point of a scheme over a local ring does not lie over the closed point, then the local
ring is not a field: over a field every point maps to the closed point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.maximalIdeal_ne_bot_of_base_ne_closedPoint {x : X}
    (hx : toBase x ≠ closedPoint R) : maximalIdeal R ≠ ⊥ := fun h ↦
  hx (PrimeSpectrum.ext (le_antisymm (le_maximalIdeal (toBase x).isPrime.ne_top)
    (h.le.trans bot_le)))

variable {R} in
/-- If some point of a scheme over a local ring does not lie over the closed point, then a
generator of the maximal ideal is nonzero. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ne_zero_of_base_ne_closedPoint {x : X}
    (hx : toBase x ≠ closedPoint R) {π : R} (hπ : maximalIdeal R = Ideal.span {π}) : π ≠ 0 :=
  fun h ↦ toBase.maximalIdeal_ne_bot_of_base_ne_closedPoint hx
    (by rw [hπ, h, Ideal.span_singleton_eq_bot])

/-- The underlying topological space of the special fibre is homeomorphic to the preimage of the
closed point, compatibly with the inclusion into `X` (`coe_specialFiberHomeomorph_apply`). -/
noncomputable def specialFiberHomeomorph :
    (specialFiber R toBase).left ≃ₜ ↥(toBase ⁻¹' {closedPoint R}) :=
  (specialFiberIsoFiberClosedPoint (.of R) toBase).hom.homeomorph.trans
    (toBase.fiberHomeo (closedPoint R))

/-- Under `specialFiberHomeomorph`, inclusion into `X` is `specialFiberι`. -/
lemma coe_specialFiberHomeomorph_apply (x : (specialFiber R toBase).left) :
    ((specialFiberHomeomorph R toBase x : ↥(toBase ⁻¹' {closedPoint R})) : X) =
      specialFiberι R toBase x := by
  rw [specialFiberHomeomorph, Homeomorph.trans_apply]
  refine (toBase.fiberHomeo_apply (closedPoint R) _).trans ?_
  rw [Scheme.Hom.homeomorph_apply, ← Scheme.Hom.comp_apply,
    specialFiberIsoFiberClosedPoint_hom_fiberι]

/-- The special fibre is nonempty if and only if some point of `X` lies over the closed point. -/
theorem nonempty_specialFiber_iff :
    Nonempty (specialFiber R toBase).left ↔ (toBase ⁻¹' {closedPoint R}).Nonempty :=
  (specialFiberHomeomorph R toBase).nonempty_congr.trans Set.nonempty_coe_sort

/-- The special fibre is preconnected iff the preimage of the closed point is preconnected. -/
theorem preconnectedSpace_specialFiber_iff :
    PreconnectedSpace (specialFiber R toBase).left ↔
      _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}) :=
  let e := specialFiberHomeomorph R toBase
  ⟨fun _ ↦ _root_.isPreconnected_iff_preconnectedSpace.mpr <|
      e.surjective.denseRange.preconnectedSpace e.continuous,
    fun h ↦ letI := Subtype.preconnectedSpace h
      e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous⟩

/-- The special fibre is connected if and only if the preimage of the closed point is connected. -/
theorem connectedSpace_specialFiber_iff :
    ConnectedSpace (specialFiber R toBase).left ↔ _root_.IsConnected (toBase ⁻¹' {closedPoint R}) :=
  (specialFiberHomeomorph R toBase).connectedSpace_iff.trans
    _root_.isConnected_iff_connectedSpace.symm

variable {R} in
/-- Every point of the special fibre of a scheme over a local ring lies on an irreducible component
of the special fibre: it specializes from a point of the special fibre which is maximal for the
specialization order. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_maximal_base_eq_closedPoint_specializes
    {x : X} (hx : toBase x = closedPoint R) :
    ∃ y, Maximal (fun y ↦ toBase y = closedPoint R) y ∧ y ⤳ x := by
  obtain ⟨y, hy, hyx, hmax⟩ :=
    ((isClosed_singleton_closedPoint R).preimage toBase.continuous).exists_maximal_specializes
      (x := x) hx
  exact ⟨y, ⟨hy, fun z hz hzy ↦ (hmax z hz hzy).le⟩, hyx⟩

variable {R} in
/-- If the generic point of an irreducible scheme over a local ring does not lie in the special
fibre, then every codimension-one point lying in the special fibre is the generic point of an
irreducible component of it. The converse holds for a locally Noetherian scheme over a local ring
of dimension at most one (`AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_iff`). -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_of_coheight_eq_one
    [IrreducibleSpace X] (hη : toBase (genericPoint X) ≠ closedPoint R) {x : X}
    (hx : toBase x = closedPoint R) (hcod : coheight x = 1) :
    Maximal (fun y ↦ toBase y = closedPoint R) x :=
  ⟨hx, fun _ hy hxy ↦ (Scheme.eq_of_specializes_of_notMem
    (U := toBase ⁻¹ᵁ TauCeti.IsLocalRing.puncturedSpectrum R)
    ⟨genericPoint X, (TauCeti.IsLocalRing.mem_puncturedSpectrum_iff R _).mpr hη⟩ hcod hxy
    fun h ↦ (TauCeti.IsLocalRing.mem_puncturedSpectrum_iff R _).mp h hy).le⟩

section UniversallyClosed

variable [UniversallyClosed toBase] [Nonempty X]

variable {R} in
/-- The preimage of the closed point under a universally closed morphism from a nonempty scheme to
the spectrum of a local ring is nonempty. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.preimage_closedPoint_nonempty :
    (toBase ⁻¹' {closedPoint R}).Nonempty :=
  let ⟨x⟩ := ‹Nonempty X›
  (IsLocalRing.specializes_closedPoint (toBase x)).mem_closed
    toBase.isClosedMap.isClosed_range ⟨x, rfl⟩

/-- The special fibre of a nonempty scheme universally closed over a local ring is nonempty. -/
instance nonempty_specialFiber : Nonempty (specialFiber R toBase).left :=
  (nonempty_specialFiber_iff R toBase).mpr toBase.preimage_closedPoint_nonempty

/-- For a nonempty scheme universally closed over a local ring, the special fibre is connected if
and only if the preimage of the closed point is preconnected. -/
theorem connectedSpace_specialFiber_iff_isPreconnected :
    ConnectedSpace (specialFiber R toBase).left ↔
      _root_.IsPreconnected (toBase ⁻¹' {closedPoint R}) :=
  (connectedSpace_specialFiber_iff R toBase).trans
    (and_iff_right toBase.preimage_closedPoint_nonempty)

end UniversallyClosed

end LocalRing

section KrullDimLEOne

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.KrullDimLE 1 R] {X : Scheme.{u}}
  (toBase : X ⟶ Spec (.of R)) [IrreducibleSpace X]

/-- The special fibre of an irreducible scheme over a local ring of dimension at most one is the
zero locus of one global function: the zero function if the generic point lies in the special fibre,
and otherwise the pullback of an element of the maximal ideal outside the prime under the generic
point. -/
private theorem exists_base_eq_closedPoint_iff_mem_zeroLocus :
    ∃ a : Γ(X, ⊤), ∀ x, toBase x = closedPoint R ↔ x ∈ X.zeroLocus {a} := by
  by_cases hη : toBase (genericPoint X) = closedPoint R
  · refine ⟨0, fun x ↦ iff_of_true (((genericPoint_specializes x).map
      toBase.continuous).mem_closed (isClosed_singleton_closedPoint R) hη) ?_⟩
    simp
  obtain ⟨π, hπ, hπη⟩ : ∃ π ∈ maximalIdeal R, π ∉ (toBase (genericPoint X)).asIdeal := by
    by_contra! h
    exact hη (PrimeSpectrum.ext (le_antisymm (le_maximalIdeal (toBase _).isPrime.ne_top) h))
  refine ⟨toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π), fun x ↦ ?_⟩
  rw [toBase.mem_zeroLocus_appTop_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact hπ
  -- The prime under `x` contains the one under the generic point, strictly as it contains `π`.
  have hle : (toBase (genericPoint X)).asIdeal ≤ (toBase x).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr
      ((genericPoint_specializes x).map toBase.continuous)
  rcases Ring.krullDimLE_one_iff.mp ‹_› _ (toBase x).isPrime with hmin | hmax
  · exact absurd (hmin.2 ⟨(toBase _).isPrime, bot_le⟩ hle h) hπη
  · exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal hmax)

variable [IsLocallyNoetherian X]

/-- **The irreducible components of the special fibre.** For an irreducible locally Noetherian
scheme over a local ring of dimension at most one, whose generic point does not lie in the special
fibre, the generic points of the irreducible components of the special fibre, that is, its points
maximal for the specialization order, are exactly the codimension-one points of `X` lying in the
special fibre. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.maximal_base_eq_closedPoint_iff
    (hη : toBase (genericPoint X) ≠ closedPoint R) {x : X} :
    Maximal (fun y ↦ toBase y = closedPoint R) x ↔
      toBase x = closedPoint R ∧ coheight x = 1 := by
  obtain ⟨a, ha⟩ := exists_base_eq_closedPoint_iff_mem_zeroLocus toBase
  have hη' := (ha _).not.mp hη
  simp only [ha]
  exact Scheme.maximal_mem_zeroLocus_iff hη'

/-- **The special fibre is the union of its irreducible components.** For an irreducible locally
Noetherian scheme over a local ring of dimension at most one, whose generic point does not lie in
the special fibre, the special fibre is the union of the closures of the codimension-one points of
`X` lying in it. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.biUnion_closure_eq_preimage_closedPoint
    (hη : toBase (genericPoint X) ≠ closedPoint R) :
    ⋃ η ∈ {η : CodimensionOnePoint X | toBase η = closedPoint R}, closure {(η : X)} =
      toBase ⁻¹' {closedPoint R} := by
  refine subset_antisymm (Set.iUnion₂_subset fun η hη' ↦
    toBase.closure_singleton_subset_preimage_closedPoint hη') fun x hx ↦ ?_
  obtain ⟨y, hy, hyx⟩ := toBase.exists_maximal_base_eq_closedPoint_specializes hx
  obtain ⟨hy', hcod⟩ := (toBase.maximal_base_eq_closedPoint_iff hη).mp hy
  exact Set.mem_biUnion (x := ⟨y, hcod⟩) hy' (specializes_iff_mem_closure.mp hyx)

/-- **A nonempty special fibre has an irreducible component.** For an irreducible locally
Noetherian scheme over a local ring of dimension at most one, whose generic point does not lie in
the special fibre, some codimension-one point of `X` lies in the special fibre as soon as the
special fibre is nonempty. It is nonempty if the scheme is universally closed over the local ring
(`TauCeti.nonempty_specialFiber`). -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.nonempty_setOf_base_eq_closedPoint
    [Nonempty (specialFiber R toBase).left] (hη : toBase (genericPoint X) ≠ closedPoint R) :
    {η : CodimensionOnePoint X | toBase η = closedPoint R}.Nonempty := by
  obtain ⟨x, hx⟩ := (nonempty_specialFiber_iff R toBase).mp inferInstance
  obtain ⟨y, hy, -⟩ := toBase.exists_maximal_base_eq_closedPoint_specializes hx
  obtain ⟨hy', hcod⟩ := (toBase.maximal_base_eq_closedPoint_iff hη).mp hy
  exact ⟨⟨y, hcod⟩, hy'⟩

end KrullDimLEOne

section DimensionLEOne

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]

/-- In a local ring whose nonzero primes are maximal, a nonzero element of the maximal ideal lies
in a prime ideal exactly when that prime is the maximal ideal. -/
theorem _root_.PrimeSpectrum.mem_asIdeal_iff_eq_closedPoint (p : PrimeSpectrum R) {π : R}
    (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) : π ∈ p.asIdeal ↔ p = closedPoint R := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hπ⟩
  have hne : p.asIdeal ≠ ⊥ := fun hbot ↦ hπ0 (Ideal.mem_bot.mp (hbot ▸ h))
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hne))

variable {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R))

/-- A point of a scheme over a local ring whose nonzero primes are maximal lies over the closed
point exactly when the pullback of a nonzero element `π` of the maximal ideal vanishes at it. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.base_eq_closedPoint_iff_mem_zeroLocus {π : R}
    (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) (x : X) :
    toBase x = closedPoint R ↔
      x ∈ X.zeroLocus {toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)} :=
  ((toBase x).mem_asIdeal_iff_eq_closedPoint hπ hπ0).symm.trans
    toBase.mem_zeroLocus_appTop_iff.symm

/-- The special fibre of a scheme over a local ring whose nonzero primes are maximal is the zero
locus of the pullback of a nonzero element of the maximal ideal. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.preimage_closedPoint_eq_zeroLocus {π : R}
    (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) :
    toBase ⁻¹' {closedPoint R} =
      X.zeroLocus {toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)} :=
  Set.ext fun x ↦ toBase.base_eq_closedPoint_iff_mem_zeroLocus hπ hπ0 x

section Irreducible

variable [IrreducibleSpace X]

omit [Ring.DimensionLEOne R] in
/-- The generic point of an irreducible scheme flat over a local domain which is not a field does
not lie in the special fibre. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.base_genericPoint_ne_closedPoint [IsDomain R]
    [Flat toBase] (hR : maximalIdeal R ≠ ⊥) : toBase (genericPoint X) ≠ closedPoint R := by
  rw [toBase.genericPoint_eq_of_flat, genericPoint_eq_bot_of_affine]
  intro h
  have h' : (⊥ : Ideal R) = maximalIdeal R := congrArg PrimeSpectrum.asIdeal h
  exact hR h'.symm

/-- If the generic point of an irreducible scheme over a local ring whose nonzero primes are maximal
does not lie in the special fibre, the pullback of a nonzero element of the maximal ideal is a
nonzero global function. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.appTop_ΓSpecIso_inv_ne_zero
    (hη : toBase (genericPoint X) ≠ closedPoint R) {π : R} (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) :
    toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π) ≠ 0 := by
  intro h
  apply hη
  rw [toBase.base_eq_closedPoint_iff_mem_zeroLocus hπ hπ0, h, Scheme.zeroLocus_singleton,
    Scheme.basicOpen_zero]
  simp

end Irreducible

variable [IsIntegral X]

/-- If the generic point of `X` does not lie in the special fibre, the pullback of a nonzero element
of the maximal ideal is a nonzero rational function. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.germToFunctionField_appTop_ne_zero
    (hη : toBase (genericPoint X) ≠ closedPoint R) {π : R} (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0) :
    X.germToFunctionField ⊤ (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π)) ≠ 0 :=
  (map_ne_zero_iff _ (X.germToFunctionField_injective ⊤)).mpr
    (toBase.appTop_ΓSpecIso_inv_ne_zero hη hπ hπ0)

variable [IsLocallyNoetherian X]

/-- If the generic point of `X` does not lie in the special fibre, the order of vanishing of the
pullback of a nonzero element `π` of the maximal ideal at a codimension-one point of `X` is positive
exactly when the point lies in the special fibre.
This order is the coefficient of the corresponding component of the special fibre in the divisor
of the pullback of `π`; when `R` is a discrete valuation ring and `π` is a uniformizer, it is the
multiplicity of that component in the special fibre. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ord_germToFunctionField_appTop_pos_iff
    (hη : toBase (genericPoint X) ≠ closedPoint R) {π : R} (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0)
    {x : X} (hx : coheight x = 1) :
    0 < X.ord (X.germToFunctionField ⊤ (toBase.appTop ((Scheme.ΓSpecIso (.of R)).inv π))) x ↔
      toBase x = closedPoint R := by
  rw [Scheme.ord_germToFunctionField_pos_iff (toBase.appTop_ΓSpecIso_inv_ne_zero hη hπ hπ0)
    trivial hx, toBase.base_eq_closedPoint_iff_mem_zeroLocus hπ hπ0]

end DimensionLEOne

section Noetherian

variable {R : Type u} [CommRing R] [IsLocalRing R] [Ring.DimensionLEOne R]
  {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsIntegral X] [IsNoetherian X]

/-- Let `X` be a Noetherian integral scheme over a local ring which is not a field and whose nonzero
primes are maximal, and let the generic point of `X` not lie in the special fibre. Then the special
fibre has finitely many irreducible components: only finitely many codimension-one points of `X` lie
in it. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.finite_setOf_base_eq_closedPoint
    (hR : maximalIdeal R ≠ ⊥) (hη : toBase (genericPoint X) ≠ closedPoint R) :
    {x : CodimensionOnePoint X | toBase x = closedPoint R}.Finite := by
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
  simp only [toBase.base_eq_closedPoint_iff_mem_zeroLocus hπ hπ0]
  exact SchemeWeilDivisor.finite_setOf_mem_zeroLocus (toBase.appTop_ΓSpecIso_inv_ne_zero hη hπ hπ0)

/-- **The divisor of a uniformizer is supported on the special fibre.** If the generic point of `X`
does not lie in the special fibre, the principal divisor of the pullback of a nonzero element `π` of
the maximal ideal is supported exactly on the codimension-one points of the special fibre, the
generic points of its irreducible components.
Together with `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.principalDivisor_ofMul_mk0_nonneg`
this is the decomposition `div_X(π) = ∑ᵢ mᵢ [Cᵢ]` with positive coefficients `mᵢ`; when `R` is a
discrete valuation ring and `π` is a uniformizer, these are the multiplicities of the components
of the special fibre. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.mem_support_principalDivisor_appTop
    (hη : toBase (genericPoint X) ≠ closedPoint R) {π : R} (hπ : π ∈ maximalIdeal R) (hπ0 : π ≠ 0)
    (x : CodimensionOnePoint X) :
    x ∈ ((WeilDivisor.OrderSystem.ofScheme X).principalDivisor (Additive.ofMul
        (Units.mk0 _ (toBase.germToFunctionField_appTop_ne_zero hη hπ hπ0)))).support ↔
      toBase x = closedPoint R := by
  rw [SchemeWeilDivisor.mem_support_principalDivisor_ofMul_mk0,
    toBase.base_eq_closedPoint_iff_mem_zeroLocus hπ hπ0]

end Noetherian

end TauCeti
