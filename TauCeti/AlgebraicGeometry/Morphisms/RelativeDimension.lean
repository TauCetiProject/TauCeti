/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
public import TauCeti.RingTheory.KrullDimension.Fiber
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.KrullDimension.ValuationRing
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Morphisms of relative dimension at most `d`

A morphism of schemes `f : X ⟶ Y` has relative dimension at most `d` if every scheme-theoretic
fibre `f.fiber y` has Krull dimension at most `d`. This is the fibrewise dimension bound in the
definition of a family of curves: a proper, flat, finitely presented morphism of relative
dimension at most one.

The fibre `f.fiber y` is homeomorphic to the set-theoretic fibre `f ⁻¹' {y}`, so the condition is
topological. It is invariant under isomorphisms and local on both the source and the target in
the Zariski topology. For a morphism locally of finite type it is stable under arbitrary base
change: the fibre of a base change at `y'` is the base change of the fibre at the image of `y'`
along the extension of residue fields, which does not change the Krull dimension of a scheme
locally of finite type over a field. Without a finiteness hypothesis the bound is not stable
under base change: `Spec K → Spec k` has relative dimension zero for every field extension
`K / k`, while `Spec (K ⊗[k] K)` can have positive dimension when `K / k` is transcendental.

Over a valuation ring `R`, a flat morphism `X ⟶ Spec R` locally of finite type has no fibre of
larger dimension than its generic fibre, so the generic fibre alone controls the relative
dimension. On an affine open `Spec A` of `X` this is the ring-level inequality
`dim (κ(p) ⊗[R] A) ≤ dim (Frac R ⊗[R] A)` (`Ideal.ringKrullDim_fiber_le_ringKrullDim_fiber_bot`).
The same holds over any integral base, by base change to valuation rings dominating its local rings.

Relative dimensions add up under composition of morphisms locally of finite type. The input is
the fibrewise dimension inequality: if `f : X ⟶ Y` is a morphism of relative dimension at most `d`
with `X` locally Noetherian, then `dim X ≤ dim Y + d`. On affine charts this is the bound
`dim S ≤ dim R + d` for a Noetherian algebra `S` over a ring `R` whose fibres `κ(p) ⊗[R] S` have
dimension at most `d`
(`ringKrullDim_le_ringKrullDim_add_of_ringKrullDim_fiber_le`). The fibre of `f ≫ g` over a point
`z` is the base change of `f` along the fibre of `g` over `z`, a scheme locally of finite type
over the field `κ(z)`, so the inequality bounds its dimension by `e + d`.

## Main declarations

* `TauCeti.AlgebraicGeometry.RelativeDimensionLE d f`: every fibre of `f` has Krull dimension at
  most `d`.
* `TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_topologicalKrullDim_preimage_le`: the
  condition in terms of set-theoretic fibres.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_inter_eq`: in a fibre of a morphism locally
  of finite type, a nonempty open part of an irreducible component has the dimension of the
  component.
* `TauCeti.AlgebraicGeometry.isOpenEmbedding_fiber`: the fibre of the restriction of a morphism
  to an open subscheme is an open subspace of the fibre of the morphism.
* `TauCeti.AlgebraicGeometry.RelativeDimensionLE.isZariskiLocalAtSource` and
  `TauCeti.AlgebraicGeometry.RelativeDimensionLE.isZariskiLocalAtTarget`: locality.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_isPullback`: for `f` locally of finite
  type, the fibres of a base change of `f` have the dimensions of the corresponding fibres of `f`.
* `TauCeti.AlgebraicGeometry.RelativeDimensionLE.of_isPullback`: stability under base change of
  morphisms locally of finite type.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_fiber_of_subsingleton`: the fibre of a morphism to
  a scheme with one point has the Krull dimension of the source
* `TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field`: over a field, the condition bounds
  the Krull dimension of the source, hence the coheight of every point
  (`TauCeti.AlgebraicGeometry.coheight_le_of_relativeDimensionLE_of_field`).
* `TauCeti.AlgebraicGeometry.relativeDimensionLE_SpecMap_iff`: for `Spec S ⟶ Spec R`, the
  condition bounds the Krull dimensions of the fibre rings `κ(p) ⊗[R] S`.
* `TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_topologicalKrullDim_preimage_genericPoint_le`:
  a flat morphism locally of finite type to the spectrum of a valuation ring has relative
  dimension at most `d` as soon as its generic fibre has dimension at most `d`.
* `TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_topologicalKrullDim_fiber_genericPoint_le`:
  the same for a flat morphism locally of finite type to any integral scheme.
* `TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE`: for a morphism of
  relative dimension at most `d` from a locally Noetherian scheme, `dim X ≤ dim Y + d`.
* `TauCeti.AlgebraicGeometry.RelativeDimensionLE.comp`: relative dimensions at most `d` and `e`
  compose to relative dimension at most `d + e` for morphisms locally of finite type.
* `AlgebraicGeometry.Scheme.Hom.coheight_le_add_of_relativeDimensionLE`,
  `AlgebraicGeometry.Scheme.Hom.coheight_le_add_of_krullDimLE`, and
  `AlgebraicGeometry.Scheme.Hom.coheight_le_add_one_of_krullDimLE`: point codimension bounds
  from `RelativeDimensionLE d` and a finite Krull-dimension bound on the base.

## References

* [Stacks Project, Tag 02NI](https://stacks.math.columbia.edu/tag/02NI)
* [Stacks Project, Tag 0C59](https://stacks.math.columbia.edu/tag/0C59)
* [Stacks Project, Tag 00OM](https://stacks.math.columbia.edu/tag/00OM), the local form of the
  fibrewise dimension inequality
-/

public section

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

universe u

/-- A morphism of schemes `f : X ⟶ Y` has relative dimension at most `d` if every
scheme-theoretic fibre `f.fiber y` has Krull dimension at most `d`. -/
class RelativeDimensionLE (d : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  topologicalKrullDim_fiber_le (y : Y) : topologicalKrullDim (f.fiber y) ≤ d

variable {d e : ℕ} {X Y Z : Scheme.{u}}

/-- A morphism has relative dimension at most `d` if and only if every set-theoretic fibre has
Krull dimension at most `d`. -/
theorem relativeDimensionLE_iff_topologicalKrullDim_preimage_le (f : X ⟶ Y) :
    RelativeDimensionLE d f ↔ ∀ y : Y, topologicalKrullDim (f ⁻¹' {y}) ≤ d := by
  simp_rw [← (f.fiberHomeo _).isHomeomorph.topologicalKrullDim_eq]
  exact ⟨fun h ↦ h.topologicalKrullDim_fiber_le, fun h ↦ ⟨h⟩⟩

/-- Every set-theoretic fibre of a morphism of relative dimension at most `d` has Krull dimension
at most `d`. -/
theorem RelativeDimensionLE.topologicalKrullDim_preimage_le (f : X ⟶ Y) [RelativeDimensionLE d f]
    (y : Y) : topologicalKrullDim (f ⁻¹' {y}) ≤ d :=
  (relativeDimensionLE_iff_topologicalKrullDim_preimage_le f).mp ‹_› y

/-- A morphism of relative dimension at most `d` has relative dimension at most every `e ≥ d`. -/
theorem RelativeDimensionLE.mono (f : X ⟶ Y) [RelativeDimensionLE d f] (hde : d ≤ e) :
    RelativeDimensionLE e f :=
  ⟨fun y ↦ (topologicalKrullDim_fiber_le y).trans (mod_cast hde)⟩

/-- In a fibre of a morphism locally of finite type, a nonempty open part of an irreducible
component has the dimension of the component. -/
theorem topologicalKrullDim_fiber_inter_eq (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y) :
    ∀ C ∈ irreducibleComponents (f.fiber y), ∀ U : Set (f.fiber y), IsOpen U →
      (C ∩ U).Nonempty → topologicalKrullDim ↥(C ∩ U) = topologicalKrullDim C := by
  intro C hC U hU hCU
  have : LocallyOfFiniteType (f.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField y)))
  exact topologicalKrullDim_inter_eq_of_locallyOfFiniteType (K := Y.residueField y)
    (f.fiberToSpecResidueField y) hC.1 (isClosed_of_mem_irreducibleComponents C hC) hU hCU

/-- The fibre over `y` of the restriction of `f` along an open immersion `i` is an open subspace
of the scheme-theoretic fibre of `f` over `y`. -/
theorem isOpenEmbedding_fiber (i : Z ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y) (y : Y) :
    IsOpenEmbedding ((f.fiberHomeo y).symm ∘ (f ⁻¹' {y}).restrictPreimage i) :=
  (f.fiberHomeo y).symm.isOpenEmbedding.comp (i.isOpenEmbedding.restrictPreimage _)

/-- Precomposing with an embedding restricts a fibre to a subspace of that fibre. -/
private theorem topologicalKrullDim_preimage_comp_le (i : Z ⟶ X) (hi : IsEmbedding i)
    (f : X ⟶ Y) (y : Y) :
    topologicalKrullDim ((i ≫ f) ⁻¹' {y}) ≤ topologicalKrullDim (f ⁻¹' {y}) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  exact (hi.restrictPreimage (f ⁻¹' {y})).isInducing.topologicalKrullDim_le

/-- Precomposing with an embedding whose range contains the fibre over `y` does not change that
fibre. -/
private theorem topologicalKrullDim_preimage_comp_eq (i : Z ⟶ X) (hi : IsEmbedding i)
    (f : X ⟶ Y) (y : Y) (hy : f ⁻¹' {y} ⊆ Set.range i) :
    topologicalKrullDim ((i ≫ f) ⁻¹' {y}) = topologicalKrullDim (f ⁻¹' {y}) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  refine IsHomeomorph.topologicalKrullDim_eq _ <| isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨hi.restrictPreimage (f ⁻¹' {y}), fun x ↦ ?_⟩
  obtain ⟨z, hz⟩ := hy x.property
  exact ⟨⟨z, by simp [hz]⟩, Subtype.ext hz⟩

/-- Precomposing with a preimmersion, such as an open or closed immersion, preserves the bound on
the relative dimension. -/
instance RelativeDimensionLE.isPreimmersion_comp (i : Z ⟶ X) [IsPreimmersion i] (f : X ⟶ Y)
    [RelativeDimensionLE d f] : RelativeDimensionLE d (i ≫ f) :=
  (relativeDimensionLE_iff_topologicalKrullDim_preimage_le _).mpr fun y ↦
    (topologicalKrullDim_preimage_comp_le i i.isEmbedding f y).trans
      (topologicalKrullDim_preimage_le f y)

/-- Postcomposing with a morphism that is injective on points does not change the relative
dimension. -/
theorem relativeDimensionLE_comp_iff_of_injective (f : X ⟶ Y) (g : Y ⟶ Z)
    (hg : Function.Injective g) : RelativeDimensionLE d (f ≫ g) ↔ RelativeDimensionLE d f := by
  have hpre (y : Y) : (f ≫ g) ⁻¹' {g y} = f ⁻¹' {y} := by
    ext x
    simp [hg.eq_iff]
  simp_rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
  refine ⟨fun h y ↦ hpre y ▸ h (g y), fun h z ↦ ?_⟩
  by_cases hz : z ∈ Set.range g
  · obtain ⟨y, rfl⟩ := hz
    exact hpre y ▸ h y
  · have : IsEmpty ((f ≫ g) ⁻¹' {z}) := ⟨fun x ↦ hz ⟨f x, by simpa using x.property⟩⟩
    exact (topologicalKrullDim_zero_of_discreteTopology _).trans (mod_cast d.zero_le)

/-- Postcomposing with a preimmersion, such as an open or closed immersion, preserves the bound on
the relative dimension. -/
instance RelativeDimensionLE.comp_isPreimmersion (f : X ⟶ Y) [RelativeDimensionLE d f]
    (g : Y ⟶ Z) [IsPreimmersion g] : RelativeDimensionLE d (f ≫ g) :=
  (relativeDimensionLE_comp_iff_of_injective f g g.isEmbedding.injective).mpr ‹_›

/-- A locally quasi-finite morphism, such as a finite morphism or an immersion, has relative
dimension zero: its fibres are discrete. -/
instance (priority := low) RelativeDimensionLE.of_locallyQuasiFinite (f : X ⟶ Y)
    [LocallyQuasiFinite f] : RelativeDimensionLE 0 f := by
  refine (relativeDimensionLE_iff_topologicalKrullDim_preimage_le f).mpr fun y ↦ ?_
  have := isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton y)
  exact_mod_cast topologicalKrullDim_zero_of_discreteTopology _

/-- Having relative dimension at most `d` is invariant under isomorphisms of arrows. -/
instance RelativeDimensionLE.respectsIso (d : ℕ) :
    MorphismProperty.RespectsIso (@RelativeDimensionLE.{u} d) :=
  MorphismProperty.RespectsIso.mk _ (fun e f (_ : RelativeDimensionLE d f) ↦
    RelativeDimensionLE.isPreimmersion_comp e.hom f)
    (fun e f (_ : RelativeDimensionLE d f) ↦
      RelativeDimensionLE.comp_isPreimmersion f e.hom)

/-- Having relative dimension at most `d` is local on the source. -/
instance RelativeDimensionLE.isZariskiLocalAtSource (d : ℕ) :
    IsZariskiLocalAtSource (@RelativeDimensionLE.{u} d) := by
  refine .mk' (fun f U hf ↦ ?_) fun f ι U hU hf ↦ ?_
  · have : RelativeDimensionLE d f := hf
    exact RelativeDimensionLE.isPreimmersion_comp U.ι f
  refine (relativeDimensionLE_iff_topologicalKrullDim_preimage_le f).mpr fun y ↦ ?_
  rw [topologicalKrullDim_eq_iSup_preimage_of_isOpenEmbedding (f ⁻¹' {y}) (fun i ↦ (U i).ι)
    (fun i ↦ (U i).ι.isOpenEmbedding) ?_]
  swap
  · intro x _
    have hx : x ∈ iSup U := by simp [hU]
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  refine iSup_le fun i ↦ ?_
  have := hf i
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base]
  exact topologicalKrullDim_preimage_le _ y

/-- Having relative dimension at most `d` is local on the target. -/
instance RelativeDimensionLE.isZariskiLocalAtTarget (d : ℕ) :
    IsZariskiLocalAtTarget (@RelativeDimensionLE.{u} d) := by
  refine .mk' (fun f U (_ : RelativeDimensionLE d f) ↦ ?_) fun f ι U hU hf ↦ ?_
  · rw [← relativeDimensionLE_comp_iff_of_injective _ U.ι U.ι.isEmbedding.injective,
      morphismRestrict_ι]
    infer_instance
  refine (relativeDimensionLE_iff_topologicalKrullDim_preimage_le f).mpr fun y ↦ ?_
  have hy : y ∈ iSup U := by
    rw [hU]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  have : RelativeDimensionLE d ((f ⁻¹ᵁ U i).ι ≫ f) := by
    rw [← morphismRestrict_ι, relativeDimensionLE_comp_iff_of_injective _ _
      (U i).ι.isEmbedding.injective]
    exact hf i
  rw [← topologicalKrullDim_preimage_comp_eq (f ⁻¹ᵁ U i).ι (f ⁻¹ᵁ U i).ι.isEmbedding f y
    fun x hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hi]
  exact topologicalKrullDim_preimage_le _ y

/-- **Fibre dimension under base change.** For a cartesian square with `f` locally of finite
type, the fibre of the base change `snd` over `y` has the Krull dimension of the fibre of `f`
over `g y`. -/
theorem topologicalKrullDim_fiber_of_isPullback {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [LocallyOfFiniteType f] (y : Y) :
    topologicalKrullDim (snd.fiber y) = topologicalKrullDim (f.fiber (g y)) := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (g y)) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Z.fromSpecResidueField (g y))))
  let := (g.residueFieldMap y).hom.toAlgebra
  -- The fibre of `snd` at `y` is the base change of the fibre of `f` at `g y` along the
  -- extension of residue fields `κ(g y) → κ(y)`. The pullback square of Mathlib's
  -- `isPullback_fiberToSpecResidueField_of_isPullback` has `snd.fiber y` as its corner, since
  -- `Scheme.Hom.fiber` is defined as that pullback.
  exact ((isPullback_fiberToSpecResidueField_of_isPullback h y).isoPullback.hom.homeomorph
    |>.isHomeomorph.topologicalKrullDim_eq).trans <|
    topologicalKrullDim_pullback_Spec_map_of_field (K := Z.residueField (g y))
      (L := Y.residueField y) (f.fiberToSpecResidueField (g y))

/-- Having relative dimension at most `d` is stable under base change of morphisms locally of
finite type. -/
theorem RelativeDimensionLE.of_isPullback {P : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [LocallyOfFiniteType f]
    [RelativeDimensionLE d f] : RelativeDimensionLE d snd :=
  ⟨fun y ↦ (topologicalKrullDim_fiber_of_isPullback h y).trans_le
    (topologicalKrullDim_fiber_le (g y))⟩

/-- The base change `pullback.snd f g` of a morphism `f` locally of finite type has relative
dimension at most that of `f`. -/
instance RelativeDimensionLE.pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) [LocallyOfFiniteType f]
    [RelativeDimensionLE d f] : RelativeDimensionLE d (pullback.snd f g) :=
  .of_isPullback (.of_hasPullback f g)

/-- The base change `pullback.fst f g` of a morphism `g` locally of finite type has relative
dimension at most that of `g`. -/
instance RelativeDimensionLE.pullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [LocallyOfFiniteType g]
    [RelativeDimensionLE d g] : RelativeDimensionLE d (pullback.fst f g) :=
  .of_isPullback (IsPullback.of_hasPullback f g).flip

/-- The morphism `Spec S ⟶ Spec R` induced by an `R`-algebra `S` has relative dimension at most `d`
if and only if every fibre ring `κ(p) ⊗[R] S` has Krull dimension at most `d`. -/
theorem relativeDimensionLE_SpecMap_iff (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    RelativeDimensionLE d (Spec.map (CommRingCat.ofHom (algebraMap R S))) ↔
      ∀ (p : Ideal R) [p.IsPrime], ringKrullDim (p.Fiber S) ≤ d := by
  have hdim := topologicalKrullDim_preimage_SpecMap_eq_ringKrullDim_fiber R S
  rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
  refine ⟨fun h p _ ↦ (hdim ⟨p, ‹_›⟩).symm.trans_le (h ⟨p, ‹_›⟩), fun h p ↦ ?_⟩
  have := p.isPrime
  exact (hdim p).trans_le (h p.asIdeal)

/-- **Fibre dimensions over a valuation ring.** A flat morphism `f : X ⟶ Spec R` locally of finite
type, for `R` a valuation ring, has relative dimension at most `d` if and only if its generic
fibre has Krull dimension at most `d`: no fibre of `f` is larger than the generic fibre. -/
theorem relativeDimensionLE_iff_topologicalKrullDim_preimage_genericPoint_le {R : Type u}
    [CommRing R] [IsDomain R] [ValuationRing R] (f : X ⟶ Spec (.of R)) [Flat f]
    [LocallyOfFiniteType f] :
    RelativeDimensionLE d f ↔ topologicalKrullDim (f ⁻¹' {genericPoint (Spec (.of R))}) ≤ d := by
  refine ⟨fun _ ↦ RelativeDimensionLE.topologicalKrullDim_preimage_le f _, fun h ↦ ?_⟩
  -- Over an affine open `U` of `X`, with `A = Γ(X, U)`, the generic fibre of `Spec A ⟶ Spec R`
  -- embeds into that of `f`, and it bounds every other fibre of `Spec A ⟶ Spec R` by the
  -- ring-level theorem.
  refine IsZariskiLocalAtSource.of_iSup_eq_top _ (iSup_affineOpens_eq_top X) fun U ↦ ?_
  have hU : IsAffineOpen (U : X.Opens) := U.property
  let := f.sectionsAlgebra U
  have hφ := f.fromSpec_toSpec hU
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) := hφ ▸ inferInstance
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) :=
    hφ ▸ inferInstance
  have : Algebra.FiniteType R Γ(X, U) := RingHom.finiteType_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ‹_›
  have : Module.Flat R Γ(X, U) := RingHom.flat_algebraMap_iff.mp <|
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹_›
  have hgen : ringKrullDim ((⊥ : Ideal R).Fiber Γ(X, U)) ≤ d := by
    have hη : genericPoint (Spec (.of R)) = (⊥ : PrimeSpectrum R) := genericPoint_eq_bot_of_affine _
    rw [hη] at h
    refine (topologicalKrullDim_preimage_SpecMap_eq_ringKrullDim_fiber R Γ(X, U) ⊥).symm.trans_le
      (le_trans ?_ h)
    rw [← hφ]
    exact topologicalKrullDim_preimage_comp_le hU.fromSpec hU.fromSpec.isEmbedding f _
  rw [← hU.isoSpec_hom_fromSpec, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso (@RelativeDimensionLE d), hφ]
  exact (relativeDimensionLE_SpecMap_iff R Γ(X, U)).mpr fun p _ ↦
    (p.ringKrullDim_fiber_le_ringKrullDim_fiber_bot).trans hgen

/-- **No fibre of a flat morphism is larger than the generic one.** A flat morphism `f : X ⟶ S`
locally of finite type to an integral scheme has relative dimension at most `d` exactly when its
generic fibre has dimension at most `d`. Over a valuation ring this is
`TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_topologicalKrullDim_preimage_genericPoint_le`. -/
theorem relativeDimensionLE_iff_topologicalKrullDim_fiber_genericPoint_le {S : Scheme.{u}}
    [IsIntegral S] (f : X ⟶ S) [Flat f] [LocallyOfFiniteType f] :
    RelativeDimensionLE d f ↔ topologicalKrullDim (f.fiber (genericPoint S)) ≤ d := by
  refine ⟨fun h ↦ h.topologicalKrullDim_fiber_le _, fun h ↦ ⟨fun y ↦ ?_⟩⟩
  -- A valuation ring `A` of the function field dominates the local ring at `y`, and by base change
  -- to `A` it suffices to treat valuation rings.
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    (algebraMap (S.presheaf.stalk y) S.functionField)
  let φ : S.presheaf.stalk y →+* A := (algebraMap _ S.functionField).codRestrict A.toSubring hA
  have hφ : Function.Injective φ := fun a b hab ↦
    IsFractionRing.injective _ S.functionField (congrArg Subtype.val hab)
  let g : Spec (.of A) ⟶ S := Spec.map (CommRingCat.ofHom φ) ≫ S.fromSpecStalk y
  have : IsDominant (Spec.map (CommRingCat.ofHom φ)) :=
    ⟨RingHom.denseRange_comap_of_injective _ hφ⟩
  have : IsDominant g := inferInstance
  let z : Spec (.of A) := IsLocalRing.closedPoint A
  have hz : g z = y := by
    have : Spec.map (CommRingCat.ofHom φ) z = IsLocalRing.closedPoint (S.presheaf.stalk y) :=
      IsLocalRing.comap_closedPoint φ
    rw [Scheme.Hom.comp_apply, this, Scheme.fromSpecStalk_closedPoint]
  have hP := IsPullback.of_hasPullback f g
  have : RelativeDimensionLE d (Limits.pullback.snd f g) := by
    rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_genericPoint_le,
      ← ((Limits.pullback.snd f g).fiberHomeo _).isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_fiber_of_isPullback hP, g.genericPoint_eq_of_isDominant]
    exact h
  rw [← hz, ← topologicalKrullDim_fiber_of_isPullback hP]
  exact this.topologicalKrullDim_fiber_le z

/-- A morphism `Spec S ⟶ Spec R` of relative dimension at most `d`, with `S` Noetherian, satisfies
`dim S ≤ dim R + d`. -/
private theorem ringKrullDim_le_add_of_relativeDimensionLE {R S : CommRingCat.{u}}
    [IsNoetherianRing S] (φ : R ⟶ S) [RelativeDimensionLE d (Spec.map φ)] :
    ringKrullDim S ≤ ringKrullDim R + d := by
  let := φ.hom.toAlgebra
  -- `φ` is `CommRingCat.ofHom (algebraMap R S)` up to structure eta.
  exact ringKrullDim_le_ringKrullDim_add_of_ringKrullDim_fiber_le
    ((relativeDimensionLE_SpecMap_iff R S).mp ‹RelativeDimensionLE d (Spec.map φ)›)

/-- If `f : X ⟶ Y` is a morphism of relative dimension at most `d` from a locally Noetherian
scheme, then the Krull dimension of `X` is at most the Krull dimension of `Y` plus `d`. -/
theorem topologicalKrullDim_le_add_of_relativeDimensionLE [IsLocallyNoetherian X]
    (f : X ⟶ Y) [RelativeDimensionLE d f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y + d := by
  -- Around every point of `X`, choose an affine open `V` mapping into an affine open `U` of `Y`.
  have (x : X) : ∃ (U : Y.Opens) (V : X.Opens), IsAffineOpen U ∧ IsAffineOpen V ∧ x ∈ V ∧
      V ≤ f ⁻¹ᵁ U := by
    obtain ⟨U, hU, hxU, -⟩ :=
      Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (U := ⊤) (x := f x) (by simp)
    obtain ⟨V, hV, hxV, hVU⟩ :=
      Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (U := f ⁻¹ᵁ U) (x := x) hxU
    exact ⟨U, V, hU, hV, hxV, hVU⟩
  choose U V hU hV hxV hVU using this
  rw [topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun x ↦ (hV x).fromSpec)
    (fun x ↦ (hV x).fromSpec.isOpenEmbedding) fun x ↦ ⟨x, (hV x).range_fromSpec.symm ▸ hxV x⟩]
  refine iSup_le fun x ↦ ?_
  have : RelativeDimensionLE d (Spec.map (f.appLE (U x) (V x) (hVU x))) := by
    rw [← relativeDimensionLE_comp_iff_of_injective _ (hU x).fromSpec
      (hU x).fromSpec.isEmbedding.injective, IsAffineOpen.SpecMap_appLE_fromSpec f (hU x) (hV x)]
    infer_instance
  have := IsLocallyNoetherian.component_noetherian ⟨V x, hV x⟩
  -- The underlying space of `Spec R` is `PrimeSpectrum R` by definition.
  calc topologicalKrullDim (Spec Γ(X, V x))
      = ringKrullDim Γ(X, V x) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ ≤ ringKrullDim Γ(Y, U x) + d :=
      ringKrullDim_le_add_of_relativeDimensionLE (f.appLE (U x) (V x) (hVU x))
    _ = topologicalKrullDim (Spec Γ(Y, U x)) + d :=
      congrArg (· + (d : WithBot ℕ∞)) (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm
    _ ≤ topologicalKrullDim Y + d := by
      gcongr
      exact (hU x).fromSpec.isEmbedding.isInducing.topologicalKrullDim_le

/-- If `f : X ⟶ Y` and `g : Y ⟶ Z` are locally of finite type of relative dimensions at most `d`
and `e`, then `f ≫ g` has relative dimension at most `d + e`. -/
instance RelativeDimensionLE.comp (f : X ⟶ Y) (g : Y ⟶ Z) [LocallyOfFiniteType f]
    [LocallyOfFiniteType g] [RelativeDimensionLE d f] [RelativeDimensionLE e g] :
    RelativeDimensionLE (d + e) (f ≫ g) := by
  refine ⟨fun z ↦ ?_⟩
  -- The fibre of `f ≫ g` over `z` is the base change of `f` along the fibre of `g` over `z`,
  -- which is locally of finite type over the field `κ(z)`, hence locally Noetherian.
  have : LocallyOfFiniteType (g.fiberToSpecResidueField z) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd g (Z.fromSpecResidueField z)))
  have : IsLocallyNoetherian (g.fiber z) :=
    LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField z)
  have : IsLocallyNoetherian (pullback f (g.fiberι z)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (g.fiberι z))
  -- `Scheme.Hom.fiber` is defined as the pullback along `Z.fromSpecResidueField z`.
  refine ((pullbackRightPullbackFstIso g (Z.fromSpecResidueField z) f).hom.homeomorph
    |>.isHomeomorph.topologicalKrullDim_eq).symm.trans_le <|
    (topologicalKrullDim_le_add_of_relativeDimensionLE (d := d)
      (pullback.snd f (g.fiberι z))).trans ?_
  rw [add_comm d e, Nat.cast_add]
  gcongr
  exact topologicalKrullDim_fiber_le z

/-- The fibre over a point outside the range is empty, so its dimension is bottom. -/
theorem topologicalKrullDim_fiber_eq_bot_of_notMem_range (f : X ⟶ Y) {y : Y}
    (hy : y ∉ Set.range f) : topologicalKrullDim (f.fiber y) = ⊥ := by
  refine topologicalKrullDim_eq_bot_iff.mpr ((f.fiberHomeo y).toEquiv.isEmpty_congr.mpr ?_)
  exact Set.isEmpty_coe_sort.mpr (Set.preimage_singleton_eq_empty.mpr hy)

/-- The fibre of a morphism to a scheme with one point has the Krull dimension of the source. This
holds in particular over a field. -/
theorem topologicalKrullDim_fiber_of_subsingleton {S : Scheme.{u}} [Subsingleton S] (f : X ⟶ S)
    (y : S) : topologicalKrullDim (f.fiber y) = topologicalKrullDim X := by
  have hy : f ⁻¹' {y} = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim (f x) y
  rw [(f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq, hy]
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

/-- A scheme over a field has relative dimension at most `d` over it if and only if its Krull
dimension is at most `d`. -/
theorem relativeDimensionLE_iff_of_field {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) :
    RelativeDimensionLE d f ↔ topologicalKrullDim X ≤ d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun y ↦ (topologicalKrullDim_fiber_of_subsingleton f y).trans_le h⟩⟩
  obtain ⟨y⟩ : Nonempty (Spec (.of K)) := inferInstance
  exact (topologicalKrullDim_fiber_of_subsingleton f y).symm.trans_le
    (h.topologicalKrullDim_fiber_le y)

/-- Every point of a scheme of relative dimension at most `d` over a field has coheight at most
`d`. -/
theorem coheight_le_of_relativeDimensionLE_of_field {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [RelativeDimensionLE d f] (x : X) : Order.coheight x ≤ d := by
  exact_mod_cast (coheight_le_topologicalKrullDim x).trans
    ((relativeDimensionLE_iff_of_field f).mp inferInstance)

/-- A bound on the coheight of every point bounds the relative dimension over a field. -/
theorem relativeDimensionLE_of_forall_coheight_le_of_field {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) (h : ∀ x : X, Order.coheight x ≤ d) : RelativeDimensionLE d f :=
  (relativeDimensionLE_iff_of_field f).mpr (by
    exact_mod_cast TauCeti.topologicalKrullDim_le_of_forall_coheight_le h)

/-- A codimension-one point of a scheme of dimension at most one over a field is closed. -/
theorem CodimensionOnePoint.isClosed_singleton_of_relativeDimensionLE {K : Type u} [Field K]
    (x : CodimensionOnePoint X) (f : X ⟶ Spec (.of K)) [RelativeDimensionLE 1 f] :
    IsClosed {(x : X)} :=
  isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (coheight_le_of_relativeDimensionLE_of_field (d := 1) f) x.property

/-- In relative dimension at most one over a field, a codimension-one point cannot
specialize to a distinct point. -/
theorem CodimensionOnePoint.not_specializes_of_ne_of_relativeDimensionLE {K : Type u} [Field K]
    (y : CodimensionOnePoint X) (f : X ⟶ Spec (.of K)) [RelativeDimensionLE 1 f]
    {x : X} (h : (y : X) ≠ x) : ¬ (y : X) ⤳ x := by
  rw [specializes_iff_mem_closure, (y.isClosed_singleton_of_relativeDimensionLE f).closure_eq]
  exact Ne.symm h

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- Every point of a locally Noetherian scheme of relative dimension at most `d` over a scheme of
Krull dimension at most `e` has codimension at most `d + e`. -/
theorem coheight_le_add_of_relativeDimensionLE {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Y) {d : ℕ} [TauCeti.AlgebraicGeometry.RelativeDimensionLE d f]
    {e : ℕ} (hY : topologicalKrullDim Y ≤ e) (x : X) :
    Order.coheight x ≤ d + e := by
  have hx : (Order.coheight x : WithBot ℕ∞) ≤ ((d + e : ℕ) : WithBot ℕ∞) :=
    (TauCeti.coheight_le_topologicalKrullDim x).trans
      ((TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
        (d := d) f).trans
        ((add_le_add_left hY _).trans_eq (by rw [Nat.cast_add, add_comm])))
  exact_mod_cast hx

/-- Every point of a locally Noetherian scheme of relative dimension at most `d` over a ring of
Krull dimension at most `e` has codimension at most `d + e`. -/
theorem coheight_le_add_of_krullDimLE {R : Type u} [CommRing R] (e : ℕ)
    [Ring.KrullDimLE e R] {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsLocallyNoetherian X]
    {d : ℕ} [TauCeti.AlgebraicGeometry.RelativeDimensionLE d toBase] (x : X) :
    Order.coheight x ≤ d + e :=
  toBase.coheight_le_add_of_relativeDimensionLE
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le
      (Order.KrullDimLE.krullDim_le (n := e) (α := PrimeSpectrum R))) x

/-- Every point of a locally Noetherian scheme of relative dimension at most `d` over a ring of
Krull dimension at most one has codimension at most `d + 1`. -/
theorem coheight_le_add_one_of_krullDimLE {R : Type u} [CommRing R] [Ring.KrullDimLE 1 R]
    {X : Scheme.{u}} (toBase : X ⟶ Spec (.of R)) [IsLocallyNoetherian X]
    {d : ℕ} [TauCeti.AlgebraicGeometry.RelativeDimensionLE d toBase] (x : X) :
    Order.coheight x ≤ d + 1 :=
  toBase.coheight_le_add_of_krullDimLE 1 x

end AlgebraicGeometry.Scheme.Hom
