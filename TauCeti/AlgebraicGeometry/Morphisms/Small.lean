/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
import TauCeti.AlgebraicGeometry.Morphisms.CodimensionOne.Basic
import TauCeti.Topology.Sober

/-!
# Small morphisms and divisorial morphisms

The exceptional locus of a morphism of schemes `f : X ⟶ Y`
(`AlgebraicGeometry.Scheme.Hom.exceptionalLocus`) is the closed set of points of `X` lying over the
centre of `f`, the complement of the largest open of `Y` over which `f` is an isomorphism. The
morphism is *small* when every point of its exceptional locus has codimension at least two in `X`,
and *divisorial* when its exceptional locus contains a point of codimension one, the generic point
of a prime divisor. A small morphism is not divisorial, and small morphisms are stable under
composition. No hypothesis on the morphisms is needed for this. Conversely, if `f ≫ g` is small
and `f` is surjective onto a reduced scheme, then `f` and `g` are small.

A small morphism is an isomorphism over every point of its image which has codimension at most one
in the target. If it is surjective, it is therefore a bijection on prime divisors and, for
irreducible schemes, an isomorphism on generic stalks. If the generic points of `X` lie over the iso
locus of `f`, then `f` is either small or divisorial.

For modifications, which are either small or divisorial when the source is locally Noetherian, see
`TauCeti.AlgebraicGeometry.Morphisms.Modification.Small`.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsSmall f`: every exceptional point has codimension at least two.
* `TauCeti.AlgebraicGeometry.IsDivisorial f`: some exceptional point has codimension one.
* `AlgebraicGeometry.Scheme.Hom.codimensionOnePointEquivOfIsSmall f`: for `f` small and surjective,
  the bijection between prime divisors of the source and of the target.

## Main results

* `TauCeti.AlgebraicGeometry.IsSmall.comp` and `TauCeti.AlgebraicGeometry.IsSmall.of_comp`: a
  composite of small morphisms is small, and if `f ≫ g` is small with `f` surjective onto a reduced
  scheme, then `f` is small.
* `TauCeti.AlgebraicGeometry.IsSmall.not_isDivisorial`: a small morphism is not divisorial.
* `AlgebraicGeometry.Scheme.Hom.isSmall_iff_not_isDivisorial_of_genericPoints_subset`: if the
  generic points of `X` lie over the iso locus of `f`, then `f` is small exactly when it is not
  divisorial.
* `AlgebraicGeometry.Scheme.Hom.apply_mem_isoLocus_of_isSmall_of_coheight_le_one`: a small morphism
  is an isomorphism near every point of its image of codimension at most one in the target.
* `AlgebraicGeometry.Scheme.Hom.mem_isoLocus_of_isSmall_of_coheight_le_one`: a surjective small
  morphism is an isomorphism near every point of codimension at most one in the target.
* `AlgebraicGeometry.Scheme.Hom.isIso_functionFieldMap_of_isSmall`: a dominant small morphism of
  irreducible schemes induces an isomorphism of generic stalks.
* `AlgebraicGeometry.Scheme.Hom.isSmall_comp_iff`: for `f` surjective onto a reduced scheme, `f ≫ g`
  is small exactly when `f` and `g` are.
* `AlgebraicGeometry.Scheme.Hom.notMem_exceptionalLocus_of_isSmall`: the exceptional locus of a
  small morphism contains no generic point of a prime divisor.

## References

* B. Bhatt, L. Ma, Z. Patakfalvi, K. Schwede, K. Tucker, J. Waldron, J. Witaszek, *Globally
  +-regular varieties and the minimal model program for threefolds in mixed characteristic*,
  [arXiv:2012.15801](https://arxiv.org/abs/2012.15801), Definition 2.24.
-/

public section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- A morphism of schemes `f : X ⟶ Y` is *small* if every point of its exceptional locus, that is,
every point of `X` whose image lies outside the largest open of `Y` over which `f` is an
isomorphism, has codimension at least two in `X`. -/
@[mk_iff]
class IsSmall (f : X ⟶ Y) : Prop where
  two_le_coheight (f) : ∀ x ∈ f.exceptionalLocus, 2 ≤ coheight x

/-- A morphism of schemes is *divisorial* if its exceptional locus contains a point of codimension
one, that is, the generic point of a prime divisor. -/
@[mk_iff]
class IsDivisorial (f : X ⟶ Y) : Prop where
  exists_coheight_eq_one (f) : ∃ x ∈ f.exceptionalLocus, coheight x = 1

/-- An isomorphism is small. -/
instance (priority := 100) IsSmall.of_isIso (f : X ⟶ Y) [IsIso f] : IsSmall f where
  two_le_coheight := by simp

/-- A composite of small morphisms is small. -/
instance IsSmall.comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsSmall f] [IsSmall g] : IsSmall (f ≫ g) where
  two_le_coheight x hx := by
    by_cases hf : x ∈ f.exceptionalLocus
    · exact IsSmall.two_le_coheight f x hf
    · rw [f.mem_exceptionalLocus_iff, not_not] at hf
      rw [← f.coheight_apply_of_mem_isoLocus hf]
      exact IsSmall.two_le_coheight g _ <|
        (f.exceptionalLocus_comp_subset g hx).resolve_left (by simpa using hf)

/-- Smallness is invariant under isomorphism. -/
instance IsSmall.respectsIso :
    MorphismProperty.RespectsIso (fun _ _ f ↦ IsSmall f : MorphismProperty Scheme.{u}) :=
  .mk _ (fun _ _ _ ↦ inferInstance) fun _ _ _ ↦ inferInstance

/-- Divisoriality is invariant under isomorphism. -/
instance IsDivisorial.respectsIso :
    MorphismProperty.RespectsIso (fun _ _ f ↦ IsDivisorial f : MorphismProperty Scheme.{u}) := by
  refine .mk _ (fun e f hf ↦ ?_) fun e f hf ↦ ?_
  · obtain ⟨y, hy, hy1⟩ := hf
    have h := e.inv.exceptionalLocus_comp_subset (e.hom ≫ f) (by simpa using hy)
    exact ⟨e.inv y, by simpa using h, (e.inv.isOpenEmbedding.coheight_eq e.inv).trans hy1⟩
  · obtain ⟨x, hx, hx1⟩ := hf
    have h := (f ≫ e.hom).exceptionalLocus_comp_subset e.inv (by simpa using hx)
    exact ⟨x, by simpa using h, hx1⟩

/-- Small morphisms contain identities and are stable under composition. -/
instance IsSmall.isMultiplicative :
    MorphismProperty.IsMultiplicative (fun _ _ f ↦ IsSmall f : MorphismProperty Scheme.{u}) where
  id_mem _ := .of_isIso _
  comp_mem f g _ _ := .comp f g

/-- A small morphism is not divisorial. -/
theorem IsSmall.not_isDivisorial (f : X ⟶ Y) [IsSmall f] : ¬ IsDivisorial f := by
  rintro ⟨x, hx, h⟩
  have := h ▸ IsSmall.two_le_coheight f x hx
  norm_num at this

/-- If a composite `f ≫ g` is small and `f` is surjective onto a reduced scheme, for instance a
modification of a reduced scheme, then `f` is small. -/
theorem IsSmall.of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsReduced Y]
    [IsSmall (f ≫ g)] : IsSmall f where
  two_le_coheight x hx := IsSmall.two_le_coheight (f ≫ g) x <| by
    rw [f.exceptionalLocus_comp g]
    exact Or.inl hx

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- If the generic point `x` of a prime divisor lies outside the exceptional locus of `f`, then its
image `f x` has codimension one, so the closure of `f x` is a prime divisor. -/
theorem coheight_apply_eq_one_of_notMem_exceptionalLocus (f : X ⟶ Y) {x : CodimensionOnePoint X}
    (hx : (x : X) ∉ f.exceptionalLocus) : coheight (f x) = 1 := by
  rw [f.mem_exceptionalLocus_iff, not_not] at hx
  rw [f.coheight_apply_of_mem_isoLocus hx, x.property]

/-- The generic point of a prime divisor does not lie in the exceptional locus of a small
morphism. -/
theorem notMem_exceptionalLocus_of_isSmall (f : X ⟶ Y) [IsSmall f]
    (x : CodimensionOnePoint X) : (x : X) ∉ f.exceptionalLocus := fun hx ↦
  IsSmall.not_isDivisorial f ⟨x, hx, x.property⟩

/-- **A small morphism is an isomorphism in codimension one.** If `f : X ⟶ Y` is small and `f x₀`
has codimension at most one in `Y`, then `f` is an isomorphism over a neighbourhood of `f x₀`. -/
theorem apply_mem_isoLocus_of_isSmall_of_coheight_le_one (f : X ⟶ Y) [IsSmall f] {x₀ : X}
    (h₀ : coheight (f x₀) ≤ 1) : f x₀ ∈ f.isoLocus := by
  -- Let `x` be a generic point of the fibre through `x₀`. It is enough that it has codimension at
  -- most one, for then it is not exceptional.
  obtain ⟨x, hx, -, hxy⟩ := f.exists_isFiberGenericPoint_specializes x₀
  rw [← hxy] at h₀ ⊢
  by_contra hfx
  have hx2 := IsSmall.two_le_coheight f x (f.mem_exceptionalLocus_iff.mpr hfx)
  suffices h : coheight x ≤ (1 : ℕ) by
    have := hx2.trans h
    norm_num at this
  refine coheight_le_coe_iff.mpr fun z hz ↦ ?_
  -- A proper generization `z` of `x` has the same image as a generic point `w` of `X`. As `f` is
  -- small, `w` is not exceptional, so that `w = z`.
  have hzx := Scheme.le_iff_specializes.mp hz.le
  have hfzx := hzx.map f.continuous
  have hlt : f x < f z := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hfzx) fun h ↦
    hz.ne' <| (f.isFiberGenericPoint_iff_forall_specializes x).mp hx z
      (hfzx.antisymm (Scheme.le_iff_specializes.mp h)).eq hzx
  have hmax : IsMax (f z) := by
    simpa using coheight_le_coe_iff.mp (h₀.trans_eq Nat.cast_one.symm) _ hlt
  obtain ⟨w, hw, -, hfw⟩ := f.continuous.exists_mem_genericPoints_specializes_apply_eq
    (TauCeti.isMax_iff_mem_genericPoints.mp hmax)
  have hw0 : coheight w = 0 := coheight_eq_zero.mpr (TauCeti.isMax_iff_mem_genericPoints.mpr hw)
  have hwiso : f w ∈ f.isoLocus := by
    by_contra h
    simpa [hw0] using IsSmall.two_le_coheight f w (f.mem_exceptionalLocus_iff.mpr h)
  have hwz : w = z := f.injOn_preimage_isoLocus hwiso (by simpa [← hfw] using hwiso) hfw
  simp [← hwz, hw0]

/-- A surjective small morphism `f : X ⟶ Y` is an isomorphism over a neighbourhood of every point of
`Y` of codimension at most one. -/
theorem mem_isoLocus_of_isSmall_of_coheight_le_one (f : X ⟶ Y) [Surjective f] [IsSmall f] {y : Y}
    (hy : coheight y ≤ 1) : y ∈ f.isoLocus := by
  obtain ⟨x, rfl⟩ := f.surjective y
  exact f.apply_mem_isoLocus_of_isSmall_of_coheight_le_one hy

/-- **Smallness of a composite.** For `f : X ⟶ Y` surjective onto a reduced scheme, for instance a
modification of a reduced scheme, and any `g : Y ⟶ Z`, the composite `f ≫ g` is small exactly when
`f` and `g` are. -/
theorem isSmall_comp_iff (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsReduced Y] :
    IsSmall (f ≫ g) ↔ IsSmall f ∧ IsSmall g := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have hf : IsSmall f := .of_comp f g
  refine ⟨hf, ⟨fun y hy ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  -- If `f x` had codimension at most one, then so would `x`, which is exceptional for `f ≫ g`.
  by_contra! hlt
  have hiso := f.apply_mem_isoLocus_of_isSmall_of_coheight_le_one
    (le_of_lt_add_one (hlt.trans_eq one_add_one_eq_two.symm))
  rw [f.coheight_apply_of_mem_isoLocus hiso] at hlt
  exact hlt.not_ge (IsSmall.two_le_coheight (f ≫ g) x (f.exceptionalLocus_comp g ▸ .inr hy))

/-- **A morphism that is an isomorphism at the generic points is either small or divisorial.** If
the generic points of the irreducible components of `X` lie over the iso locus of `f : X ⟶ Y`, then
`f` is small exactly when its exceptional locus contains no prime divisor. -/
theorem isSmall_iff_not_isDivisorial_of_genericPoints_subset (f : X ⟶ Y)
    (hf : genericPoints X ⊆ f ⁻¹ᵁ f.isoLocus) : IsSmall f ↔ ¬ IsDivisorial f := by
  refine ⟨fun _ ↦ IsSmall.not_isDivisorial f, fun h ↦ ⟨fun x hx ↦ ?_⟩⟩
  have h1 := f.one_le_coheight_of_mem_exceptionalLocus_of_genericPoints_subset hf hx
  have hne : 1 ≠ coheight x := fun hx1 ↦ h ⟨x, hx, hx1.symm⟩
  simpa [one_add_one_eq_two] using add_one_le_of_lt (lt_of_le_of_ne h1 hne)

/-- **A surjective small morphism is a bijection on prime divisors**, sending a prime divisor to the
closure of its image. -/
noncomputable def codimensionOnePointEquivOfIsSmall (f : X ⟶ Y) [Surjective f] [IsSmall f] :
    CodimensionOnePoint X ≃ CodimensionOnePoint Y :=
  .ofBijective (f.codimensionOneMap fun x hx ↦
      f.coheight_apply_eq_one_of_notMem_exceptionalLocus
        (f.notMem_exceptionalLocus_of_isSmall ⟨x, hx⟩)) <| by
    refine ⟨fun x x' h ↦ Subtype.ext (f.injOn_preimage_isoLocus ?_ ?_ ?_), fun y ↦ ?_⟩
    · simpa using f.notMem_exceptionalLocus_of_isSmall x
    · simpa using f.notMem_exceptionalLocus_of_isSmall x'
    · simpa using congrArg Subtype.val h
    · obtain ⟨x, hx⟩ := f.surjective y
      have hiso := f.mem_isoLocus_of_isSmall_of_coheight_le_one y.property.le
      exact ⟨⟨x, by rw [← f.coheight_apply_of_mem_isoLocus (hx ▸ hiso), hx, y.property]⟩,
        Subtype.ext ((f.codimensionOneMap_apply _ _).trans hx)⟩

/-- `codimensionOnePointEquivOfIsSmall f` sends a prime divisor to its image. -/
@[simp]
theorem coe_codimensionOnePointEquivOfIsSmall_apply (f : X ⟶ Y) [Surjective f] [IsSmall f]
    (x : CodimensionOnePoint X) : (f.codimensionOnePointEquivOfIsSmall x : Y) = f x :=
  f.codimensionOneMap_apply _ x

/-- The inverse of `codimensionOnePointEquivOfIsSmall f` sends `y` to a point over `y`. -/
@[simp]
theorem apply_codimensionOnePointEquivOfIsSmall_symm (f : X ⟶ Y) [Surjective f] [IsSmall f]
    (y : CodimensionOnePoint Y) : f (f.codimensionOnePointEquivOfIsSmall.symm y : X) = y := by
  rw [← coe_codimensionOnePointEquivOfIsSmall_apply, Equiv.apply_symm_apply]

/-- The bijection on prime divisors given by the identity is the identity. -/
@[simp]
theorem codimensionOnePointEquivOfIsSmall_id :
    codimensionOnePointEquivOfIsSmall (𝟙 X) = .refl _ :=
  Equiv.ext fun x ↦ Subtype.ext (by simp)

/-- The bijection on prime divisors given by a composite is the composite of the bijections. -/
@[simp]
theorem codimensionOnePointEquivOfIsSmall_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Surjective f] [IsSmall f]
    [Surjective g] [IsSmall g] :
    (f ≫ g).codimensionOnePointEquivOfIsSmall =
      f.codimensionOnePointEquivOfIsSmall.trans g.codimensionOnePointEquivOfIsSmall :=
  Equiv.ext fun x ↦ Subtype.ext (by simp)

/-- A dominant small morphism of irreducible schemes, for instance a surjective one, induces an
isomorphism of generic stalks, the function fields when the schemes are integral. -/
instance isIso_functionFieldMap_of_isSmall [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y)
    [IsDominant f] [IsSmall f] : IsIso f.functionFieldMap := by
  -- The generic point has codimension zero, so it is not exceptional.
  have : IsIso (f.stalkMap (genericPoint X)) := f.isIso_stalkMap_of_mem_isoLocus <| by
    by_contra h
    simpa [coheight_eq_zero.mpr Scheme.isMax_genericPoint] using
      IsSmall.two_le_coheight f _ (f.mem_exceptionalLocus_iff.mpr h)
  infer_instance

end AlgebraicGeometry.Scheme.Hom
