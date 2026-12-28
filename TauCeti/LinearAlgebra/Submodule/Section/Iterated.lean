/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Section.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Taking two section factors successively

A submodule induces a submodule of a section factor by intersecting with the upper
endpoint and projecting. Applying this to a second section gives the same factor as
pairing the two sections in the original module. This comparison is natural in maps
preserving both sections. It lets one apply a one-filtration criterion twice in the
functorial filtration method of W. Crawley-Boevey, *Classification of modules for
infinite-dimensional string algebras*, §§6–7, 10.
-/

public section

namespace Submodule.Section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

variable (B D : Section R M)

/-- Intersect a submodule with the upper endpoint of a section and take its image
in the factor. -/
def imageInFactor : Submodule R M →o Submodule R B.Factor where
  toFun X := (X.comap B.snd.subtype).map (B.fst.comap B.snd.subtype).mkQ
  monotone' _ _ h := map_mono (comap_mono h)

/-- The image of `X` in the factor is the image under the quotient map of `X` intersected with
the upper endpoint. -/
theorem imageInFactor_apply (X : Submodule R M) :
    B.imageInFactor X = (X.comap B.snd.subtype).map (B.fst.comap B.snd.subtype).mkQ :=
  (rfl)

/-- A class belongs to the induced submodule if it admits a representative in the
original submodule. -/
@[simp]
theorem mem_imageInFactor {X : Submodule R M} {z : B.Factor} :
    z ∈ B.imageInFactor X ↔ ∃ x : B.snd, (x : M) ∈ X ∧ (Quotient.mk x : B.Factor) = z :=
  Iff.rfl

/-- The class of an element `x` of the upper endpoint lies in the image of a submodule `X`
exactly when `x` lies in `B.snd ⊓ X ⊔ B.fst`. -/
theorem mk_mem_imageInFactor_iff {X : Submodule R M} (x : B.snd) :
    (Quotient.mk x : B.Factor) ∈ B.imageInFactor X ↔ (x : M) ∈ B.snd ⊓ X ⊔ B.fst :=
  mk_mem_map_mkQ_comap_subtype_iff x

/-- Taking images in the factor preserves the join of `X` and `Y` when the upper endpoint meets
`X ⊔ Y` in `B.snd ⊓ X ⊔ B.snd ⊓ Y`, as it does when `X` or `Y` lies in the upper endpoint. -/
theorem imageInFactor_sup {X Y : Submodule R M}
    (h : B.snd ⊓ (X ⊔ Y) = B.snd ⊓ X ⊔ B.snd ⊓ Y) :
    B.imageInFactor (X ⊔ Y) = B.imageInFactor X ⊔ B.imageInFactor Y := by
  refine (congrArg (map (B.fst.comap B.snd.subtype).mkQ) ?_).trans (map_sup _ _ _)
  apply map_injective_of_injective B.snd.injective_subtype
  rw [map_sup, map_comap_subtype, map_comap_subtype, map_comap_subtype, h]

/-- The section that the endpoints of the second section induce on the first factor. -/
def induced : Section R B.Factor :=
  D.map B.imageInFactor

@[simp]
theorem induced_fst : (B.induced D).fst = B.imageInFactor D.fst := (rfl)

@[simp]
theorem induced_snd : (B.induced D).snd = B.imageInFactor D.snd := (rfl)

/-- The class of a vector in both upper endpoints dies in the iterated quotient
exactly when the vector belongs to the lower endpoint of the pair. -/
theorem mk_mem_induced_fst_iff (x : B.snd) (hx : (x : M) ∈ D.snd) :
    (Quotient.mk x : B.Factor) ∈ (B.induced D).fst ↔ (x : M) ∈ (B.pair D).fst := by
  rw [induced_fst, mem_imageInFactor, pair_fst]
  constructor
  · rintro ⟨y, hy, he⟩
    have hxy := (Subquotient.mk_eq_mk_iff x y).mp he.symm
    exact mem_sup.mpr ⟨y, ⟨y.property, hy⟩, (x : M) - y,
      ⟨hxy, D.snd.sub_mem hx (D.fst_le_snd hy)⟩, add_sub_cancel ..⟩
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp h
    refine ⟨⟨a, ha.1⟩, ha.2, Eq.symm ((Subquotient.mk_eq_mk_iff x _).mpr ?_)⟩
    simp only [← hab, add_sub_cancel_left]
    exact hb.1

/-- Project the common upper endpoint to the upper endpoint of the induced section. -/
def pairProjection : (B.pair D).snd →ₗ[R] (B.induced D).snd :=
  ((B.fst.comap B.snd.subtype).mkQ.comp (inclusion (show (B.pair D).snd ≤ B.snd by
    rw [pair_snd]; exact inf_le_left))).codRestrict
    (B.induced D).snd fun x ↦ (B.mem_imageInFactor).mpr
      ⟨⟨x, (mem_pair_snd.mp x.property).1⟩, (mem_pair_snd.mp x.property).2, rfl⟩

@[simp]
theorem coe_pairProjection_apply (x : (B.pair D).snd) :
    (B.pairProjection D x : B.Factor) =
      Quotient.mk (⟨x, (mem_pair_snd.mp x.property).1⟩ : B.snd) := (rfl)

/-- Every vector in the induced upper endpoint lifts to the common upper endpoint. -/
theorem pairProjection_surjective : Function.Surjective (B.pairProjection D) := by
  intro z
  obtain ⟨x, hx, he⟩ := (B.mem_imageInFactor (X := D.snd)).mp z.property
  exact ⟨⟨x, mem_pair_snd.mpr ⟨x.property, hx⟩⟩, Subtype.ext he⟩

private theorem pairProjection_ker :
    LinearMap.ker ((B.pair D).fst.comap (B.pair D).snd.subtype).mkQ =
      LinearMap.ker (((B.induced D).fst.comap (B.induced D).snd.subtype).mkQ.comp
        (B.pairProjection D)) := by
  ext x
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply,
    Quotient.mk_eq_zero, mem_comap, subtype_apply, coe_pairProjection_apply]
  exact (B.mk_mem_induced_fst_iff D ⟨x, (mem_pair_snd.mp x.property).1⟩
    (mem_pair_snd.mp x.property).2).symm

/-- Taking the factor of the pair agrees with first taking the factor of one section
and then taking the factor of the section induced by the other. -/
noncomputable def pairEquivInduced : (B.pair D).Factor ≃ₗ[R] (B.induced D).Factor :=
  LinearMap.equivOfSurjectiveOfKerEq _ _ (mkQ_surjective _)
    ((mkQ_surjective _).comp (B.pairProjection_surjective D)) (B.pairProjection_ker D)

@[simp]
theorem pairEquivInduced_mk (x : (B.pair D).snd) :
    B.pairEquivInduced D (Quotient.mk x) = Quotient.mk (B.pairProjection D x) :=
  LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ x

/-- The inverse comparison sends the projected class of a vector back to its
class in the common factor. -/
@[simp]
theorem pairEquivInduced_symm_mk (x : (B.pair D).snd) :
    (B.pairEquivInduced D).symm (Quotient.mk (B.pairProjection D x)) = Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (B.pairEquivInduced_mk D x).symm

/-- The inverse comparison sends the class of any vector `y` of the induced upper endpoint that
represents the class of `x` to the class of `x` in the common factor. -/
theorem pairEquivInduced_symm_mk_of_coe_eq (x : (B.pair D).snd) {y : (B.induced D).snd}
    (hy : (y : B.Factor) = Quotient.mk ⟨x, (mem_pair_snd.mp x.property).1⟩) :
    (B.pairEquivInduced D).symm (Quotient.mk y) = Quotient.mk x := by
  rw [← B.pairEquivInduced_symm_mk D x,
    Subtype.ext (hy.trans (B.coe_pairProjection_apply D x).symm)]

variable {B D} {C E : Section R N} {f : M →ₗ[R] N}

/-- The map of section factors preserves the images of compatible submodules. -/
theorem MapsTo.imageInFactor (h : B.MapsTo C f) {X : Submodule R M} {Y : Submodule R N}
    (hXY : X ≤ Y.comap f) : B.imageInFactor X ≤ (C.imageInFactor Y).comap h.factorMap := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (B.mem_imageInFactor).mp hz
  exact (C.mem_imageInFactor).mpr ⟨⟨f x, h.snd_le x.property⟩, hXY hx, (h.factorMap_mk x).symm⟩

/-- A map preserving two sections induces a map preserving the induced sections. -/
theorem MapsTo.induced (h : B.MapsTo C f) (k : D.MapsTo E f) :
    (B.induced D).MapsTo (C.induced E) h.factorMap :=
  mapsTo_iff.mpr ⟨h.imageInFactor k.fst_le, h.imageInFactor k.snd_le⟩

/-- The comparison with the iterated factor commutes with maps preserving both sections. -/
theorem pairEquivInduced_factorMap (h : B.MapsTo C f) (k : D.MapsTo E f)
    (x : (B.pair D).Factor) :
    C.pairEquivInduced E ((h.pair k).factorMap x) =
      (h.induced k).factorMap (B.pairEquivInduced D x) := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  simp only [MapsTo.factorMap_mk, pairEquivInduced_mk]
  apply congrArg Quotient.mk
  apply Subtype.ext
  simp only [coe_pairProjection_apply, MapsTo.factorMap_mk]

end Submodule.Section
