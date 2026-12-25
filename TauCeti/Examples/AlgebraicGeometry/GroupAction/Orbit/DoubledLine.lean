/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.AlgebraicGeometry.Gluing.Product
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Scheme
public import TauCeti.AlgebraicGeometry.GroupAction.Scaling
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
import TauCeti.AlgebraicGeometry.Gluing.Double
import TauCeti.AlgebraicGeometry.Pullback.Over

/-!
# The multiplicative group acting on the line with a doubled origin

Let `k` be a field. The multiplicative group `𝔾_m = Spec k[T, T⁻¹]` acts on the affine line by
scaling, and the inclusion `𝔾_m ⟶ 𝔸¹` is an equivariant open immersion. Gluing two copies of the
line along `𝔾_m` gives the line with a doubled origin, on which `𝔾_m` acts by scaling each copy. It
is of finite type over `k` but not separated.

The orbit of the point `1` is the image of `𝔾_m`, which is open, and its orbit scheme is `𝔾_m`. This
illustrates that the theorem on the local closedness of the orbits of rational points
(`TauCeti.SchemeAction.isLocallyClosed_orbit`) does not assume the scheme acted on to be separated.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Polynomial LaurentPolynomial

universe u

namespace TauCeti.Examples.DoubledLine

noncomputable section

variable (k : Type u) [Field k]

/-- The affine scheme `Spec A` over `Spec k`. -/
local notation "𝐒[" A "]" => Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of k))

/-- The inclusion of the multiplicative group in the affine line, on which the coordinate `X` takes
the value `T`. -/
abbrev inclusion : 𝐒[k[T;T⁻¹]] ⟶ 𝐒[k[X]] :=
  (MultiplicativeGroup.groupLikeT k).isGroupLikeElem_val.toAffineLine

/-- The inclusion of the multiplicative group in the affine line is the spectrum of the localization
map `k[X] → k[T, T⁻¹]`. -/
theorem inclusion_left :
    (inclusion k).left = Spec.map (CommRingCat.ofHom (algebraMap k[X] k[T;T⁻¹])) := by
  rw [IsGroupLikeElem.toAffineLine_left]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ))
    (Polynomial.ringHom_ext (fun r ↦ by simp) (by simp))

/-- The inclusion of the multiplicative group in the affine line is an open immersion. -/
instance isOpenImmersion_inclusion : IsOpenImmersion (inclusion k).left := by
  rw [inclusion_left]
  exact .of_isLocalization (X : k[X])

/-! ### The line with a doubled origin -/

/-- The line with a doubled origin: two copies of the affine line, glued along the multiplicative
group. -/
def doubledLine : Over (Spec (.of k)) :=
  Over.mk (pushout.desc (𝐒[k[X]]).hom (𝐒[k[X]]).hom rfl :
    pushout (inclusion k).left (inclusion k).left ⟶ Spec (.of k))

/-- The first copy of the affine line in the line with a doubled origin. -/
def inl : 𝐒[k[X]] ⟶ doubledLine k :=
  Over.homMk (pushout.inl (inclusion k).left (inclusion k).left) (pushout.inl_desc _ _ _)

/-- The second copy of the affine line in the line with a doubled origin. -/
def inr : 𝐒[k[X]] ⟶ doubledLine k :=
  Over.homMk (pushout.inr (inclusion k).left (inclusion k).left) (pushout.inr_desc _ _ _)

/-- The line with a doubled origin is glued from two copies of the affine line along the
multiplicative group. -/
theorem isPushout_doubledLine : IsPushout (inclusion k) (inclusion k) (inl k) (inr k) :=
  .of_map_of_faithful (Over.forget _) (.of_hasPushout (inclusion k).left (inclusion k).left)

instance isOpenImmersion_inl : IsOpenImmersion (inl k).left :=
  inferInstanceAs (IsOpenImmersion (pushout.inl (inclusion k).left (inclusion k).left))

instance isOpenImmersion_inr : IsOpenImmersion (inr k).left :=
  inferInstanceAs (IsOpenImmersion (pushout.inr (inclusion k).left (inclusion k).left))

instance locallyOfFiniteType_doubledLine : LocallyOfFiniteType (doubledLine k).hom :=
  LocallyOfFiniteType.pushout_desc _ _ _ _ rfl

instance compactSpace_doubledLine : CompactSpace (doubledLine k).left :=
  inferInstanceAs (CompactSpace ↑(pushout (inclusion k).left (inclusion k).left))

/-- The multiplicative group is not the whole affine line: it does not contain the origin. -/
private theorem range_inclusion_ne_univ : Set.range (inclusion k).left ≠ Set.univ := by
  let o : PrimeSpectrum k[X] :=
    ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩
  rw [inclusion_left]
  intro h
  -- The map of spaces underlying `Spec.map φ` is `PrimeSpectrum.comap φ`.
  have ho := ((PrimeSpectrum.localization_away_comap_range k[T;T⁻¹] (X : k[X])).symm.trans h).ge
    (Set.mem_univ o)
  exact (PrimeSpectrum.mem_basicOpen _ o).mp ho (Ideal.mem_span_singleton_self X)

/-- **The line with a doubled origin is not separated.** -/
theorem not_isSeparated_doubledLine : ¬ IsSeparated (doubledLine k).hom := by
  intro h
  let j := (inclusion k).left
  -- Otherwise the fold map onto the line is separated, so that `𝔾_m` is closed in the line.
  have hfold : pushout.codiagonal j ≫ (𝐒[k[X]]).hom = (doubledLine k).hom :=
    pushout.hom_ext (by rw [pushout.inl_codiagonal_assoc]; exact (Over.w (inl k)).symm)
      (by rw [pushout.inr_codiagonal_assoc]; exact (Over.w (inr k)).symm)
  have : IsSeparated (pushout.codiagonal j ≫ (𝐒[k[X]]).hom) := hfold ▸ h
  have : IsClosedImmersion j := (Scheme.isSeparated_pushout_codiagonal_iff j).mp
    (IsSeparated.of_comp _ (𝐒[k[X]]).hom)
  have : Nonempty (𝐒[k[T;T⁻¹]]).left := inferInstanceAs (Nonempty (PrimeSpectrum k[T;T⁻¹]))
  have : PreconnectedSpace (𝐒[k[X]]).left :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum k[X]))
  exact range_inclusion_ne_univ k (IsClopen.eq_univ
    ⟨j.isClosedEmbedding.isClosed_range, j.isOpenEmbedding.isOpen_range⟩ (Set.range_nonempty j))

/-! ### The action of the multiplicative group -/

/-- The action of the multiplicative group on the affine line by scaling. -/
@[instance_reducible]
def lineAction : ModObj 𝐒[k[T;T⁻¹]] 𝐒[k[X]] :=
  (MultiplicativeGroup.groupLikeT k).isGroupLikeElem_val.scaling

attribute [local instance] ModObj.regular lineAction

/-- A point `g` of the multiplicative group acts on the points of the affine line as multiplication
by `g`, viewed as a point of the line. -/
theorem lineAction_smul {T : Over (Spec (.of k))} (g : T ⟶ 𝐒[k[T;T⁻¹]]) (t : T ⟶ 𝐒[k[X]]) :
    g • t = (g ≫ inclusion k) * t :=
  IsGroupLikeElem.scaling_smul _ g t

/-- The inclusion of the multiplicative group in the affine line is equivariant. -/
instance isModHom_inclusion : IsModHom 𝐒[k[T;T⁻¹]] (inclusion k) := by
  rw [inclusion, ← IsGroupLikeElem.orbitMap_scaling_one]
  exact isModHom_orbitMap _ rfl 1

/-- The action of the multiplicative group on the line with a doubled origin which scales each copy
of the affine line. -/
@[instance_reducible]
def doubledLineAction : ModObj 𝐒[k[T;T⁻¹]] (doubledLine k) :=
  (isPushout_doubledLine k).modObj 𝐒[k[T;T⁻¹]]

attribute [local instance] doubledLineAction

/-- The multiplicative group acts on the first copy of the affine line by scaling. -/
instance isModHom_inl : IsModHom 𝐒[k[T;T⁻¹]] (inl k) :=
  (isPushout_doubledLine k).isModHom_inl 𝐒[k[T;T⁻¹]]

/-- The multiplicative group acts on the second copy of the affine line by scaling. -/
instance isModHom_inr : IsModHom 𝐒[k[T;T⁻¹]] (inr k) :=
  (isPushout_doubledLine k).isModHom_inr 𝐒[k[T;T⁻¹]]

/-- The point `1` of the line with a doubled origin, in its first copy of the affine line. It also
lies in the second copy, since the two copies are glued along the multiplicative group. -/
def one : 𝟙_ (Over (Spec (.of k))) ⟶ doubledLine k :=
  (1 : 𝟙_ _ ⟶ 𝐒[k[X]]) ≫ inl k

/-- The point `1` of the line with a doubled origin is the point `1` of the first copy of the affine
line. -/
theorem one_def : one k = (1 : 𝟙_ _ ⟶ 𝐒[k[X]]) ≫ inl k :=
  (rfl)

/-- The point `1` of the line with a doubled origin is the point `1` of the second copy of the
affine line. -/
theorem one_eq_inr : one k = (1 : 𝟙_ _ ⟶ 𝐒[k[X]]) ≫ inr k := by
  -- The point `1` of the line is the image of the unit section of the multiplicative group.
  have h : (1 : 𝟙_ _ ⟶ 𝐒[k[T;T⁻¹]]) ≫ inclusion k = 1 := MonObj.one_comp _
  rw [one_def, ← h, Category.assoc, Category.assoc, (isPushout_doubledLine k).w]

/-- The orbit morphism of the point `1` is the inclusion of the multiplicative group. -/
theorem orbitMap_one : orbitMap 𝐒[k[T;T⁻¹]] (one k) = inclusion k ≫ inl k := by
  rw [one_def, ← orbitMap_comp, IsGroupLikeElem.orbitMap_scaling_one]

/-- The orbit morphism of the point `1` is an open immersion. -/
instance isOpenImmersion_orbitMap_one :
    IsOpenImmersion (orbitMap 𝐒[k[T;T⁻¹]] (one k)).left := by
  rw [orbitMap_one, Over.comp_left]
  infer_instance

/-- **The orbit of `1` in the line with a doubled origin is open.** -/
theorem isOpen_orbit_one : IsOpen (SchemeAction.orbit 𝐒[k[T;T⁻¹]] (one k)) := by
  rw [SchemeAction.orbit_def]
  exact (orbitMap 𝐒[k[T;T⁻¹]] (one k)).left.isOpenEmbedding.isOpen_range

/-- **The orbit scheme of `1` in the line with a doubled origin is `𝔾_m`.** -/
theorem isIso_toOrbit_one : IsIso (SchemeAction.toOrbit 𝐒[k[T;T⁻¹]] (one k)) :=
  (SchemeAction.isIso_toOrbit_iff _ _).mpr inferInstance

end

end TauCeti.Examples.DoubledLine
