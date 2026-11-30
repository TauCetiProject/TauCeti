/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAlgGeom.AlgebraicSet
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Coordinate groups under a change of the group of solutions or of the coefficient group

Let `S` and `T` be systems over `G` in the variables `X`, with solutions in groups `H` and `K`
receiving `G` through `ι` and `κ`. If their radicals are equal, their coordinate groups are the
same quotient `G[X] ⧸ Rad_H(S) = G[X] ⧸ Rad_K(T)` of `G[X]`, and the isomorphism
`QuotientGroup.quotientMulEquivOfEq` between them fixes the coefficients and the generic point:
it is a bijective `G`-homomorphism `CoordGroup.homOfRadEq`. Equal radicals arise, for instance,
when each of `H` and `K` is separated by the other over `G`
(`TauCeti.GroupAlgGeom.IsSeparatedBy.Rad_eq`).

Let `f : G →* G'` be a homomorphism of coefficient groups and `ι : G' →* H`. A system `S ⊆ G[X]`
has the same solutions in `H` through `ι ∘ f` as its image `f(S) ⊆ G'[X]` through `ι`, so the
map `G[X] → G'[X]` induced by `f` passes to an injective homomorphism of coordinate groups
`CoordGroup.mapCoeff f ι S : G_{R(S)} → G'_{R(f(S))}`.

## Main definitions

* `TauCeti.GroupAlgGeom.CoordGroup.homOfRadEq`: the `G`-isomorphism between coordinate groups with
  the same radical.
* `TauCeti.GroupAlgGeom.CoordGroup.mapCoeff`: the homomorphism of coordinate groups induced by a
  change of the coefficient group.

## Main results

* `TauCeti.GroupAlgGeom.CoordGroup.homOfRadEq_bijective`: the homomorphism between coordinate
  groups with the same radical is bijective; it sends the class of a word to the class of the
  same word (`TauCeti.GroupAlgGeom.CoordGroup.homOfRadEq_mk`) and the generic point to the
  generic point (`TauCeti.GroupAlgGeom.CoordGroup.homOfRadEq_comp_genericPoint`). For a system
  compared with itself it is the identity, and for `Rad_H(S) = Rad_K(T) = Rad_L(U)` the
  homomorphisms compose to the one for `Rad_H(S) = Rad_L(U)`
  (`TauCeti.GroupAlgGeom.CoordGroup.homOfRadEq_refl`,
  `TauCeti.GroupAlgGeom.CoordGroup.homOfRadEq_comp`).
* `TauCeti.GroupAlgGeom.V_image_map`: the solutions of the image of a system under a change of
  coefficients are those of the system.
* `TauCeti.GroupAlgGeom.CoordGroup.mapCoeff_injective`: the homomorphism of coordinate groups
  induced by a change of coefficients is injective; it sends the generic point to the generic
  point (`TauCeti.GroupAlgGeom.CoordGroup.mapCoeff_comp_genericPoint`).

## References

* O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), §6, Lemma 37 (homomorphisms of coordinate groups induced by homomorphisms of the
  groups; here the coefficient group itself changes).
-/

public section

namespace TauCeti.GroupAlgGeom

variable {G G' H X : Type*} [Group G] [Group G'] [Group H]

/-! ### Coordinate groups with the same radical -/

namespace CoordGroup

section RadEq

variable {K : Type*} [Group K] {ι : G →* H} {κ : G →* K} {S T : Set (GX G X)}
  (h : Rad ι S = Rad κ T)

/-- The isomorphism `QuotientGroup.quotientMulEquivOfEq` between the coordinate groups
`G[X] ⧸ Rad_H(S)` and `G[X] ⧸ Rad_K(T)` of systems `S` and `T` over `G` with the same radical, with
solutions in `H` and in `K`, as a `G`-homomorphism: it fixes the coefficients. It is bijective
(`homOfRadEq_bijective`). -/
noncomputable def homOfRadEq : GHom (coeff ι S) (coeff κ T) :=
  .ofMulEquiv (QuotientGroup.quotientMulEquivOfEq h) fun g => by
    rw [coeff_apply, coeff_apply, QuotientGroup.quotientMulEquivOfEq_mk]

/-- The homomorphism between coordinate groups with the same radical sends the class of a word to
the class of the same word. -/
@[simp]
theorem homOfRadEq_mk (w : GX G X) :
    homOfRadEq h (w : CoordGroup ι S) = (w : CoordGroup κ T) := by
  rw [homOfRadEq, GHom.coe_ofMulEquiv, QuotientGroup.quotientMulEquivOfEq_mk]

/-- The homomorphism between coordinate groups with the same radical commutes with the quotient
maps from `G[X]`. -/
@[simp]
theorem homOfRadEq_comp_mk' :
    (homOfRadEq h : CoordGroup ι S →* CoordGroup κ T).comp (QuotientGroup.mk' (Rad ι S)) =
      QuotientGroup.mk' (Rad κ T) :=
  MonoidHom.ext (homOfRadEq_mk h)

/-- The homomorphism between coordinate groups with the same radical sends each coordinate of the
generic point of `S` to that of the generic point of `T`. -/
@[simp]
theorem homOfRadEq_genericPoint (x : X) :
    homOfRadEq h (genericPoint ι S x) = genericPoint κ T x := by
  rw [genericPoint_apply, genericPoint_apply, homOfRadEq_mk]

/-- The homomorphism between coordinate groups with the same radical sends the generic point of
`S` to that of `T`. -/
@[simp]
theorem homOfRadEq_comp_genericPoint :
    ⇑(homOfRadEq h) ∘ genericPoint ι S = genericPoint κ T :=
  funext (homOfRadEq_genericPoint h)

/-- The homomorphism between coordinate groups with the same radical is bijective. -/
theorem homOfRadEq_bijective : Function.Bijective (homOfRadEq h) := by
  rw [homOfRadEq]
  exact GHom.ofMulEquiv_bijective _ _

/-- The homomorphism for the equality of a radical with itself is the identity. -/
@[simp]
theorem homOfRadEq_refl : homOfRadEq (rfl : Rad ι S = Rad ι S) = GHom.id (coeff ι S) := by
  ext; simp

/-- The homomorphisms between coordinate groups with the same radical compose. -/
@[simp]
theorem homOfRadEq_comp {L : Type*} [Group L] {ν : G →* L} {U : Set (GX G X)}
    (h' : Rad κ T = Rad ν U) :
    (homOfRadEq h').comp (homOfRadEq h) = homOfRadEq (h.trans h') := by
  ext; simp

end RadEq

end CoordGroup

/-! ### Changing the coefficient group -/

variable (f : G →* G') (ι : G' →* H) (S : Set (GX G X))

/-- The solutions of `S` through `ι ∘ f` are those of its image under the change of
coefficients `f`. -/
theorem V_image_map : V ι (Monoid.Coprod.map f (FreeGroup.map id) '' S) = V (ι.comp f) S := by
  ext v
  simp [eval_map]

namespace CoordGroup

/-- The homomorphism `G_{R(S)} → G'_{R(f(S))}` of coordinate groups induced by a change of
coefficients `f : G →* G'`, the solutions being taken in `H` through `ι`. -/
noncomputable def mapCoeff :
    GHom (coeff (ι.comp f) S) ((coeff ι (Monoid.Coprod.map f (FreeGroup.map id) '' S)).comp f) :=
  { toMonoidHom := QuotientGroup.map _ _ (Monoid.Coprod.map f (FreeGroup.map id)) (by
      intro w hw
      rw [Subgroup.mem_comap, mem_Rad]
      intro v hv
      rw [V_image_map] at hv
      simpa using (mem_Rad.1 hw) v hv)
    map_coeff' := fun g => by simp [coeff_apply] }

variable {f ι S}

/-- The class of a word `w` is sent to the class of its image `f(w)`. -/
@[simp]
theorem mapCoeff_mk (w : GX G X) :
    mapCoeff f ι S (w : CoordGroup (ι.comp f) S) =
      (Monoid.Coprod.map f (FreeGroup.map id) w :
        CoordGroup ι (Monoid.Coprod.map f (FreeGroup.map id) '' S)) := (rfl)

/-- The homomorphism of coordinate groups induced by a change of coefficients commutes with the
quotient maps and with the homomorphism `G[X] →* G'[X]` induced by `f`. -/
@[simp]
theorem mapCoeff_comp_mk' :
    (mapCoeff f ι S : CoordGroup (ι.comp f) S →*
        CoordGroup ι (Monoid.Coprod.map f (FreeGroup.map id) '' S)).comp
        (QuotientGroup.mk' (Rad (ι.comp f) S)) =
      (QuotientGroup.mk' (Rad ι (Monoid.Coprod.map f (FreeGroup.map id) '' S))).comp
        (Monoid.Coprod.map f (FreeGroup.map id)) :=
  MonoidHom.ext mapCoeff_mk

/-- The homomorphism of coordinate groups sends each coordinate of the generic point of `S` to
that of the generic point of `f(S)`. -/
@[simp]
theorem mapCoeff_genericPoint (x : X) :
    mapCoeff f ι S (genericPoint (ι.comp f) S x) =
      genericPoint ι (Monoid.Coprod.map f (FreeGroup.map id) '' S) x := by
  simp [genericPoint_apply]

/-- The homomorphism of coordinate groups sends the generic point of `S` to that of `f(S)`. -/
@[simp]
theorem mapCoeff_comp_genericPoint :
    ⇑(mapCoeff f ι S) ∘ genericPoint (ι.comp f) S =
      genericPoint ι (Monoid.Coprod.map f (FreeGroup.map id) '' S) :=
  funext mapCoeff_genericPoint

/-- The homomorphism of coordinate groups induced by a change of coefficients is injective: a
word over `G` vanishes at every solution of `f(S)` in `H` exactly when it vanishes at every
solution of `S` through `ι ∘ f`, these being the same points. -/
theorem mapCoeff_injective : Function.Injective (mapCoeff f ι S) := by
  refine (injective_iff_map_eq_one _).2 fun c hc => ?_
  induction c using QuotientGroup.induction_on with | H w => ?_
  rw [mapCoeff_mk, QuotientGroup.eq_one_iff, mem_Rad, V_image_map] at hc
  exact (QuotientGroup.eq_one_iff w).2 (mem_Rad.2 fun v hv => by simpa using hc v hv)

end CoordGroup

end TauCeti.GroupAlgGeom
