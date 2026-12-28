/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.CategoryTheory.Monoidal.Grp.Subobject
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The closed-subgroup criterion

A closed subscheme of a group scheme is a subgroup scheme exactly when the identity,
multiplication of its two copies, and inversion factor through it. Scheme-theoretic
factorization is expressed by inclusion of ideal sheaves in the kernels of these maps.
Thus the criterion detects the equations on nonreduced bases, not merely stability of
geometric points.

`grpObjOfClosedImmersion` constructs the group law from these three conditions, and
`exists_grpObj_isMonHom_iff_ker_le` proves the converse; `exists_grpObj_isMonHom_iff_le` states
the criterion for the closed subscheme `V(D)` cut out by an ideal sheaf `D`, whose ideal is `D`
itself, and `exists_grpObj_isMonHom_iff_ker_subschemeι` passes between a closed immersion and the
closed subscheme cut out by its ideal sheaf. The compatible group structure is unique,
and is commutative if the ambient group scheme is commutative. The resulting inclusion
can be used with `ClosedSubgroupScheme.mk`. A subgroup scheme is stable under translation by its
own points (`ker_comap_leftTranslation`, and `comap_leftTranslation_inv_of_le_ker` for the closed
subscheme cut out by an ideal sheaf).

The criterion applies to arbitrary closed subschemes, in particular to the finite locally
free divisors used to define Drinfeld structures. No Cartier, flatness, finiteness, or
smoothness assumption is needed for the group axioms themselves.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.3.
* Mathlib's `AlgebraicGeometry.IsClosedImmersion.lift` supplies the factorization of the
  three scheme morphisms through the closed immersion.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} {H G : Over S} [GrpObj G]

/-- Construct the group structure on a closed subscheme whose ideal vanishes on the identity,
multiplication and inversion maps. -/
@[instance_reducible]
noncomputable def grpObjOfClosedImmersion (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) : GrpObj H := by
  have : Mono i := Over.mono_of_mono_left i
  exact grpObjOfMono i
    (closedImmersionOverLift i η[G] he)
    (closedImmersionOverLift i ((i ⊗ₘ i) ≫ μ[G]) hm)
    (closedImmersionOverLift i (i ≫ ι[G]) hj)
    (by simp) (by simp) (by simp)

/-- The identity of the induced group scheme is the lift of the ambient identity. -/
@[simp]
theorem grpObjOfClosedImmersion_one (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) :
    (grpObjOfClosedImmersion i he hm hj).one = closedImmersionOverLift i η[G] he := by
  simp

/-- The multiplication of the induced group scheme is the lift of the ambient multiplication. -/
@[simp]
theorem grpObjOfClosedImmersion_mul (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) :
    (grpObjOfClosedImmersion i he hm hj).mul =
      closedImmersionOverLift i ((i ⊗ₘ i) ≫ μ[G]) hm := by
  simp

/-- The inversion of the induced group scheme is the lift of the ambient inversion. -/
@[simp]
theorem grpObjOfClosedImmersion_inv (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) :
    (grpObjOfClosedImmersion i he hm hj).inv =
      closedImmersionOverLift i (i ≫ ι[G]) hj := by
  simp

/-- The inclusion of the group scheme constructed by the closed-subgroup criterion is a
homomorphism. -/
theorem isMonHom_grpObjOfClosedImmersion (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) :
    letI := grpObjOfClosedImmersion i he hm hj
    IsMonHom i := by
  let := grpObjOfClosedImmersion i he hm hj
  exact ⟨by simp, by simp⟩

/-- **The closed-subgroup criterion.** A closed subscheme carries a compatible group structure
if and only if its defining ideal vanishes on identity, multiplication and inversion. -/
theorem exists_grpObj_isMonHom_iff_ker_le (i : H ⟶ G) [IsClosedImmersion i.left] :
    (∃ h : GrpObj H, letI := h; IsMonHom i) ↔
      i.left.ker ≤ η[G].left.ker ∧
      i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker ∧
      i.left.ker ≤ (i ≫ ι[G]).left.ker := by
  constructor
  · rintro ⟨h, hi⟩
    let := h
    let := hi
    refine ⟨?_, ?_, ?_⟩
    · rw [← IsMonHom.one_hom i]
      exact η[H].left.le_ker_comp i.left
    · rw [← IsMonHom.mul_hom i]
      exact μ[H].left.le_ker_comp i.left
    · rw [← GrpObj.inv_hom i]
      exact ι[H].left.le_ker_comp i.left
  · rintro ⟨he, hm, hj⟩
    exact ⟨grpObjOfClosedImmersion i he hm hj,
      isMonHom_grpObjOfClosedImmersion i he hm hj⟩

/-- **The closed-subgroup criterion for an ideal sheaf.** The closed subscheme `V(D)` of a group
scheme `G` is a subgroup scheme if and only if `D` vanishes on the identity, on the product of two
points of `V(D)`, and on the inverse of a point of `V(D)`. -/
theorem exists_grpObj_isMonHom_iff_le (D : G.left.IdealSheafData) :
    (∃ _ : GrpObj (Over.mk (D.subschemeι ≫ G.hom)),
        IsMonHom (Over.homMk D.subschemeι : Over.mk (D.subschemeι ≫ G.hom) ⟶ G)) ↔
      D ≤ η[G].left.ker ∧
      D ≤ (Limits.pullback.map (D.subschemeι ≫ G.hom) (D.subschemeι ≫ G.hom) G.hom G.hom
        D.subschemeι D.subschemeι (𝟙 S) (by simp) (by simp) ≫ μ[G].left).ker ∧
      D ≤ (D.subschemeι ≫ ι[G].left).ker := by
  let i : Over.mk (D.subschemeι ≫ G.hom) ⟶ G := Over.homMk D.subschemeι
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion D.subschemeι)
  rw [exists_grpObj_isMonHom_iff_ker_le i]
  simp only [i, Over.comp_left, Over.homMk_left, Over.tensorHom_left, Over.tensorObj_left,
    Over.mk_hom, Scheme.IdealSheafData.ker_subschemeι]

/-- A closed immersion `i : K ⟶ M` into a monoid scheme carries a group law on `K` for which it is
a homomorphism exactly when the closed subscheme `V(ker i)` of `M` it cuts out does: `K` and
`V(ker i)` are isomorphic over `M`. -/
theorem exists_grpObj_isMonHom_iff_ker_subschemeι {K M : Over S} [MonObj M] (i : K ⟶ M)
    [IsClosedImmersion i.left] :
    (∃ _ : GrpObj K, IsMonHom i) ↔
      ∃ _ : GrpObj (Over.mk (i.left.ker.subschemeι ≫ M.hom)),
        IsMonHom (Over.homMk i.left.ker.subschemeι : Over.mk (i.left.ker.subschemeι ≫ M.hom) ⟶ M) :=
  Iso.exists_grpObj_isMonHom_iff (Over.isoMk (asIso i.left.toImage) (by simp)) (by ext; simp)

/-- The compatible group structure supplied by the closed-subgroup criterion is unique. -/
theorem eq_grpObjOfClosedImmersion (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) (h : GrpObj H)
    (hi : @IsMonHom _ _ _ H G h.toMonObj inferInstance i) :
    h = grpObjOfClosedImmersion i he hm hj := by
  have : Mono i := Over.mono_of_mono_left i
  exact grpObj_eq_of_mono i _ _ hi (isMonHom_grpObjOfClosedImmersion i he hm hj)

/-- The subgroup of a commutative group scheme constructed by the criterion is commutative. -/
theorem isCommMonObj_grpObjOfClosedImmersion [IsCommMonObj G]
    (i : H ⟶ G) [IsClosedImmersion i.left]
    (he : i.left.ker ≤ η[G].left.ker)
    (hm : i.left.ker ≤ ((i ⊗ₘ i) ≫ μ[G]).left.ker)
    (hj : i.left.ker ≤ (i ≫ ι[G]).left.ker) :
    letI := grpObjOfClosedImmersion i he hm hj
    IsCommMonObj H := by
  let := grpObjOfClosedImmersion i he hm hj
  have : Mono i := Over.mono_of_mono_left i
  have := isMonHom_grpObjOfClosedImmersion i he hm hj
  exact isCommMonObj_of_mono i

/-- **A subgroup scheme is stable under translation by its points.** Let `i : H ⟶ G` be a
homomorphism of group schemes over `S` and `x` an `S`-point of `H`. Then left translation by
`x ≫ i` on `G` pulls the ideal sheaf of `i` back to itself. -/
theorem ker_comap_leftTranslation [GrpObj H] (i : H ⟶ G) [IsMonHom i] (x : 𝟙_ (Over S) ⟶ H) :
    i.left.ker.comap (leftTranslation (x ≫ i)).hom.left = i.left.ker := by
  have hle (y : 𝟙_ (Over S) ⟶ H) :
      i.left.ker.comap (leftTranslation (y ≫ i)).hom.left ≤ i.left.ker := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.map_ker,
      ← Over.comp_left, ← leftTranslation_hom_comp, Over.comp_left]
    exact Scheme.Hom.le_ker_comp _ _
  refine le_antisymm (hle x) ?_
  -- translation by the inverse of `x` also carries the subgroup scheme into itself
  have h := hle x⁻¹
  rw [GrpObj.inv_comp, ← leftTranslation_inv] at h
  calc i.left.ker
      = i.left.ker.comap ((leftTranslation (x ≫ i)).hom ≫ (leftTranslation (x ≫ i)).inv).left := by
        rw [Iso.hom_inv_id, Over.id_left, Scheme.IdealSheafData.comap_id]
    _ = (i.left.ker.comap (leftTranslation (x ≫ i)).inv.left).comap
          (leftTranslation (x ≫ i)).hom.left := by
        rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
    _ ≤ i.left.ker.comap (leftTranslation (x ≫ i)).hom.left :=
        Scheme.IdealSheafData.comap_mono _ h

/-- **A closed subgroup scheme is stable under translation by its points**: if `Q` is an `S`-point
of a closed subgroup scheme `V(I)` of `G`, then translation by the inverse of `Q` pulls `I` back to
itself. -/
theorem comap_leftTranslation_inv_of_le_ker {I : G.left.IdealSheafData}
    (hI : ∃ _ : GrpObj (Over.mk (I.subschemeι ≫ G.hom)),
      IsMonHom (Over.homMk I.subschemeι : Over.mk (I.subschemeι ≫ G.hom) ⟶ G))
    {Q : 𝟙_ (Over S) ⟶ G} (hQ : I ≤ Q.left.ker) :
    I.comap (leftTranslation Q).inv.left = I := by
  obtain ⟨_, _⟩ := hI
  let i : Over.mk (I.subschemeι ≫ G.hom) ⟶ G := Over.homMk I.subschemeι
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hi : i.left.ker = I := Scheme.IdealSheafData.ker_subschemeι _
  -- `Q` is a point of the subgroup scheme, through the lift `closedImmersionOverLift i Q _`
  have h := ker_comap_leftTranslation i (closedImmersionOverLift i Q (hi.trans_le hQ))⁻¹
  rwa [GrpObj.inv_comp, closedImmersionOverLift_comp, ← leftTranslation_inv, hi] at h

end TauCeti.GroupScheme

namespace CategoryTheory.Over.Hom

/-- Points factoring through a closed immersion that is a monoid homomorphism remain in its
closed subscheme after multiplication. -/
theorem le_ker_mul {S : Scheme.{u}} {X Y Z : Over S} [MonObj X] [MonObj Y]
    (i : X ⟶ Y) [IsClosedImmersion i.left] [IsMonHom i] (x y : Z ⟶ Y)
    (hx : i.left.ker ≤ x.left.ker) (hy : i.left.ker ≤ y.left.ker) :
    i.left.ker ≤ (x * y).left.ker := by
  let x' := TauCeti.closedImmersionOverLift i x hx
  let y' := TauCeti.closedImmersionOverLift i y hy
  have he : (x' * y') ≫ i = x * y := by
    simp [MonObj.mul_comp, x', y']
  rw [← he, Over.comp_left]
  exact Scheme.Hom.le_ker_comp (x' * y').left i.left

/-- Points factoring through a closed immersion that is a monoid homomorphism remain in its
closed subscheme after taking powers. -/
theorem le_ker_pow {S : Scheme.{u}} {X Y Z : Over S} [MonObj X] [MonObj Y]
    (i : X ⟶ Y) [IsClosedImmersion i.left] [IsMonHom i] (x : Z ⟶ Y)
    (hx : i.left.ker ≤ x.left.ker) (n : ℕ) : i.left.ker ≤ (x ^ n).left.ker := by
  rw [← TauCeti.closedImmersionOverLift_comp i x hx, ← MonObj.pow_comp, Over.comp_left]
  exact Scheme.Hom.le_ker_comp _ i.left

end CategoryTheory.Over.Hom
