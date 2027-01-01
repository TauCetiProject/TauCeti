/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Rational points centralizing a closed subgroup

Let `G = Spec H` be an affine group over a commutative ring `R` and `L ⊆ G` a closed subgroup, cut
out by a Hopf ideal `J`. A rational point `g` of `G` *centralizes* `L` when conjugation by `g`
restricts to the identity of the scheme `L`: in coordinates, the coordinate automorphism of
`x ↦ g x g⁻¹` fixes every function modulo `J`. These points form a subgroup
`TauCeti.HopfIdeal.centralizerPoints` of `G(R)`, the group of rational points of the centralizer
functor `C_G(L)`.

The condition is the functorial one: `g` centralizes `L` exactly when its image in `G(A)` commutes
with every point of `L(A)`, for every commutative `R`-algebra `A`
(`TauCeti.HopfIdeal.mem_centralizerPoints_iff_forall_commute`). Commuting with the rational points
of `L` alone is weaker: for `L = μ_p` over a field of characteristic `p` the only rational point
is the identity. One value algebra decides it, namely `H ⧸ J` with the tautological point of `L`,
and the subgroup is defined by that single condition.

The points centralizing the whole group are the central points
(`TauCeti.HopfIdeal.centralizerPoints_bot`), and every point centralizes the trivial subgroup. A
centralizing point normalizes `L` (`TauCeti.HopfIdeal.centralizerPoints_le_stabilizer`), and a
normalizing point centralizes `L` exactly when the endomorphism of `L` it induces,
`TauCeti.HopfIdeal.quotientPointConjugation`, is the identity.

## Main declarations

* `TauCeti.HopfIdeal.centralizerPoints`: the subgroup of rational points centralizing the closed
  subgroup cut out by a Hopf ideal.
* `TauCeti.HopfIdeal.mem_centralizerPoints_iff_commute_mkₐ`: membership as commuting with the
  tautological point.
* `TauCeti.HopfIdeal.mem_centralizerPoints_iff`: membership in coordinates.
* `TauCeti.HopfIdeal.mem_centralizerPoints_ker_iff_commute`: a rational point centralizes the image
  of a homomorphism exactly when it commutes with the homomorphism.
* `TauCeti.HopfIdeal.commute_mapValue_of_mem_centralizerPoints` and
  `TauCeti.HopfIdeal.mem_centralizerPoints_iff_forall_commute`: membership on points.
* `TauCeti.HopfIdeal.centralizerPoints_bot`: the centralizer of the whole group is the center.
* `TauCeti.HopfIdeal.conj_mem_centralizerPoints_conjugate_iff`: the centralizing points of a
  conjugate.
* `TauCeti.HopfIdeal.centralizerPoints_le_stabilizer`: centralizing points normalize.
* `TauCeti.HopfIdeal.quotientPointConjugation_eq_id_iff`: a normalizing point centralizes exactly
  when it induces the identity of the subgroup.

## References

* J. S. Milne, *Algebraic Groups* (2017), §1.k.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.HopfIdeal

universe u v w

variable {R : Type u} [CommRing R] {H : Type v} [CommRing H] [HopfAlgebra R H]

/-- The rational points of an affine group `G = Spec H` centralizing the closed subgroup `L` cut
out by the Hopf ideal `J`: the points whose image in `G(H ⧸ J)` commutes with the tautological
point of `L`, the quotient map `H → H ⧸ J`. This is the group of rational points of the
centralizer functor of `L`. -/
noncomputable def centralizerPoints (J : HopfIdeal R H) : Subgroup (WithConv (H →ₐ[R] R)) :=
  (Subgroup.centralizer {toConv (Ideal.Quotient.mkₐ R J.toIdeal)}).comap
    (AlgHom.mapValue (H := H) (Algebra.ofId R (H ⧸ J.toIdeal)))

variable {J : HopfIdeal R H} {g : WithConv (H →ₐ[R] R)}

/-- A rational point centralizes the closed subgroup `L` cut out by `J` exactly when its image
commutes with the tautological point of `L`, with values in `H ⧸ J`. -/
theorem mem_centralizerPoints_iff_commute_mkₐ :
    g ∈ J.centralizerPoints ↔
      Commute (AlgHom.mapValue (H := H) (Algebra.ofId R (H ⧸ J.toIdeal)) g)
        (toConv (Ideal.Quotient.mkₐ R J.toIdeal)) := by
  rw [centralizerPoints, Subgroup.mem_comap, Subgroup.mem_centralizer_iff, commute_iff_eq]
  simp only [Set.mem_singleton_iff, forall_eq, eq_comm]

/-- A rational point centralizes the closed subgroup cut out by `J` exactly when conjugation by
it fixes every function modulo `J`. -/
theorem mem_centralizerPoints_iff :
    g ∈ J.centralizerPoints ↔ ∀ x, HopfAlgebra.pointConjugationAlgHom g x - x ∈ J := by
  -- Conjugating the tautological point precomposes the quotient map with the coordinate map.
  rw [mem_centralizerPoints_iff_commute_mkₐ,
    HopfAlgebra.commute_mapValue_iff_comp_pointConjugationAlgHom_eq, ofConv_toConv, AlgHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [AlgHom.comp_apply, mkₐ_eq_mkₐ_iff]

/-- A rational point centralizes the image of a homomorphism `f : L → G` exactly when it commutes
with `f`, as a point of `G` with values in the coordinate ring of `L`. -/
theorem mem_centralizerPoints_ker_iff_commute {C : Type w} [CommRing C] [HopfAlgebra R C]
    [Module.Flat R C] {f : H →ₐc[R] C}
    [Module.Flat R (H ⧸ RingHom.ker (f.toAlgHom : H →+* C))] :
    g ∈ (HopfIdeal.ker f).centralizerPoints ↔
      Commute (AlgHom.mapValue (H := H) (Algebra.ofId R C) g) (toConv f.toAlgHom) := by
  rw [mem_centralizerPoints_iff, HopfAlgebra.commute_mapValue_iff_comp_pointConjugationAlgHom_eq,
    ofConv_toConv, AlgHom.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_ker, map_sub, sub_eq_zero, AlgHom.comp_apply, BialgHom.coe_toAlgHom]

/-- A larger Hopf ideal cuts out a smaller closed subgroup, which more rational points
centralize. -/
theorem centralizerPoints_mono {K : HopfIdeal R H} (h : J ≤ K) :
    J.centralizerPoints ≤ K.centralizerPoints :=
  fun _ hg ↦ mem_centralizerPoints_iff.mpr fun x ↦ h (mem_centralizerPoints_iff.mp hg x)

/-- A rational point centralizing a closed subgroup `L` commutes with the points of `L` with
values in every commutative algebra, in any universe. -/
theorem commute_mapValue_of_mem_centralizerPoints (hg : g ∈ J.centralizerPoints)
    {A : Type w} [CommRing A] [Algebra R A]
    {x : WithConv (H →ₐ[R] A)}
    (hx : x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J
      (CommAlgCat.of R A)) :
    Commute (AlgHom.mapValue (H := H) (Algebra.ofId R A) g) x := by
  -- Conjugating `x` by `g` precomposes it with the coordinate map, which `x` does not see.
  refine HopfAlgebra.commute_mapValue_iff_comp_pointConjugationAlgHom_eq.mpr <|
    AlgHom.ext fun y ↦ ?_
  rw [AlgHom.comp_apply, ← sub_eq_zero, ← map_sub]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff (_root_.CommHopfAlgCat.of R H) J
    (CommAlgCat.of R A) x).mp hx _ (mem_centralizerPoints_iff.mp hg y)

/-- **Centralizing a closed subgroup is the functorial condition.** A rational point `g`
centralizes the closed subgroup `L` cut out by `J` exactly when its image commutes with every
point of `L` with values in every commutative algebra. -/
theorem mem_centralizerPoints_iff_forall_commute :
    g ∈ J.centralizerPoints ↔
      ∀ (A : CommAlgCat.{v} R) (x : WithConv (H →ₐ[R] A)),
        x ∈ CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) J A →
          Commute (AlgHom.mapValue (H := H) (Algebra.ofId R A) g) x := by
  refine ⟨fun hg A x hx ↦ commute_mapValue_of_mem_centralizerPoints hg hx,
    fun h ↦ mem_centralizerPoints_iff_commute_mkₐ.mpr
      (h (CommAlgCat.of R (H ⧸ J.toIdeal)) _ ?_)⟩
  -- The tautological point of `L`, with values in `H ⧸ J`, is a point of `L`.
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro y hy
  rw [ofConv_toConv, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_toIdeal.mpr hy)

/-- Every rational point centralizes the trivial subgroup. -/
@[simp]
theorem centralizerPoints_augmentation : (augmentation R H).centralizerPoints = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ mem_centralizerPoints_iff_forall_commute.mpr fun A x hx ↦ ?_
  rw [CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ A hx]
  exact Commute.one_right _

/-- The rational points centralizing the whole group are the central points. -/
@[simp]
theorem centralizerPoints_bot :
    (⊥ : HopfIdeal R H).centralizerPoints = HopfAlgebra.center R H R := by
  ext g
  refine ⟨fun hg ↦ HopfAlgebra.mem_center.mpr
      ((HopfAlgebra.isCentralPoint_def g).mpr fun B _ _ φ h ↦ ?_),
    fun hg ↦ mem_centralizerPoints_iff_commute_mkₐ.mpr
      ((HopfAlgebra.mem_center.mp hg).commute_mapValue _ _)⟩
  rw [Subsingleton.elim φ (Algebra.ofId R B)]
  exact commute_mapValue_of_mem_centralizerPoints hg
    ((CommHopfAlgCat.quotientPointsSubgroup_bot (_root_.CommHopfAlgCat.of R H)
      (CommAlgCat.of R B)).ge (Subgroup.mem_top h))

/-- A rational point centralizing a closed subgroup normalizes it. -/
theorem conjugate_eq_self_of_mem_centralizerPoints (hg : g ∈ J.centralizerPoints) :
    J.conjugate g = J := by
  ext x
  -- The function `x` and its conjugate by `g` differ by an element of `J`.
  have hx := mem_toIdeal.mpr (mem_centralizerPoints_iff.mp hg x)
  rw [mem_conjugate, ← mem_toIdeal, ← mem_toIdeal]
  exact ⟨fun h ↦ (Submodule.sub_mem_iff_right _ h).mp hx,
    fun h ↦ (Submodule.sub_mem_iff_left _ h).mp hx⟩

/-- A rational point `x` centralizes a closed subgroup `L` exactly when `g x g⁻¹` centralizes
`g L g⁻¹`. -/
@[simp]
theorem conj_mem_centralizerPoints_conjugate_iff {J : HopfIdeal R H}
    {g x : WithConv (H →ₐ[R] R)} :
    g * x * g⁻¹ ∈ (J.conjugate g).centralizerPoints ↔ x ∈ J.centralizerPoints := by
  simp only [mem_centralizerPoints_iff, mem_conjugate, map_sub,
    HopfAlgebra.pointConjugationAlgHom_mul, AlgHom.comp_apply,
    HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv]
  refine ⟨fun h y ↦ ?_, fun h y ↦ h _⟩
  simpa only [HopfAlgebra.pointConjugationAlgHom_apply_pointConjugationAlgHom_inv] using
    h (HopfAlgebra.pointConjugationAlgHom g⁻¹ y)

/-- The rational points centralizing a closed subgroup lie in the stabilizer of its Hopf ideal
under conjugation. -/
theorem centralizerPoints_le_stabilizer (J : HopfIdeal R H) :
    J.centralizerPoints ≤ MulAction.stabilizer (WithConv (H →ₐ[R] R)) J :=
  fun _ hg ↦ MulAction.mem_stabilizer_iff.mpr (conjugate_eq_self_of_mem_centralizerPoints hg)

/-- A rational point normalizing a closed subgroup `L` centralizes it exactly when the
endomorphism of `L` it induces by conjugation is the identity. -/
theorem quotientPointConjugation_eq_id_iff (hg : J ≤ J.conjugate g) :
    J.quotientPointConjugation g hg = BialgHom.id R (H ⧸ J.toIdeal) ↔
      g ∈ J.centralizerPoints := by
  rw [mem_centralizerPoints_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ BialgHom.ext fun q ↦ ?_⟩
  · rw [← mem_toIdeal, ← Ideal.Quotient.eq, ← quotientPointConjugation_mk J g hg, h,
      BialgHom.id_apply]
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [quotientPointConjugation_mk, BialgHom.id_apply]
    exact Ideal.Quotient.eq.mpr (mem_toIdeal.mpr (h x))

end TauCeti.HopfIdeal
