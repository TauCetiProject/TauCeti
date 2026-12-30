/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Stabilizer
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Affine

/-!
# Orbits of the positive loop group on the loop Grassmannian

Let `G = Spec H` be an affine group over `k`. The positive loop group `L⁺G` acts on the loop
Grassmannian `Gr_G`, the fpqc sheafification of `LG / L⁺G`, by left translation. The orbit of the
point defined by a loop `x ∈ LG(k)` is an fpqc subsheaf of `Gr_G`: a section of it is only fpqc
locally of the form `g x` for a positive loop `g`.

Over a finite field no covering is needed for the sections over `k` if the stabilizer
`L⁺G ∩ x L⁺G x⁻¹` is geometrically connected: every point over `k` of the orbit is of the form `g x`
with `g ∈ L⁺G(k) = G(k⟦t⟧)`. For the proof, write the point as `g x` with `g` over a field extension
of `k`. The point and `x` are fixed by the Frobenius `F`, so `g⁻¹ F(g)` lies in the stabilizer. By
Lang's theorem for the stabilizer, `g` can be changed to a rational positive loop.
The stabilizer is an affine group which is not of finite type in general.

This applies to `x = t^λ` for a cocharacter `λ` of a smooth connected group. Here `t^λ` is usually
not a positive loop.

## Main definitions

* `TauCeti.HopfAlgebra.positiveLoopOrbit x`: the orbit of `x` under `L⁺G`.

## Main results

* `TauCeti.HopfAlgebra.positiveLoopPerm_constPt_loopGrassmannianClass_eq_iff`: the stabilizer of
  the point defined by `x` is `positiveLoopStabilizer x`.
* `TauCeti.HopfAlgebra.mem_positiveLoopOrbit_iff`: the points of the orbit of `x` are those which
  become of the form `g x` over each of finitely many algebras with faithfully flat product.
* `TauCeti.HopfAlgebra.loopGrassmannianProjection_app_mem_positiveLoopOrbit`: the classes of the
  loops in the double coset of `x` for the positive loops lie in the orbit of `x`.
* `TauCeti.HopfAlgebra.isSheaf_positiveLoopOrbit`: the orbit is an fpqc sheaf.
* `TauCeti.HopfAlgebra.positiveLoopPerm_mem_positiveLoopOrbit_iff` and
  `TauCeti.HopfAlgebra.positiveLoopOrbit_le_iff`: the orbit is stable under positive loops, and it
  is the smallest fpqc subsheaf containing the points `g x`.
* `TauCeti.HopfAlgebra.positiveLoopOrbit_le_positiveLoopOrbit_iff`: the orbit of `x` contains the
  orbit of `y` exactly when it contains `y`.
* `TauCeti.HopfAlgebra.exists_field_map_eq_positiveLoopPerm_of_mem_positiveLoopOrbit`: a point of
  the orbit of `x` over a nonzero algebra is of the form `g x` over some field.
* `TauCeti.HopfAlgebra.exists_field_mapValue_mem_doubleCoset_of_mem_positiveLoopOrbit`: if the
  orbits of `x` and `y` have a common point over a nonzero algebra, then `x` and `y` lie in the same
  double coset for the positive loops over some field.
* `TauCeti.HopfAlgebra.mem_positiveLoopOrbit_obj_baseRing_iff_of_geometricallyConnected`: the
  rational points of the orbit of `x` lift to positive loops, if the stabilizer of `x` is
  geometrically connected.
* `TauCeti.HopfAlgebra.mem_positiveLoopOrbit_loopPoint_obj_baseRing_iff`: the rational points of the
  orbit of `t^λ` lift to positive loops, for a smooth connected group.

## References

* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Lemma 5.2.5, whose argument is followed here.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017).
-/

public section

open CategoryTheory Opposite WithConv TauCeti.Cocharacter TauCeti.FunctorOfPoints
open scoped LaurentPolynomial LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

section Points

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

/-- **The stabilizer of a point of the loop Grassmannian.** Two positive loops `g`, `g'` over `R`
take the class of `x ∈ LG(k)` to the same point exactly when `g⁻¹ g'` lies in
`positiveLoopStabilizer x R`. -/
theorem positiveLoopPerm_constPt_loopGrassmannianClass_eq_iff (x : WithConv (H →ₐ[k] k⸨X⸩))
    (A : CommAlgCat.{u} k) (g g' : WithConv (H →ₐ[k] A⟦X⟧)) :
    positiveLoopPerm k H (op (op A)) g (constPt (loopGrassmannianClass x) A) =
        positiveLoopPerm k H (op (op A)) g' (constPt (loopGrassmannianClass x) A) ↔
      g⁻¹ * g' ∈ positiveLoopStabilizer x A := by
  let i : WithConv (H →ₐ[k] A⟦X⟧) →* WithConv (H →ₐ[k] A⸨X⸩) :=
    AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
  let y := AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k A)) x
  have h (g) : positiveLoopPerm k H (op (op A)) g (constPt (loopGrassmannianClass x) A) =
      loopGrassmannianClass (i g * y) := by
    rw [constPt_loopGrassmannianClass]
    exact positiveLoopPerm_loopGrassmannianClass g y
  have hy : (i g * y)⁻¹ * (i g' * y) = positiveLoopConjInv x A (g⁻¹ * g') := by
    rw [positiveLoopConjInv_apply]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, i, y]
  rw [h, h, mem_positiveLoopStabilizer_iff_forall_coeff_eq_zero, ← hy,
    loopGrassmannianClass_eq_iff]

/-- **The orbit of a point under the positive loop group.** For `x ∈ LG(k)`, the fpqc subsheaf
`L⁺G · x` of `Gr_G`: its sections are the points of `Gr_G` which are fpqc locally of the form
`g x` for a positive loop `g`. -/
def positiveLoopOrbit (x : WithConv (H →ₐ[k] k⸨X⸩)) : Subfunctor (loopGrassmannian k H).obj :=
  Subfunctor.sheafify (CommAlgCat.fpqcTopology k)
    { obj A := Set.range fun g ↦
        positiveLoopPerm k H A g (constPt (loopGrassmannianClass x) A.unop.unop)
      map {A B} f := by
        rintro _ ⟨g, rfl⟩
        exact ⟨_, ((loopGrassmannian_map_positiveLoopPerm f g _).trans
          (congrArg _ (map_constPt _ f.unop.unop))).symm⟩ }

/-- **Membership in the orbit.** A point `z` of `Gr_G(A)` lies in the orbit of `x` exactly when
there are finitely many `A`-algebras `B i`, with faithfully flat product, over each of which `z` is
of the form `g x` for a positive loop `g`. -/
theorem mem_positiveLoopOrbit_iff {x : WithConv (H →ₐ[k] k⸨X⸩)} {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (positiveLoopOrbit x).obj A ↔
      ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} k) (f : ∀ i, A.unop.unop ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat ∧
          ∀ i, ∃ g : WithConv (H →ₐ[k] (B i)⟦X⟧), (loopGrassmannian k H).obj.map (f i).op.op z =
            positiveLoopPerm k H (op (op (B i))) g (constPt (loopGrassmannianClass x) (B i)) := by
  -- By definition `z` is in the orbit if the maps along which it becomes of this form are a
  -- covering sieve.
  simp only [eq_comm (a := (loopGrassmannian k H).obj.map _ z)]
  exact CommAlgCat.mem_fpqcTopology_iff

/-- The orbit of `x` is a sheaf for the fpqc topology. -/
theorem isSheaf_positiveLoopOrbit (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    Presieve.IsSheaf (CommAlgCat.fpqcTopology k) (positiveLoopOrbit x).toFunctor :=
  Subfunctor.sheafify_isSheaf _
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property)

/-- The points `g x`, for a positive loop `g`, lie in the orbit of `x`. -/
theorem positiveLoopPerm_constPt_loopGrassmannianClass_mem_positiveLoopOrbit
    (x : WithConv (H →ₐ[k] k⸨X⸩)) (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) :
    positiveLoopPerm k H A g (constPt (loopGrassmannianClass x) A.unop.unop) ∈
      (positiveLoopOrbit x).obj A :=
  Subfunctor.le_sheafify _ _ _ ⟨g, rfl⟩

/-- The point `x` lies in its orbit. -/
@[simp]
theorem constPt_loopGrassmannianClass_mem_positiveLoopOrbit (x : WithConv (H →ₐ[k] k⸨X⸩))
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    constPt (loopGrassmannianClass x) A.unop.unop ∈ (positiveLoopOrbit x).obj A := by
  simpa only [map_one, Equiv.Perm.coe_one, id_eq] using
    positiveLoopPerm_constPt_loopGrassmannianClass_mem_positiveLoopOrbit x A 1

/-- If a loop `y` over `A` lies in the double coset `L⁺G(A) x L⁺G(A)` of a loop `x` over `k`, then
the class of `y` lies in the orbit of `x`. -/
theorem loopGrassmannianProjection_app_mem_positiveLoopOrbit {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} {y : WithConv (H →ₐ[k] A.unop.unop⸨X⸩)}
    (hy : y ∈ DoubleCoset.doubleCoset
      (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) x)
      (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k :
        A.unop.unop⟦X⟧ →ₐ[k] A.unop.unop⸨X⸩)).range
      (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k :
        A.unop.unop⟦X⟧ →ₐ[k] A.unop.unop⸨X⸩)).range) :
    (loopGrassmannianProjection k H).app A (ULift.up y) ∈ (positiveLoopOrbit x).obj A := by
  obtain ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy
  have h : (loopGrassmannianProjection k H).app A (ULift.up
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g *
        AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) x)) ∈
      (positiveLoopOrbit x).obj A := by
    have h := positiveLoopPerm_constPt_loopGrassmannianClass_mem_positiveLoopOrbit x A g
    rw [constPt_loopGrassmannianClass, loopGrassmannianClass_def] at h
    rwa [← positiveLoopPerm_loopGrassmannianProjection_app]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact (loopGrassmannianProjection_app_eq_iff k H A _ _).mpr ⟨g', (positiveLoopToLoop_app_apply
    k H _ g').trans (inv_mul_cancel_left _ _).symm⟩ ▸ h

/-- **Minimality of the orbit.** The orbit of `x` is the smallest fpqc subsheaf of `Gr_G` which
contains the points `g x` for all positive loops `g`. -/
theorem positiveLoopOrbit_le_iff {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {F : Subfunctor (loopGrassmannian k H).obj}
    (hF : Presieve.IsSheaf (CommAlgCat.fpqcTopology k) F.toFunctor) :
    positiveLoopOrbit x ≤ F ↔
      ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
        positiveLoopPerm k H A g (constPt (loopGrassmannianClass x) A.unop.unop) ∈ F.obj A := by
  refine ⟨fun h A g ↦
    h A (positiveLoopPerm_constPt_loopGrassmannianClass_mem_positiveLoopOrbit x A g), fun h ↦ ?_⟩
  refine Subfunctor.sheafify_le _ _ ?_
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property) hF
  rintro A _ ⟨g, rfl⟩
  exact h A g

/-- **The orbit is stable under positive loops.** -/
@[simp]
theorem positiveLoopPerm_mem_positiveLoopOrbit_iff {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧))
    {z : (loopGrassmannian k H).obj.obj A} :
    positiveLoopPerm k H A g z ∈ (positiveLoopOrbit x).obj A ↔ z ∈ (positiveLoopOrbit x).obj A := by
  have key (g) {z} (hz : z ∈ (positiveLoopOrbit x).obj A) :
      positiveLoopPerm k H A g z ∈ (positiveLoopOrbit x).obj A := by
    obtain ⟨n, B, f, hff, hmem⟩ := mem_positiveLoopOrbit_iff.mp hz
    refine mem_positiveLoopOrbit_iff.mpr ⟨n, B, f, hff, fun i ↦ ?_⟩
    obtain ⟨g', hg'⟩ := hmem i
    exact ⟨_, by rw [loopGrassmannian_map_positiveLoopPerm, hg', ← Equiv.Perm.mul_apply, ← map_mul]⟩
  refine ⟨fun hz ↦ ?_, key g⟩
  have := key g⁻¹ hz
  rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at this

/-- The orbit of `x` contains the orbit of `y` exactly when it contains the point `y`. -/
theorem positiveLoopOrbit_le_positiveLoopOrbit_iff {x y : WithConv (H →ₐ[k] k⸨X⸩)} :
    positiveLoopOrbit y ≤ positiveLoopOrbit x ↔
      loopGrassmannianClass y ∈ (positiveLoopOrbit x).obj (op (op (.of k k))) := by
  refine ⟨fun h ↦ h _ ?_, fun h ↦ (positiveLoopOrbit_le_iff (isSheaf_positiveLoopOrbit x)).mpr
    fun A g ↦ (positiveLoopPerm_mem_positiveLoopOrbit_iff g).mpr ?_⟩
  · simpa only [constPt_self] using
      constPt_loopGrassmannianClass_mem_positiveLoopOrbit y (op (op (.of k k)))
  · rw [constPt_def]
    exact (positiveLoopOrbit x).map _ h

/-- Membership in an orbit can be tested over a faithfully flat algebra. -/
theorem map_mem_positiveLoopOrbit_iff_of_faithfullyFlat {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) (hf : f.hom.toRingHom.FaithfullyFlat)
    {z : (loopGrassmannian k H).obj.obj (op (op A))} :
    (loopGrassmannian k H).obj.map f.op.op z ∈ (positiveLoopOrbit x).obj (op (op B)) ↔
      z ∈ (positiveLoopOrbit x).obj (op (op A)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (positiveLoopOrbit x).map f.op.op h⟩
  refine (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).mp
    (loopGrassmannian k H).property)).mp (isSheaf_positiveLoopOrbit x) _ z ?_
  exact GrothendieckTopology.superset_covering _
    ((Sieve.generate_le_iff _ _).mpr (by rintro _ _ ⟨⟩; exact h))
    (CommAlgCat.generate_singleton_op_mem_fpqcTopology f hf)

/-- **Points of an orbit become of the form `g x` over a field.** A point of the orbit of `x` over a
nonzero algebra `A` is of the form `g x`, for a positive loop `g`, over some field over `A`. -/
theorem exists_field_map_eq_positiveLoopPerm_of_mem_positiveLoopOrbit
    {x : WithConv (H →ₐ[k] k⸨X⸩)} {A : CommAlgCat.{u} k} [Nontrivial A]
    {z : (loopGrassmannian k H).obj.obj (op (op A))}
    (hz : z ∈ (positiveLoopOrbit x).obj (op (op A))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (f : A ⟶ .of k K)
      (g : WithConv (H →ₐ[k] K⟦X⟧)), (loopGrassmannian k H).obj.map f.op.op z =
        positiveLoopPerm k H (op (op (.of k K))) g
          (constPt (loopGrassmannianClass x) (.of k K)) := by
  obtain ⟨n, B, f, hff, hmem⟩ := mem_positiveLoopOrbit_iff.mp hz
  -- One of the finitely many covering algebras is nonzero, since `A` is.
  obtain ⟨i, hi⟩ : ∃ i, Nontrivial (B i) := by
    by_contra! h
    exact not_subsingleton A hff.injective.subsingleton
  obtain ⟨g, hg⟩ := hmem i
  -- Pass to a residue field of this algebra.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (B i)
  let q : B i ⟶ .of k (B i ⧸ m) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)
  refine ⟨B i ⧸ m, Ideal.Quotient.field m, inferInstance, f i ≫ q,
    AlgHom.mapValue (PowerSeries.mapAlgHom q.hom) g, ?_⟩
  rw [op_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hg,
    loopGrassmannian_map_positiveLoopPerm, map_constPt, Quiver.Hom.unop_op, Quiver.Hom.unop_op]

/-- **Loops whose orbits have a common point.** If the orbits of the loops `x` and `y` over `k` have
a common point over a nonzero algebra `A`, then over some field `K` over `A` the loop `y` lies in
the double coset `L⁺G(K) x L⁺G(K)`. -/
theorem exists_field_mapValue_mem_doubleCoset_of_mem_positiveLoopOrbit
    {x y : WithConv (H →ₐ[k] k⸨X⸩)} {A : CommAlgCat.{u} k} [Nontrivial A]
    {z : (loopGrassmannian k H).obj.obj (op (op A))}
    (hx : z ∈ (positiveLoopOrbit x).obj (op (op A)))
    (hy : z ∈ (positiveLoopOrbit y).obj (op (op A))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : A ⟶ .of k K),
      AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k K)) y ∈ DoubleCoset.doubleCoset
        (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k K)) x)
        (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k : K⟦X⟧ →ₐ[k] K⸨X⸩)).range
        (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k : K⟦X⟧ →ₐ[k] K⸨X⸩)).range := by
  obtain ⟨K, _, _, f, g, hg⟩ := exists_field_map_eq_positiveLoopPerm_of_mem_positiveLoopOrbit hx
  obtain ⟨L, _, _, f', g', hg'⟩ := exists_field_map_eq_positiveLoopPerm_of_mem_positiveLoopOrbit
    ((positiveLoopOrbit y).map f.op.op hy)
  refine ⟨L, inferInstance, inferInstance, f ≫ f', ?_⟩
  rw [hg, loopGrassmannian_map_positiveLoopPerm, map_constPt, constPt_loopGrassmannianClass,
    constPt_loopGrassmannianClass] at hg'
  simp only [Quiver.Hom.unop_op] at hg'
  -- `g₁ x` and `g' y` have the same class over `L`, so `(g₁ x)⁻¹ g' y = c` is a positive loop.
  obtain ⟨c, hc⟩ := mem_range_mapValue_ofPowerSeriesAlg_iff.mpr <|
    loopGrassmannianClass_eq_iff.mp <| (positiveLoopPerm_loopGrassmannianClass _ _).symm.trans <|
      hg'.trans (positiveLoopPerm_loopGrassmannianClass _ _)
  refine DoubleCoset.mem_doubleCoset.mpr
    ⟨_, ⟨g'⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom f'.hom) g, rfl⟩, _, ⟨c, rfl⟩, ?_⟩
  rw [hc, map_mul, map_inv]
  group

/-- A relation `z = g x` over a `k`-algebra `A` between points `z` and `x` of the loop Grassmannian
over `k` persists over every `A`-algebra. -/
private theorem constPt_eq_positiveLoopPerm_map
    {z w : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) {g : WithConv (H →ₐ[k] A⟦X⟧)}
    (hg : constPt z A = positiveLoopPerm k H (op (op A)) g (constPt w A)) :
    constPt z B = positiveLoopPerm k H (op (op B))
      (AlgHom.mapValue (PowerSeries.mapAlgHom f.hom) g) (constPt w B) := by
  rw [← map_constPt z f, hg, loopGrassmannian_map_positiveLoopPerm, map_constPt,
    Quiver.Hom.unop_op, Quiver.Hom.unop_op]

/-- If `z = g x` for points `z` and `x` of the loop Grassmannian over `k`, then `g` and its image
under an endomorphism of the coefficients differ by an element of the stabilizer of `x`. -/
private theorem inv_mul_mapValue_mem_positiveLoopStabilizer {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))} {A : CommAlgCat.{u} k}
    (f : A ⟶ A) {g : WithConv (H →ₐ[k] A⟦X⟧)}
    (hg : constPt z A = positiveLoopPerm k H (op (op A)) g (constPt (loopGrassmannianClass x) A)) :
    g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom f.hom) g ∈ positiveLoopStabilizer x A :=
  (positiveLoopPerm_constPt_loopGrassmannianClass_eq_iff x A _ _).mp
    (hg.symm.trans (constPt_eq_positiveLoopPerm_map f hg))

end Points

section Rational

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

/-- The rational points of a Frobenius-stable coset of a connected closed subgroup, for a
description `e`, `e₀` of the points of the group over a domain `K` and over `k`: if `F` and `i` are
the Frobenius and the inclusion of the rational points in this description, and `S` is the subgroup
of the points of the closed subgroup, then every `g` with `g⁻¹ F(g) ∈ S` satisfies `g S = i(g₀) S`
for a rational point `g₀`. The groups of points are abstract here, so that applying this to the
positive loop group does not make Lean unfold its coordinate ring. -/
private theorem exists_inv_mul_mem_of_pointsMulEquiv [Fintype k] {H : CommHopfAlgCat.{u} k}
    {K : Type u} [CommRing K] [IsDomain K] [Algebra k K] (I : HopfIdeal k H)
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H I))
    {M₀ M : Type*} [Group M₀] [Group M]
    (e₀ : WithConv (H →ₐ[k] k) ≃* M₀) (e : WithConv (H →ₐ[k] K) ≃* M) {F : M → M} {i : M₀ → M}
    (hF : ∀ q, e (AlgHom.mapValue (_root_.FiniteField.frobeniusAlgHom k K) q) = F (e q))
    (hi : ∀ q, e (AlgHom.mapValue (Algebra.ofId k K) q) = i (e₀ q)) {S : Subgroup M}
    (hS : ∀ q, q ∈ CommHopfAlgCat.quotientPointsSubgroup H I (.of k K) ↔ e q ∈ S) {g : M}
    (hg : g⁻¹ * F g ∈ S) : ∃ g₀, g⁻¹ * i g₀ ∈ S := by
  obtain ⟨q, rfl⟩ := e.surjective g
  obtain ⟨q₀, hq₀⟩ :=
    FiniteField.exists_inv_mul_mapValue_ofId_mem_of_inv_mul_frobeniusPoints_mem I hI (g := q)
      ((hS _).mpr (by
        rwa [map_mul, map_inv, FiniteField.frobeniusPoints_eq_mapValue, pow_one, hF]))
  exact ⟨e₀ q₀, by rw [← hi, ← map_inv, ← map_mul]; exact (hS _).mp hq₀⟩

/-- **Lang's theorem for the stabilizer of a loop**: over a finite field `k` and for a loop
`x ∈ LG(k)` with geometrically connected stabilizer, a coset of the stabilizer over a domain `A`
over `k` which is stable under the Frobenius of `A` contains the image of a positive loop
over `k`. -/
theorem exists_inv_mul_mapValue_ofId_mem_positiveLoopStabilizer [Fintype k]
    {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] {g : WithConv (H →ₐ[k] A⟦X⟧)}
    (hg : g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom (_root_.FiniteField.frobeniusAlgHom k A)) g ∈
        positiveLoopStabilizer x A) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k A)) g₀ ∈
        positiveLoopStabilizer x A :=
  exists_inv_mul_mem_of_pointsMulEquiv
    (H := .of k (positiveLoopHopfAlgebra k H)) (positiveLoopStabilizerHopfIdeal x) hx
    (positiveLoopPointsMulEquiv k H k) (positiveLoopPointsMulEquiv k H A)
    (positiveLoopPointsMulEquiv_naturality _) (positiveLoopPointsMulEquiv_naturality _)
    (mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff x) hg

/-- The case of a point given over a field extension of `k`. -/
private theorem exists_eq_positiveLoopPerm_of_field [Finite k]
    {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    (K : Type u) [Field K] [Algebra k K] {g : WithConv (H →ₐ[k] K⟦X⟧)}
    (hg : constPt z (.of k K) = positiveLoopPerm k H (op (op (.of k K))) g
      (constPt (loopGrassmannianClass x) (.of k K))) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      z = positiveLoopPerm k H (op (op (.of k k))) g₀ (loopGrassmannianClass x) := by
  let := Fintype.ofFinite k
  -- The Frobenius `F` of `K` fixes `z` and the class of `x`, so `g⁻¹ F(g)` stabilizes the latter.
  have hF := inv_mul_mapValue_mem_positiveLoopStabilizer
    (CommAlgCat.ofHom (_root_.FiniteField.frobeniusAlgHom k K)) hg
  rw [CommAlgCat.hom_ofHom] at hF
  obtain ⟨g₀, hg₀⟩ := exists_inv_mul_mapValue_ofId_mem_positiveLoopStabilizer hx hF
  -- `Gr_G` is a sheaf and `K` is faithfully flat over `k`, so the relation can be checked over `K`.
  refine ⟨g₀, CommAlgCat.map_injective_of_isSeparated_fpqcTopology
    ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property).isSeparated
    (CommAlgCat.ofHom (Algebra.ofId k K))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) ?_⟩
  rw [← constPt_eq_map, ← constPt_eq_map, constPt_positiveLoopPerm, hg]
  exact (positiveLoopPerm_constPt_loopGrassmannianClass_eq_iff x (.of k K) _ _).mpr hg₀

/-- **Descent of a relation `z = g x` to a finite field.** Let `x ∈ LG(k)` be a loop over a finite
field `k` whose stabilizer in `L⁺G` is geometrically connected, and `z` a point of `Gr_G` over `k`.
If the image of `z` over some nonzero `k`-algebra `A` is `g x` for some `g ∈ L⁺G(A)`, then
`z = g₀ x` for some `g₀ ∈ L⁺G(k) = G(k⟦t⟧)`. -/
theorem exists_eq_positiveLoopPerm_of_constPt_eq [Finite k] {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    {A : CommAlgCat.{u} k} [Nontrivial A] {g : WithConv (H →ₐ[k] A⟦X⟧)}
    (hg : constPt z A = positiveLoopPerm k H (op (op A)) g (constPt (loopGrassmannianClass x) A)) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      z = positiveLoopPerm k H (op (op (.of k k))) g₀ (loopGrassmannianClass x) := by
  -- Pass to a point over a residue field of `A`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  exact exists_eq_positiveLoopPerm_of_field hx (A ⧸ m)
    (constPt_eq_positiveLoopPerm_map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m)) hg)

/-- **Rational points of an orbit lift to positive loops.** Let `x ∈ LG(k)` be a loop over a finite
field `k` whose stabilizer in `L⁺G` is geometrically connected. Then the points over `k` of the
orbit `L⁺G · x` are the points `g x` for `g ∈ L⁺G(k) = G(k⟦t⟧)`. -/
theorem mem_positiveLoopOrbit_obj_baseRing_iff_of_geometricallyConnected [Finite k]
    {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))} :
    z ∈ (positiveLoopOrbit x).obj (op (op (.of k k))) ↔ ∃ g : WithConv (H →ₐ[k] k⟦X⟧),
      z = positiveLoopPerm k H (op (op (.of k k))) g (loopGrassmannianClass x) := by
  constructor
  · intro hz
    obtain ⟨K, _, _, f, g, hg⟩ :=
      exists_field_map_eq_positiveLoopPerm_of_mem_positiveLoopOrbit hz
    exact exists_eq_positiveLoopPerm_of_constPt_eq hx ((constPt_eq_map z f).trans hg)
  · rintro ⟨g, rfl⟩
    simpa only [constPt_self] using
      positiveLoopPerm_constPt_loopGrassmannianClass_mem_positiveLoopOrbit x (op (op (.of k k))) g

/-- **Rational points of the orbit of a coweight lift to positive loops.** Let `G = Spec H` be a
smooth connected affine group over a finite field `k`, and let `l` be a cocharacter of `G` over `k`.
Then the points over `k` of the orbit `L⁺G · t^l` are the points `g t^l` for `g ∈ G(k⟦t⟧)`. -/
theorem mem_positiveLoopOrbit_loopPoint_obj_baseRing_iff [Finite k] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] k[T;T⁻¹])
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))} :
    z ∈ (positiveLoopOrbit (Cocharacter.loopPoint k l)).obj (op (op (.of k k))) ↔
      ∃ g : WithConv (H →ₐ[k] k⟦X⟧),
        z = positiveLoopPerm k H (op (op (.of k k))) g
          (loopGrassmannianClass (Cocharacter.loopPoint k l)) :=
  mem_positiveLoopOrbit_obj_baseRing_iff_of_geometricallyConnected <|
    geometricallyConnectedCommHopfAlgProperty_quotient_positiveLoopStabilizerHopfIdeal_loopPoint l

end Rational

end

end TauCeti.HopfAlgebra
