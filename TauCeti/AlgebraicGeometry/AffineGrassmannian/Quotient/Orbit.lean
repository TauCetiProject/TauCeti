/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsSepClosed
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
with `g ∈ L⁺G(k) = G(k⟦t⟧)`. For the proof, write the point as `g x` with `g` over an algebraically
closed extension of `k`. The point and `x` are fixed by the Frobenius `F`, so `g⁻¹ F(g)` lies in the
stabilizer. By Lang's theorem for the stabilizer, `g` can be changed to a rational positive loop.
The stabilizer is an affine group which is not of finite type in general.

This applies to `x = t^λ` for a cocharacter `λ` of a smooth connected group. Here `t^λ` is usually
not a positive loop.

## Main definitions

* `TauCeti.HopfAlgebra.positiveLoopOrbit x`: the orbit of `x` under `L⁺G`.

## Main results

* `TauCeti.HopfAlgebra.positiveLoopPerm_extend_class_eq_iff`: the stabilizer of the point defined by
  `x` is `positiveLoopStabilizer x`.
* `TauCeti.HopfAlgebra.mem_positiveLoopOrbit_iff`: the points of the orbit of `x` are those which
  become of the form `g x` over each of finitely many algebras with faithfully flat product.
* `TauCeti.HopfAlgebra.isSheaf_positiveLoopOrbit`: the orbit is an fpqc sheaf.
* `TauCeti.HopfAlgebra.positiveLoopPerm_mem_positiveLoopOrbit_iff` and
  `TauCeti.HopfAlgebra.positiveLoopOrbit_le_iff`: the orbit is stable under positive loops, and it
  is the smallest fpqc subsheaf containing the points `g x`.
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

open CategoryTheory Opposite WithConv TauCeti.Cocharacter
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
theorem positiveLoopPerm_extend_class_eq_iff (x : WithConv (H →ₐ[k] k⸨X⸩))
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (g g' : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) :
    positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x)) =
        positiveLoopPerm k H A g' (loopGrassmannianExtend A (loopGrassmannianClass x)) ↔
      g⁻¹ * g' ∈ positiveLoopStabilizer x A.unop.unop := by
  let i : WithConv (H →ₐ[k] A.unop.unop⟦X⟧) →* WithConv (H →ₐ[k] A.unop.unop⸨X⸩) :=
    AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)
  let y := AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) x
  have h (g) : positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x)) =
      (loopGrassmannianProjection k H).app A (ULift.up (i g * y)) := by
    rw [loopGrassmannianExtend_class, positiveLoopPerm_projection_app]
  have hy : (i g * y)⁻¹ * (i g' * y) = positiveLoopConjInv x A.unop.unop (g⁻¹ * g') := by
    rw [positiveLoopConjInv_apply]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, i, y]
  rw [h, h, mem_positiveLoopStabilizer_iff, ← hy]
  -- `exact`, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
  -- unfolding.
  exact (loopGrassmannianProjection_app_eq_iff k H A _ _).trans mem_range_positiveLoopToLoop_app_iff

/-- **The orbit of a point under the positive loop group.** For `x ∈ LG(k)`, the fpqc subsheaf
`L⁺G · x` of `Gr_G`: its sections are the points of `Gr_G` which are fpqc locally of the form
`g x` for a positive loop `g`. -/
def positiveLoopOrbit (x : WithConv (H →ₐ[k] k⸨X⸩)) : Subfunctor (loopGrassmannian k H).obj :=
  Subfunctor.sheafify (CommAlgCat.fpqcTopology k)
    { obj A := Set.range fun g ↦
        positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x))
      map {A B} f := by
        rintro _ ⟨g, rfl⟩
        exact ⟨_, ((loopGrassmannian_map_positiveLoopPerm f g _).trans
          (congrArg _ (loopGrassmannian_map_extend f _))).symm⟩ }

/-- **Membership in the orbit.** A point `z` of `Gr_G(A)` lies in the orbit of `x` exactly when
there are finitely many `A`-algebras `B i`, with faithfully flat product, over each of which `z` is
of the form `g x` for a positive loop `g`. -/
theorem mem_positiveLoopOrbit_iff {x : WithConv (H →ₐ[k] k⸨X⸩)} {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {z : (loopGrassmannian k H).obj.obj A} :
    z ∈ (positiveLoopOrbit x).obj A ↔
      ∃ (n : ℕ) (B : Fin n → CommAlgCat.{u} k) (f : ∀ i, A.unop.unop ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat ∧
          ∀ i, ∃ g : WithConv (H →ₐ[k] (B i)⟦X⟧), (loopGrassmannian k H).obj.map (f i).op.op z =
            positiveLoopPerm k H (op (op (B i))) g
              (loopGrassmannianExtend (op (op (B i))) (loopGrassmannianClass x)) := by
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
theorem positiveLoopPerm_extend_class_mem_positiveLoopOrbit (x : WithConv (H →ₐ[k] k⸨X⸩))
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) :
    positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x)) ∈
      (positiveLoopOrbit x).obj A :=
  Subfunctor.le_sheafify _ _ _ ⟨g, rfl⟩

/-- The point `x` lies in its orbit. -/
theorem loopGrassmannianExtend_class_mem_positiveLoopOrbit (x : WithConv (H →ₐ[k] k⸨X⸩))
    (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    loopGrassmannianExtend A (loopGrassmannianClass x) ∈ (positiveLoopOrbit x).obj A := by
  simpa only [map_one, Equiv.Perm.coe_one, id_eq] using
    positiveLoopPerm_extend_class_mem_positiveLoopOrbit x A 1

/-- **Minimality of the orbit.** The orbit of `x` is the smallest fpqc subsheaf of `Gr_G` which
contains the points `g x` for all positive loops `g`. -/
theorem positiveLoopOrbit_le_iff {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {F : Subfunctor (loopGrassmannian k H).obj}
    (hF : Presieve.IsSheaf (CommAlgCat.fpqcTopology k) F.toFunctor) :
    positiveLoopOrbit x ≤ F ↔
      ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
        positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x)) ∈
          F.obj A := by
  refine ⟨fun h A g ↦ h A (positiveLoopPerm_extend_class_mem_positiveLoopOrbit x A g), fun h ↦ ?_⟩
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

/-- A point of the orbit of `x` over the nonzero base ring `k` is of the form `g x` over
some nonzero `k`-algebra. -/
theorem exists_extend_eq_positiveLoopPerm_of_mem_positiveLoopOrbit [Nontrivial k]
    {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    (hz : z ∈ (positiveLoopOrbit x).obj (op (op (.of k k)))) :
    ∃ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (_ : Nontrivial A.unop.unop)
      (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
      loopGrassmannianExtend A z =
        positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x)) := by
  obtain ⟨n, B, f, hff, hmem⟩ := mem_positiveLoopOrbit_iff.mp hz
  -- One of the finitely many covering algebras is nonzero, since `k` is.
  obtain ⟨i, hi⟩ : ∃ i, Nontrivial (B i) := by
    by_contra! h
    exact not_subsingleton k hff.injective.subsingleton
  obtain ⟨g, hg⟩ := hmem i
  exact ⟨op (op (B i)), hi, g, (loopGrassmannianExtend_eq_map (f i) z).trans hg⟩

/-- A relation `z = g x` over a `k`-algebra `A` between points `z` and `x` of the loop Grassmannian
over `k` persists over every `A`-algebra. -/
private theorem extend_eq_positiveLoopPerm_map
    {z w : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B) {g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)}
    (hg : loopGrassmannianExtend A z = positiveLoopPerm k H A g (loopGrassmannianExtend A w)) :
    loopGrassmannianExtend B z = positiveLoopPerm k H B
      (AlgHom.mapValue (PowerSeries.mapAlgHom f.unop.unop.hom) g) (loopGrassmannianExtend B w) := by
  rw [← loopGrassmannian_map_extend f z, hg, loopGrassmannian_map_positiveLoopPerm,
    loopGrassmannian_map_extend]

/-- If `z = g x` for points `z` and `x` of the loop Grassmannian over `k`, then `g` and its image
under an endomorphism of the coefficients differ by an element of the stabilizer of `x`. -/
private theorem inv_mul_mapValue_mem_positiveLoopStabilizer {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))} {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (f : A ⟶ A) {g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)}
    (hg : loopGrassmannianExtend A z =
      positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x))) :
    g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom f.unop.unop.hom) g ∈
      positiveLoopStabilizer x A.unop.unop :=
  (positiveLoopPerm_extend_class_eq_iff x A _ _).mp
    (hg.symm.trans (extend_eq_positiveLoopPerm_map f hg))

end Points

section Rational

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

/-- The rational points of a Frobenius-stable coset of a connected closed subgroup, for a
description `e`, `e₀` of the points of the group over `K` and over `k`: if `F` and `i` are the
Frobenius and the inclusion of the rational points in this description, and `S` is the subgroup of
the points of the closed subgroup, then every `g` with `g⁻¹ F(g) ∈ S` satisfies `g S = i(g₀) S` for
a rational point `g₀`. The groups of points are abstract here, so that applying this to the positive
loop group does not make Lean unfold its coordinate ring. -/
private theorem exists_inv_mul_mem_of_pointsMulEquiv [Fintype k] {H : CommHopfAlgCat.{u} k}
    {K : Type u} [Field K] [IsSepClosed K] [Algebra k K] (I : HopfIdeal k H)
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
`x ∈ LG(k)` with geometrically connected stabilizer, a coset of the stabilizer over a separably
closed extension `K` of `k` which is stable under the Frobenius of `K` contains the image of a
positive loop over `k`. -/
theorem exists_inv_mul_mapValue_ofId_mem_positiveLoopStabilizer [Fintype k]
    {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {K : Type u} [Field K] [IsSepClosed K] [Algebra k K] {g : WithConv (H →ₐ[k] K⟦X⟧)}
    (hg : g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom (_root_.FiniteField.frobeniusAlgHom k K)) g ∈
        positiveLoopStabilizer x K) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k K)) g₀ ∈
        positiveLoopStabilizer x K :=
  exists_inv_mul_mem_of_pointsMulEquiv
    (H := .of k (positiveLoopHopfAlgebra k H)) (positiveLoopStabilizerHopfIdeal x) hx
    (positiveLoopPointsMulEquiv k H k) (positiveLoopPointsMulEquiv k H K)
    (positiveLoopPointsMulEquiv_naturality _) (positiveLoopPointsMulEquiv_naturality _)
    (mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff x) hg

/-- The case of a point given over a separably closed extension of `k`. -/
private theorem exists_eq_positiveLoopPerm_of_isSepClosed [Finite k]
    {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    (K : Type u) [Field K] [IsSepClosed K] [Algebra k K] {g : WithConv (H →ₐ[k] K⟦X⟧)}
    (hg : loopGrassmannianExtend (op (op (.of k K))) z = positiveLoopPerm k H (op (op (.of k K))) g
      (loopGrassmannianExtend (op (op (.of k K))) (loopGrassmannianClass x))) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      z = positiveLoopPerm k H (op (op (.of k k))) g₀ (loopGrassmannianClass x) := by
  let := Fintype.ofFinite k
  -- The Frobenius `F` of `K` fixes `z` and the class of `x`, so `g⁻¹ F(g)` stabilizes the latter.
  have hF := inv_mul_mapValue_mem_positiveLoopStabilizer
    (CommAlgCat.ofHom (_root_.FiniteField.frobeniusAlgHom k K)).op.op hg
  rw [Quiver.Hom.unop_op, Quiver.Hom.unop_op, CommAlgCat.hom_ofHom] at hF
  obtain ⟨g₀, hg₀⟩ := exists_inv_mul_mapValue_ofId_mem_positiveLoopStabilizer hx hF
  refine ⟨g₀, loopGrassmannianExtend_injective (op (op (.of k K))) ?_⟩
  rw [loopGrassmannianExtend_positiveLoopPerm, hg]
  exact (positiveLoopPerm_extend_class_eq_iff x (op (op (.of k K))) _ _).mpr hg₀

/-- **Descent of a relation `z = g x` to a finite field.** Let `x ∈ LG(k)` be a loop over a finite
field `k` whose stabilizer in `L⁺G` is geometrically connected, and `z` a point of `Gr_G` over `k`.
If the image of `z` over some nonzero `k`-algebra `A` is `g x` for some `g ∈ L⁺G(A)`, then
`z = g₀ x` for some `g₀ ∈ L⁺G(k) = G(k⟦t⟧)`. -/
theorem exists_eq_positiveLoopPerm_of_extend_eq [Finite k] {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} [Nontrivial A.unop.unop]
    {g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)}
    (hg : loopGrassmannianExtend A z =
      positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x))) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      z = positiveLoopPerm k H (op (op (.of k k))) g₀ (loopGrassmannianClass x) := by
  -- Pass to a point over an algebraically closed extension of `k`.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A.unop.unop
  let := Ideal.Quotient.field m
  let φ : A.unop.unop →ₐ[k] AlgebraicClosure (A.unop.unop ⧸ m) :=
    (IsScalarTower.toAlgHom k (A.unop.unop ⧸ m) _).comp (Ideal.Quotient.mkₐ k m)
  exact exists_eq_positiveLoopPerm_of_isSepClosed hx _
    (extend_eq_positiveLoopPerm_map (CommAlgCat.ofHom φ).op.op hg)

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
    obtain ⟨A, _, g, hg⟩ := exists_extend_eq_positiveLoopPerm_of_mem_positiveLoopOrbit hz
    exact exists_eq_positiveLoopPerm_of_extend_eq hx hg
  · rintro ⟨g, rfl⟩
    simpa only [loopGrassmannianExtend_baseRing] using
      positiveLoopPerm_extend_class_mem_positiveLoopOrbit x (op (op (.of k k))) g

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
