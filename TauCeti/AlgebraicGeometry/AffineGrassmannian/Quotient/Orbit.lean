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

* `TauCeti.HopfAlgebra.positiveLoopPerm`: the action of `L⁺G(R)` on `Gr_G(R)`.
* `TauCeti.HopfAlgebra.loopGrassmannianClass x`: the point over `k` of `Gr_G` defined by
  `x ∈ LG(k)`.
* `TauCeti.HopfAlgebra.loopGrassmannianExtend A z`: the image over `A` of a point `z` over `k`.
* `TauCeti.HopfAlgebra.positiveLoopOrbit x`: the orbit of `x` under `L⁺G`.

## Main results

* `TauCeti.HopfAlgebra.positiveLoopPerm_extend_class_eq_iff`: the stabilizer of the point defined by
  `x` is `positiveLoopStabilizer x`.
* `TauCeti.HopfAlgebra.mem_positiveLoopOrbit_iff`: the rational points of the orbit of `x` lift to
  positive loops, if the stabilizer of `x` is geometrically connected.
* `TauCeti.HopfAlgebra.mem_positiveLoopOrbit_loopPoint_iff`: the rational points of the orbit of
  `t^λ` lift to positive loops, for a smooth connected group.

## References

* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Lemma 5.2.5, whose argument is followed here.
* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017).
-/

public section

open CategoryTheory Opposite WithConv
open scoped LaurentPolynomial LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

section Points

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [_root_.HopfAlgebra k H]

variable (k H) in
/-- **The action of positive loops on the loop Grassmannian.** The action of `L⁺G(R)` on `Gr_G(R)`,
the restriction of the action of `LG(R)` by left translation, as a homomorphism to the
permutations of `Gr_G(R)`. -/
def positiveLoopPerm (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) :
    WithConv (H →ₐ[k] A.unop.unop⟦X⟧) →* Equiv.Perm ((loopGrassmannian k H).obj.obj A) :=
  (MulAction.toPermHom ((loopGroup k H).obj A.unop.unop) _).comp
    ((positiveLoopToLoop k H).app A.unop.unop).hom

/-- A positive loop acts through the loop it defines. -/
theorem positiveLoopPerm_apply {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) (z : (loopGrassmannian k H).obj.obj A) :
    positiveLoopPerm k H A g z = (positiveLoopToLoop k H).app A.unop.unop g • z :=
  (rfl)

/-- The action of positive loops is natural in the coefficient algebra. -/
theorem loopGrassmannian_map_positiveLoopPerm {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B)
    (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)) (z : (loopGrassmannian k H).obj.obj A) :
    (loopGrassmannian k H).obj.map f (positiveLoopPerm k H A g z) =
      positiveLoopPerm k H B (AlgHom.mapValue (PowerSeries.mapAlgHom f.unop.unop.hom) g)
        ((loopGrassmannian k H).obj.map f z) :=
  (congrArg _ (positiveLoopPerm_apply g z)).trans <|
    (loopGrassmannian_map_smul k H f _ z).trans <|
      (congrArg (· • (loopGrassmannian k H).obj.map f z)
        (NatTrans.naturality_apply (positiveLoopToLoop k H) f.unop.unop g).symm).trans
          (positiveLoopPerm_apply _ _).symm

/-- The image in `Gr_G(R)` of a point of the loop Grassmannian over the base ring `k`. -/
def loopGrassmannianExtend (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))) : (loopGrassmannian k H).obj.obj A :=
  (loopGrassmannian k H).obj.map (CommAlgCat.ofHom (Algebra.ofId k A.unop.unop)).op.op z

/-- Extension of points from the base ring is natural in the coefficient algebra. -/
@[simp]
theorem loopGrassmannian_map_extend {A B : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (f : A ⟶ B)
    (z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))) :
    (loopGrassmannian k H).obj.map f (loopGrassmannianExtend A z) =
      loopGrassmannianExtend B z := by
  rw [loopGrassmannianExtend, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    loopGrassmannianExtend]
  congr 3
  exact Quiver.Hom.unop_inj (Quiver.Hom.unop_inj (CommAlgCat.hom_ext (Subsingleton.elim _ _)))

/-- Extension of points from the base ring to itself is the identity. -/
@[simp]
theorem loopGrassmannianExtend_self (z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))) :
    loopGrassmannianExtend (op (op (.of k k))) z = z := by
  have h : CommAlgCat.ofHom (Algebra.ofId k k) = 𝟙 (CommAlgCat.of k k) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact (congrArg (fun a : CommAlgCat.of k k ⟶ .of k k ↦
    (loopGrassmannian k H).obj.map a.op.op z) h).trans
      (ConcreteCategory.congr_hom ((loopGrassmannian k H).obj.map_id _) z)

/-- Extension of points from the base ring is equivariant for positive loops. -/
theorem loopGrassmannianExtend_positiveLoopPerm (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (g : WithConv (H →ₐ[k] k⟦X⟧)) (z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))) :
    loopGrassmannianExtend A (positiveLoopPerm k H (op (op (.of k k))) g z) =
      positiveLoopPerm k H A
        (AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) g)
        (loopGrassmannianExtend A z) :=
  loopGrassmannian_map_positiveLoopPerm (A := op (op (.of k k)))
    (CommAlgCat.ofHom (Algebra.ofId k A.unop.unop)).op.op g z

/-- **Points of the loop Grassmannian over `k` are determined by their image over a faithfully flat
algebra.** -/
theorem loopGrassmannianExtend_injective (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    [Module.FaithfullyFlat k A.unop.unop] :
    Function.Injective (loopGrassmannianExtend (H := H) A) := by
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).mp (loopGrassmannian k H).property).isSeparated
    _ (CommAlgCat.generate_singleton_op_mem_fpqcTopology
      (CommAlgCat.ofHom (Algebra.ofId k A.unop.unop))
        (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance))
  intro z z' h
  refine hsep.ext fun B f hf ↦ ?_
  obtain ⟨C, a, b, hb, rfl⟩ := hf
  obtain ⟨⟩ := hb
  rw [op_comp, Functor.map_comp]
  exact congrArg ((loopGrassmannian k H).obj.map a.op) h

/-- The point of the loop Grassmannian over the base ring `k` given by a loop `x ∈ LG(k)`, the class
of `x`. -/
def loopGrassmannianClass (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    (loopGrassmannian k H).obj.obj (op (op (.of k k))) :=
  (loopGrassmannianProjection k H).app (op (op (.of k k))) (ULift.up x)

/-- The class of a loop is its image under the projection `LG ⟶ Gr_G`. -/
theorem loopGrassmannianClass_def (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    loopGrassmannianClass x =
      (loopGrassmannianProjection k H).app (op (op (.of k k))) (ULift.up x) :=
  (rfl)

/-- The extension of the class of a loop `x` is the class of the image of `x`. -/
theorem loopGrassmannianExtend_class (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ)
    (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    loopGrassmannianExtend A (loopGrassmannianClass x) = (loopGrassmannianProjection k H).app A
      (ULift.up (AlgHom.mapValue (HahnSeries.mapAlgHom (Algebra.ofId k A.unop.unop)) x)) :=
  loopGrassmannian_map_projection_app k H
    (CommAlgCat.ofHom (Algebra.ofId k A.unop.unop)).op.op x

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
    rw [loopGrassmannianExtend_class]
    refine (positiveLoopPerm_apply g _).trans
      ((smul_loopGrassmannianProjection_app k H A _ _).trans ?_)
    exact congrArg (fun l : WithConv (H →ₐ[k] A.unop.unop⸨X⸩) ↦
      (loopGrassmannianProjection k H).app A (ULift.up (l * y)))
      (positiveLoopToLoop_app_apply k H A.unop.unop g)
  have hy : (i g * y)⁻¹ * (i g' * y) = positiveLoopConj x A.unop.unop (g⁻¹ * g') := by
    rw [positiveLoopConj_apply]
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, i, y]
  rw [h, h, mem_positiveLoopStabilizer_iff, ← hy]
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

end Points

section Rational

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [_root_.HopfAlgebra k H]

/-- A point of the orbit of `x` over the field `k` is of the form `g x` over some nonzero
`k`-algebra. -/
theorem exists_extend_eq_positiveLoopPerm_of_mem_positiveLoopOrbit {x : WithConv (H →ₐ[k] k⸨X⸩)}
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))}
    (hz : z ∈ (positiveLoopOrbit x).obj (op (op (.of k k)))) :
    ∃ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (_ : Nontrivial A.unop.unop)
      (g : WithConv (H →ₐ[k] A.unop.unop⟦X⟧)),
      loopGrassmannianExtend A z =
        positiveLoopPerm k H A g (loopGrassmannianExtend A (loopGrassmannianClass x)) := by
  obtain ⟨n, B, f, hff, hmem⟩ := CommAlgCat.mem_fpqcTopology_iff.mp hz
  -- One of the finitely many covering algebras is nonzero, since `k` is.
  obtain ⟨i, hi⟩ : ∃ i, Nontrivial (B i) := by
    by_contra! h
    exact not_subsingleton k hff.injective.subsingleton
  obtain ⟨g, hg⟩ := hmem i
  refine ⟨op (op (B i)), hi, g, ?_⟩
  have hf : CommAlgCat.ofHom (Algebra.ofId k (B i)) = f i :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact (congrArg (fun a : CommAlgCat.of k k ⟶ B i ↦ (loopGrassmannian k H).obj.map a.op.op z)
    hf).trans hg.symm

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

/-- **Lang's theorem for the stabilizer of a loop**: over a finite field `k` and for a loop
`x ∈ LG(k)` with geometrically connected stabilizer, a coset of the stabilizer over a separably
closed extension `K` of `k` which is stable under the Frobenius of `K` contains the image of a
positive loop over `k`. -/
theorem exists_mapValue_ofId_mem_positiveLoopStabilizer [Fintype k] {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {K : Type u} [Field K] [IsSepClosed K] [Algebra k K] {g : WithConv (H →ₐ[k] K⟦X⟧)}
    (hg : g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom (_root_.FiniteField.frobeniusAlgHom k K)) g ∈
        positiveLoopStabilizer x K) :
    ∃ g₀ : WithConv (H →ₐ[k] k⟦X⟧),
      g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom (Algebra.ofId k K)) g₀ ∈
        positiveLoopStabilizer x K :=
  FiniteField.exists_inv_mul_mem_of_pointsMulEquiv
    (H := .of k (positiveLoopHopfAlgebra k H)) (positiveLoopStabilizerHopfIdeal x) hx
    (positiveLoopPointsMulEquiv k H k) (positiveLoopPointsMulEquiv k H K)
    (positiveLoopPointsMulEquiv_naturality _) (positiveLoopPointsMulEquiv_naturality _)
    (mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff x) hg

/-- The case of a point given over a separably closed extension of `k`. -/
private theorem exists_positiveLoopPerm_eq_of_isSepClosed [Finite k]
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
  have hF : g⁻¹ * AlgHom.mapValue (PowerSeries.mapAlgHom
      (_root_.FiniteField.frobeniusAlgHom k K)) g ∈ positiveLoopStabilizer x K :=
    inv_mul_mapValue_mem_positiveLoopStabilizer
      (CommAlgCat.ofHom (_root_.FiniteField.frobeniusAlgHom k K)).op.op hg
  obtain ⟨g₀, hg₀⟩ := exists_mapValue_ofId_mem_positiveLoopStabilizer hx hF
  refine ⟨g₀, loopGrassmannianExtend_injective (op (op (.of k K))) ?_⟩
  rw [loopGrassmannianExtend_positiveLoopPerm, hg]
  exact (positiveLoopPerm_extend_class_eq_iff x (op (op (.of k K))) _ _).mpr hg₀

/-- **Rational points of an orbit lift to positive loops**, for a loop with geometrically connected
stabilizer. -/
theorem exists_positiveLoopPerm_eq_of_extend_eq [Finite k] {x : WithConv (H →ₐ[k] k⸨X⸩)}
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
  exact exists_positiveLoopPerm_eq_of_isSepClosed hx _
    (extend_eq_positiveLoopPerm_map (CommAlgCat.ofHom φ).op.op hg)

/-- **Rational points of an orbit lift to positive loops.** Let `x ∈ LG(k)` be a loop over a finite
field `k` whose stabilizer in `L⁺G` is geometrically connected. Then the points over `k` of the
orbit `L⁺G · x` are the points `g x` for `g ∈ L⁺G(k) = G(k⟦t⟧)`. -/
theorem mem_positiveLoopOrbit_iff [Finite k] {x : WithConv (H →ₐ[k] k⸨X⸩)}
    (hx : geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal x)))
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))} :
    z ∈ (positiveLoopOrbit x).obj (op (op (.of k k))) ↔ ∃ g : WithConv (H →ₐ[k] k⟦X⟧),
      z = positiveLoopPerm k H (op (op (.of k k))) g (loopGrassmannianClass x) := by
  constructor
  · intro hz
    obtain ⟨A, _, g, hg⟩ := exists_extend_eq_positiveLoopPerm_of_mem_positiveLoopOrbit hz
    exact exists_positiveLoopPerm_eq_of_extend_eq hx hg
  · rintro ⟨g, rfl⟩
    simpa only [loopGrassmannianExtend_self] using
      positiveLoopPerm_extend_class_mem_positiveLoopOrbit x (op (op (.of k k))) g

/-- **Rational points of the orbit of a coweight lift to positive loops.** Let `G = Spec H` be a
smooth connected affine group over a finite field `k`, and let `l` be a cocharacter of `G` over `k`.
Then the points over `k` of the orbit `L⁺G · t^l` are the points `g t^l` for `g ∈ G(k⟦t⟧)`. -/
theorem mem_positiveLoopOrbit_loopPoint_iff [Finite k] [Algebra.Smooth k H]
    [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] k[T;T⁻¹])
    {z : (loopGrassmannian k H).obj.obj (op (op (.of k k)))} :
    z ∈ (positiveLoopOrbit (Cocharacter.loopPoint k l)).obj (op (op (.of k k))) ↔
      ∃ g : WithConv (H →ₐ[k] k⟦X⟧),
        z = positiveLoopPerm k H (op (op (.of k k))) g
          (loopGrassmannianClass (Cocharacter.loopPoint k l)) :=
  mem_positiveLoopOrbit_iff
    (Cocharacter.geometricallyConnected_quotient_positiveLoopStabilizerHopfIdeal_loopPoint l)

end Rational

end

end TauCeti.HopfAlgebra
