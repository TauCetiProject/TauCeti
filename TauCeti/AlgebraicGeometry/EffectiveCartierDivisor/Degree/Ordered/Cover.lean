/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Addition
public import TauCeti.AlgebraicGeometry.Limits.FiberPower
public import TauCeti.AlgebraicGeometry.Morphisms.Proper.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.TensorPow
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.EffectiveEpi.Over
import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered covers of relative effective Cartier divisors

For a family of representing schemes for finite degree divisors of a proper smooth
relative curve, the successive addition maps give a finite flat cover from each
ordered power. The cover of degree `d` has rank `d!`. It descends universal
closedness from the ordered power to the representing scheme, and surjectivity when the curve
is surjective over the base.
The cover is invariant under coordinate permutations, whose graphs give sections of a
projection from its kernel pair. It is an effective epimorphism over the base, so maps out
of the divisor scheme agree if they agree after precomposition with the cover.

Over an algebraically closed field, `exists_le_graphDivisor_of_succ_degree` finds a graph
divisor contained in any positive-degree divisor. The factorization
`exists_prod_graphDivisor_eq` expresses a degree-`d` divisor as a product of `d` graph
divisors, giving a tuple of points that lifts it through the ordered cover.

## References

* The Stacks Project, Tag 0B9I, moduli of divisors on smooth curves.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))

/-- The map from the ordered power to the space of divisors, obtained by adding the
graphs of the points in order. -/
def orderedDivisorCover : (n : ℕ) → tensorPow (Over.mk f) n ⟶ H n
  | 0 => (e 0).homEquiv.symm default
  | n + 1 => (tensorPowSuccIso (Over.mk f) n).inv ≫
      (orderedDivisorCover n ▷ Over.mk f) ≫ (e n).effectiveCartierAddition (e (n + 1))

/-- In degree zero the ordered cover classifies the unique empty divisor. -/
theorem orderedDivisorCover_zero : orderedDivisorCover f e 0 =
    (e 0).homEquiv.symm default := (rfl)

/-- The cover on the next ordered power adjoins the last point by divisor addition. -/
theorem orderedDivisorCover_succ (n : ℕ) :
    orderedDivisorCover f e (n + 1) =
      (tensorPowSuccIso (Over.mk f) n).inv ≫
        (orderedDivisorCover f e n ▷ Over.mk f) ≫ (e n).effectiveCartierAddition (e (n + 1)) :=
  (rfl)

/-- The empty tuple gives the identity divisor on every test scheme. -/
theorem homEquiv_toUnit_comp_orderedDivisorCover_zero_val {T : Over S} :
    ((e 0).homEquiv (toUnit T ≫ orderedDivisorCover f e 0)).val = 1 :=
  Subtype.ext ((mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mp
    ((e 0).homEquiv (toUnit T ≫ orderedDivisorCover f e 0)).property)

/-- On a tuple of points over a test scheme, the last step multiplies the prefix divisor
by the graph ideal of the last point. -/
theorem homEquiv_lift_comp_orderedDivisorCover_succ_val (n : ℕ) {T : Over S}
    (x : Fin (n + 1) → (T ⟶ Over.mk f)) :
    ((e (n + 1)).homEquiv (tensorPow.lift (n + 1) x ≫ orderedDivisorCover f e (n + 1))).val =
      ((e n).homEquiv (tensorPow.lift n (fun i ↦ x i.castSucc) ≫ orderedDivisorCover f e n)).val *
        (graphDivisor f).app (op T) (x (Fin.last n)) := by
  rw [orderedDivisorCover_succ, tensorPow.lift_comp_tensorPowSuccIso_inv_assoc,
    lift_whiskerRight_assoc]
  exact (e n).homEquiv_lift_comp_effectiveCartierAddition_val (e (n + 1)) _ _

/-- The ordered cover sends a tuple to the product of its graph divisors. -/
theorem homEquiv_lift_comp_orderedDivisorCover_val (n : ℕ) {T : Over S}
    (x : Fin n → (T ⟶ Over.mk f)) :
    ((e n).homEquiv (tensorPow.lift n x ≫ orderedDivisorCover f e n)).val =
      ∏ i, (graphDivisor f).app (op T) (x i) := by
  induction n with
  | zero =>
    rw [tensorPow.lift_zero, homEquiv_toUnit_comp_orderedDivisorCover_zero_val, Fin.prod_univ_zero]
  | succ n ih =>
    rw [homEquiv_lift_comp_orderedDivisorCover_succ_val, ih, Fin.prod_univ_castSucc]

/-- An effective Cartier divisor of positive degree over an algebraically closed field
contains a graph divisor. -/
theorem exists_le_graphDivisor_of_succ_degree {K : Type u} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ S) {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f (d + 1)).toFunctor.obj (op (Over.mk g))) :
    ∃ x : Over.mk g ⟶ Over.mk f,
      D.val.val ≤ ((graphDivisor f).app (op (Over.mk g)) x).val := by
  let π := D.val.val.subschemeι ≫ pullback.fst g f
  have hD := (mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.val.property
  have : IsFinite π := hD.isFinite
  have : Flat π := hD.flat
  have hrank : π.finrank = fun _ ↦ d + 1 :=
    (mem_relativeEffectiveCartierDegreeSubfunctor_obj_iff f).mp D.property
  have : Surjective π := (Scheme.Hom.one_le_finrank_iff_surjective π).mp fun s ↦ by
    rw [Pi.one_apply, congrFun hrank s]
    exact Nat.succ_pos d
  have : Nonempty D.val.val.subscheme := (Scheme.Hom.surjective π).nonempty
  obtain ⟨p, hp, -⟩ := isClosed_univ.isLocallyClosed.exists_rationalPoint_mem π
    Set.univ_nonempty
  obtain ⟨x, hgraph⟩ := exists_graphSection_eq_of_comp_fst_eq_id (T := Over.mk g) (f := f)
    (p ≫ D.val.val.subschemeι) (by
      -- Expose the first projection over the field to use the rational-point equation.
      change (p ≫ D.val.val.subschemeι) ≫ pullback.fst g f = 𝟙 _
      simpa only [Category.assoc, π] using hp)
  refine ⟨x, ?_⟩
  rw [graphDivisor_app_apply_val, hgraph]
  exact (Scheme.IdealSheafData.ker_subschemeι D.val.val).ge.trans
    (Scheme.Hom.le_ker_comp p D.val.val.subschemeι)

/-- An effective Cartier divisor of degree `d` over an algebraically closed field is a
product of `d` graph divisors, with repetitions allowed. -/
theorem exists_prod_graphDivisor_eq {K : Type u} [Field K] [IsAlgClosed K]
    (g : Spec (.of K) ⟶ S) {d : ℕ}
    (D : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.obj (op (Over.mk g))) :
    ∃ x : Fin d → (Over.mk g ⟶ Over.mk f),
      ∏ i, (graphDivisor f).app (op (Over.mk g)) (x i) = D.val := by
  induction d with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    rw [Fin.prod_univ_zero]
    exact (Subtype.ext
      ((mem_relativeEffectiveCartierDegreeSubfunctor_zero_obj_iff f).mp D.property)).symm
  | succ d ih =>
    obtain ⟨y, hy⟩ := exists_le_graphDivisor_of_succ_degree f g D
    let E := (graphDivisorDegreeOne f).app (op (Over.mk g)) y
    have hE : E.val = (graphDivisor f).app (op (Over.mk g)) y :=
      graphDivisorDegreeOne_app_apply_val f y
    have hle : D.val.val ≤ E.val.val := hE.symm ▸ hy
    obtain ⟨x, hx⟩ := ih (relativeEffectiveCartierDegreeResidual f D E hle)
    refine ⟨Fin.snoc x y, ?_⟩
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, ← hE]
    simp only [Fin.snoc_castSucc, hx, relativeEffectiveCartierDegreeResidual_mul]

variable {n : ℕ} in
/-- Permuting a tuple leaves the product of its graph ideals unchanged. -/
@[reassoc (attr := simp)]
theorem tensorPow_perm_comp_orderedDivisorCover (σ : Equiv.Perm (Fin n)) :
    tensorPow.perm (Over.mk f) σ ≫ orderedDivisorCover f e n = orderedDivisorCover f e n := by
  apply (e n).homEquiv.injective
  apply Subtype.ext
  conv_lhs => rw [← Category.id_comp (tensorPow.perm (Over.mk f) σ), ← tensorPow.lift_π,
    tensorPow.lift_comp_perm, homEquiv_lift_comp_orderedDivisorCover_val]
  conv_rhs => rw [← Category.id_comp (orderedDivisorCover f e n), ← tensorPow.lift_π,
    homEquiv_lift_comp_orderedDivisorCover_val]
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

variable {n : ℕ} in
/-- The graph of a coordinate permutation in the kernel pair of the cover. -/
def orderedDivisorPermutationGraph (σ : Equiv.Perm (Fin n)) :
    (tensorPow (Over.mk f) n).left ⟶
      pullback (orderedDivisorCover f e n).left (orderedDivisorCover f e n).left :=
  pullback.lift (𝟙 _) (tensorPow.perm (Over.mk f) σ).left (by
    rw [Category.id_comp, ← Over.comp_left, tensorPow_perm_comp_orderedDivisorCover])

variable {n : ℕ} in
/-- The first projection of a permutation graph is the identity. -/
@[reassoc (attr := simp)]
theorem orderedDivisorPermutationGraph_fst (σ : Equiv.Perm (Fin n)) :
    orderedDivisorPermutationGraph f e σ ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

variable {n : ℕ} in
/-- The second projection of a permutation graph is the coordinate permutation. -/
@[reassoc (attr := simp)]
theorem orderedDivisorPermutationGraph_snd (σ : Equiv.Perm (Fin n)) :
    orderedDivisorPermutationGraph f e σ ≫ pullback.snd _ _ =
      (tensorPow.perm (Over.mk f) σ).left :=
  pullback.lift_snd _ _ _

/-- The ordered cover in degree zero is an isomorphism onto the space of empty divisors. -/
instance isIso_orderedDivisorCover_zero : IsIso (orderedDivisorCover f e 0) := by
  have : IsIso ((e 0).homEquiv.symm default : Over.mk (𝟙 S) ⟶ H 0) :=
    ⟨Over.mkIdTerminal.from (H 0), Over.mkIdTerminal.hom_ext _ _,
      (e 0).homEquiv.injective (Subsingleton.elim _ _)⟩
  rw [orderedDivisorCover_zero]
  infer_instance

private theorem orderedDivisorCover_properties (n : ℕ) :
    IsFinite (orderedDivisorCover f e n).left ∧ Flat (orderedDivisorCover f e n).left ∧
      LocallyOfFinitePresentation (orderedDivisorCover f e n).left ∧
      ∀ t : (H n).left, (orderedDivisorCover f e n).left.finrank t = n.factorial := by
  induction n with
  | zero =>
    exact ⟨inferInstance, inferInstance, inferInstance, fun t ↦ by
      simpa only [Pi.one_apply, Nat.factorial_zero] using
        congrFun (Scheme.Hom.finrank_eq_one_of_isIso (orderedDivisorCover f e 0).left) t⟩
  | succ n ih =>
    rw [orderedDivisorCover_succ, Over.comp_left, Over.comp_left]
    obtain ⟨hfinite, hflat, hlfp, hrank⟩ := ih
    let a := (orderedDivisorCover f e n ▷ Over.mk f).left
    let b := ((e n).effectiveCartierAddition (e (n + 1))).left
    have hpb := Over.isPullback_whiskerRight (orderedDivisorCover f e n) (Over.mk f)
    have : IsFinite a := MorphismProperty.of_isPullback hpb inferInstance
    have : Flat a := MorphismProperty.of_isPullback hpb inferInstance
    have : LocallyOfFinitePresentation a := MorphismProperty.of_isPullback hpb inferInstance
    have ha (y : (H n ⊗ Over.mk f).left) : a.finrank y = n.factorial :=
      (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb y).trans (hrank _)
    have hb (t : (H (n + 1)).left) : b.finrank t = n + 1 :=
      (e n).finrank_effectiveCartierAddition_left (e (n + 1)) t
    let i := (tensorPowSuccIso (Over.mk f) n).inv.left
    have : IsIso i := inferInstanceAs (IsIso (tensorPowSuccIso (Over.mk f) n).inv.left)
    refine ⟨inferInstance, inferInstance, inferInstance, fun t ↦ ?_⟩
    rw [Scheme.Hom.finrank_comp_left_of_isIso i (a ≫ b),
      Scheme.Hom.finrank_comp a b ha, hb, Nat.factorial_succ, Nat.mul_comm]

instance (n : ℕ) : IsFinite (orderedDivisorCover f e n).left :=
  (orderedDivisorCover_properties f e n).1

instance (n : ℕ) : Flat (orderedDivisorCover f e n).left :=
  (orderedDivisorCover_properties f e n).2.1

instance (n : ℕ) : LocallyOfFinitePresentation (orderedDivisorCover f e n).left :=
  (orderedDivisorCover_properties f e n).2.2.1

/-- The ordered cover has rank `n!` at every point of the degree-`n` representative. -/
theorem finrank_orderedDivisorCover_left (n : ℕ) (t : (H n).left) :
    (orderedDivisorCover f e n).left.finrank t = n.factorial :=
  (orderedDivisorCover_properties f e n).2.2.2 t

instance (n : ℕ) :
    Surjective (orderedDivisorCover f e n).left := by
  exact (Scheme.Hom.one_le_finrank_iff_surjective _).mp fun t ↦ by
    rw [finrank_orderedDivisorCover_left]
    exact Nat.factorial_pos n

/-- The finite flat surjective ordered divisor cover is an effective epimorphism over the base. -/
instance effectiveEpi_orderedDivisorCover (n : ℕ) :
    EffectiveEpi (orderedDivisorCover f e n) :=
  Over.effectiveEpi_of_effectiveEpi_left _

/-- The ordered divisor cover detects equality of morphisms out of the divisor scheme. -/
theorem orderedDivisorCover_hom_ext {n : ℕ} {Y : Over S} {a b : H n ⟶ Y}
    (h : orderedDivisorCover f e n ≫ a = orderedDivisorCover f e n ≫ b) : a = b :=
  (cancel_epi _).mp h

include e in
private theorem universallyClosed_orderedDivisorCover_comp (n : ℕ) :
    UniversallyClosed ((orderedDivisorCover f e n).left ≫ (H n).hom) := by
  rw [Over.w]
  have : IsProper (tensorPow (Over.mk f) n).hom := isProper_tensorPow_mk_hom f n
  infer_instance

include e in
/-- A scheme representing fixed degree divisors of a proper smooth relative curve is
universally closed over the base. -/
theorem universallyClosed_hom_of_relativeEffectiveCartierDegreeSubfunctor_representableBy
    (n : ℕ) :
    UniversallyClosed (H n).hom := by
  have := universallyClosed_orderedDivisorCover_comp f e n
  exact UniversallyClosed.of_comp_surjective (orderedDivisorCover f e n).left (H n).hom

include e in
/-- A scheme representing fixed degree divisors of a surjective proper smooth relative curve
is surjective over the base. -/
theorem surjective_hom_of_relativeEffectiveCartierDegreeSubfunctor_representableBy
    [Surjective f] (n : ℕ) : Surjective (H n).hom := by
  have : Surjective ((orderedDivisorCover f e n).left ≫ (H n).hom) := by
    rw [Over.w]
    exact tensorPow_hom_of_hom (P := @Surjective) (X := Over.mk f) ‹Surjective f› n
  exact Surjective.of_comp (orderedDivisorCover f e n).left (H n).hom

include e in
/-- A separated, locally finite type representative of fixed degree divisors is proper. -/
theorem isProper_hom_of_relativeEffectiveCartierDegreeSubfunctor_representableBy (n : ℕ)
    [IsSeparated (H n).hom] [LocallyOfFiniteType (H n).hom] : IsProper (H n).hom := by
  have := universallyClosed_orderedDivisorCover_comp f e n
  exact IsProper.of_comp_surjective (orderedDivisorCover f e n).left (H n).hom

end

end TauCeti.AlgebraicGeometry
