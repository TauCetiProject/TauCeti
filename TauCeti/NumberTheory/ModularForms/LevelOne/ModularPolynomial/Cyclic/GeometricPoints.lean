/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Cyclic.Forgetful
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Representability
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section

/-!
# Fibres of the cyclic forgetful map

When 3 and N are units in the base, the cyclic subgroups of any one elliptic curve
over a separably closed field surject onto the fibre over its j-invariant. Automorphisms may
identify subgroups. Counting subgroups gives a finite fibre with at most `ψ(N)` points.
Extension of scalars embeds each fibre on field-valued points into a geometric fibre.
Nonempty geometric fibres give surjectivity.
For any elliptic family the scheme representing cyclic subgroups surjects onto the
corresponding pullback of the forgetful map.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite ArithmeticFunction

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry ModuliProblem

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Invertible (3 : R)]

local notation "B" => Spec (CommRingCat.of R)
local notation "hn" => Scheme.Hom.natCast_residueField_ne_zero_of_invertible (𝟙 B)
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 R)
  (genericPoint (modularPolynomialPlane 1 R))

variable (N : ℕ) [Invertible (N : R)] {K : Type u} [Field K]

/-- Every geometric point over the j-invariant of `E` is represented by a cyclic subgroup
of `E` itself. -/
private theorem exists_cyclicSubgroup_of_isAlgClosed [IsAlgClosed K]
    (b : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K)))
    (p : Spec (.of K) ⟶ cyclicInvariantQuotient B N)
    (hp : p ≫ cyclicForgetLevel R N = toLevelOneModularPolynomialNormalization E b) :
    ∃ a : (gammaZero B N).obj (op (⟨_, b, E⟩ : EllObj B)),
      toCyclicInvariantQuotient (hn 3) (hn N) a = p := by
  have hb : b = p ≫ cyclicInvariantStructureMap B N := by
    rw [← cyclicForgetLevel_structureMap R N, ← Category.assoc, hp,
      toLevelOneModularPolynomialNormalization_fromNormalization_modularPolynomialPlaneToSpec]
  subst b
  obtain ⟨F, c, hc⟩ := exists_cyclicPair_toCyclicInvariantQuotient_eq
    (hn 3) (hn N) p
  have hEF : toLevelOneModularPolynomialNormalization E (p ≫ cyclicInvariantStructureMap B N) =
      toLevelOneModularPolynomialNormalization F (p ≫ cyclicInvariantStructureMap B N) :=
    hp.symm.trans ((congrArg (· ≫ cyclicForgetLevel R N) hc.symm).trans
      (toCyclicInvariantQuotient_cyclicForgetLevel R N _ c))
  obtain ⟨e, he, h0⟩ := (toLevelOneModularPolynomialNormalization_eq_iff_exists_iso _ E F).mp hEF
  refine ⟨(gammaZero B N).map
    (EllObj.homOfPointedIso (p ≫ cyclicInvariantStructureMap B N) e he h0).op c, ?_⟩
  rw [toCyclicInvariantQuotient_map, hc, EllObj.homOfPointedIso_base, Category.id_comp]

open Limits in
/-- For a family of elliptic curves, the scheme of cyclic subgroups surjects onto the
base change of the coarse forgetful map along the family's j-invariant. -/
theorem exists_surjective_gammaZero_rep_to_pullback_cyclicForgetLevel
    (D : (gammaZero B N).RelRepData) (X : EllObj B) (p : X.base ⟶ (η).normalization)
    (hp : toLevelOneModularPolynomialNormalization X.curve X.structureMap = p) :
    ∃ π : (D.rep X).left ⟶ pullback (cyclicForgetLevel R N) p,
      π ≫ pullback.fst _ _ = toCyclicInvariantQuotient (hn 3) (hn N) (D.universal X) ∧
      π ≫ pullback.snd _ _ = (D.rep X).hom ∧ Surjective π := by
  subst p
  -- The base of the family pulled back along T is T.left by definition.
  have hbase (T : Over X.base) : T.hom ≫
      toLevelOneModularPolynomialNormalization X.curve X.structureMap =
        toLevelOneModularPolynomialNormalization (X.baseChangeFunctor.obj T).curve
          (X.baseChangeFunctor.obj T).structureMap := by
    simpa only [EllObj.baseChangeFunctorHom_base] using!
      toLevelOneModularPolynomialNormalization_naturality (X.baseChangeFunctorHom T)
  let c : (D.rep X).left ⟶ cyclicInvariantQuotient B N :=
    toCyclicInvariantQuotient (hn 3) (hn N) (D.universal X)
  have h : c ≫ cyclicForgetLevel R N =
      (D.rep X).hom ≫ toLevelOneModularPolynomialNormalization X.curve X.structureMap :=
    (toCyclicInvariantQuotient_cyclicForgetLevel R N _ (D.universal X)).trans
      (hbase (D.rep X)).symm
  refine ⟨pullback.lift c _ h, pullback.lift_fst .., pullback.lift_snd .., ?_⟩
  apply Scheme.Hom.surjective_of_geometricPoint_lifts
  intro L _ _ q
  let T : Over X.base := Over.mk (q ≫ pullback.snd _ _)
  let Y := X.baseChangeFunctor.obj T
  have hq : (q ≫ pullback.fst _ _) ≫ cyclicForgetLevel R N =
      toLevelOneModularPolynomialNormalization Y.curve Y.structureMap := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact hbase T
  obtain ⟨a, ha⟩ := exists_cyclicSubgroup_of_isAlgClosed
    R N Y.structureMap Y.curve _ hq
  obtain ⟨u, hu⟩ := ((D.representableBy X).homEquiv (X := T)).surjective a
  refine ⟨u.left, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    have hu' := (D.map_baseChangeFunctor_map_universal u).trans hu
    have hm := toCyclicInvariantQuotient_map (hn 3) (hn N)
      (X.baseChangeFunctor.map u) (D.universal X)
    rw [EllObj.baseChangeFunctor_map_base] at hm
    exact hm.symm.trans ((congrArg (toCyclicInvariantQuotient (hn 3) (hn N)) hu').trans ha)
  · rw [Category.assoc, pullback.lift_snd]
    exact Over.w u

open Limits in
/-- Over a separably closed field, every point over the j-invariant of `E` is represented
by a cyclic subgroup of `E` itself. -/
theorem exists_toCyclicInvariantQuotient_eq_of_comp_cyclicForgetLevel_eq [IsSepClosed K]
    (b : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K)))
    (p : Spec (.of K) ⟶ cyclicInvariantQuotient B N)
    (hp : p ≫ cyclicForgetLevel R N = toLevelOneModularPolynomialNormalization E b) :
    ∃ a : (gammaZero B N).obj (op (⟨_, b, E⟩ : EllObj B)),
      toCyclicInvariantQuotient (hn 3) (hn N) a = p := by
  let X : EllObj B := ⟨_, b, E⟩
  let D := gammaZeroRelRepData B N (hn N)
  obtain ⟨π, hfst, hsnd, hπ⟩ := exists_surjective_gammaZero_rep_to_pullback_cyclicForgetLevel
    R N D X (p ≫ cyclicForgetLevel R N) hp.symm
  let q := pullbackSection (cyclicForgetLevel R N) _ p rfl
  have hq : q ≫ pullback.snd _ _ = 𝟙 _ := pullbackSection_snd ..
  -- Lift the underlying point of the section, then use étaleness to lift it over K.
  obtain ⟨x, hx⟩ := hπ.surj (q default)
  have : Etale (D.rep X).hom :=
    D.hasProperty_iff.mp (hasProperty_etale_gammaZeroRelRepData B N (hn N)) X
  obtain ⟨u, hu, hux⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (D.rep X).hom
    (𝟙 (Spec (.of K))) x (Subsingleton.elim _ _)
  have huπ : (u ≫ π) ≫ pullback.snd _ _ = 𝟙 _ := by rw [Category.assoc, hsnd, hu]
  have he := comp_eq_comp_iff_of_section huπ hq (𝟙 _) default
  rw [Category.id_comp, Category.id_comp] at he
  have heq : u ≫ π = q := he.mpr (by
    rw [Scheme.Hom.comp_apply]
    exact (congrArg π hux).trans hx)
  -- Pull the universal cyclic subgroup back along the section.
  let v := EllObj.Hom.lift (X.baseChangeFunctorHom (D.rep X)) (𝟙 X) u
    ((congrArg (u ≫ ·) (EllObj.baseChangeFunctorHom_base _)).trans hu)
  refine ⟨(gammaZero B N).map v.op (D.universal X), ?_⟩
  rw [toCyclicInvariantQuotient_map, show v.base = u from EllObj.Hom.lift_base _ _ _ _,
    ← hfst]
  exact (Category.assoc u π _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) heq).trans (pullbackSection_fst ..))

/-- Over a separably closed field, each fibre on field-valued points is nonempty and has
at most `ψ(N)` elements. -/
theorem natCard_geometricFiber_cyclicForgetLevel_pos_and_le_dedekindPsi [IsSepClosed K]
    (p : Spec (.of K) ⟶ (η).normalization) :
    let F := {q : Spec (.of K) ⟶ cyclicInvariantQuotient B N // q ≫ cyclicForgetLevel R N = p}
    0 < Nat.card F ∧ (Nat.card F : ℤ) ≤ dedekindPsi N := by
  let b := p ≫ (η).fromNormalization ≫ modularPolynomialPlaneToSpec 1 R
  obtain ⟨E, hE⟩ := exists_toLevelOneModularPolynomialNormalization_eq p
  let X : EllObj B := ⟨_, b, E⟩
  let f (a : (gammaZero B N).obj (op X)) :
      {q : Spec (.of K) ⟶ cyclicInvariantQuotient B N // q ≫ cyclicForgetLevel R N = p} :=
    ⟨_, (toCyclicInvariantQuotient_cyclicForgetLevel R N X a).trans hE⟩
  have hf : Function.Surjective f := fun q ↦
    (exists_toCyclicInvariantQuotient_eq_of_comp_cyclicForgetLevel_eq R N b E q.val
      (q.property.trans hE.symm)).imp fun _ ha ↦ Subtype.ext ha
  have hNK : (N : K) ≠ 0 := (Spec.natCast_residueField_ne_zero_iff default).mp
    (b.natCast_residueField_ne_zero_of_invertible N _)
  have hc := natCard_gammaZero_obj hNK b E
  have hN : N ≠ 0 := fun h ↦ Invertible.ne_zero (N : R) (by rw [h, Nat.cast_zero])
  have hpos := dedekindPsi_pos hN
  rw [← hc, Nat.cast_pos, Nat.card_pos_iff] at hpos
  obtain ⟨hne, hfin⟩ := hpos
  refine ⟨Nat.card_pos_iff.mpr ⟨hne.map f, Finite.of_surjective f hf⟩, ?_⟩
  rw [← hc]
  exact_mod_cast Nat.card_le_card_of_surjective f hf

/-- Over any field `K`, the fibre on `K`-points above a given j-invariant is finite and has
at most `ψ(N)` elements. It may be empty. -/
theorem finite_and_natCard_fiber_cyclicForgetLevel_le_dedekindPsi
    (p : Spec (.of K) ⟶ (η).normalization) :
    let F := {q : Spec (.of K) ⟶ cyclicInvariantQuotient B N // q ≫ cyclicForgetLevel R N = p}
    Finite F ∧ (Nat.card F : ℤ) ≤ dedekindPsi N := by
  intro F
  let i := Spec.algebraMap K (AlgebraicClosure K)
  obtain ⟨hpos, hle⟩ := natCard_geometricFiber_cyclicForgetLevel_pos_and_le_dedekindPsi R N (i ≫ p)
  have := (Nat.card_pos_iff.mp hpos).2
  let f : F → {q : Spec (.of (AlgebraicClosure K)) ⟶ cyclicInvariantQuotient B N //
      q ≫ cyclicForgetLevel R N = i ≫ p} := fun q ↦ ⟨i ≫ q.val, by rw [Category.assoc, q.property]⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Subtype.ext ((cancel_epi i).mp (congrArg Subtype.val h))
  exact ⟨Finite.of_injective f hf,
    (Int.ofNat_le.mpr (Nat.card_le_card_of_injective f hf)).trans hle⟩

/-- The forgetful map is surjective since every geometric fibre contains a point. -/
instance : Surjective (cyclicForgetLevel R N) := by
  apply Scheme.Hom.surjective_of_geometricPoint_lifts
  intro K _ _ p
  have h := (natCard_geometricFiber_cyclicForgetLevel_pos_and_le_dedekindPsi R N p).1
  exact nonempty_subtype.mp (Nat.card_pos_iff.mp h).1

end TauCeti.ModularForm
