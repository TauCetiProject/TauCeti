/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.AlgebraicGeometry.Blowup.Tower.Projective
public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Blowup
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification
import TauCeti.AlgebraicGeometry.Blowup.Point.Ramification
import TauCeti.AlgebraicGeometry.Blowup.Point.Smooth
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.CategoryTheory.Comma.Over.OverClass
import TauCeti.LinearAlgebra.Dimension.Prod

/-!
# Picard groups and intersection forms of regular point blowup towers

For a regular point tower `T : BlowupTower X n Y`:

* on a Noetherian regular integral scheme `X`, `IsRegularPointTower.picardEquiv` gives
  `Pic(X) × ℤⁿ ≃+ Pic(Y)` via `(a, c) ↦ T.toBase^* a + ∑ i, c i • Eᵢ`, preserving freeness,
  finite generation, and increasing Picard rank by `n` (`moduleFree_picard`, `moduleFinite_picard`,
  `finrank_picard`);
* over a field `k` with `X` projective over `k`, `classIntersectionNumber_picardHom` compares the
  truncated Euler-characteristic expressions on `X` and `Y` without requiring global regularity or
  integrality. When both schemes have dimension at most two, this identifies the intersection form
  on `Y` with the orthogonal sum of the form on `X` and `n` diagonal summands `-[κ(pᵢ) : k]`;
* when every centre has residue degree one (`centreResidueDegree_eq_one_of_isAlgClosed` when `k` is
  algebraically closed), `Y` stays smooth of relative dimension two,
  `K_Y = T.toBase^* K_X + ∑ i, Eᵢ`, `K_Y² = K_X² - n`, and
  `rank Pic(Y) + K_Y² = rank Pic(X) + K_X²`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ}

/-- The `i`-th total exceptional class `Eᵢ`, pulled back along subsequent blowups. -/
def exceptionalClass : {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → Fin n →
    LineBundleClass Y
  | _, _, .nil => Fin.elim0
  | _, _, .snoc T I =>
    Fin.snoc (fun i ↦ LineBundleClass.pullback I.blowupToBase (T.exceptionalClass i))
      I.blowupExceptionalClass

@[simp]
theorem exceptionalClass_snoc_castSucc (T : BlowupTower X n Y) (I : Y.IdealSheafData) (i : Fin n) :
    (T.snoc I).exceptionalClass i.castSucc =
      LineBundleClass.pullback I.blowupToBase (T.exceptionalClass i) :=
  Fin.snoc_castSucc _ _ i

@[simp]
theorem exceptionalClass_snoc_last (T : BlowupTower X n Y) (I : Y.IdealSheafData) :
    (T.snoc I).exceptionalClass (Fin.last n) = I.blowupExceptionalClass :=
  Fin.snoc_last _ _

/-- The homomorphism `Pic(X) × ℤⁿ →+ Pic(Y)` sending `(a, c)` to `T.toBase^* a ⊗ ⨂ᵢ Eᵢ^{cᵢ}`. -/
def picardHom {n : ℕ} {Y : Scheme.{u}} (T : BlowupTower X n Y) :
    Additive (LineBundleClass X) × (Fin n → ℤ) →+ Additive (LineBundleClass Y) :=
  (MonoidHom.toAdditive (LineBundleClass.pullbackHom T.toBase)).coprod
    (Fintype.linearCombination ℤ (fun i ↦ Additive.ofMul (T.exceptionalClass i))).toAddMonoidHom

@[simp]
theorem picardHom_apply_toMul (T : BlowupTower X n Y)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    (T.picardHom a).toMul =
      LineBundleClass.pullback T.toBase a.1.toMul * ∏ i, T.exceptionalClass i ^ a.2 i := by
  simp only [picardHom, AddMonoidHom.coprod_apply, LinearMap.toAddMonoidHom_coe,
    Fintype.linearCombination_apply, MonoidHom.toAdditive_apply_apply,
    LineBundleClass.pullbackHom_apply, toMul_add, toMul_sum, toMul_zsmul, toMul_ofMul]

@[simp]
theorem picardHom_nil (a : Additive (LineBundleClass X) × (Fin 0 → ℤ)) :
    (BlowupTower.nil (X := X)).picardHom a = a.1 :=
  Additive.toMul.injective (by simp [toBase_nil])

/-- On a `snoc` tower, `picardHom` pulls back the value of the prefix tower and multiplies by the
final exceptional power. -/
theorem picardHom_snoc_toMul (T : BlowupTower X n Y) (I : Y.IdealSheafData)
    (a : Additive (LineBundleClass X) × (Fin (n + 1) → ℤ)) :
    ((T.snoc I).picardHom a).toMul =
      LineBundleClass.pullback I.blowupToBase (T.picardHom (a.1, a.2 ∘ Fin.castSucc)).toMul *
        I.blowupExceptionalClass ^ a.2 (Fin.last n) := by
  simp only [picardHom_apply_toMul, toBase_snoc, ← LineBundleClass.pullbackHom_apply,
    Fin.prod_univ_castSucc, exceptionalClass_snoc_castSucc, exceptionalClass_snoc_last, map_mul,
    map_prod, map_zpow, ← LineBundleClass.pullbackHom_comp, MonoidHom.comp_apply,
    Function.comp_apply, mul_assoc]

@[simp]
theorem picardHom_apply_zero_right (T : BlowupTower X n Y) (a : Additive (LineBundleClass X)) :
    T.picardHom (a, 0) = Additive.ofMul (LineBundleClass.pullback T.toBase a.toMul) :=
  Additive.toMul.injective (by simp)

@[simp]
theorem picardHom_apply_single (T : BlowupTower X n Y) (i : Fin n) :
    T.picardHom (0, Pi.single i 1) = Additive.ofMul (T.exceptionalClass i) :=
  Additive.toMul.injective (by simp [Pi.single_apply])

namespace IsRegularPointTower

/-- The residue degree `[κ(pᵢ) : k]` of the `i`-th centre of a regular point tower over a
field `k`, with value zero for an infinite residue-field extension. -/
noncomputable def centreResidueDegree (k : Type u) [Field k] [X.Over (Spec (.of k))] :
    {n : ℕ} → {Y : Scheme.{u}} → {T : BlowupTower X n Y} → IsRegularPointTower X T → Fin n → ℕ
  | _, _, .nil, _ => Fin.elim0
  | _, _, .snoc T _, hT =>
    let h := snoc_iff.mp hT
    Fin.snoc (centreResidueDegree k h.1)
      ((T.toBase ≫ X ↘ Spec (.of k)).residueDegree h.2.choose)

/-- On a `snoc` regular point tower, earlier centre residue degrees come from the prefix tower. -/
@[simp]
theorem centreResidueDegree_snoc_castSucc (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hreg : IsRegularLocalRing (Y.presheaf.stalk p))
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) (i : Fin n) :
    (hT.snoc p hp hreg hdim).centreResidueDegree k i.castSucc = hT.centreResidueDegree k i :=
  Fin.snoc_castSucc _ _ i

/-- On a `snoc` regular point tower, the last centre residue degree is the residue degree of
the final blown-up closed point over `k`, with value zero for an infinite residue-field
extension. -/
@[simp]
theorem centreResidueDegree_snoc_last (k : Type u) [Field k] [X.Over (Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) {p : Y} (hp : IsClosed ({p} : Set Y))
    (hreg : IsRegularLocalRing (Y.presheaf.stalk p))
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
    (hT.snoc p hp hreg hdim).centreResidueDegree k (Fin.last n) =
      (T.toBase ≫ X ↘ Spec (.of k)).residueDegree p := by
  dsimp only [centreResidueDegree]; rw [Fin.snoc_last]
  have hspec := (snoc_iff.mp (hT.snoc p hp hreg hdim)).2.choose_spec
  rw [vanishingIdeal_closure_singleton_inj.mp hspec.2.2.2.symm]

/-- Over an algebraically closed field, every centre on a scheme locally of finite type has
residue degree one. -/
theorem centreResidueDegree_eq_one_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) (i : Fin n) :
    hT.centreResidueDegree k i = 1 := by
  induction hT with
  | nil => exact Fin.elim0 i
  | @snoc n Y T hT p hp hreg hdim ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [centreResidueDegree_snoc_last k hT hp hreg hdim]
      have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
      have : LocallyOfFiniteType (T.toBase ≫ X ↘ Spec (.of k)) := inferInstance
      exact (T.toBase ≫ X ↘ Spec (.of k)).residueDegree_eq_one_of_isClosed hp
    · rw [centreResidueDegree_snoc_castSucc k hT hp hreg hdim j]; exact ih j

private theorem bijective_picardHom_snoc_of_ker [IsIntegral Y] [IsNoetherian Y] [IsRegular Y]
    (T : BlowupTower X n Y) (ih : Function.Bijective T.picardHom) {p : Y}
    (hp : IsClosed ({p} : Set Y)) (hdim : ringKrullDim (Y.presheaf.stalk p) = 2)
    (I : Y.IdealSheafData) (hI : (Y.fromSpecResidueField p).ker = I) :
    Function.Bijective (T.snoc I).picardHom := by
  subst hI
  let e : Additive (LineBundleClass X) × (Fin (n + 1) → ℤ) ≃
      (Additive (LineBundleClass X) × (Fin n → ℤ)) × ℤ :=
    ((Equiv.refl _).prodCongr
      ((Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ℤ)).symm.trans (Equiv.prodComm _ _))).trans
      (Equiv.prodAssoc _ _ _).symm
  have hcomp : ⇑(T.snoc (Y.fromSpecResidueField p).ker).picardHom =
      ⇑(Y.picardPointBlowupEquiv hp hdim) ∘ Prod.map T.picardHom id ∘ e := by
    ext ⟨a, c⟩; apply Additive.toMul.injective
    rw [picardHom_snoc_toMul, Function.comp_apply, Function.comp_apply, Prod.map_apply, id_eq,
      Scheme.picardPointBlowupEquiv_apply_toMul]
    rfl
  rw [hcomp]
  exact (Y.picardPointBlowupEquiv hp hdim).bijective.comp
    ((ih.prodMap Function.bijective_id).comp e.bijective)

/-- **Picard group decomposition for a regular point tower.** On a Noetherian regular integral
scheme `X`, `T.picardHom : Pic(X) × ℤⁿ →+ Pic(Y)` is bijective. -/
theorem bijective_picardHom [IsIntegral X] [IsNoetherian X] [IsRegular X]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) : Function.Bijective T.picardHom := by
  induction hT with
  | nil =>
    refine ⟨fun a b h ↦ Prod.ext ?_ (Subsingleton.elim _ _), fun b ↦ ⟨(b, 0), by simp⟩⟩
    simpa only [picardHom_nil] using h
  | @snoc n Y T hT p hp _ hdim ih =>
    have := hT.isIntegral; have := hT.isRegular
    have : IsNoetherian Y := isNoetherian_of_finiteType T.toBase
    exact bijective_picardHom_snoc_of_ker T ih hp hdim _
      (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p)

/-- **The Picard equivalence of a regular point tower.** On a Noetherian regular integral
scheme `X`, `Pic(X) × ℤⁿ ≃+ Pic(Y)` via `(a, c) ↦ T.toBase^* a + ∑ i, c i • Eᵢ`. -/
def picardEquiv [IsIntegral X] [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) :
    Additive (LineBundleClass X) × (Fin n → ℤ) ≃+ Additive (LineBundleClass Y) :=
  AddEquiv.ofBijective T.picardHom hT.bijective_picardHom

@[simp]
theorem picardEquiv_apply_toMul [IsIntegral X] [IsNoetherian X] [IsRegular X]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    (a : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    (hT.picardEquiv a).toMul =
      LineBundleClass.pullback T.toBase a.1.toMul * ∏ i, T.exceptionalClass i ^ a.2 i :=
  T.picardHom_apply_toMul a

@[simp]
theorem picardEquiv_apply_zero_right [IsIntegral X] [IsNoetherian X] [IsRegular X]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) (a : Additive (LineBundleClass X)) :
    hT.picardEquiv (a, 0) = Additive.ofMul (LineBundleClass.pullback T.toBase a.toMul) :=
  T.picardHom_apply_zero_right a

@[simp]
theorem picardEquiv_apply_single [IsIntegral X] [IsNoetherian X] [IsRegular X]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T) (i : Fin n) :
    hT.picardEquiv (0, Pi.single i 1) = Additive.ofMul (T.exceptionalClass i) :=
  T.picardHom_apply_single i

/-- A regular point tower preserves freeness of the Picard group. -/
theorem moduleFree_picard [IsIntegral X] [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [Module.Free ℤ (Additive (LineBundleClass X))] :
    Module.Free ℤ (Additive (LineBundleClass Y)) :=
  Module.Free.of_equiv hT.picardEquiv.toIntLinearEquiv

/-- A regular point tower preserves finite generation of the Picard group. -/
theorem moduleFinite_picard [IsIntegral X] [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [Module.Finite ℤ (Additive (LineBundleClass X))] :
    Module.Finite ℤ (Additive (LineBundleClass Y)) :=
  Module.Finite.equiv hT.picardEquiv.toIntLinearEquiv

/-- A regular point tower of length `n` increases the rank of a finitely generated base Picard
group by `n`. -/
theorem finrank_picard [IsIntegral X] [IsNoetherian X] [IsRegular X] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [Module.Finite ℤ (Additive (LineBundleClass X))] :
    Module.finrank ℤ (Additive (LineBundleClass Y)) =
      Module.finrank ℤ (Additive (LineBundleClass X)) + n := by
  let e : ULift.{u + 1} (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := ULift.moduleEquiv
  rw [← hT.picardEquiv.toIntLinearEquiv.finrank_eq,
    ← ((LinearEquiv.refl ℤ (Additive (LineBundleClass X))).prodCongr e).finrank_eq,
    Module.finrank_prod_of_hasRankNullity (Module.rank_lt_aleph0 ℤ (Additive (LineBundleClass X)))
      (Module.rank_lt_aleph0 ℤ (ULift.{u + 1} (Fin n → ℤ))),
    e.finrank_eq, Module.finrank_fin_fun]

section Intersection

variable (k : Type u) [Field k] [hX : X.Over (Spec (.of k))]

private theorem classIntersectionNumber_snoc_of_ker [Y.Over (Spec (.of k))]
    [Y.IsProjectiveOver k] {p : Y} [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hp : IsClosed ({p} : Set Y)) (hdim : ringKrullDim (Y.presheaf.stalk p) = 2)
    (I : Y.IdealSheafData) (hI : (Y.fromSpecResidueField p).ker = I)
    [I.blowup.Over (Spec (.of k))] [I.blowupToBase.IsOver (Spec (.of k))]
    (u v : LineBundleClass Y) (c d : ℤ) :
    Chow.classIntersectionNumber k I.blowup
        (LineBundleClass.pullback I.blowupToBase u * I.blowupExceptionalClass ^ c)
        (LineBundleClass.pullback I.blowupToBase v * I.blowupExceptionalClass ^ d) =
      Chow.classIntersectionNumber k Y u v - c * d * ((Y ↘ Spec (.of k)).residueDegree p : ℤ) := by
  subst hI
  exact Chow.classIntersectionNumber_pointBlowup k hp hdim u v c d

/-- The truncated Euler-characteristic expression on `Y` in the coordinates of `T.picardHom`
is the expression on `X` minus the diagonal contribution weighted by the centre residue degrees.
When `X` and `Y` have dimension at most two, this gives the orthogonal sum formula for their
intersection forms. -/
theorem classIntersectionNumber_picardHom [X.IsProjectiveOver k]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [hY : Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (a b : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    Chow.classIntersectionNumber k Y (T.picardHom a).toMul (T.picardHom b).toMul =
      Chow.classIntersectionNumber k X a.1.toMul b.1.toMul -
        ∑ i, a.2 i * b.2 i * (hT.centreResidueDegree k i : ℤ) := by
  revert hY ‹T.toBase.IsOver (Spec (.of k))›
  induction hT with
  | nil =>
    intro hY h
    have hOver : hX = hY := OverClass.ext (by simpa [toBase_nil] using h.comp_over)
    subst hOver; simp
  | @snoc n Y T hT p hp hreg hdim ih =>
    intro _ h
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    have := T.isLocallyNoetherian
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ X ↘ Spec (.of k)⟩
    have : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩; have := T.isProjectiveOver k
    have hcomp : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase.IsOver
        (Spec (.of k)) := ⟨by rw [← h.comp_over, toBase_snoc, Category.assoc]; rfl⟩
    have hstep := classIntersectionNumber_snoc_of_ker k hp hdim _
      (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p)
      (T.picardHom (a.1, a.2 ∘ Fin.castSucc)).toMul
      (T.picardHom (b.1, b.2 ∘ Fin.castSucc)).toMul (a.2 (Fin.last n)) (b.2 (Fin.last n))
    rw [← picardHom_snoc_toMul, ← picardHom_snoc_toMul] at hstep
    rw [hstep, ih (a.1, a.2 ∘ Fin.castSucc) (b.1, b.2 ∘ Fin.castSucc), Fin.sum_univ_castSucc,
      centreResidueDegree_snoc_last k hT hp hreg hdim]
    simp only [centreResidueDegree, Fin.snoc_castSucc, Function.comp_apply]
    exact (sub_add_eq_sub_sub _ _ _).symm

/-- The truncated Euler-characteristic expression on `Y` read through `hT.picardEquiv`.
In dimension at most two this is the orthogonal sum formula for the intersection forms. -/
theorem classIntersectionNumber_picardEquiv [X.IsProjectiveOver k] [IsIntegral X] [IsRegular X]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (a b : Additive (LineBundleClass X) × (Fin n → ℤ)) :
    haveI : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    Chow.classIntersectionNumber k Y (hT.picardEquiv a).toMul (hT.picardEquiv b).toMul =
      Chow.classIntersectionNumber k X a.1.toMul b.1.toMul -
        ∑ i, a.2 i * b.2 i * (hT.centreResidueDegree k i : ℤ) :=
  hT.classIntersectionNumber_picardHom k a b

/-- Every total exceptional class of a regular point tower is orthogonal to pullbacks from the
base. -/
theorem classIntersectionNumber_exceptionalClass_pullback [X.IsProjectiveOver k]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))] (i : Fin n) (a : LineBundleClass X) :
    Chow.classIntersectionNumber k Y (T.exceptionalClass i) (LineBundleClass.pullback T.toBase a) =
      0 := by
  simpa only [picardHom_apply_single, picardHom_apply_zero_right, toMul_ofMul, toMul_zero,
    Chow.classIntersectionNumber_one_left, mul_zero, zero_mul, Pi.zero_apply,
    Finset.sum_const_zero, sub_zero]
    using hT.classIntersectionNumber_picardHom k (0, Pi.single i 1) (Additive.ofMul a, 0)

/-- The `i`-th total exceptional class has square minus the residue degree of its centre. -/
theorem classIntersectionNumber_exceptionalClass_self [X.IsProjectiveOver k]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))] (i : Fin n) :
    Chow.classIntersectionNumber k Y (T.exceptionalClass i) (T.exceptionalClass i) =
      -(hT.centreResidueDegree k i : ℤ) := by
  simpa [Pi.single_apply]
    using hT.classIntersectionNumber_picardHom k (0, Pi.single i 1) (0, Pi.single i 1)

/-- Distinct total exceptional classes of a regular point tower are orthogonal, including when
later centres are infinitely near. -/
theorem classIntersectionNumber_exceptionalClass_of_ne [X.IsProjectiveOver k]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))] {i j : Fin n} (hne : i ≠ j) :
    Chow.classIntersectionNumber k Y (T.exceptionalClass i) (T.exceptionalClass j) = 0 := by
  simpa [Pi.single_apply, hne, hne.symm]
    using hT.classIntersectionNumber_picardHom k (0, Pi.single i 1) (0, Pi.single j 1)

end Intersection

section Canonical

variable (k : Type u) [Field k] [hX : X.Over (Spec (.of k))]

private theorem smoothOfRelativeDimension_snoc_of_ker {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] {p : Z} (hp : IsClosed ({p} : Set Z))
    (hdeg : f.residueDegree p = 1) (I : Z.IdealSheafData)
    (hI : (Z.fromSpecResidueField p).ker = I) :
    SmoothOfRelativeDimension 2 (I.blowupToBase ≫ f) := by
  subst hI
  have := (f.isIso_fromSpecResidueField_comp_iff_residueDegree_eq_one p).mpr hdeg
  exact Scheme.Hom.smoothOfRelativeDimension_blowupToBase_comp_of_closedPoint f hp

/-- **Smoothness of a regular point tower with rational centres.** Blowing up closed points of
residue degree one on a smooth surface over `k` preserves smoothness of relative dimension two. -/
theorem smoothOfRelativeDimension_of_centreResidueDegree_eq_one
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [hY : Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k)) := by
  revert hY ‹T.toBase.IsOver (Spec (.of k))›
  induction hT with
  | nil =>
    intro hY h
    have hOver : hX = hY := OverClass.ext (by simpa [toBase_nil] using h.comp_over)
    subst hOver; infer_instance
  | @snoc n Y T hT p hp hreg hdim ih =>
    intro hY h
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ X ↘ Spec (.of k)⟩
    have : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
    have := ih fun i ↦ by rw [← centreResidueDegree_snoc_castSucc k hT hp hreg hdim i]; exact hdeg _
    have hlast : (Y ↘ Spec (.of k)).residueDegree p = 1 := by
      -- Unfold `Y ↘ Spec k` in `snoc` to match `centreResidueDegree_snoc_last`.
      change (T.toBase ≫ X ↘ Spec (.of k)).residueDegree p = 1
      rw [← centreResidueDegree_snoc_last k hT hp hreg hdim]; exact hdeg (Fin.last n)
    have hsm := smoothOfRelativeDimension_snoc_of_ker k (Y ↘ Spec (.of k)) hp hlast _
      (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p)
    have heq := h.comp_over; rw [toBase_snoc, Category.assoc] at heq
    rw [← heq]; exact hsm

private lemma canonicalBundle_snoc_aux {Z : Scheme.{u}} [Z.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (Z ↘ Spec (.of k))] {p : Z} (hp : IsClosed ({p} : Set Z))
    (hdeg : (Z ↘ Spec (.of k)).residueDegree p = 1) (I : Z.IdealSheafData)
    (hI : vanishingIdeal ⟨closure (Set.singleton p), isClosed_closure⟩ = I)
    [I.blowup.Over (Spec (.of k))] [hOver : I.blowupToBase.IsOver (Spec (.of k))] :
    letI : SmoothOfRelativeDimension 2 (I.blowup ↘ Spec (.of k)) := by
      rw [← hOver.comp_over]
      exact smoothOfRelativeDimension_snoc_of_ker k (Z ↘ Spec (.of k)) hp hdeg I
        (hI ▸ Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p)
    LineBundleClass.mk (I.blowup.canonicalBundle k 2) =
      LineBundleClass.pullback I.blowupToBase (LineBundleClass.mk (Z.canonicalBundle k 2)) *
        I.blowupExceptionalClass := by
  subst hI
  have := SmoothOfRelativeDimension.smooth 2 (Z ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of k))
  let : SmoothOfRelativeDimension 2 ((vanishingIdeal
      ⟨closure (Set.singleton p), isClosed_closure⟩).blowup ↘ Spec (.of k)) := by
    rw [← hOver.comp_over]
    exact smoothOfRelativeDimension_snoc_of_ker k (Z ↘ Spec (.of k)) hp hdeg _
      (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p)
  have hram := ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension (p := p) k hp
  let hE := (vanishingIdeal
    ⟨closure (Set.singleton p), isClosed_closure⟩).isEffectiveCartier_comap_blowupToBase
  have hCart : (ramificationIdealSheaf k (vanishingIdeal
      ⟨closure (Set.singleton p), isClosed_closure⟩).blowupToBase).IsEffectiveCartier :=
    hram ▸ hE
  rw [mk_canonicalBundle_eq_pullback_mul_inv_ramification k _ 2 hCart,
    blowupExceptionalClass_def, LineBundleClass.mk_toInvertibleSheaf_congr hCart hE hram]

/-- Canonical class of a smooth surface after blowing up `n` closed `k`-rational points:
`K_Y = T.toBase^* K_X + ∑ᵢ Eᵢ`. -/
theorem mk_canonicalBundle_of_centreResidueDegree_eq_one
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [hY : Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
    LineBundleClass.mk (Y.canonicalBundle k 2) =
      LineBundleClass.pullback T.toBase (LineBundleClass.mk (X.canonicalBundle k 2)) *
        ∏ i, T.exceptionalClass i := by
  revert hY ‹T.toBase.IsOver (Spec (.of k))›
  induction hT with
  | nil =>
    intro hY h
    have hOver : hX = hY := OverClass.ext (by simpa [toBase_nil] using h.comp_over)
    subst hOver
    simp only [toBase_nil, LineBundleClass.pullback_id, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
  | @snoc n Y T hT p hp hreg hdim ih =>
    intro hY h
    let : Y.Over (Spec (.of k)) := ⟨T.toBase ≫ X ↘ Spec (.of k)⟩
    have : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
    have hdeg' : ∀ i, hT.centreResidueDegree k i = 1 := fun i ↦ by
      rw [← centreResidueDegree_snoc_castSucc k hT hp hreg hdim i]; exact hdeg i.castSucc
    have := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg'
    have hlast : (Y ↘ Spec (.of k)).residueDegree p = 1 := by
      -- Unfold `Y ↘ Spec k` in `snoc` to match `centreResidueDegree_snoc_last`.
      change (T.toBase ≫ X ↘ Spec (.of k)).residueDegree p = 1
      rw [← centreResidueDegree_snoc_last k hT hp hreg hdim]; exact hdeg (Fin.last n)
    have : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase.IsOver (Spec (.of k)) :=
      ⟨by rw [← h.comp_over, toBase_snoc, Category.assoc]; rfl⟩
    have hstep := canonicalBundle_snoc_aux k hp hlast
      (vanishingIdeal ⟨closure {p}, isClosed_closure⟩) rfl
    rw [hstep, ih hdeg', LineBundleClass.pullback_mul, ← LineBundleClass.pullbackHom_apply
      (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase (∏ i, T.exceptionalClass i),
      map_prod, Fin.prod_univ_castSucc]
    simp only [toBase_snoc, ← LineBundleClass.pullback_comp, LineBundleClass.pullbackHom_apply,
      exceptionalClass_snoc_castSucc, exceptionalClass_snoc_last, mul_assoc]

/-- Each blowup of a closed `k`-rational point lowers `K²` by one: `K_Y² = K_X² - n`. -/
theorem classIntersectionNumber_canonicalBundle_self_of_centreResidueDegree_eq_one
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    {T : BlowupTower X n Y} (hT : IsRegularPointTower X T)
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
    Chow.classIntersectionNumber k Y
        (LineBundleClass.mk (Y.canonicalBundle k 2)) (LineBundleClass.mk (Y.canonicalBundle k 2)) =
      Chow.classIntersectionNumber k X
        (LineBundleClass.mk (X.canonicalBundle k 2))
        (LineBundleClass.mk (X.canonicalBundle k 2)) - n := by
  have := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
  have hK : LineBundleClass.mk (Y.canonicalBundle k 2) = (T.picardHom
      (Additive.ofMul (LineBundleClass.mk (X.canonicalBundle k 2)), fun _ ↦ 1)).toMul := by
    rw [hT.mk_canonicalBundle_of_centreResidueDegree_eq_one k hdeg]; simp
  rw [hK, hT.classIntersectionNumber_picardHom k]; simp [hdeg]

/-- **Invariance of `rank Pic + K²` under rational-centre point blow-ups.** -/
theorem finrank_picard_add_canonical_self_of_centreResidueDegree_eq_one
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
    [Module.Finite ℤ (Additive (LineBundleClass X))] {T : BlowupTower X n Y}
    (hT : IsRegularPointTower X T) [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    (hdeg : ∀ i, hT.centreResidueDegree k i = 1) :
    haveI := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
    (Module.finrank ℤ (Additive (LineBundleClass Y)) : ℤ) +
        Chow.classIntersectionNumber k Y (LineBundleClass.mk (Y.canonicalBundle k 2))
          (LineBundleClass.mk (Y.canonicalBundle k 2)) =
      (Module.finrank ℤ (Additive (LineBundleClass X)) : ℤ) +
        Chow.classIntersectionNumber k X (LineBundleClass.mk (X.canonicalBundle k 2))
          (LineBundleClass.mk (X.canonicalBundle k 2)) := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsRegular X := AlgebraicGeometry.IsRegular.of_smooth (X ↘ Spec (.of k))
  have := hT.smoothOfRelativeDimension_of_centreResidueDegree_eq_one k hdeg
  rw [hT.finrank_picard, Nat.cast_add,
    hT.classIntersectionNumber_canonicalBundle_self_of_centreResidueDegree_eq_one k hdeg]
  ring

end Canonical

end IsRegularPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
