/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cluster.ElementaryTransformation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Group.TypeTags.Hom

/-!
# The contraction morphism of an elementary transformation

Let `v` be a primitive vector in an integral lattice `i : N →+ V`, let `m : N →+ ℤ` satisfy
`m v = 0`, and let `c : Rˣ` be a unit of a commutative ring `R`. From
`TauCeti/AlgebraicGeometry/Cluster/ElementaryTransformation/Basic.lean`, `P = X_{Φ,R}` is the
toric scheme of `oppositeRays hi hv = {0, ℝ≥0 v, ℝ≥0 (-v)}`, with boundary divisors `D_v` and
`D_{-v}`, binomial subscheme `H = V(1 + c z^m)`, and opposite blowup centers `Z = D_v ∩ H` and
`Z' = D_{-v} ∩ H`.

Given a splitting `e : N →+ ℤ` with `e v = 1`, this file glues the three explicit chart ring
homomorphisms (`contractionChartHRingHom`, `contractionChartXRingHom`,
`contractionChartNegRingHom`) on the affine open cover `elemTransCover` into the **contraction
morphism** `TauCeti.ElementaryTransformation.contraction : Bl_Z P ⟶ P`. When `m ≠ 0`, the pullback
of `Z' = D_{-v} ∩ H` along `contraction` is an effective Cartier divisor
(`isEffectiveCartier_comap_contraction`), so the universal property of the blowup yields the
unique lift for this splitting `e`,
`TauCeti.ElementaryTransformation.elemTransHom : Bl_Z P ⟶ Bl_{Z'} P`.

The formulas use the chosen splitting `e`. Independence of that choice is not proved here.

## Main declarations

* `TauCeti.ElementaryTransformation.contractionChartHRingHom`,
  `TauCeti.ElementaryTransformation.contractionChartXRingHom`,
  `TauCeti.ElementaryTransformation.contractionChartNegRingHom`: chart ring homomorphisms defining
  the contraction morphism.
* `TauCeti.ElementaryTransformation.contraction`: the glued contraction morphism `Bl_Z P ⟶ P`.
* `TauCeti.ElementaryTransformation.isEffectiveCartier_comap_contraction`: for `m ≠ 0`, the
  pullback of `Z'` along `contraction` is an effective Cartier divisor.
* `TauCeti.ElementaryTransformation.elemTransHom`: for `m ≠ 0`, the induced morphism
  `Bl_Z P ⟶ Bl_{Z'} P` over `P` via `contraction`.

## References

* P. Hacking and S. Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018, Vol. 2, §3.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra TauCeti.AlgebraicGeometry
open scoped AlgebraMonoidAlgebra TauCeti.Toric

namespace TauCeti.ElementaryTransformation

open Toric Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
  {v : N} (hv : IsPrimitive v)

/-! ### Chart coordinate rings and contraction homomorphisms -/

section NegChartHom

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)

/-- Contraction ring homomorphism on the negative-ray chart: `z^a ↦ z^a · h_-^{-a v}`. -/
noncomputable def contractionChartNegRingHom :
    affineChartRing R hi (rayCone i (-v)) →ₐ[R] affineChartRing R hi (rayCone i (-v)) :=
  AddMonoidAlgebra.lift R _ _
    (MonoidHom.shiftedMonomial (AddMonoidAlgebra.of R _)
      (AddMonoidHom.id _) (posDegree hi (-v))
      (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩))

@[simp] theorem contractionChartNegRingHom_single
    (a : dualSemigroup hi (rayCone i (-v))) (r : R) :
    contractionChartNegRingHom R hi hv m hmv c (single a r) =
      r • (single a (1 : R) *
        binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ ^
          (-a.val v).toNat) := by
  simp [contractionChartNegRingHom, lift_single, AddMonoidAlgebra.of_apply]

theorem contractionChartNegRingHom_rayMonomial_neg (e : N →+ ℤ) (he : e v = 1) :
    contractionChartNegRingHom R hi hv m hmv c (rayMonomial R hi (v := -v) (-e) (by simp [he])) =
      rayMonomial R hi (v := -v) (-e) (by simp [he]) *
        binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  simp [rayMonomial, he]

@[simp] theorem contractionChartNegRingHom_binomial :
    contractionChartNegRingHom R hi hv m hmv c
      (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  have hb := binomial_def R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
  rw [hb, map_add, map_one, ← AddMonoidAlgebra.smul_single_one, map_smul,
    contractionChartNegRingHom_single]
  simp [hmv]

end NegChartHom

section ChartHoms

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1)

/-- Contraction ring homomorphism on the `h`-chart: `z^a ↦ z^{a - (a v) e} (x / h_+)^{a v}`. -/
noncomputable def contractionChartHRingHom :
    affineChartRing R hi (rayCone i v) →ₐ[R] chartHRing R hi hv m hmv c e he :=
  AddMonoidAlgebra.lift R _ _
    (MonoidHom.shiftedMonomial
      ((algebraMap (affineChartRing R hi (rayCone i v)) _).toMonoidHom.comp
        (AddMonoidAlgebra.of R _))
      (rayShift hi (rayCone i v) he) (posDegree hi v) (chartU R hi hv m hmv c e he))

@[simp] theorem contractionChartHRingHom_single (a : dualSemigroup hi (rayCone i v)) (r : R) :
    contractionChartHRingHom R hi hv m hmv c e he (single a r) =
      r • (algebraMap (affineChartRing R hi (rayCone i v)) (chartHRing R hi hv m hmv c e he)
        (single (rayShift hi (rayCone i v) he a) (1 : R)) *
        chartU R hi hv m hmv c e he ^ (a.val v).toNat) := by
  simp [contractionChartHRingHom, lift_single, AddMonoidAlgebra.of_apply]

@[simp] theorem contractionChartHRingHom_rayMonomial :
    contractionChartHRingHom R hi hv m hmv c e he (rayMonomial R hi e he) =
      chartU R hi hv m hmv c e he := by
  have heq : rayShift hi (rayCone i v) he (rayCharacter hi e he) = 0 := by ext x; simp [he]
  rw [rayMonomial, contractionChartHRingHom_single, one_smul, heq]
  simp [he, ← AddMonoidAlgebra.one_def]

@[simp] theorem contractionChartHRingHom_binomial :
    contractionChartHRingHom R hi hv m hmv c e he
      (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) =
      algebraMap (affineChartRing R hi (rayCone i v)) _
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) := by
  have hb := binomial_def R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
  -- Only rewrite the arguments: the target `chartHRing` is defined by localizing at the binomial.
  conv_lhs => arg 2; rw [hb]
  conv_rhs => arg 2; rw [hb]
  rw [map_add, map_one, contractionChartHRingHom_single, rayShift_rayCone_of_eq_zero hi he hmv]
  simp only [hmv, Int.toNat_zero, pow_zero, mul_one, map_add, map_one,
    ← algebraMap.smul, AddMonoidAlgebra.smul_single']

/-- Contraction ring homomorphism on the `x`-chart: `z^a ↦ z^{a + (-a v) e} (h_+ / x)^{-a v}`. -/
noncomputable def contractionChartXRingHom :
    affineChartRing R hi (rayCone i (-v)) →ₐ[R] chartXRing R hi hv m hmv c e he :=
  AddMonoidAlgebra.lift R _ _
    (MonoidHom.shiftedMonomial
      ((algebraMap (affineChartRing R hi (rayCone i v)) _).toMonoidHom.comp
        (AddMonoidAlgebra.of R _))
      (rayShift hi (rayCone i (-v)) he) (posDegree hi (-v)) (chartS R hi hv m hmv c e he))

@[simp] theorem contractionChartXRingHom_single (a : dualSemigroup hi (rayCone i (-v))) (r : R) :
    contractionChartXRingHom R hi hv m hmv c e he (single a r) =
      r • (algebraMap (affineChartRing R hi (rayCone i v)) (chartXRing R hi hv m hmv c e he)
        (single (rayShift hi (rayCone i (-v)) he a) (1 : R)) *
        chartS R hi hv m hmv c e he ^ (-a.val v).toNat) := by
  simp [contractionChartXRingHom, lift_single, AddMonoidAlgebra.of_apply]

@[simp↓] theorem contractionChartXRingHom_rayMonomial_neg :
    contractionChartXRingHom R hi hv m hmv c e he
      (rayMonomial R hi (v := -v) (-e) (by simp [he])) =
      chartS R hi hv m hmv c e he := by
  have heq : rayShift hi (rayCone i (-v)) he
      (rayCharacter hi (v := -v) (-e) (by simp [he])) = 0 := by
    ext x; simp [he]
  rw [rayMonomial, contractionChartXRingHom_single, one_smul, heq]
  simp [he, ← AddMonoidAlgebra.one_def]

@[simp] theorem contractionChartXRingHom_binomial :
    contractionChartXRingHom R hi hv m hmv c e he
      (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) =
      algebraMap (affineChartRing R hi (rayCone i v)) _
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) := by
  have hsub : rayShift hi (rayCone i (-v)) he
      ⟨m, mem_dualSemigroup_oppositeRays_of_eval_eq_zero hi hv
        (rayCone_neg_mem_oppositeRays hi hv) hmv⟩ =
      ⟨m, mem_dualSemigroup_oppositeRays_of_eval_eq_zero hi hv
        (rayCone_mem_oppositeRays hi hv) hmv⟩ :=
    Subtype.ext (rayShift_rayCone_neg_val_of_eq_zero hi he hmv)
  have hb₁ := binomial_def R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
  have hb₂ := binomial_def R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
  rw [hb₁, hb₂, map_add, map_one, contractionChartXRingHom_single,
    hsub]
  simp only [hmv, neg_zero, Int.toNat_zero, pow_zero, mul_one, map_add, map_one,
    ← algebraMap.smul, AddMonoidAlgebra.smul_single']

end ChartHoms

/-- Torus factorization and coordinate identities on a positive chart's overlap with the
negative ray chart of the blowup. -/
private structure ChartNegOverlap
    (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {B : Type u} [CommRing B] [Algebra (affineChartRing R hi (rayCone i v)) B]
    [Algebra R B]
    (f : Spec (.of B) ⟶ (centerIdealPos R hi hv m hmv c).blowup) where
  /-- The map from the overlap to the torus. -/
  torusMap : pullback f (chartNeg R hi hv m hmv c) ⟶ affineChart R hi ⊥
  /-- Functions from the positive ray chart can be evaluated through the torus map. -/
  positive_apply (x : affineChartRing R hi (rayCone i v)) :
    (pullback.fst f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap _ B x) =
      torusMap.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x)
  /-- Functions from the negative ray chart can be evaluated through the torus map. -/
  negative_apply (x : affineChartRing R hi (rayCone i (-v))) :
    (pullback.snd f (chartNeg R hi hv m hmv c)).specHomRingHom x =
      torusMap.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i (-v)) x)
  /-- The two projections agree on scalars from the base ring. -/
  algebraMap_apply (r : R) :
    (pullback.fst f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap R B r) =
      (pullback.snd f (chartNeg R hi hv m hmv c)).specHomRingHom (algebraMap R _ r)
  /-- Evaluation of the centre binomial on the torus agrees with its negative-chart value. -/
  binomial_apply :
    torusMap.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v)
        (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)) =
      (pullback.snd f (chartNeg R hi hv m hmv c)).specHomRingHom
        (binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)

/-- On the overlap of a positive chart with the negative chart, both evaluations factor
through the torus and agree on scalars and the binomial defining the centre. -/
private noncomputable def chartNegOverlap
    (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ)
    {B : Type u} [CommRing B] [Algebra (affineChartRing R hi (rayCone i v)) B]
    [Algebra R B] [IsScalarTower R (affineChartRing R hi (rayCone i v)) B]
    {f : Spec (.of B) ⟶ (centerIdealPos R hi hv m hmv c).blowup}
    (hf : f ≫ (centerIdealPos R hi hv m hmv c).blowupToBase =
      Spec.map (CommRingCat.ofHom (algebraMap (affineChartRing R hi (rayCone i v)) B)) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) :
    ChartNegOverlap R hi hv m hmv c f := by
  let p₁ := pullback.fst f (chartNeg R hi hv m hmv c)
  let p₂ := pullback.snd f (chartNeg R hi hv m hmv c)
  have hbase : (p₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap _ B))) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
      p₂ ≫ (oppositeRays hi hv).affineChartι R
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
    simpa only [Category.assoc, hf, chartNeg_blowupToBase] using
      congrArg (· ≫ (centerIdealPos R hi hv m hmv c).blowupToBase)
        (pullback.condition (f := f) (g := chartNeg R hi hv m hmv c))
  let q := (isPullback_affineChartι_pos_neg R hi hv).lift _ _ hbase
  have hpos (x : affineChartRing R hi (rayCone i v)) :
      p₁.specHomRingHom (algebraMap _ B x) =
        q.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) x) := by
    have h := congrArg (fun g ↦ g.specHomRingHom x)
      ((isPullback_affineChartι_pos_neg R hi hv).lift_fst _ _ hbase)
    rw [specHomRingHom_comp_faceAffineChartMap, Scheme.Hom.specHomRingHom_comp_SpecMap] at h
    exact h.symm
  have hneg (x : affineChartRing R hi (rayCone i (-v))) :
      p₂.specHomRingHom x =
        q.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i (-v)) x) := by
    have h := congrArg (fun g ↦ g.specHomRingHom x)
      ((isPullback_affineChartι_pos_neg R hi hv).lift_snd _ _ hbase)
    rw [specHomRingHom_comp_faceAffineChartMap] at h; exact h.symm
  refine ⟨q, hpos, hneg, ?_, ?_⟩
  · intro r
    rw [IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v)) B,
      hpos, hneg, AlgHom.commutes, AlgHom.commutes]
  rw [hneg,
    faceAffineChartRingMap_binomial R hi hv m hmv c (τ := ⟨⊥, bot_mem_oppositeRays hi hv⟩)
      (σ :=
        ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩) (show (⊥ : PointedCone ℝ V) ≤ _ from bot_le),
    faceAffineChartRingMap_binomial R hi hv m hmv c (τ := ⟨⊥, bot_mem_oppositeRays hi hv⟩)
      (σ :=
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)
        (show (⊥ : PointedCone ℝ V) ≤ _ from bot_le)]

private theorem ChartNegOverlap.eval_mul_of_eq
    {m : N →+ ℤ} {hmv : m v = 0} {c : Rˣ}
    {B : Type u} [CommRing B] [Algebra (affineChartRing R hi (rayCone i v)) B] [Algebra R B]
    {f : Spec (.of B) ⟶ (centerIdealPos R hi hv m hmv c).blowup}
    (overlap : ChartNegOverlap R hi hv m hmv c f)
    {a b : affineChartRing R hi (rayCone i v)} {y : B}
    (h : algebraMap _ B a * y = algebraMap _ B b) :
    overlap.torusMap.specHomRingHom (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) a) *
        (pullback.fst f (chartNeg R hi hv m hmv c)).specHomRingHom y =
      overlap.torusMap.specHomRingHom
        (faceAffineChartRingMap R hi (bot_isFaceOf_rayCone i v) b) := by
  rw [← overlap.positive_apply a, ← overlap.positive_apply b, ← map_mul, h]

/-! ### The glued contraction morphism `Bl_Z P ⟶ P` -/

section Contraction

variable (m : N →+ ℤ) (hmv : m v = 0) (c : Rˣ) (e : N →+ ℤ) (he : e v = 1)

private noncomputable def contractionPiece :
    ∀ k : Fin 3, (elemTransCover R hi hv m hmv c e he).X k ⟶
      (oppositeRays hi hv).finiteFanScheme R
  | 0 => Spec.map (CommRingCat.ofHom (contractionChartHRingHom R hi hv m hmv c e he).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩
  | 1 => Spec.map (CommRingCat.ofHom (contractionChartXRingHom R hi hv m hmv c e he).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩
  | 2 => Spec.map (CommRingCat.ofHom (contractionChartNegRingHom R hi hv m hmv c).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩

private theorem contractionPiece_zero : contractionPiece R hi hv m hmv c e he 0 =
    Spec.map (CommRingCat.ofHom (contractionChartHRingHom R hi hv m hmv c e he).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ :=
  (rfl)

private theorem contractionPiece_one : contractionPiece R hi hv m hmv c e he 1 =
    Spec.map (CommRingCat.ofHom (contractionChartXRingHom R hi hv m hmv c e he).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (rfl)

private theorem contractionPiece_two : contractionPiece R hi hv m hmv c e he 2 =
    Spec.map (CommRingCat.ofHom (contractionChartNegRingHom R hi hv m hmv c).toRingHom) ≫
      (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (rfl)

private theorem comp_chartAlgHom_pos_eq_comp_chartAlgHom_neg
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] {P : Scheme.{u}}
    (p₀ : P ⟶ Spec (.of A)) (p₁ : P ⟶ Spec (.of B))
    (φ₀ : affineChartRing R hi (rayCone i v) →ₐ[R] A)
    (φ₁ : affineChartRing R hi (rayCone i (-v)) →ₐ[R] B)
    (hR : ∀ r : R, p₀.specHomRingHom (φ₀ (algebraMap R _ r)) =
      p₁.specHomRingHom (φ₁ (algebraMap R _ r)))
    (hcommon : ∀ (a₀ : N →+ ℤ) (ha₀ : a₀ v = 0),
      p₀.specHomRingHom (φ₀ (single ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr ha₀.ge⟩ 1)) =
      p₁.specHomRingHom
        (φ₁ (single ⟨a₀, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr ha₀.le⟩ 1)))
    (hinv : p₀.specHomRingHom (φ₀ (rayMonomial R hi e he)) *
      p₁.specHomRingHom (φ₁ (rayMonomial R hi (v := -v) (-e) (by simp [he]))) = 1) :
    p₀ ≫ Spec.map (CommRingCat.ofHom φ₀.toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ =
      p₁ ≫ Spec.map (CommRingCat.ofHom φ₁.toRingHom) ≫
        (oppositeRays hi hv).affineChartι R
          ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ := by
  rw [← Category.assoc, ← Category.assoc]
  refine comp_affineChartι_pos_eq_comp_affineChartι_neg R hi hv he _ _ ?_ ?_ ?_
  · intro r
    simpa only [Scheme.Hom.specHomRingHom_comp_SpecMap_algHom] using hR r
  · intro a₀ ha₀
    simpa only [Scheme.Hom.specHomRingHom_comp_SpecMap_algHom] using hcommon a₀ ha₀
  · simpa only [Scheme.Hom.specHomRingHom_comp_SpecMap_algHom] using hinv

private theorem shifts_eq_of_common (a : N →+ ℤ) (ha : a v = 0) :
    let x : dualSemigroup hi (rayCone i v) :=
      ⟨a, (mem_dualSemigroup_rayCone_iff hi v _).mpr ha.ge⟩
    let y : dualSemigroup hi (rayCone i (-v)) :=
      ⟨a, (mem_dualSemigroup_rayCone_neg_iff hi v _).mpr ha.le⟩
    rayShift hi (rayCone i v) he x = x ∧ rayShift hi (rayCone i (-v)) he y = x :=
  ⟨rayShift_rayCone_of_eq_zero hi he ha, Subtype.ext (rayShift_rayCone_neg_val_of_eq_zero hi he ha)⟩

private theorem contraction_compat_01 :
    pullback.fst (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he) ≫
        contractionPiece R hi hv m hmv c e he 0 =
      pullback.snd (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he) ≫
        contractionPiece R hi hv m hmv c e he 1 := by
  let p₀ := pullback.fst (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he)
  let p₁ := pullback.snd (chartH R hi hv m hmv c e he) (chartX R hi hv m hmv c e he)
  have hcond : p₀ ≫ chartH R hi hv m hmv c e he = p₁ ≫ chartX R hi hv m hmv c e he :=
    pullback.condition
  have hproj :
      p₀ ≫ affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (Localization.Away (binomial R hi hv m hmv c ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) =
      p₁ ≫ affineBlowupι (I := centerChartIdeal R hi hv m hmv c e he)
        (affineChartRing R hi (⊥ : PointedCone ℝ V))
        (Ideal.subset_span (Set.mem_insert (rayMonomial R hi e he) _)) :=
    (cancel_mono ((centerIdealPos R hi hv m hmv c).blowupChartSpec
      ((oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩)
      (comap_centerIdealPos_pos R hi hv m hmv c e he))).mp <| by
      simpa only [chartH_def, chartX_def, Category.assoc] using hcond
  have hbase := chartHX_agree_on_base R hi hv m hmv c e he p₀ p₁ hcond
  rw [contractionPiece_zero, contractionPiece_one]
  refine comp_chartAlgHom_pos_eq_comp_chartAlgHom_neg R hi hv e he p₀ p₁ _ _ (fun r ↦ by
      rw [AlgHom.commutes, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v))
          (chartHRing ..), IsScalarTower.algebraMap_apply R (affineChartRing R hi (rayCone i v))
          (chartXRing ..)]
      exact hbase (algebraMap R _ r)) (fun a₀ ha₀ ↦ by
      obtain ⟨hpos, hneg⟩ := shifts_eq_of_common hi e he a₀ ha₀
      rw [contractionChartHRingHom_single, contractionChartXRingHom_single,
        one_smul, one_smul, hpos, hneg]
      simp only [ha₀, neg_zero, Int.toNat_zero, pow_zero, mul_one]; exact hbase _) (by
      rw [contractionChartHRingHom_rayMonomial, contractionChartXRingHom_rayMonomial_neg]
      rw [chartU_def, chartS_def]
      exact mul_divBy_eq_one_of_comp_affineBlowupι_eq _ _ _ _ p₀ p₁ hproj)

private theorem contraction_compat_02 :
    pullback.fst (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 0 =
      pullback.snd (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 2 := by
  let p₀ := pullback.fst (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c)
  let p₂ := pullback.snd (chartH R hi hv m hmv c e he) (chartNeg R hi hv m hmv c)
  let overlap := chartNegOverlap R hi hv m hmv c (chartH_blowupToBase R hi hv m hmv c e he)
  let q := overlap.torusMap
  have hhu := overlap.eval_mul_of_eq R hi hv (binomial_mul_chartU R hi hv m hmv c e he)
  rw [overlap.binomial_apply, faceAffineChartRingMap_rayMonomial] at hhu
  rw [contractionPiece_zero, contractionPiece_two]
  refine comp_chartAlgHom_pos_eq_comp_chartAlgHom_neg R hi hv e he p₀ p₂ _ _
    (fun r ↦ by rw [AlgHom.commutes, AlgHom.commutes, overlap.algebraMap_apply r])
    (fun a₀ ha₀ ↦ by
      have hpos := rayShift_rayCone_of_eq_zero hi he
        (a := ⟨a₀, (mem_dualSemigroup_rayCone_iff hi v _).mpr (by omega)⟩) ha₀
      rw [contractionChartHRingHom_single, contractionChartNegRingHom_single, one_smul, one_smul,
        hpos]
      simp only [ha₀, neg_zero, Int.toNat_zero, pow_zero, mul_one]
      rw [overlap.positive_apply, overlap.negative_apply, faceAffineChartRingMap_bot_single,
        faceAffineChartRingMap_bot_single])
    (by
      rw [contractionChartHRingHom_rayMonomial, contractionChartNegRingHom_rayMonomial_neg
          R hi hv m hmv c e he,
        map_mul, overlap.negative_apply,
        faceAffineChartRingMap_rayMonomial R hi (-e) (by simp [he])]
      calc p₀.specHomRingHom (chartU R hi hv m hmv c e he) *
              (q.specHomRingHom (single ⟨-e, by simp⟩ 1) * p₂.specHomRingHom
                (binomial R hi hv m hmv c
                ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩))
          = q.specHomRingHom (single ⟨-e, by simp⟩ 1) * (p₂.specHomRingHom (binomial R hi hv m hmv c
              ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) *
              p₀.specHomRingHom (chartU R hi hv m hmv c e he)) := by ring
        _ = 1 := by
          rw [hhu]
          simpa only [neg_neg] using bot_monomial_mul_neg R hi q.specHomRingHom (-e))

private theorem map_single_mul_pow {A B : Type*} [AddMonoid A] [Semiring B]
    (q : R[A] →+* B) (a b : A) (k : ℕ) :
    q (single a 1) * q (single b 1) ^ k = q (single (a + k • b) 1) := by
  rw [← map_pow, ← map_mul, single_pow, single_mul_single, one_pow, mul_one]

private theorem contraction_compat_12 :
    pullback.fst (chartX R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 1 =
      pullback.snd (chartX R hi hv m hmv c e he) (chartNeg R hi hv m hmv c) ≫
        contractionPiece R hi hv m hmv c e he 2 := by
  let overlap := chartNegOverlap R hi hv m hmv c (chartX_blowupToBase R hi hv m hmv c e he)
  let q := overlap.torusMap
  have hxs := overlap.eval_mul_of_eq R hi hv (rayMonomial_mul_chartS R hi hv m hmv c e he)
  rw [overlap.binomial_apply, faceAffineChartRingMap_rayMonomial] at hxs
  have hS := eq_bot_monomial_neg_mul_of_mul_eq R hi (q.specHomRingHom) e hxs
  rw [contractionPiece_one, contractionPiece_two]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (oppositeRays hi hv).affineChartι R
    ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩) (Scheme.Hom.ext_of_specHomRingHom_eq ?_)
  refine AddMonoidAlgebra.ringHom_ext (fun r ↦ by
    rw [Scheme.Hom.specHomRingHom_comp_SpecMap_algHom,
      Scheme.Hom.specHomRingHom_comp_SpecMap_algHom,
      show (single (0 : dualSemigroup hi (rayCone i (-v))) r :
        affineChartRing R hi (rayCone i (-v))) = algebraMap R _ r by
          rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
            ← AddMonoidAlgebra.smul_single_one],
      AlgHom.commutes, AlgHom.commutes,
      overlap.algebraMap_apply r]) (fun a ↦ ?_)
  simp only [Scheme.Hom.specHomRingHom_comp_SpecMap_algHom,
    contractionChartXRingHom_single, contractionChartNegRingHom_single, one_smul,
    map_mul, map_pow, overlap.positive_apply, overlap.negative_apply (single a 1)]
  rw [hS, mul_pow, ← mul_assoc]
  dsimp only [q]
  simp only [faceAffineChartRingMap_bot_single, map_single_mul_pow]
  exact congrArg (fun x ↦ q.specHomRingHom (single x (1 : R)) * _)
    (Subtype.ext (rayShift_rayCone_neg_val_add_nsmul_neg hi he a))

/-- The **contraction morphism** `Bl_Z P ⟶ P`, glued on `elemTransCover` from the three chart
homomorphisms `contractionChartHRingHom`, `contractionChartXRingHom`, and
`contractionChartNegRingHom`. The formulas depend on the splitting `e`. -/
noncomputable def contraction :
    (centerIdealPos R hi hv m hmv c).blowup ⟶ (oppositeRays hi hv).finiteFanScheme R :=
  (elemTransCover R hi hv m hmv c e he).glueMorphisms
    (contractionPiece R hi hv m hmv c e he) fun j k ↦ by
      have sym {X Y Z W : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {p : X ⟶ W} {q : Y ⟶ W}
          (h : pullback.fst f g ≫ p = pullback.snd f g ≫ q) :
          pullback.fst g f ≫ q = pullback.snd g f ≫ p := by
        have := congrArg ((pullbackSymmetry g f).hom ≫ ·) h
        simpa [Category.assoc] using this.symm
      match j, k with
      | (0 : Fin 3), (0 : Fin 3) =>
          exact congrArg (· ≫ _) (fst_eq_snd_of_mono_eq (chartH R hi hv m hmv c e he))
      | (0 : Fin 3), (1 : Fin 3) => exact contraction_compat_01 R hi hv m hmv c e he
      | (0 : Fin 3), (2 : Fin 3) => exact contraction_compat_02 R hi hv m hmv c e he
      | (1 : Fin 3), (0 : Fin 3) => exact sym (contraction_compat_01 R hi hv m hmv c e he)
      | (1 : Fin 3), (1 : Fin 3) =>
          exact congrArg (· ≫ _) (fst_eq_snd_of_mono_eq (chartX R hi hv m hmv c e he))
      | (1 : Fin 3), (2 : Fin 3) => exact contraction_compat_12 R hi hv m hmv c e he
      | (2 : Fin 3), (0 : Fin 3) => exact sym (contraction_compat_02 R hi hv m hmv c e he)
      | (2 : Fin 3), (1 : Fin 3) => exact sym (contraction_compat_12 R hi hv m hmv c e he)
      | (2 : Fin 3), (2 : Fin 3) =>
          exact congrArg (· ≫ _) (fst_eq_snd_of_mono_eq (chartNeg R hi hv m hmv c))

@[reassoc (attr := simp)] theorem chartH_contraction :
    chartH R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he =
      Spec.map (CommRingCat.ofHom (contractionChartHRingHom R hi hv m hmv c e he).toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i v, rayCone_mem_oppositeRays hi hv⟩ :=
  (elemTransCover R hi hv m hmv c e he).ι_glueMorphisms _ _ (0 : Fin 3)

@[reassoc (attr := simp)] theorem chartX_contraction :
    chartX R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he =
      Spec.map (CommRingCat.ofHom (contractionChartXRingHom R hi hv m hmv c e he).toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (elemTransCover R hi hv m hmv c e he).ι_glueMorphisms _ _ (1 : Fin 3)

@[reassoc (attr := simp)] theorem chartNeg_contraction :
    chartNeg R hi hv m hmv c ≫ contraction R hi hv m hmv c e he =
      Spec.map (CommRingCat.ofHom (contractionChartNegRingHom R hi hv m hmv c).toRingHom) ≫
        (oppositeRays hi hv).affineChartι R ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩ :=
  (elemTransCover R hi hv m hmv c e he).ι_glueMorphisms _ _ (2 : Fin 3)

/-! ### Effective Cartier pullback of `Z'` and lift to `Bl_{Z'} P` -/

/-- On the h-chart `chartH` the opposite center pulls back to the unit ideal. -/
theorem comap_centerIdealNeg_chartH_contraction :
    (centerIdealNeg R hi hv m hmv c).comap
      (chartH R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he) = ⊤ := by
  rw [chartH_contraction, Scheme.IdealSheafData.comap_comp, comap_centerIdealNeg_pos,
    Scheme.IdealSheafData.comap_top]

/-- On the x-chart `chartX` the opposite center pulls back to `(s)`. -/
theorem comap_centerIdealNeg_chartX_contraction :
    (centerIdealNeg R hi hv m hmv c).comap
      (chartX R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (chartXRing R hi hv m hmv c e he))
        (Ideal.span {chartS R hi hv m hmv c e he}) := by
  rw [chartX_contraction, comap_centerIdealNeg_specMap R hi hv m hmv c e he,
    contractionChartXRingHom_rayMonomial_neg,
    contractionChartXRingHom_binomial, ← rayMonomial_mul_chartS]
  congr 1
  exact Ideal.span_pair_eq_span_left_iff_dvd.mpr (dvd_mul_left _ _)

/-- On the negative-ray chart `chartNeg` the pullback is the ideal of the negative binomial. -/
theorem comap_centerIdealNeg_chartNeg_contraction :
    (centerIdealNeg R hi hv m hmv c).comap
      (chartNeg R hi hv m hmv c ≫ contraction R hi hv m hmv c e he) =
      Scheme.IdealSheafData.ofIdealSpec (R := .of (affineChartRing R hi (rayCone i (-v))))
        (Ideal.span
          {binomial R hi hv m hmv c ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩}) := by
  rw [chartNeg_contraction, comap_centerIdealNeg_specMap R hi hv m hmv c e he,
    contractionChartNegRingHom_rayMonomial_neg R hi hv m hmv c e he,
    contractionChartNegRingHom_binomial]
  congr 1
  exact Ideal.span_pair_eq_span_right_iff_dvd.mpr (dvd_mul_left _ _)

/-- When `m ≠ 0`, the pullback of the opposite center `Z' = D_{-v} ∩ H` along `contraction` is an
effective Cartier divisor on `Bl_Z P`. -/
theorem isEffectiveCartier_comap_contraction (hm : m ≠ 0) :
    ((centerIdealNeg R hi hv m hmv c).comap
      (contraction R hi hv m hmv c e he)).IsEffectiveCartier := by
  refine Scheme.IdealSheafData.isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun x ↦ ?_
  obtain ⟨k, y, hy⟩ := (elemTransCover R hi hv m hmv c e he).exists_eq x
  refine ⟨_, (elemTransCover R hi hv m hmv c e he).f k, inferInstance, ⟨y, hy⟩, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp]
  clear hy y
  -- The `elemTransCover_f_*` rewrites leave the domain expressed as a cover object.
  -- Expose the concrete chart domain so that the comap rewrites can match it.
  match k with
  | (0 : Fin 3) =>
    change ((centerIdealNeg R hi hv m hmv c).comap
      (chartH R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he)).IsEffectiveCartier
    rw [comap_centerIdealNeg_chartH_contraction]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  | (1 : Fin 3) =>
    change ((centerIdealNeg R hi hv m hmv c).comap
      (chartX R hi hv m hmv c e he ≫ contraction R hi hv m hmv c e he)).IsEffectiveCartier
    rw [comap_centerIdealNeg_chartX_contraction,
      Scheme.IdealSheafData.ofIdealSpec, Ideal.map_span, Set.image_singleton]
    exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
      (isSMulRegular_chartS R hi hv m hmv c e he hm)
  | (2 : Fin 3) =>
    change ((centerIdealNeg R hi hv m hmv c).comap
      (chartNeg R hi hv m hmv c ≫ contraction R hi hv m hmv c e he)).IsEffectiveCartier
    rw [comap_centerIdealNeg_chartNeg_contraction,
      Scheme.IdealSheafData.ofIdealSpec, Ideal.map_span, Set.image_singleton]
    exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_ΓSpecIso_inv
      (isSMulRegular_binomial R hi hv m hmv hm c
        ⟨rayCone i (-v), rayCone_neg_mem_oppositeRays hi hv⟩)

/-- The morphism `Bl_Z P ⟶ Bl_{Z'} P` lifting `contraction` via the universal property of the
blowup when `m ≠ 0`. -/
noncomputable def elemTransHom (hm : m ≠ 0) :
    (centerIdealPos R hi hv m hmv c).blowup ⟶ (centerIdealNeg R hi hv m hmv c).blowup :=
  (centerIdealNeg R hi hv m hmv c).blowupLift
    (contraction R hi hv m hmv c e he)
    (isEffectiveCartier_comap_contraction R hi hv m hmv c e he hm)

theorem elemTransHom_def (hm : m ≠ 0) :
    elemTransHom R hi hv m hmv c e he hm =
  (centerIdealNeg R hi hv m hmv c).blowupLift
    (contraction R hi hv m hmv c e he)
    (isEffectiveCartier_comap_contraction R hi hv m hmv c e he hm) := (rfl)

/-- The lift `elemTransHom` lies over `contraction`. -/
@[reassoc (attr := simp)] theorem elemTransHom_blowupToBase (hm : m ≠ 0) :
    elemTransHom R hi hv m hmv c e he hm ≫ (centerIdealNeg R hi hv m hmv c).blowupToBase =
      contraction R hi hv m hmv c e he :=
  (centerIdealNeg R hi hv m hmv c).blowupLift_blowupToBase _ _

/-- A morphism over the contraction is its canonical blowup lift. -/
theorem eq_elemTransHom (hm : m ≠ 0)
    {g : (centerIdealPos R hi hv m hmv c).blowup ⟶ (centerIdealNeg R hi hv m hmv c).blowup}
    (hg : g ≫ (centerIdealNeg R hi hv m hmv c).blowupToBase = contraction R hi hv m hmv c e he) :
    g = elemTransHom R hi hv m hmv c e he hm := by
  rw [elemTransHom_def]
  exact (centerIdealNeg R hi hv m hmv c).eq_blowupLift _ hg

end Contraction

end TauCeti.ElementaryTransformation
