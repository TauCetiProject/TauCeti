/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.MappingCone
import Mathlib.Topology.Order.ProjIcc

/-!
# Homotopy invariance of mapping cones

For a homotopy `Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁` between `⋆`-homomorphisms
`φ₀, φ₁ : A →⋆ₙₐ[ℂ] B`, the endpoint evaluations
`evalZeroMap Φ : CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone φ₀` and
`evalOneMap Φ : CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone φ₁` are `⋆`-homotopy
equivalences. Hence homotopic `⋆`-homomorphisms have `⋆`-homotopy-equivalent mapping cones
(Blackadar, *Operator Algebras*, II.5.5.10–II.5.5.11; CStarAlgebras roadmap C5.5).

The homotopy inverse of `evalZeroMap Φ` rescales and concatenates: it sends `(a, f)` to
`(a, F)`, where `F(s)(t)` follows the cone path `f` at time `s(1 + t)` until `s(1 + t) = 1`, and
then the path `Φ a` at time `s(1 + t) - 1`.

## Main declarations

* `TauCeti.CStarMappingCone.evalMap`, `evalZeroMap`, `evalOneMap`: evaluation of the path
  coordinate of `C_Φ` at a time `t`, and at the endpoints.
* `TauCeti.CStarMappingCone.fstHom_comp_evalMap`, `evalMap_comp_inr` (and the endpoint forms):
  evaluation is the identity on the quotient `A` and evaluation at `t` on the kernel
  `CStarSuspension C(unitInterval, B)`.
* `TauCeti.CStarMappingCone.inclZeroMap`: the rescaling-and-concatenation inverse, with
  `evalZeroMap_comp_inclZeroMap`.
* `TauCeti.CStarMappingCone.evalZeroHomotopyEquiv`, `symmEquiv`, `evalOneHomotopyEquiv`,
  `homotopyEquiv`: homotopy invariance of mapping cones.
* `NonUnitalStarAlgHom.Homotopic.nonempty_starHomotopyEquiv_cStarMappingCone`: homotopic
  `⋆`-homomorphisms have `⋆`-homotopy-equivalent mapping cones.

The construction follows the mapping-cone homotopy invariance of the Tau Ceti contributors in
https://github.com/TauCetiProject/TauCeti/pull/41355 (paths, cones, suspensions, mapping cones and
homotopies of C⋆-algebras), rebuilt on `TauCeti.CStarMappingCone`.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.10–II.5.5.11.
-/

public section

noncomputable section

open Set unitInterval
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

namespace CStarMappingCone

section Reparametrization

/-- Clamped rescaling `(s, t) ↦ min (s * (1 + t)) 1` on `unitInterval × unitInterval`. -/
private def scaleClamp : C(I × I, I) where
  toFun p := Set.projIcc (0 : ℝ) 1 zero_le_one ((p.1 : ℝ) * (1 + (p.2 : ℝ)))
  continuous_toFun := continuous_projIcc.comp
    ((continuous_subtypeVal.comp _root_.continuous_fst).mul
      (continuous_const.add (continuous_subtypeVal.comp _root_.continuous_snd)))

private theorem scaleClamp_of_ge_one {p : I × I} (hp : 1 ≤ (p.1 : ℝ) * (1 + (p.2 : ℝ))) :
    scaleClamp p = 1 := Set.projIcc_of_right_le zero_le_one hp

@[simp]
private theorem scaleClamp_zero_left (t : I) : scaleClamp (0, t) = 0 := by simp [scaleClamp]

@[simp] private theorem scaleClamp_one_left (t : I) : scaleClamp (1, t) = 1 :=
  scaleClamp_of_ge_one (by simpa using le_add_of_nonneg_right (a := (1 : ℝ)) t.property.1)

@[simp]
private theorem scaleClamp_zero_right (s : I) : scaleClamp (s, 0) = s := by simp [scaleClamp]

/-- Clamped shift `(s, t) ↦ max (s * (1 + t) - 1) 0` on `unitInterval × unitInterval`. -/
private def shiftClamp : C(I × I, I) where
  toFun p := Set.projIcc (0 : ℝ) 1 zero_le_one ((p.1 : ℝ) * (1 + (p.2 : ℝ)) - 1)
  continuous_toFun := continuous_projIcc.comp
    (((continuous_subtypeVal.comp _root_.continuous_fst).mul
      (continuous_const.add (continuous_subtypeVal.comp _root_.continuous_snd))).sub
      continuous_const)

private theorem shiftClamp_of_le_one {p : I × I} (hp : (p.1 : ℝ) * (1 + (p.2 : ℝ)) ≤ 1) :
    shiftClamp p = 0 := Set.projIcc_of_le_left zero_le_one (sub_nonpos.mpr hp)

@[simp] private theorem shiftClamp_zero_left (t : I) : shiftClamp (0, t) = 0 :=
  shiftClamp_of_le_one (by norm_num)

@[simp]
private theorem shiftClamp_one_left (t : I) : shiftClamp (1, t) = t := by simp [shiftClamp]

@[simp] private theorem shiftClamp_zero_right (s : I) : shiftClamp (s, 0) = 0 :=
  shiftClamp_of_le_one (by simpa using s.property.2)

/-- Linear homotopy `((r, s), t) ↦ (Set.Icc.convexComb (scaleClamp (s, t)) s r,
Set.Icc.convexComb (shiftClamp (s, t)) t r)` from `(scaleClamp (s, t), shiftClamp (s, t))` at
`r = 0` to `(s, t)` at `r = 1`. -/
private def warpHomotopy : C((I × I) × I, I × I) where
  toFun q :=
    (Set.Icc.convexComb (scaleClamp (q.1.2, q.2)) q.1.2 q.1.1,
     Set.Icc.convexComb (shiftClamp (q.1.2, q.2)) q.2 q.1.1)
  continuous_toFun := by refine Continuous.prodMk ?_ ?_ <;> fun_prop

private theorem warpHomotopy_apply (q : (I × I) × I) :
    warpHomotopy q =
      (Set.Icc.convexComb (scaleClamp (q.1.2, q.2)) q.1.2 q.1.1,
       Set.Icc.convexComb (shiftClamp (q.1.2, q.2)) q.2 q.1.1) := (rfl)

@[simp] private theorem warpHomotopy_zero_left (s t : I) :
    warpHomotopy ((0, s), t) = (scaleClamp (s, t), shiftClamp (s, t)) := by
  simp [warpHomotopy_apply]

@[simp] private theorem warpHomotopy_one_left (s t : I) : warpHomotopy ((1, s), t) = (s, t) := by
  simp [warpHomotopy_apply]

@[simp] private theorem warpHomotopy_fst_zero (r t : I) : (warpHomotopy ((r, 0), t)).1 = 0 := by
  simp [warpHomotopy_apply]

@[simp] private theorem warpHomotopy_one_mid (r t : I) : warpHomotopy ((r, 1), t) = (1, t) := by
  simp [warpHomotopy_apply]

end Reparametrization

section HomotopyInvariance

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B}

/-- Evaluation `CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone (Φ.eval t)` of the path
coordinate at `t : unitInterval`. -/
def evalMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) (t : I) :
    CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone (Φ.eval t) :=
  map (.id ℂ A) (ContinuousMap.evalNonUnitalStarAlgHom ℂ B t) <| by ext a; simp

@[simp]
theorem fst_evalMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) (t : I)
    (x : CStarMappingCone Φ.toHom) : (evalMap Φ t x).fst = x.fst := by simp [evalMap]

@[simp]
theorem snd_evalMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) (t : I)
    (x : CStarMappingCone Φ.toHom) (s : Ioc (0 : ℝ) 1) : (evalMap Φ t x).snd s = x.snd s t := by
  simp [evalMap]

/-- On the quotient `A`, `evalMap Φ t` is the identity. -/
@[simp] theorem fstHom_comp_evalMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) (t : I) :
    (CStarPullback.fstHom (Φ.eval t) CStarCone.evalOne).comp (evalMap Φ t) =
      CStarPullback.fstHom Φ.toHom CStarCone.evalOne :=
  (fstHom_comp_map _ _ _).trans (NonUnitalStarAlgHom.id_comp _)

/-- On the kernel `CStarSuspension C(unitInterval, B)`, `evalMap Φ t` is evaluation at `t`. -/
theorem evalMap_comp_inr (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) (t : I) :
    (evalMap Φ t).comp (inr Φ.toHom) =
      (inr (Φ.eval t)).comp (CStarSuspension.map (ContinuousMap.evalNonUnitalStarAlgHom ℂ B t)) :=
  map_comp_inr _ _ _ _

/-- Endpoint evaluation `CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone φ₀` at `t = 0`. -/
def evalZeroMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone φ₀ :=
  (map (φ := Φ.eval 0) (.id ℂ A) (.id ℂ B) (by rw [Φ.eval_zero]; rfl)).comp (evalMap Φ 0)

@[simp]
theorem fst_evalZeroMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.toHom) : (evalZeroMap Φ x).fst = x.fst := by simp [evalZeroMap]

@[simp]
theorem snd_evalZeroMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.toHom) (s : Ioc (0 : ℝ) 1) :
    (evalZeroMap Φ x).snd s = x.snd s 0 := by simp [evalZeroMap]

/-- On the quotient `A`, `evalZeroMap Φ` is the identity. -/
@[simp] theorem fstHom_comp_evalZeroMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (CStarPullback.fstHom φ₀ CStarCone.evalOne).comp (evalZeroMap Φ) =
      CStarPullback.fstHom Φ.toHom CStarCone.evalOne := by
  ext x; simp

/-- On the kernel `CStarSuspension C(unitInterval, B)`, `evalZeroMap Φ` is evaluation at `0`. -/
theorem evalZeroMap_comp_inr (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalZeroMap Φ).comp (inr Φ.toHom) =
      (inr φ₀).comp (CStarSuspension.map (ContinuousMap.evalNonUnitalStarAlgHom ℂ B 0)) := by
  rw [evalZeroMap, NonUnitalStarAlgHom.comp_assoc, evalMap_comp_inr,
    ← NonUnitalStarAlgHom.comp_assoc, map_comp_inr, NonUnitalStarAlgHom.comp_assoc,
    CStarSuspension.map_id, NonUnitalStarAlgHom.id_comp]

/-- Endpoint evaluation `CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone φ₁` at `t = 1`. -/
def evalOneMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    CStarMappingCone Φ.toHom →⋆ₙₐ[ℂ] CStarMappingCone φ₁ :=
  (map (φ := Φ.eval 1) (.id ℂ A) (.id ℂ B) (by rw [Φ.eval_one]; rfl)).comp (evalMap Φ 1)

@[simp]
theorem fst_evalOneMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.toHom) : (evalOneMap Φ x).fst = x.fst := by simp [evalOneMap]

@[simp]
theorem snd_evalOneMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.toHom) (s : Ioc (0 : ℝ) 1) :
    (evalOneMap Φ x).snd s = x.snd s 1 := by simp [evalOneMap]

/-- On the quotient `A`, `evalOneMap Φ` is the identity. -/
@[simp] theorem fstHom_comp_evalOneMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (CStarPullback.fstHom φ₁ CStarCone.evalOne).comp (evalOneMap Φ) =
      CStarPullback.fstHom Φ.toHom CStarCone.evalOne := by
  ext x; simp

/-- On the kernel `CStarSuspension C(unitInterval, B)`, `evalOneMap Φ` is evaluation at `1`. -/
theorem evalOneMap_comp_inr (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalOneMap Φ).comp (inr Φ.toHom) =
      (inr φ₁).comp (CStarSuspension.map (ContinuousMap.evalNonUnitalStarAlgHom ℂ B 1)) := by
  rw [evalOneMap, NonUnitalStarAlgHom.comp_assoc, evalMap_comp_inr,
    ← NonUnitalStarAlgHom.comp_assoc, map_comp_inr, NonUnitalStarAlgHom.comp_assoc,
    CStarSuspension.map_id, NonUnitalStarAlgHom.id_comp]

/-- Reparametrization `(s, t) ↦ s * (1 + t) / 2` of `unitInterval × unitInterval` into
`unitInterval`. -/
private def inclZeroHalfScale : C(I × I, I) where
  toFun p := ⟨(p.1 : ℝ) * (1 + (p.2 : ℝ)) / 2,
    div_nonneg (mul_nonneg p.1.property.1 (by linarith [p.2.property.1])) zero_le_two,
    by nlinarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]⟩
  continuous_toFun := by fun_prop

/-- The concatenated path from `0` to `φ₁ x.fst` made of the cone path `x.snd` and the path
`Φ.toHom x.fst`. -/
private def inclZeroPath (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) (x : CStarMappingCone φ₀) :
    Path (0 : B) (φ₁ x.fst) :=
  (Path.mk (CStarCone.toUnitIntervalMap x.snd) (CStarCone.toUnitIntervalMap_apply_zero x.snd)
      ((CStarCone.toUnitIntervalMap_apply_one x.snd).trans x.condition.symm)).trans
    (Path.mk (Φ.toHom x.fst) (Φ.toHom_apply_zero x.fst) (Φ.toHom_apply_one x.fst))

/-- The square `(s, t) ↦ f(s(1 + t))` for `s(1 + t) ≤ 1` and `Φ_a(s(1 + t) - 1)` for
`s(1 + t) ≥ 1`, a reparametrization of `inclZeroPath`. -/
private def inclZeroSquareFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) : C(I × I, B) :=
  (inclZeroPath Φ x).toContinuousMap.comp inclZeroHalfScale

private theorem inclZeroSquareFun_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) (p : I × I) :
    inclZeroSquareFun Φ x p =
      if (p.1 : ℝ) * (1 + (p.2 : ℝ)) ≤ 1 then
        CStarCone.toUnitIntervalMap x.snd (scaleClamp p)
      else
        Φ.toHom x.fst (shiftClamp p) := by
  simp only [inclZeroSquareFun, ContinuousMap.comp_apply, Path.coe_toContinuousMap, inclZeroPath]
  rw [Path.trans_apply]
  by_cases hp : (p.1 : ℝ) * (1 + (p.2 : ℝ)) ≤ 1
  · have hhalf : ((inclZeroHalfScale p : I) : ℝ) ≤ 1 / 2 := by
      simp only [inclZeroHalfScale, ContinuousMap.coe_mk]; linarith
    simp only [hhalf, hp, ↓reduceDIte, ↓reduceIte]
    exact congrArg (CStarCone.toUnitIntervalMap x.snd) <| Subtype.ext <| by
      have h0 : 0 ≤ (p.1 : ℝ) * (1 + (p.2 : ℝ)) :=
        mul_nonneg p.1.property.1 (by linarith [p.2.property.1])
      simp [inclZeroHalfScale, scaleClamp, Set.coe_projIcc, hp, h0]; ring
  · have hhalf : ¬ ((inclZeroHalfScale p : I) : ℝ) ≤ 1 / 2 := by
      simp only [inclZeroHalfScale, ContinuousMap.coe_mk]; linarith
    simp only [hhalf, hp, ↓reduceDIte, ↓reduceIte]
    exact congrArg (Φ.toHom x.fst) <| Subtype.ext <| by
      have hle : (p.1 : ℝ) * (1 + (p.2 : ℝ)) - 1 ≤ 1 := by
        nlinarith [p.1.property.1, p.1.property.2, p.2.property.1, p.2.property.2]
      simp [inclZeroHalfScale, shiftClamp, Set.coe_projIcc, hle,
        sub_nonneg.mpr (not_le.mp hp).le]; ring

/-- The square of `inclZeroSquareFun` as a `⋆`-homomorphism
`CStarMappingCone φ₀ →⋆ₙₐ[ℂ] C(unitInterval × unitInterval, B)`. -/
private def inclZeroSquare (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    CStarMappingCone φ₀ →⋆ₙₐ[ℂ] C(I × I, B) :=
  ContinuousMap.nonUnitalStarAlgHomOfPointwise (inclZeroSquareFun Φ) fun p => by
    by_cases hp : (p.1 : ℝ) * (1 + (p.2 : ℝ)) ≤ 1
    · refine ⟨((ContinuousMap.evalNonUnitalStarAlgHom ℂ B (scaleClamp p)).comp
          CStarCone.toUnitIntervalMap).comp (CStarPullback.sndHom φ₀ CStarCone.evalOne),
        fun x => ?_⟩
      simp [inclZeroSquareFun_apply, hp]
    · refine ⟨((ContinuousMap.evalNonUnitalStarAlgHom ℂ B (shiftClamp p)).comp
          Φ.toHom).comp (CStarPullback.fstHom φ₀ CStarCone.evalOne), fun x => ?_⟩
      simp [inclZeroSquareFun_apply, hp]

private theorem inclZeroSquare_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) (p : I × I) :
    inclZeroSquare Φ x p =
      if (p.1 : ℝ) * (1 + (p.2 : ℝ)) ≤ 1 then
        CStarCone.toUnitIntervalMap x.snd (scaleClamp p)
      else
        Φ.toHom x.fst (shiftClamp p) := by
  rw [inclZeroSquare, ContinuousMap.nonUnitalStarAlgHomOfPointwise_apply, inclZeroSquareFun_apply]

private theorem inclZeroSquare_zero_left (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) : (inclZeroSquare Φ x).curry 0 = 0 := by
  ext t
  rw [ContinuousMap.curry_apply, ContinuousMap.zero_apply]
  simp [inclZeroSquare_apply]

private theorem inclZeroSquare_one_left (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) : (inclZeroSquare Φ x).curry 1 = Φ.toHom x.fst := by
  ext t
  rw [ContinuousMap.curry_apply, inclZeroSquare_apply, Set.Icc.coe_one, one_mul]
  split_ifs with ht
  · have ht_le : (t : ℝ) ≤ 0 := by linarith
    have ht0 : t = 0 := Subtype.ext (le_antisymm ht_le t.property.1)
    subst ht0
    rw [scaleClamp_one_left, CStarCone.toUnitIntervalMap_apply_one, ← x.condition,
      Φ.toHom_apply_zero]
  · rw [shiftClamp_one_left]

/-- The cone coordinate of `inclZeroMap`, as a `⋆`-homomorphism into `CStarCone C(I, B)`. -/
private def inclZeroConeHom (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    CStarMappingCone φ₀ →⋆ₙₐ[ℂ] CStarCone C(I, B) where
  toFun x := CStarCone.ofUnitIntervalMap ((inclZeroSquare Φ x).curry)
    (inclZeroSquare_zero_left Φ x)
  map_smul' c x := by ext s t; simp [map_smul]
  map_zero' := by ext s t; simp
  map_add' x y := by ext s t; simp [map_add]
  map_mul' x y := by ext s t; simp [map_mul]
  map_star' x := by ext s t; simp [map_star]

private theorem inclZeroConeHom_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) (s : Ioc (0 : ℝ) 1) :
    inclZeroConeHom Φ x s = (inclZeroSquare Φ x).curry (Set.inclusion Ioc_subset_Icc_self s) :=
  CStarCone.ofUnitIntervalMap_apply _ _ s

/-- The rescaling-and-concatenation `⋆`-homomorphism
`CStarMappingCone φ₀ →⋆ₙₐ[ℂ] CStarMappingCone Φ.toHom`, a `⋆`-homotopy inverse of
`evalZeroMap Φ`. Its first coordinate is `x.fst`; its second coordinate at `(s, t)` follows the
cone path of `x.snd` at time `s * (1 + t)` up to `s * (1 + t) = 1`, and then the path
`Φ.toHom x.fst` at time `s * (1 + t) - 1`. -/
def inclZeroMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    CStarMappingCone φ₀ →⋆ₙₐ[ℂ] CStarMappingCone Φ.toHom :=
  CStarPullback.lift Φ.toHom CStarCone.evalOne (CStarPullback.fstHom φ₀ CStarCone.evalOne)
    (inclZeroConeHom Φ) <| by
    ext x t
    simpa [CStarCone.evalOne_apply, inclZeroConeHom_apply] using
      DFunLike.congr_fun (inclZeroSquare_one_left Φ x).symm t

@[simp]
theorem fst_inclZeroMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) : (inclZeroMap Φ x).fst = x.fst := by simp [inclZeroMap]

/-- The second coordinate of `inclZeroMap Φ x`: the cone path of `x.snd` at time `s * (1 + t)` up
to `s * (1 + t) = 1`, and then the path `Φ.toHom x.fst` at time `s * (1 + t) - 1`. -/
theorem snd_inclZeroMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone φ₀) (s : Ioc (0 : ℝ) 1) (t : I) :
    (inclZeroMap Φ x).snd s t =
      if h : (s : ℝ) * (1 + (t : ℝ)) ≤ 1 then
        CStarCone.toUnitIntervalMap x.snd ⟨(s : ℝ) * (1 + (t : ℝ)),
          mul_nonneg s.property.1.le (by linarith [t.property.1]), h⟩
      else
        Φ.toHom x.fst ⟨(s : ℝ) * (1 + (t : ℝ)) - 1,
          by linarith, by nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]⟩ := by
  rw [inclZeroMap, CStarPullback.snd_lift_apply, inclZeroConeHom_apply, ContinuousMap.curry_apply,
    inclZeroSquare_apply]
  split_ifs with h
  · congr 1; ext
    have h0 : 0 ≤ (s : ℝ) * (1 + (t : ℝ)) :=
      mul_nonneg s.property.1.le (by linarith [t.property.1])
    simp [scaleClamp, Set.coe_projIcc, h, h0]
  · congr 1; ext
    have hle : (s : ℝ) * (1 + (t : ℝ)) - 1 ≤ 1 := by
      nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]
    simp [shiftClamp, Set.coe_projIcc, hle, (not_le.mp h).le]

/-- `inclZeroMap Φ` is a strict right inverse of `evalZeroMap Φ`. -/
@[simp] theorem evalZeroMap_comp_inclZeroMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalZeroMap Φ).comp (inclZeroMap Φ) = .id ℂ (CStarMappingCone φ₀) := by
  ext x : 1
  refine CStarPullback.ext (by simp) ?_
  ext s
  simp only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_id, id_eq,
    snd_evalZeroMap_apply]
  rw [snd_inclZeroMap_apply, dite_eq_left (by simpa using s.property.2)]
  have hsub :
      (⟨(s : ℝ) * (1 + ((0 : I) : ℝ)),
        mul_nonneg s.property.1.le (by linarith [(0 : I).property.1]),
        by simpa using s.property.2⟩ : I) = Set.inclusion Ioc_subset_Icc_self s := by
    ext; simp
  rw [hsub, CStarCone.toUnitIntervalMap_apply_inclusion]

/-- The family of paths `r ↦ (s ↦ (t ↦ G(warpHomotopy ((r, s), t))))` underlying
`warpConeMap G`. -/
private def warpSquare (G : CStarCone C(I, B)) : C(I, C(I, C(I, B))) :=
  (((CStarCone.toUnitIntervalMap G).uncurry.comp warpHomotopy).curry).curry

private theorem warpSquare_apply_zero (G : CStarCone C(I, B)) (r : I) : warpSquare G r 0 = 0 := by
  ext t; simp [warpSquare, ContinuousMap.curry_apply, Function.uncurry]

/-- The continuous family `r ↦ G_r` in `CStarCone C(I, B)` deforming
`(s, t) ↦ G(scaleClamp (s, t), shiftClamp (s, t))` at `r = 0` to `G` at `r = 1`. -/
private def warpConeMap (G : CStarCone C(I, B)) : C(I, CStarCone C(I, B)) where
  toFun r := CStarCone.ofUnitIntervalMap (warpSquare G r) (warpSquare_apply_zero G r)
  continuous_toFun :=
    CStarCone.continuous_ofUnitIntervalMap (warpSquare G).continuous (warpSquare_apply_zero G)

@[simp] private theorem warpConeMap_apply (G : CStarCone C(I, B)) (r : I) (s : Ioc (0 : ℝ) 1)
    (t : I) :
    warpConeMap G r s t =
      CStarCone.toUnitIntervalMap G
        (warpHomotopy ((r, Set.inclusion Ioc_subset_Icc_self s), t)).1
        (warpHomotopy ((r, Set.inclusion Ioc_subset_Icc_self s), t)).2 := by
  simp [warpConeMap, warpSquare, Function.uncurry]

private theorem evalOne_warpConeMap (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (y : CStarMappingCone Φ.toHom) (r : I) :
    CStarCone.evalOne (warpConeMap y.snd r) = Φ.toHom y.fst := by
  ext t
  have h1 : (Set.inclusion Ioc_subset_Icc_self (1 : Ioc (0 : ℝ) 1) : I) = 1 := rfl
  simp [h1, y.condition]

private theorem snd_inclZeroMap_evalZeroMap_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (y : CStarMappingCone Φ.toHom) (s : Ioc (0 : ℝ) 1) (t : I) :
    (inclZeroMap Φ (evalZeroMap Φ y)).snd s t =
      CStarCone.toUnitIntervalMap y.snd (scaleClamp (Set.inclusion Ioc_subset_Icc_self s, t))
        (shiftClamp (Set.inclusion Ioc_subset_Icc_self s, t)) := by
  have hsnd0 : (evalZeroMap Φ y).snd =
      CStarCone.map (ContinuousMap.evalNonUnitalStarAlgHom ℂ B 0) y.snd := by
    ext s; simp
  have hpath0 (u : I) :
      CStarCone.toUnitIntervalMap (evalZeroMap Φ y).snd u =
        CStarCone.toUnitIntervalMap y.snd u 0 := by
    rw [hsnd0]
    simpa using DFunLike.congr_fun
      (DFunLike.congr_fun
        (CStarCone.toUnitIntervalMap_comp_map (ContinuousMap.evalNonUnitalStarAlgHom ℂ B 0))
        y.snd)
      u
  rw [snd_inclZeroMap_apply]
  split_ifs with hs
  · rw [shiftClamp_of_le_one hs, hpath0]
    congr 2; ext
    have h0 : 0 ≤ (s : ℝ) * (1 + (t : ℝ)) :=
      mul_nonneg s.property.1.le (by linarith [t.property.1])
    simp [scaleClamp, Set.coe_projIcc, hs, h0]
  · rw [scaleClamp_of_ge_one (not_le.mp hs).le, fst_evalZeroMap_apply,
      CStarCone.toUnitIntervalMap_apply_one, ← y.condition]
    congr 1; ext
    have hle : (s : ℝ) * (1 + (t : ℝ)) - 1 ≤ 1 := by
      nlinarith [s.property.1, s.property.2, t.property.1, t.property.2]
    simp [shiftClamp, Set.coe_projIcc, hle, (not_le.mp hs).le]

/-- A homotopy from `(inclZeroMap Φ).comp (evalZeroMap Φ)` to the identity of
`CStarMappingCone Φ.toHom`. -/
private def inclZeroCompEvalZeroHomotopy (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    NonUnitalStarAlgHom.Homotopy ((inclZeroMap Φ).comp (evalZeroMap Φ))
      (.id ℂ (CStarMappingCone Φ.toHom)) where
  toHom :=
    { toFun y :=
        { toFun r := CStarPullback.mk Φ.toHom CStarCone.evalOne y.fst (warpConeMap y.snd r)
            (evalOne_warpConeMap Φ y r).symm
          continuous_toFun := CStarPullback.continuous_iff.mpr
            ⟨by simp_rw [CStarPullback.fst_mk]; exact continuous_const,
             by simp_rw [CStarPullback.snd_mk]; exact (warpConeMap y.snd).continuous⟩ }
      map_smul' c y := by
        ext r : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp [map_smul]
      map_zero' := by ext r : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp
      map_add' x y := by
        ext r : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp [map_add]
      map_mul' x y := by
        ext r : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp [map_mul]
      map_star' y := by
        ext r : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp [map_star] }
  toHom_apply_zero y := by
    refine CStarPullback.ext (by simp) ?_; ext s t
    simp [snd_inclZeroMap_evalZeroMap_apply]
  toHom_apply_one y := by
    refine CStarPullback.ext (by simp) ?_; ext s t
    simp

/-- Endpoint evaluation at `0` is a `⋆`-homotopy equivalence
`CStarMappingCone Φ.toHom → CStarMappingCone φ₀`, with inverse `inclZeroMap Φ`. -/
def evalZeroHomotopyEquiv (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    StarHomotopyEquiv (CStarMappingCone Φ.toHom) (CStarMappingCone φ₀) where
  toFun := evalZeroMap Φ
  invFun := inclZeroMap Φ
  left_inv := ⟨inclZeroCompEvalZeroHomotopy Φ⟩
  right_inv := by rw [evalZeroMap_comp_inclZeroMap]; exact ⟨.refl _⟩

@[simp] theorem evalZeroHomotopyEquiv_toFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalZeroHomotopyEquiv Φ).toFun = evalZeroMap Φ := (rfl)

@[simp] theorem evalZeroHomotopyEquiv_invFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalZeroHomotopyEquiv Φ).invFun = inclZeroMap Φ := (rfl)

/-- Time reversal `σ` of the path algebra `C(unitInterval, B)`. -/
private def pathSymm : C(I, B) →⋆ₙₐ[ℂ] C(I, B) :=
  ContinuousMap.compNonUnitalStarAlgHom' ℂ B ⟨σ, continuous_symm⟩

@[simp] private theorem pathSymm_apply (f : C(I, B)) (t : I) : pathSymm f t = f (σ t) := by
  simp [pathSymm]

private theorem pathSymm_comp_pathSymm : (pathSymm (B := B)).comp pathSymm = .id ℂ C(I, B) := by
  ext f t; simp

/-- The time-reversal `⋆`-isomorphism
`CStarMappingCone Φ.toHom ≃⋆ₐ[ℂ] CStarMappingCone Φ.symm.toHom`, which intertwines `evalOneMap Φ`
with `evalZeroMap Φ.symm`. -/
def symmEquiv (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    CStarMappingCone Φ.toHom ≃⋆ₐ[ℂ] CStarMappingCone Φ.symm.toHom :=
  StarAlgEquiv.ofNonUnitalStarAlgHom
    (map (.id ℂ A) pathSymm (by ext a t; simp))
    (map (.id ℂ A) pathSymm (by ext a t; simp))
    (by ext x : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp)
    (by ext x : 1; refine CStarPullback.ext (by simp) ?_; ext s t; simp)

@[simp]
theorem fst_symmEquiv_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.toHom) : (symmEquiv Φ x).fst = x.fst := by simp [symmEquiv]

@[simp]
theorem snd_symmEquiv_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.toHom) (s : Ioc (0 : ℝ) 1) (t : I) :
    (symmEquiv Φ x).snd s t = x.snd s (σ t) := by simp [symmEquiv]

@[simp]
theorem fst_symmEquiv_symm_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.symm.toHom) : ((symmEquiv Φ).symm x).fst = x.fst := by
  simp [symmEquiv]

@[simp]
theorem snd_symmEquiv_symm_apply (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁)
    (x : CStarMappingCone Φ.symm.toHom) (s : Ioc (0 : ℝ) 1) (t : I) :
    ((symmEquiv Φ).symm x).snd s t = x.snd s (σ t) := by simp [symmEquiv]

theorem evalOneMap_eq_evalZeroMap_comp_symmEquiv (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    evalOneMap Φ = (evalZeroMap Φ.symm).comp (symmEquiv Φ).toNonUnitalStarAlgHom := by
  ext x : 1; refine CStarPullback.ext (by simp) ?_; ext s; simp

/-- Endpoint evaluation at `1` is a `⋆`-homotopy equivalence
`CStarMappingCone Φ.toHom → CStarMappingCone φ₁`. -/
def evalOneHomotopyEquiv (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    StarHomotopyEquiv (CStarMappingCone Φ.toHom) (CStarMappingCone φ₁) where
  toFun := evalOneMap Φ
  invFun := (symmEquiv Φ).symm.toNonUnitalStarAlgHom.comp (inclZeroMap Φ.symm)
  left_inv := by
    rw [evalOneMap_eq_evalZeroMap_comp_symmEquiv]
    simpa using ((symmEquiv Φ).toStarHomotopyEquiv.trans
      (evalZeroHomotopyEquiv Φ.symm)).left_inv
  right_inv := by
    rw [evalOneMap_eq_evalZeroMap_comp_symmEquiv]
    simpa using ((symmEquiv Φ).toStarHomotopyEquiv.trans
      (evalZeroHomotopyEquiv Φ.symm)).right_inv

@[simp] theorem evalOneHomotopyEquiv_toFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalOneHomotopyEquiv Φ).toFun = evalOneMap Φ := (rfl)

@[simp] theorem evalOneHomotopyEquiv_invFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalOneHomotopyEquiv Φ).invFun =
      (symmEquiv Φ).symm.toNonUnitalStarAlgHom.comp (inclZeroMap Φ.symm) := (rfl)

/-- The time-reversed inverse `(symmEquiv Φ).symm ∘ inclZeroMap Φ.symm` is a strict right inverse
of `evalOneMap Φ`. -/
@[simp] theorem evalOneMap_comp_symmEquiv_symm_comp_inclZeroMap
    (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (evalOneMap Φ).comp ((symmEquiv Φ).symm.toNonUnitalStarAlgHom.comp (inclZeroMap Φ.symm)) =
      .id ℂ (CStarMappingCone φ₁) := by
  rw [evalOneMap_eq_evalZeroMap_comp_symmEquiv]
  ext x : 1
  change evalZeroMap Φ.symm (symmEquiv Φ ((symmEquiv Φ).symm (inclZeroMap Φ.symm x))) = x
  rw [StarAlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (evalZeroMap_comp_inclZeroMap Φ.symm) x

/-- A homotopy `Φ` from `φ₀` to `φ₁` induces a `⋆`-homotopy equivalence between
`CStarMappingCone φ₀` and `CStarMappingCone φ₁`. -/
def homotopyEquiv (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    StarHomotopyEquiv (CStarMappingCone φ₀) (CStarMappingCone φ₁) :=
  (evalZeroHomotopyEquiv Φ).symm.trans (evalOneHomotopyEquiv Φ)

@[simp] theorem homotopyEquiv_toFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (homotopyEquiv Φ).toFun = (evalOneMap Φ).comp (inclZeroMap Φ) := by simp [homotopyEquiv]

@[simp] theorem homotopyEquiv_invFun (Φ : NonUnitalStarAlgHom.Homotopy φ₀ φ₁) :
    (homotopyEquiv Φ).invFun =
      (evalZeroMap Φ).comp ((symmEquiv Φ).symm.toNonUnitalStarAlgHom.comp (inclZeroMap Φ.symm)) :=
  by simp [homotopyEquiv]

end HomotopyInvariance

end CStarMappingCone

end TauCeti

namespace NonUnitalStarAlgHom.Homotopic

/-- Homotopic `⋆`-homomorphisms of C⋆-algebras have `⋆`-homotopy-equivalent mapping cones. -/
theorem nonempty_starHomotopyEquiv_cStarMappingCone {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {φ₀ φ₁ : A →⋆ₙₐ[ℂ] B} (h : φ₀.Homotopic φ₁) :
    Nonempty (TauCeti.StarHomotopyEquiv (TauCeti.CStarMappingCone φ₀)
      (TauCeti.CStarMappingCone φ₁)) :=
  h.elim fun Φ => ⟨TauCeti.CStarMappingCone.homotopyEquiv Φ⟩

end NonUnitalStarAlgHom.Homotopic

end
