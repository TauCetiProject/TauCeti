/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.Blowup.Projective
import TauCeti.AlgebraicGeometry.Cohomology.FieldTower
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Euler characteristics of exceptional twists at a point blowup

The blowup at a regular closed point of local dimension two has exceptional fibre
`E ≅ ℙ¹_κ`, where `κ` is the residue field. The line bundle `π*L(mE)` restricts
to `𝒪(-m)` on this projective line. The Cartier ideal sequence therefore gives a
change in Euler characteristic of `[κ : k] (1 - m)` from the twist by `(m - 1)E`
to the twist by `mE`. Iterating in both directions gives the exceptional term
`[κ : k] m(1 - m) / 2` in the surface Riemann–Roch computation.

Adapted from [QPainleve's exceptional twist calculation](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Exceptional/EulerCharacteristic.lean)
(Apache-2.0). The geometric computation is also described in Hacking, *Compact Complex
Surfaces*, §7. Here the cohomology over the residue field is compared with that over the
ground field, allowing nonrational centres.
-/

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (cohomologyBaseLinearEquivOfIso)
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open TauCeti.AlgebraicGeometry.LineBundleClass hiding mk

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} (p : X)

local notation "I[" p "]" => Scheme.Hom.ker (Scheme.fromSpecResidueField _ p)
local notation "π[" p "]" => blowupToBase I[p]
local notation "E[" p "]" => comap I[p] π[p]
local notation "J[" p "]" =>
  LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf
    (isEffectiveCartier_comap_blowupToBase I[p]))
local notation "κ" => X.residueField p
local notation "P" => projectiveLine κ
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)
local notation "𝒪" => Proj.twistingSheaf 𝒜

/-- On the exceptional projective line of a regular closed point of local dimension two,
the pullback of a line bundle twisted by `mE` has class `[𝒪(-m)]`. The isomorphism
exhibits the fibre over the specified residue-field point. -/
theorem exists_blowupExceptionalIsoProjectiveLine_pullback_eq_twistingSheaf
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    ∃ e : P ≅ E[p].subscheme,
      IsPullback (e.hom ≫ E[p].subschemeι) (P ↘ Spec (.of κ)) π[p]
        (X.fromSpecResidueField p) ∧
      ∀ (a : LineBundleClass X) (m : ℤ),
        pullback (e.hom ≫ E[p].subschemeι) (pullback π[p] a * J[p] ^ (-m)) =
          LineBundleClass.mk ⟨𝒪 (-m), inferInstance⟩ := by
  obtain ⟨e, he, hJ⟩ := exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim
  refine ⟨e, he, fun a m ↦ ?_⟩
  have h₁ : pullback (X.fromSpecResidueField p) a = 1 := Subsingleton.elim _ _
  have h₂ : pullback (e.hom ≫ E[p].subschemeι) J[p] = LineBundleClass.mk ⟨𝒪 1, inferInstance⟩ :=
    (pullback_mk _ _).trans (mk_eq_mk_iff.mpr hJ)
  rw [pullback_mul, pullback_zpow, pullback_comp, he.w, ← pullback_comp, h₁,
    pullback_one, one_mul, h₂, projectiveLine.lineBundleClass_twistingSheaf_eq_zpow κ (-m)]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [Scheme.Over I[p].blowup (Spec (.of k))]
  [Scheme.Hom.IsOver π[p] (Spec (.of k))]

/-- Passing from the exceptional twist `(m - 1)E` to `mE` changes the Euler
characteristic through degree two by `[κ(p) : k] (1 - m)`. -/
theorem eulerCharBelow_sub_pointBlowup_exceptional_twist
    [IsProper (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) :
    eulerCharBelow k (pullback π[p] a * J[p] ^ (-m)) 3 -
        eulerCharBelow k (pullback π[p] a * J[p] ^ (1 - m)) 3 =
      ((X ↘ Spec (.of k)).residueDegree p : ℤ) * (1 - m) := by
  have : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (I[p].blowup ↘ Spec (.of k)) := by
    rw [← comp_over π[p] (Spec (.of k))]
    infer_instance
  obtain ⟨e, he, htwist⟩ :=
    exists_blowupExceptionalIsoProjectiveLine_pullback_eq_twistingSheaf p hp hdim
  let : Scheme.Over P (Spec (.of k)) :=
    ⟨(P ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))⟩
  have hπ : π[p] ≫ (X ↘ Spec (.of k)) = I[p].blowup ↘ Spec (.of k) := HomIsOver.comp_over
  have : e.hom.IsOver (Spec (.of k)) := by
    constructor
    rw [over_eq_subschemeι_comp, ← hπ, ← Category.assoc, ← Category.assoc, he.w,
      Category.assoc, X.fromSpecResidueField_comp_over (k := k) p]
    rfl
  let b := pullback π[p] a * J[p] ^ (-m)
  obtain ⟨L, hL⟩ := mk_surjective b
  have hL' : pullback e.hom (pullback E[p].subschemeι (LineBundleClass.mk L)) =
      LineBundleClass.mk ⟨𝒪 (-m), inferInstance⟩ := by
    rw [pullback_comp, hL]
    exact htwist a m
  have hvan :
      Subsingleton (Cohomology ((InvertibleSheaf.pullback E[p].subschemeι).obj L).obj 2) := by
    have hL'' := hL'
    simp only [pullback_mk] at hL''
    obtain ⟨i⟩ := mk_eq_mk_iff.mp hL''
    have := (Pi.basisFun κ (Fin 2)).subsingleton_cohomology_proj_of_card_le (𝒪 (-m)) 2
      (by decide)
    let N := ((InvertibleSheaf.pullback E[p].subschemeι).obj L).obj
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback e.hom).obj N) 2) := by
      rw [← InvertibleSheaf.pullback_obj_obj]
      exact (cohomologyBaseLinearEquivOfIso k i 2).injective.subsingleton
    exact (Scheme.Hom.cohomologyPullbackBaseLinearEquivOfIsIso e.hom k N 2).surjective.subsingleton
  have h := I[p].isEffectiveCartier_comap_blowupToBase
    |>.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_subsingleton_restriction k hvan
  have hχ := (Pi.basisFun κ (Fin 2)).eulerCharBelow_twistingSheaf (-m) (n := 0) (by decide)
  have hdeg : (X ↘ Spec (.of k)).residueDegree p = Module.finrank k κ := by
    have hr := (X ↘ Spec (.of k)).residueDegree_eq_finrank p
    rw [← Scheme.residueFieldBaseAlgebra_eq_compHom k X p] at hr
    exact hr
  have htower : (P ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      (P ↘ Spec (.of k)) := rfl
  rw [← eulerCharBelow_pullback_of_isIso e.hom, hL', eulerCharBelow_mk k ⟨𝒪 (-m), inferInstance⟩ 2,
    AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_finrank_mul htower, hχ,
    Ring.choose_one_right, ← hdeg, hL] at h
  have hexp : 1 - m = -m + 1 := by omega
  rw [hexp, zpow_add_one, ← mul_assoc]
  simpa only [b, Nat.zero_add, Nat.cast_one] using h

/-- For the blowup of a proper scheme over a field at a regular closed point of local
dimension two, twice the change in Euler characteristic from `L` to `π*L(mE)` is
`[κ(p) : k] m(1 - m)`. The formula holds for all integer twists and uses the
truncation through degree two on both schemes. -/
theorem two_mul_eulerCharBelow_sub_pointBlowup_exceptional_twist
    [IsProper (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) :
    2 * (eulerCharBelow k (pullback π[p] a * J[p] ^ (-m)) 3 - eulerCharBelow k a 3) =
      ((X ↘ Spec (.of k)).residueDegree p : ℤ) * (m * (1 - m)) := by
  let χ (t : ℤ) := eulerCharBelow k (pullback π[p] a * J[p] ^ (-t)) 3
  let d : ℤ := (X ↘ Spec (.of k)).residueDegree p
  have hstep (t : ℤ) : χ t - χ (t - 1) = d * (1 - t) := by
    simpa only [χ, d, neg_sub] using
      eulerCharBelow_sub_pointBlowup_exceptional_twist p k hp hdim a t
  have hzero : χ 0 = eulerCharBelow k a 3 := by
    have : IsLocallyNoetherian X :=
      LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    have hI : I[p] = vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
      rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range, Scheme.range_fromSpecResidueField]
      rfl
    simp only [χ, neg_zero, zpow_zero, mul_one]
    apply eulerCharBelow_pullback_of_isIso_app
    · exact hI ▸ isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
    · exact hI ▸ isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim
  suffices 2 * (χ m - χ 0) = d * (m * (1 - m)) by rw [← hzero]; exact this
  induction m using Int.induction_on with
  | zero => ring
  | succ m ih =>
      have h := hstep ((m : ℤ) + 1)
      rw [add_sub_cancel_right] at h
      linear_combination ih + 2 * h
  | pred m ih =>
      have h := hstep (-(m : ℤ))
      linear_combination ih - 2 * h

end AlgebraicGeometry.Scheme.IdealSheafData
