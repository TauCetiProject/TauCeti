/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic

/-!
# Euler characteristics of exceptional twists at a point blowup

Let `X` be a proper scheme over a field `k` and `π : X' ⟶ X` the blowup of `X`, with its reduced
structure, at a regular closed point `p` of local dimension two. The exceptional fibre is
`E ≅ ℙ¹_κ`, where `κ` is the residue field at `p`, and the line bundle `π*L(mE)` restricts to
`𝒪(-m)` on this projective line. The Cartier ideal sequence therefore gives a change in Euler
characteristic of `[κ : k] (1 - m)` from the twist by `(m - 1)E` to the twist by `mE`.
Iterating in both directions gives the exceptional term `[κ : k] m(1 - m) / 2` in the surface
Riemann–Roch computation.

The Euler characteristics here are truncated: they sum the cohomology of degrees below a cutoff
`N ≥ 3`, so they include the cohomology through degree two, as in the surface intersection
pairing. They agree with the full Euler characteristics when the cohomology vanishes from
degree `N` on, for instance on a surface.

Adapted from [QPainleve's exceptional twist calculation](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Blowup/Exceptional/EulerCharacteristic.lean)
(Apache-2.0). The geometric computation is also described in Hacking, *Compact Complex
Surfaces*, §7. Here the cohomology over the residue field is compared with that over the
ground field, allowing nonrational centres.
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open TauCeti.AlgebraicGeometry.LineBundleClass hiding mk

namespace TauCeti.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} (p : X) (k : Type u) [Field k] [X.Over (Spec (.of k))]

local notation "κ" => X.residueField p
local notation "P" => projectiveLine κ
local notation "𝒪" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ))
local notation "J[" I "]" => LineBundleClass.mk
  (Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf
    (Scheme.IdealSheafData.isEffectiveCartier_comap_blowupToBase I))
local notation "E[" I "]" => Scheme.IdealSheafData.comap I (Scheme.IdealSheafData.blowupToBase I)

/-- The fibre computation of `exists_blowupExceptionalIsoProjectiveLine_of_closedPoint`, for any
ideal equal to the kernel of the residue-field point. -/
private theorem exists_iso_projectiveLine_of_ker_eq (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (I : X.IdealSheafData) (hI : (X.fromSpecResidueField p).ker = I) :
    ∃ e : P ≅ E[I].subscheme,
      IsPullback (e.hom ≫ E[I].subschemeι) (P ↘ Spec (.of κ)) I.blowupToBase
        (X.fromSpecResidueField p) ∧
      Nonempty (((InvertibleSheaf.pullback (e.hom ≫ E[I].subschemeι)).obj
        I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf).obj ≅ 𝒪 1) := by
  subst hI
  exact Scheme.IdealSheafData.exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim

/-- The one-step formula for any ideal equal to the kernel of the residue-field point. -/
private theorem eulerCharBelow_exceptional_twist_sub_pred_of_ker_eq
    [IsProper (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (I : X.IdealSheafData) (hI : (X.fromSpecResidueField p).ker = I)
    [I.blowup.Over (Spec (.of k))] [I.blowupToBase.IsOver (Spec (.of k))]
    (a : LineBundleClass X) (m : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    eulerCharBelow k (pullback I.blowupToBase a * J[I] ^ (-m)) (n + 1) -
        eulerCharBelow k (pullback I.blowupToBase a * J[I] ^ (1 - m)) (n + 1) =
      ((X ↘ Spec (.of k)).residueDegree p : ℤ) * (1 - m) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (I.blowup ↘ Spec (.of k)) := by
    rw [← comp_over I.blowupToBase (Spec (.of k))]
    infer_instance
  obtain ⟨e, he, hJ⟩ := exists_iso_projectiveLine_of_ker_eq p hp hdim I hI
  -- `ℙ¹_κ` is a `k`-scheme through `Spec κ`; `htower` holds by construction of this instance.
  let : Scheme.Over P (Spec (.of k)) :=
    ⟨(P ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))⟩
  have htower : (P ↘ Spec (.of κ)) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) =
      P ↘ Spec (.of k) := rfl
  have : e.hom.IsOver (Spec (.of k)) := by
    constructor
    have h := he.w =≫ (X ↘ Spec (.of k))
    simp only [Category.assoc, comp_over, X.fromSpecResidueField_comp_over (k := k) p] at h
    rw [h, htower]
  obtain ⟨L, hL⟩ := mk_surjective (pullback I.blowupToBase a * J[I] ^ (-m))
  have hres : pullback e.hom (pullback E[I].subschemeι (LineBundleClass.mk L)) =
      LineBundleClass.mk ⟨𝒪 (-m), inferInstance⟩ := by
    rw [pullback_comp, hL]
    exact I.lineBundleClass_pullback_blowupToBase_mul_zpow_eq_twistingSheaf _ he.w hJ a m
  -- The exceptional fibre is isomorphic to `ℙ¹_κ`, so its cohomology vanishes from degree two.
  have hvan := e.inv.subsingleton_cohomology_of_card_le_of_isAffineHom_to_projSymmetricAlgebra
    (Pi.basisFun κ (Fin 2)) (Pi.basisFun κ (Fin 2)).span_eq
    ((InvertibleSheaf.pullback E[I].subschemeι).obj L).obj n (by simpa using hn)
  -- The tower law and `χ(ℙ¹_κ, 𝒪(-m)) = 1 - m` compute the restricted Euler characteristic.
  have hχE : eulerCharBelow k (pullback E[I].subschemeι (LineBundleClass.mk L)) n =
      Module.finrank k κ * (1 - m) := by
    rw [← eulerCharBelow_pullback_of_isIso e.hom, hres, eulerCharBelow_mk,
      Scheme.Modules.eulerCharBelow_eq_finrank_mul htower,
      (Pi.basisFun κ (Fin 2)).eulerCharBelow_twistingSheaf_of_le (-m) (n := 0) (by simp) hn]
    simp only [Nat.zero_add, Nat.cast_one, Ring.choose_one_right, neg_add_eq_sub]
  have h := I.isEffectiveCartier_comap_blowupToBase
    |>.eulerCharBelow_sub_eulerCharBelow_mul_mk_of_subsingleton_cohomology_restriction k hvan
  rw [hχE, hL, Scheme.finrank_residueField_eq_residueDegree] at h
  have hpred : pullback I.blowupToBase a * J[I] ^ (1 - m) =
      pullback I.blowupToBase a * J[I] ^ (-m) * J[I] := by
    rw [mul_assoc, ← zpow_add_one, neg_add_eq_sub]
  rw [hpred]
  exact h

variable [(Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup.Over
    (Spec (.of k))]
  [(Scheme.IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase.IsOver
    (Spec (.of k))]

local notation "I[" p "]" =>
  Scheme.IdealSheafData.vanishingIdeal (Closeds.mk (closure {p}) isClosed_closure)
local notation "π[" p "]" => Scheme.IdealSheafData.blowupToBase I[p]

/-- Let `π : X' ⟶ X` be the blowup of a proper scheme over a field at a regular closed point `p`
of local dimension two, with exceptional divisor `E`. Passing from the twist `π*a((m - 1)E)` to
`π*a(mE)` changes the Euler characteristic, truncated at any `N ≥ 3`, by `[κ(p) : k] (1 - m)`. -/
theorem eulerCharBelow_pointBlowup_exceptional_twist_sub_pred
    [IsProper (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) {N : ℕ} (hN : 3 ≤ N) :
    eulerCharBelow k (pullback π[p] a * J[I[p]] ^ (-m)) N -
        eulerCharBelow k (pullback π[p] a * J[I[p]] ^ (1 - m)) N =
      ((X ↘ Spec (.of k)).residueDegree p : ℤ) * (1 - m) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  exact eulerCharBelow_exceptional_twist_sub_pred_of_ker_eq p k hp hdim _
    (Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p) a m (by omega)

/-- Let `π : X' ⟶ X` be the blowup of a proper scheme over a field at a regular closed point `p`
of local dimension two, with exceptional divisor `E`. Twice the change in Euler characteristic
from `a` to `π*a(mE)` is `[κ(p) : k] m(1 - m)`. The formula holds for all integer twists and
for the Euler characteristics on both schemes truncated at any `N ≥ 3`. -/
theorem two_mul_eulerCharBelow_pointBlowup_exceptional_twist_sub_base
    [IsProper (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk p)] (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) {N : ℕ} (hN : 3 ≤ N) :
    2 * (eulerCharBelow k (pullback π[p] a * J[I[p]] ^ (-m)) N - eulerCharBelow k a N) =
      ((X ↘ Spec (.of k)).residueDegree p : ℤ) * (m * (1 - m)) := by
  let χ (t : ℤ) := eulerCharBelow k (pullback π[p] a * J[I[p]] ^ (-t)) N
  let d : ℤ := (X ↘ Spec (.of k)).residueDegree p
  have hstep (t : ℤ) : χ t - χ (t - 1) = d * (1 - t) := by
    simpa only [χ, d, neg_sub] using
      eulerCharBelow_pointBlowup_exceptional_twist_sub_pred p k hp hdim a t hN
  have hzero : χ 0 = eulerCharBelow k a N := by
    have : IsLocallyNoetherian X :=
      LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    simp only [χ, neg_zero, zpow_zero, mul_one]
    apply eulerCharBelow_pullback_of_isIso_app
    · exact Scheme.IdealSheafData.isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
    · exact
        Scheme.IdealSheafData.isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton
          hp hdim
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

end TauCeti.AlgebraicGeometry
