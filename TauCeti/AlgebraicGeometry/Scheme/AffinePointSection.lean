/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.BaseChangeSection
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Sections.BaseChange
import TauCeti.RingTheory.TensorProduct.PolynomialUnits

/-!
# Rational points of affine parameter schemes

A point of an affine parameter scheme over a ring gives a section of the first projection
on its base change of a scheme. Restricting a base-ring section to this point section evaluates
the corresponding ring element at the point. On each affine open of an integral scheme over a
field, two point sections of a principal open of the affine line defined by a split polynomial
evaluate a unit up to a base-field unit.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open scoped Polynomial TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {X : Scheme.{u}}

local notation "Specₐ[" k "," B "]" => Spec.map (CommRingCat.ofHom (algebraMap k B))

local notation "sectionAt[" f "," p "]" =>
  baseChangeSection _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)

/-- Pulling a base-ring section back along an affine point section evaluates it at that point. -/
@[simp↓]
theorem _root_.AlgebraicGeometry.Scheme.Hom.appLE_baseChangeSection_baseRingToStructurePresheaf_app
    (f : X ⟶ Spec (.of k)) (p : B →ₐ[k] k)
    (U : X.Opens) (b : B) :
    sectionAt[f,p].appLE _ U
        (preimage_preimage_of_comp_eq_id (pullback.fst f Specₐ[k,B])
          (baseChangeSection_fst _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)) U).ge
        ((@Scheme.baseRingToStructurePresheaf B _ (Limits.pullback f Specₐ[k,B])
          ⟨pullback.snd f Specₐ[k,B]⟩).app (op (pullback.fst f Specₐ[k,B] ⁻¹ᵁ U)) b) =
      (@Scheme.baseRingToStructurePresheaf k _ X ⟨f⟩).app (op U) (p b) := by
  let π := pullback.fst f Specₐ[k,B]
  let q := pullback.snd f Specₐ[k,B]
  let s := sectionAt[f,p]
  let : Algebra B k := (p : B →+* k).toAlgebra
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let : (Limits.pullback f Specₐ[k,B]).Over (Spec (.of B)) := ⟨q⟩
  have hg : Specₐ[B,k] ≫ Specₐ[k,B] = 𝟙 _ := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Spec.map_algHom_comp_map_algebraMap_self p
  have hfst : s ≫ π = 𝟙 X :=
    baseChangeSection_fst _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)
  have hsnd : s ≫ q = f ≫ Specₐ[B,k] := by
    rw [RingHom.algebraMap_toAlgebra]
    exact baseChangeSection_snd _ _ (Spec.map_algHom_comp_map_algebraMap_self p) (Over.mk f)
  have hs : IsPullback s f q Specₐ[B,k] :=
    IsPullback.of_right (by rw [hfst, hg]; exact IsPullback.of_id_fst) hsnd
      (IsPullback.of_hasPullback f Specₐ[k,B])
  have hw := (preimage_preimage_of_comp_eq_id π hfst U).ge
  have hb : s.appLE _ U hw
        (((Limits.pullback f Specₐ[k,B]).baseRingToStructurePresheaf B).app (op (π ⁻¹ᵁ U)) b) =
      (X.baseRingToStructurePresheaf k).app (op U) (algebraMap B k b) :=
    ConcreteCategory.congr_hom (baseRingToStructurePresheaf_app_comp_appLE_of_isPullback hs hw) b
  rw [RingHom.algebraMap_toAlgebra] at hb
  exact hb

/-- On an affine open of an integral scheme, evaluating a unit at two rational points of a
localized affine line defined by a split polynomial gives values that differ by a base-field
unit. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_units_appLE_baseChangeSection_eq_mul
    {K : Type u} [Field K] [IsIntegral X] (f : X ⟶ Spec (.of K)) {g : K[X]}
    {B : Type u} [CommRing B] [Algebra K B] [Algebra K[X] B] [IsScalarTower K K[X] B]
    [IsLocalization.Away g B] (hsplit : g.Splits) (p q : B →ₐ[K] K)
    (U : X.Opens) (hU : IsAffineOpen U) :
    let Y := Limits.pullback f Specₐ[K,B]
    let π := pullback.fst f Specₐ[K,B]
    let s (r : B →ₐ[K] K) : X ⟶ Y := sectionAt[f,r]
    let hs (r : B →ₐ[K] K) : s r ≫ π = 𝟙 X :=
      baseChangeSection_fst _ _ (Spec.map_algHom_comp_map_algebraMap_self r) (Over.mk f)
    letI : X.Over (Spec (.of K)) := ⟨f⟩
    ∀ v : Γ(Y, π ⁻¹ᵁ U)ˣ, ∃ c : Kˣ,
      (s p).appLE _ U (preimage_preimage_of_comp_eq_id π (hs p) U).ge
          (v : Γ(Y, π ⁻¹ᵁ U)) =
        ((X.baseRingToStructurePresheaf K).app (op U) (c : K)) *
          (s q).appLE _ U (preimage_preimage_of_comp_eq_id π (hs q) U).ge
            (v : Γ(Y, π ⁻¹ᵁ U)) := by
  intro Y π s hs v
  let : X.Over (Spec (.of K)) := ⟨f⟩
  let : Y.Over (Spec (.of B)) := ⟨pullback.snd f Specₐ[K,B]⟩
  by_cases h : Nonempty U
  swap
  · have : Subsingleton Γ(X, U) :=
      TauCeti.AlgebraicGeometry.Scheme.subsingleton_of_genericPoint_notMem
        (fun hx ↦ h ⟨⟨genericPoint X, hx⟩⟩)
    exact ⟨1, Subsingleton.elim _ _⟩
  let := h
  let : Algebra K Γ(X, U) := X.algebraOfOver K U
  let : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.app U).hom.toAlgebra
  have hPullback : IsPullback π (Y ↘ Spec (.of B)) (X ↘ Spec (.of K)) Specₐ[K,B] :=
    IsPullback.of_hasPullback f Specₐ[K,B]
  let e := affineSectionsTensorEquiv hPullback hU
  obtain ⟨a, b, hab⟩ :=
    hsplit.exists_units_eq_tmul (Units.map e.symm.toRingHom.toMonoidHom v)
  have hv : (v : Γ(Y, π ⁻¹ᵁ U)) = e ((a : Γ(X, U)) ⊗ₜ[K] (b : B)) :=
    e.symm_apply_eq.mp hab
  let bp := Units.map p.toMonoidHom b
  let bq := Units.map q.toMonoidHom b
  let c := bp * bq⁻¹
  have hc : (c : K) * q b = p b := congrArg Units.val (inv_mul_cancel_right bp bq)
  refine ⟨c, ?_⟩
  have evaluate (r : B →ₐ[K] K) :
      (s r).appLE _ U (preimage_preimage_of_comp_eq_id π (hs r) U).ge (v : Γ(Y, π ⁻¹ᵁ U)) =
        (a : Γ(X, U)) * (X.baseRingToStructurePresheaf K).app (op U) (r b) := by
    rw [hv, affineSectionsTensorEquiv_tmul, map_mul,
      f.appLE_baseChangeSection_baseRingToStructurePresheaf_app,
      app_comp_appLE_of_comp_eq_id_apply π (hs r) U a]
  rw [evaluate p, evaluate q, ← hc, map_mul, mul_left_comm]

end TauCeti.AlgebraicGeometry
