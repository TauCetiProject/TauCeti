/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet
public import TauCeti.RingTheory.Isocrystal.WittGeneralLinear
import Mathlib.Tactic.NormNum

/-!
# Checks for the Kottwitz set `B(G)`

These examples test the API of `MonoidHom.TwistedConjClasses`,
`CategoryTheory.ActionCategory` on `MonoidHom.TwistedConj`,
`TauCeti.MultiplicativeGroup.twistedConjClassesEquiv`,
`TauCeti.MaxUnramifiedCompletion.KottwitzSet`, and `TauCeti.wittGL_isocrystal_classes` against
the checks listed in Layer 0 (`§0.6`):

* For split `𝔾ₘ` over an algebraically closed residue field, valuation gives `B(𝔾ₘ) ≃ ℤ`
  (`TauCeti.wittGmTwistedConjClassesEquivInt`); over `Breve E`, `kottwitzGmValuation` gives
  the normalized slope map `KottwitzSet E E[T;T⁻¹] → ℤ`.
* When `σ = id`, twisted conjugacy reduces to ordinary conjugacy
  (`TwistedConjClasses.mk_id_eq_mk_iff`).
* For an abelian group, the orbit relation is multiplication by `g / F g`, not equality unless `F`
  is trivial (witnessed on `ℚˣ` with inversion, where `1` and `4` lie in the same class).
* For representative objects `b, c`, equality of twisted conjugacy classes is equivalent to
  existence of an arrow `b ⟶ c` in `ActionCategory G F.TwistedConj`.
* Categorical composition `(f ≫ f').hom = f'.hom * f.hom` multiplies conjugators on the left; an
  explicit check in `GL (Fin 2) ℚ` shows reversing this order gives a distinct matrix.
* At `b = 1` with `σ = id`, the automorphism group is the full group `G` via
  `ActionCategory.autMulEquivOfMemFixedPoints` rather than trivial.
* `TauCeti.MultiplicativeGroup.twistedConjClassesEquiv` sends the class of `toConv (laurentEval u)`
  to the class of `u`.
* Over `K(p, k)`, `p ^ m` has slope `m`, `1` has slope `0`, and `[1] ≠ [p]`; similarly over
  `Breve E`, any uniformizer of `E` has slope `1` and differs from `[1]`.
-/

public section

open CategoryTheory MonoidHom MulAction WittVector IsNonarchimedeanLocalField
open scoped Isocrystal LaurentPolynomial

namespace TauCeti.KottwitzSetChecks

-- Split `𝔾ₘ`: valuation gives `B(𝔾ₘ) ≃ ℤ` over Witt fraction fields (`IsAlgClosed k`).
example (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [IsAlgClosed k] :
    Nonempty ((Units.map (WittVector.FractionRing.frobenius p k :
      K(p, k) →* K(p, k))).TwistedConjClasses ≃ ℤ) :=
  ⟨TauCeti.wittGmTwistedConjClassesEquivInt p k⟩

-- With `σ = id`, the orbit relation is ordinary conjugacy.
example {G : Type*} [Group G] (b c : G) :
    TwistedConjClasses.mk (MonoidHom.id G) b = TwistedConjClasses.mk (MonoidHom.id G) c ↔
      IsConj b c :=
  TwistedConjClasses.mk_id_eq_mk_iff

-- For an abelian group, the relation is multiplication by `g / σ(g)`, not equality in general.
example {A : Type*} [CommGroup A] (F : A →* A) (b c : A) :
    TwistedConjClasses.mk F b = TwistedConjClasses.mk F c ↔ ∃ g : A, (g / F g) * b = c :=
  TwistedConjClasses.mk_eq_mk_iff_of_commGroup F

example :
    let u4 : ℚˣ := Units.mk0 (4 : ℚ) (by norm_num)
    TwistedConjClasses.mk (MulEquiv.inv ℚˣ).toMonoidHom (1 : ℚˣ) =
        TwistedConjClasses.mk (MulEquiv.inv ℚˣ).toMonoidHom u4 ∧
      (1 : ℚˣ) ≠ u4 := by
  intro u4
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine ⟨(TwistedConjClasses.mk_eq_mk_iff_of_commGroup _).2 ⟨u2, ?_⟩, ?_⟩
  · ext
    norm_num [u2, u4]
  · intro h
    have hval := congrArg (fun x : ℚˣ ↦ (x : ℚ)) h
    norm_num [u4] at hval

-- Equality of sigma classes is equivalent to existence of a conjugator arrow in the groupoid.
example {G : Type*} [Group G] (F : G →* G) (b c : G) :
    Nonempty (ActionCategory.objEquiv G F.TwistedConj ⟨b⟩ ⟶
        ActionCategory.objEquiv G F.TwistedConj ⟨c⟩) ↔
      TwistedConjClasses.mk F b = TwistedConjClasses.mk F c :=
  ActionCategory.nonempty_hom_iff_quotientMk_eq

-- Composition in the representative groupoid multiplies conjugators in diagram-reversed order
-- `h * g`, and reversing the order fails in the noncommutative point group `GL (Fin 2) ℚ`.
/-- Upper-triangular unipotent shear matrix in `GL (Fin 2) ℚ`. -/
noncomputable def upperShear : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mk'' !![1, 1; 0, 1] (by norm_num)

/-- Lower-triangular unipotent shear matrix in `GL (Fin 2) ℚ`. -/
noncomputable def lowerShear : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mk'' !![1, 0; 1, 1] (by norm_num)

example :
    let G := Matrix.GeneralLinearGroup (Fin 2) ℚ
    let o : ActionCategory G (MonoidHom.id G).TwistedConj :=
      ActionCategory.objEquiv G (MonoidHom.id G).TwistedConj ⟨1⟩
    let f : o ⟶ o := Functor.Elements.homMk upperShear
      (by change upperShear • (⟨1⟩ : (MonoidHom.id G).TwistedConj) = ⟨1⟩; simp [G])
    let f' : o ⟶ o := Functor.Elements.homMk lowerShear
      (by change lowerShear • (⟨1⟩ : (MonoidHom.id G).TwistedConj) = ⟨1⟩; simp [G])
    (f ≫ f').hom = lowerShear * upperShear ∧
      lowerShear * upperShear ≠ upperShear * lowerShear := by
  refine ⟨rfl, ?_⟩
  intro h
  have h00 := congrArg
    (fun m : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ (m : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  norm_num [upperShear, lowerShear, Matrix.mul_apply] at h00

-- With identity Frobenius at `b = 1`, the automorphism group is the full group `G`, not trivial.
example (G : Type*) [Group G] :
    Nonempty (Aut (ActionCategory.objEquiv G (MonoidHom.id G).TwistedConj ⟨1⟩) ≃* G) :=
  ⟨ActionCategory.autMulEquivOfMemFixedPoints G (TwistedConj.one_mem_fixedPoints_id G)⟩

example : Nontrivial (Aut (ActionCategory.objEquiv (Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℚ)).TwistedConj ⟨1⟩)) :=
  haveI : Nontrivial (Matrix.GeneralLinearGroup (Fin 2) ℚ) :=
    ⟨⟨1, upperShear, by
      intro h
      have h01 := congrArg
        (fun m : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ (m : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
      norm_num [upperShear] at h01⟩⟩
  (ActionCategory.autMulEquivOfMemFixedPoints (Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (TwistedConj.one_mem_fixedPoints_id _)).symm.injective.nontrivial

-- Laurent evaluation sends the class of `laurentEval u` to the class of `u`.
example {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (σ : A →ₐ[R] A) (u : Aˣ) :
    TauCeti.MultiplicativeGroup.twistedConjClassesEquiv (R := R) σ
        (.mk _ (WithConv.toConv (TauCeti.laurentEval (R := R) u))) =
      .mk _ u :=
  TauCeti.MultiplicativeGroup.twistedConjClassesEquiv_mk_toConv_laurentEval σ u

-- Over `K(p, k)`: `p^m` has slope `m`, `1` has slope `0`, and `[1] ≠ [p]`.
example (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (m : ℤ) :
    TauCeti.wittGmValuation p k (TwistedConjClasses.mk _ (TauCeti.wittPrimeUnit p k ^ m)) = m ∧
      TauCeti.wittGmValuation p k (TwistedConjClasses.mk
        (Units.map (WittVector.FractionRing.frobenius p k : K(p, k) →* K(p, k))) 1) = 0 ∧
      TwistedConjClasses.mk
        (Units.map (WittVector.FractionRing.frobenius p k : K(p, k) →* K(p, k))) 1 ≠
        TwistedConjClasses.mk _ (TauCeti.wittPrimeUnit p k) :=
  ⟨TauCeti.wittGmValuation_wittPrimeUnit_zpow p k m,
    TauCeti.wittGmValuation_one p k,
    TauCeti.mk_one_ne_mk_wittPrimeUnit p k⟩

-- Over `Breve E`: a uniformizer represents a class in `KottwitzSet E E[T;T⁻¹]` of slope `1`,
-- distinct from `1`.
example (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {π : Eˣ} (hπ : IsUniformizer E π) :
    TauCeti.MaxUnramifiedCompletion.kottwitzGmValuation E
        (TwistedConjClasses.mk _ (WithConv.toConv (TauCeti.laurentEval (R := E)
          (Units.map (algebraMap E (TauCeti.MaxUnramifiedCompletion.Breve E) :
            E →* TauCeti.MaxUnramifiedCompletion.Breve E) π)))) = 1 ∧
      (TwistedConjClasses.mk _ (WithConv.toConv (TauCeti.laurentEval (R := E)
          (Units.map (algebraMap E (TauCeti.MaxUnramifiedCompletion.Breve E) :
            E →* TauCeti.MaxUnramifiedCompletion.Breve E) π))) :
          TauCeti.MaxUnramifiedCompletion.KottwitzSet E E[T;T⁻¹]) ≠
        TwistedConjClasses.mk _ 1 :=
  ⟨TauCeti.MaxUnramifiedCompletion.kottwitzGmValuation_mk_laurentEval_uniformizer E hπ,
    TauCeti.MaxUnramifiedCompletion.mk_laurentEval_uniformizer_ne_one E hπ⟩

end TauCeti.KottwitzSetChecks
