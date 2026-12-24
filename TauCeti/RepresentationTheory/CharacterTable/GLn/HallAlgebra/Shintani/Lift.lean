/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.GroupAction.Effective
import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.ShintaniDescent

/-!
# Shintani descent and lifts of Hall-algebra functions along finite-field extensions

For an extension of finite fields `k ⊆ k'`, let `E_n = GL_n(k') ⋊ Gal(k'/k)` be the semidirect
product where `Gal(k'/k)` acts entrywise on `GL_n(k')` (`TauCeti.HallAlgebra.GalSemidirect`).
Given an intermediate field `k₀` and `X ∈ HallAlgebra k₀`, a function `Φ : E_n → ℂ` *descends* to
`X` (`TauCeti.HallAlgebra.DescendsTo`) if `Φ(s) = X(s^{ord σ})` for every `σ ∈ Gal(k'/k)` with
fixed field `k₀` and every `s ∈ E_n` over `σ` with `s^{ord σ} ∈ GL_n(k₀)`. For a commutative
semiring `Z` with a homomorphism to `ℂ`, `F ∈ HallAlgebra k` *lifts* to `F' ∈ HallAlgebra k'` over
`Z` (`TauCeti.HallAlgebra.LiftsTo`) if in every rank `m` some `Z`-linear combination of characters
of `E_m` descends simultaneously to `F` over `k` and to `F'` over `k'`.

## Main definitions

* `TauCeti.HallAlgebra.GalSemidirect`: the semidirect product `GL_n(k') ⋊ Gal(k'/k)`.
* `TauCeti.HallAlgebra.GalSemidirect.reindex`: reindexing
  `GalSemidirect k k' n →* GalSemidirect k k' m` along an equivalence `e : n ≃ m`.
* `TauCeti.HallAlgebra.DescendsTo`: Shintani descent of a function on `GalSemidirect k k' n` to
  an element of `HallAlgebra k₀`.
* `TauCeti.HallAlgebra.HasCommonLift`, `TauCeti.HallAlgebra.LiftsTo`: existence of a `Z`-linear
  combination of characters of `GalSemidirect k k' n` descending to both `F` and `F'`.

## Main results

* `TauCeti.HallAlgebra.descendsTo_iff_forall`, `TauCeti.HallAlgebra.hasCommonLift_iff`,
  `TauCeti.HallAlgebra.liftsTo_iff_forall`: characterizing equivalences for `DescendsTo`,
  `HasCommonLift`, and `LiftsTo`.
* `TauCeti.HallAlgebra.descendsTo_self_iff`, `TauCeti.HallAlgebra.DescendsTo.congr_toClassFunction`,
  `TauCeti.HallAlgebra.DescendsTo.comp_reindex`,
  `TauCeti.HallAlgebra.indClassFun_galSemidirect_eq_of_pow_orderOf`,
  `TauCeti.HallAlgebra.DescendsTo.indClassFun_parabolic`: descent to `HallAlgebra k'` is
  restriction to `GL_n(k')`, and descent respects equality of rank restrictions, reindexing, and
  induction from subgroups `B ⋊ Gal(k'/k)` closed under polynomial adjoin (including parabolic
  induction).
* `TauCeti.HallAlgebra.LiftsTo.hasCommonLift`, `TauCeti.HallAlgebra.LiftsTo.exists_of_descendsTo`,
  `TauCeti.HallAlgebra.LiftsTo.exists_iff_forall_descendsTo`,
  `TauCeti.HallAlgebra.LiftsTo.zero`, `TauCeti.HallAlgebra.LiftsTo.rankPart_of_hasCommonLift`,
  `TauCeti.HallAlgebra.LiftsTo.constOne`, `TauCeti.HallAlgebra.LiftsTo.one`,
  `TauCeti.HallAlgebra.LiftsTo.add`, `TauCeti.HallAlgebra.LiftsTo.sub`,
  `TauCeti.HallAlgebra.LiftsTo.mul`, `TauCeti.HallAlgebra.LiftsTo.pow`,
  `TauCeti.HallAlgebra.LiftsTo.pointwiseMul`, `TauCeti.HallAlgebra.LiftsTo.moebius`,
  `TauCeti.HallAlgebra.LiftsTo.pointwiseMul_moebius`,
  `TauCeti.HallAlgebra.LiftsTo.neg_one_pow_smul_rankPart_pointwiseMul_moebius_mul_constOne`,
  `TauCeti.HallAlgebra.LiftsTo.domainSubring`,
  `TauCeti.HallAlgebra.LiftsTo.mem_domainSubring`,
  `TauCeti.HallAlgebra.LiftsTo.exists_neg_of_pointwiseMul_moebius`,
  `TauCeti.HallAlgebra.LiftsTo.exists_of_pointwiseMul_moebius`:
  closure properties of Shintani lifts under differences, induction products, pointwise products,
  the Möbius inverse `μ = 𝟙⁻¹`, and rank-induction descent.
* `TauCeti.HallAlgebra.LiftsTo.toClassFunction_mem_span_character`: a lift along the trivial
  extension `k' = k` restricts to a `Z`-linear combination of characters of `GL_n(k)`.
* `TauCeti.HallAlgebra.LiftsTo.zero_card_aut_smul_constOne`,
  `TauCeti.HallAlgebra.LiftsTo.add_card_aut_smul_constOne`: for a nontrivial extension `k ⊊ k'`,
  `LiftsTo Z 0 (|Gal(k'/k)| • constOne)` holds, so `LiftsTo Z A A'` implies
  `LiftsTo Z A (A' + |Gal(k'/k)| • constOne)`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. A. Springer, *Caractères de groupes de Chevalley finis*, Sém. Bourbaki 441 (1973/74), 1.1–1.7.
* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `src/Lib/LocalGL/Shintani/CosetDescent.lean` (`New.DescendsTo`,
  `New.HasCommonLift`, `New.Lift`, `New.Lift.exists_lift_of_descendsTo`, `New.Lift.lift_constOne`,
  `New.Lift.one`, `New.Lift.sub`, `New.Lift.mul`, `New.Lift.mulMoebius`,
  `New.Lift.rankPart_mulMoebius_mul_constOne`, `New.Lift.evalGL_mem_virtualChars`,
  `New.exists_lift_greenCuspidal_add_eq_zero`) of https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix SemidirectProduct TauCeti
open scoped BigOperators

namespace TauCeti.HallAlgebra

/-! ### Definitions -/

/-- The semidirect product `GL_n(k') ⋊ Gal(k'/k)`, where `Gal(k'/k)` acts entrywise on `GL_n(k')`.
-/
abbrev GalSemidirect (k k' n : Type*) [Field k] [Field k'] [Algebra k k'] [Fintype n]
    [DecidableEq n] : Type _ :=
  GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')

/-- Reindexing the matrix rows and columns of `GalSemidirect k k' n` along `e : n ≃ m`. -/
def GalSemidirect.reindex {k k' n m : Type*} [Field k] [Field k'] [Algebra k k']
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m) :
    GalSemidirect k k' n →* GalSemidirect k k' m :=
  SemidirectProduct.map (e.reindexGL k').toMonoidHom (.id _) fun _ ↦ by
    ext g i j
    simp [Equiv.coe_reindexGL]

/-- The matrix component of `GalSemidirect.reindex e s`. -/
@[simp]
theorem GalSemidirect.reindex_apply_left {k k' n m : Type*} [Field k] [Field k'] [Algebra k k']
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m)
    (s : GalSemidirect k k' n) :
    (GalSemidirect.reindex e s).left = e.reindexGL k' s.left := by
  rfl

/-- The Galois component of `GalSemidirect.reindex e s`. -/
@[simp]
theorem GalSemidirect.reindex_apply_right {k k' n m : Type*} [Field k] [Field k'] [Algebra k k']
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (e : n ≃ m)
    (s : GalSemidirect k k' n) :
    (GalSemidirect.reindex e s).right = s.right := by
  rfl

/-- A function `Φ` on `GL_n(k') ⋊ Gal(k'/k)` *descends* to `X ∈ HallAlgebra k₀` if for every
`σ ∈ Gal(k'/k)` whose fixed field is `k₀` and every `s` over `σ` with `s^{ord σ} = γ ∈ GL_n(k₀)`,
`Φ s = X(γ)`. -/
def DescendsTo {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
    [Fintype n] [DecidableEq n] (Φ : GalSemidirect k k' n → ℂ) (X : HallAlgebra k₀) : Prop :=
  ∀ (σ : k' ≃ₐ[k] k'), Set.range (algebraMap k₀ k') = Function.fixedPoints σ →
    ∀ (s : GalSemidirect k k' n) (γ : GL n k₀),
      s.right = σ → s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) →
      Φ s = (X.toClassFunction n).val γ

/-- Unfolding lemma for `DescendsTo`. -/
theorem descendsTo_iff_forall {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
    [Algebra k₀ k'] [Fintype n] [DecidableEq n] {Φ : GalSemidirect k k' n → ℂ}
    {X : HallAlgebra k₀} :
    DescendsTo Φ X ↔
      ∀ (σ : k' ≃ₐ[k] k'), Set.range (algebraMap k₀ k') = Function.fixedPoints σ →
        ∀ (s : GalSemidirect k k' n) (γ : GL n k₀),
          s.right = σ → s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) →
          Φ s = (X.toClassFunction n).val γ :=
  Iff.rfl

/-- Some `Z`-linear combination of characters of `GL_n(k') ⋊ Gal(k'/k)` descends simultaneously to
`F ∈ HallAlgebra k` and to `F' ∈ HallAlgebra k'`. -/
def HasCommonLift (Z : Type*) {k k' : Type*} [CommSemiring Z] [Algebra Z ℂ]
    [Field k] [Field k'] [Algebra k k'] (F : HallAlgebra k) (F' : HallAlgebra k')
    (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∃ Φ ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)),
    DescendsTo Φ F ∧ DescendsTo Φ F'

/-- Unfolding lemma for `HasCommonLift`. -/
theorem hasCommonLift_iff {Z k k' n : Type*} [CommSemiring Z] [Algebra Z ℂ]
    [Field k] [Field k'] [Algebra k k'] [Fintype n] [DecidableEq n]
    {F : HallAlgebra k} {F' : HallAlgebra k'} :
    HasCommonLift Z F F' n ↔
      ∃ Φ ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)),
        DescendsTo Φ F ∧ DescendsTo Φ F' :=
  Iff.rfl

/-- `F ∈ HallAlgebra k` *lifts* to `F' ∈ HallAlgebra k'` over `Z` if `HasCommonLift Z F F' (Fin m)`
holds for every rank `m : ℕ`. -/
def LiftsTo (Z : Type*) {k k' : Type*} [CommSemiring Z] [Algebra Z ℂ]
    [Field k] [Field k'] [Algebra k k'] (F : HallAlgebra k) (F' : HallAlgebra k') : Prop :=
  ∀ m : ℕ, HasCommonLift Z F F' (Fin m)

/-- Unfolding lemma for `LiftsTo`. -/
theorem liftsTo_iff_forall {Z k k' : Type*} [CommSemiring Z] [Algebra Z ℂ]
    [Field k] [Field k'] [Algebra k k'] {F : HallAlgebra k} {F' : HallAlgebra k'} :
    LiftsTo Z F F' ↔ ∀ m : ℕ, HasCommonLift Z F F' (Fin m) :=
  Iff.rfl

/-! ### Basic properties of descent and lifts -/

section Basic

variable {k k' k₀ Z R n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  [Fintype n] [DecidableEq n] {F G : HallAlgebra k} {F' G' : HallAlgebra k'}

/-- Descent to `HallAlgebra k'` is equivalent to agreement on `GL_n(k')`. -/
@[simp]
theorem descendsTo_self_iff {Φ : GalSemidirect k k' n → ℂ} :
    DescendsTo Φ F' ↔ (fun g : GL n k' ↦ Φ (inl g)) = (F'.toClassFunction n).val := by
  have hfix (σ : k' ≃ₐ[k] k') : Set.range (algebraMap k' k') = Function.fixedPoints σ ↔ σ = 1 :=
    ⟨fun h ↦ AlgEquiv.ext fun x ↦ h.le ⟨x, rfl⟩,
      fun h ↦ by subst h; ext x; simp [Function.IsFixedPt]⟩
  simp only [descendsTo_iff_forall, hfix, forall_eq]
  refine ⟨fun h ↦ funext fun g ↦ h (inl g) g (by simp) (by simp), fun h s γ _ hγ ↦ ?_⟩
  have hs : s = inl (γ.map (algebraMap k' k')) := by simpa using hγ
  simpa [hs] using congrFun h γ

/-- Descent depends only on the restricted class function on `GL n k₀`. -/
theorem DescendsTo.congr_toClassFunction {Φ : GalSemidirect k k' n → ℂ} {X Y : HallAlgebra k₀}
    (hΦ : DescendsTo Φ X) (hXY : X.toClassFunction n = Y.toClassFunction n) :
    DescendsTo Φ Y :=
  descendsTo_iff_forall.mpr fun σ hσ s γ hs hγ ↦
    (descendsTo_iff_forall.mp hΦ σ hσ s γ hs hγ).trans
      (congrFun (congrArg Subtype.val hXY) γ)

/-- If in every rank `m` some `Z`-linear combination of characters of `GL_m(k') ⋊ Gal(k'/k)`
descends to `F : HallAlgebra k`, then `F` lifts over `Z` to some `F' : HallAlgebra k'`. -/
theorem LiftsTo.exists_of_descendsTo
    (h : ∀ m : ℕ, ∃ Φ ∈ Submodule.span Z
        (Set.range (FDRep.character (G := GalSemidirect k k' (Fin m)))),
      DescendsTo (k := k) (k' := k') Φ F) :
    ∃ F' : HallAlgebra k', LiftsTo Z F F' := by
  choose Φ hΦ hdesc using h
  let f : ∀ m : ℕ, ClassFunction ℂ (GL (Fin m) k') := fun m ↦
    ⟨Φ m ∘ SemidirectProduct.inl, ClassFunction.mem_iff.mpr fun y c ↦
      apply_conj_of_mem_span_character
        (comp_mem_span_character SemidirectProduct.inl (hΦ m)) y c⟩
  refine ⟨ofClassFunction f, liftsTo_iff_forall.mpr fun m ↦ ?_⟩
  refine hasCommonLift_iff.mpr ⟨Φ m, hΦ m, hdesc m, descendsTo_self_iff.mpr ?_⟩
  rw [toClassFunction_ofClassFunction]
  rfl

/-- `F : HallAlgebra k` admits a `Z`-lift to `HallAlgebra k'` if and only if in every rank `m`
some `Z`-linear combination of characters of `GL_m(k') ⋊ Gal(k'/k)` descends to `F`. -/
theorem LiftsTo.exists_iff_forall_descendsTo :
    (∃ F' : HallAlgebra k', LiftsTo Z F F') ↔
      ∀ m : ℕ, ∃ Φ ∈ Submodule.span Z
          (Set.range (FDRep.character (G := GalSemidirect k k' (Fin m)))),
        DescendsTo (k := k) (k' := k') Φ F :=
  ⟨fun ⟨_, h⟩ m ↦
    let ⟨Φ, hΦ, hdesc, _⟩ := hasCommonLift_iff.mp (liftsTo_iff_forall.mp h m)
    ⟨Φ, hΦ, hdesc⟩,
    LiftsTo.exists_of_descendsTo⟩

/-- Reindexing rows and columns along `e : n ≃ m` preserves `DescendsTo`. -/
theorem DescendsTo.comp_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    {Φ : GalSemidirect k k' m → ℂ} {X : HallAlgebra k₀} (hΦ : DescendsTo Φ X) :
    DescendsTo (Φ ∘ GalSemidirect.reindex e) X := by
  intro σ hσ s γ hs hγ
  have hpow : GalSemidirect.reindex e s ^ orderOf σ =
      inl ((e.reindexGL k₀ γ).map (algebraMap k₀ k')) := by
    rw [← map_pow, hγ]
    refine SemidirectProduct.ext ?_ (by simp)
    ext i j
    simp [Equiv.coe_reindexGL]
  exact (hΦ σ hσ (GalSemidirect.reindex e s) (e.reindexGL k₀ γ) hs hpow).trans
    (toClassFunction_reindexGL X e γ).symm

/-- A `LiftsTo` relation yields a common lift on every finite index type `n`. -/
theorem LiftsTo.hasCommonLift (h : LiftsTo Z F F') (n : Type*) [Fintype n] [DecidableEq n] :
    HasCommonLift Z F F' n := by
  obtain ⟨Φ, hΦ, hF, hF'⟩ := h (Fintype.card n)
  exact ⟨Φ ∘ GalSemidirect.reindex (Fintype.equivFin n),
    comp_mem_span_character (GalSemidirect.reindex (Fintype.equivFin n)) hΦ,
    hF.comp_reindex (Fintype.equivFin n), hF'.comp_reindex (Fintype.equivFin n)⟩

/-- If `F` lifts to `G` along the trivial extension `k' = k`, then `F.toClassFunction n` is a
`Z`-linear combination of characters of `GL_n(k)`. -/
theorem LiftsTo.toClassFunction_mem_span_character (h : LiftsTo Z F G) :
    (F.toClassFunction n).val ∈
      Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GL n k) → _)) := by
  obtain ⟨Φ, hΦ, hF, -⟩ := h.hasCommonLift n
  rw [← descendsTo_self_iff.mp hF]
  exact comp_mem_span_character inl hΦ

/-- The zero Hall-algebra element lifts to itself. -/
theorem LiftsTo.zero : LiftsTo Z (0 : HallAlgebra k) (0 : HallAlgebra k') :=
  fun _ ↦ ⟨0, zero_mem _, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- A common lift in rank `m` gives a lift of the rank-`m` parts in all ranks. -/
theorem LiftsTo.rankPart_of_hasCommonLift {m : ℕ} (h : HasCommonLift Z F F' (Fin m)) :
    LiftsTo Z (rankPart m F) (rankPart m F') := by
  intro r
  obtain rfl | hr := eq_or_ne r m
  · obtain ⟨Φ, hΦ, hF, hF'⟩ := h
    exact ⟨Φ, hΦ,
      fun σ hσ s γ hs hγ ↦ by simpa [toClassFunction_rankPart] using hF σ hσ s γ hs hγ,
      fun σ hσ s γ hs hγ ↦ by simpa [toClassFunction_rankPart] using hF' σ hσ s γ hs hγ⟩
  · refine ⟨0, zero_mem _, ?_, ?_⟩ <;>
      intro σ _ s γ _ _ <;>
      simp [toClassFunction_rankPart_of_ne _ (Fin r) (by simpa using hr.symm)]

/-- The constant function `constOne` lifts to itself through the trivial character. -/
theorem LiftsTo.constOne :
    LiftsTo Z (HallAlgebra.constOne : HallAlgebra k) (HallAlgebra.constOne : HallAlgebra k') :=
  fun _ ↦ ⟨1, one_mem_span_character,
    fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- The unit `1` of the induction product lifts to itself. -/
@[simp]
theorem LiftsTo.one : LiftsTo Z (1 : HallAlgebra k) (1 : HallAlgebra k') := by
  rw [one_eq_rankPart, one_eq_rankPart]
  exact LiftsTo.rankPart_of_hasCommonLift (LiftsTo.constOne 0)

/-- Lifts over a commutative semiring are closed under addition. -/
theorem LiftsTo.add (hF : LiftsTo Z F F') (hG : LiftsTo Z G G') : LiftsTo Z (F + G) (F' + G') := by
  intro m
  obtain ⟨Φ, hΦ, hΦF, hΦF'⟩ := hF m
  obtain ⟨Ψ, hΨ, hΨG, hΨG'⟩ := hG m
  refine ⟨Φ + Ψ, add_mem hΦ hΨ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simp [hΦF σ hσ s γ hs hγ, hΨG σ hσ s γ hs hγ]
  · intro σ hσ s γ hs hγ
    simp [hΦF' σ hσ s γ hs hγ, hΨG' σ hσ s γ hs hγ]

/-- Lifts over a commutative ring are closed under differences. -/
theorem LiftsTo.sub (hF : LiftsTo R F F') (hG : LiftsTo R G G') : LiftsTo R (F - G) (F' - G') := by
  intro m
  obtain ⟨Φ, hΦ, hΦF, hΦF'⟩ := hF m
  obtain ⟨Ψ, hΨ, hΨG, hΨG'⟩ := hG m
  refine ⟨Φ - Ψ, sub_mem hΦ hΨ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simp [hΦF σ hσ s γ hs hγ, hΨG σ hσ s γ hs hγ]
  · intro σ hσ s γ hs hγ
    simp [hΦF' σ hσ s γ hs hγ, hΨG' σ hσ s γ hs hγ]

/-- Lifts are closed under pointwise multiplication. -/
theorem LiftsTo.pointwiseMul (hF : LiftsTo Z F F') (hG : LiftsTo Z G G') :
    LiftsTo Z (fun c ↦ F c * G c : HallAlgebra k) (fun c ↦ F' c * G' c : HallAlgebra k') := by
  intro m
  obtain ⟨Φ, hΦ, hΦF, hΦF'⟩ := hF m
  obtain ⟨Ψ, hΨ, hΨG, hΨG'⟩ := hG m
  refine ⟨Φ * Ψ, mul_mem_span_character hΦ hΨ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simp [toClassFunction_apply, hΦF σ hσ s γ hs hγ, hΨG σ hσ s γ hs hγ]
  · intro σ hσ s γ hs hγ
    simp [toClassFunction_apply, hΦF' σ hσ s γ hs hγ, hΨG' σ hσ s γ hs hγ]

/-- Parabolic induction of a product of `Z`-character combinations on diagonal blocks stays in the
`Z`-span of characters of `GalSemidirect k k' n`. -/
theorem indClassFun_parabolic_mem_span_character {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : n → ι) [(semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k') b).FiniteIndex]
    {Φ : ∀ a : ι, GalSemidirect k k' {i // b i = a} → ℂ}
    (hΦ : ∀ a, Φ a ∈ Submodule.span Z
      (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' {i // b i = a}) → _))) :
    (semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k') b).indClassFun
        (fun s ↦ ∏ a : ι, Φ a (semidirectDiagBlock b a s)) ∈
      Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)) := by
  have heq : (fun s : semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k') b ↦
      ∏ a : ι, Φ a (semidirectDiagBlock b a s)) = ∏ a : ι, Φ a ∘ semidirectDiagBlock b a :=
    funext fun s ↦ by simp
  rw [heq]
  exact Subgroup.indClassFun_mem_span_character _
    (prod_mem_span_character Finset.univ fun a _ ↦ comp_mem_span_character _ (hΦ a))

/-! ### Multiplicativity under the Hall-algebra induction product -/

variable [Finite k']

/-- **Shintani descent for induced class functions on `GalSemidirect k k' n`.** Given
`B ≤ GL n k'` closed under `Algebra.adjoin k' {g}`, `P ≤ GalSemidirect k k' n` with
`s ∈ P ↔ s.left ∈ B`, `B₀ ≤ GL n k₀` with `g.map (algebraMap k₀ k') ∈ B ↔ g ∈ B₀`,
conjugation-invariant `Ψ : P → ℂ` and `X : B₀ → ℂ` matching on the `σ`-coset for an automorphism
`σ : k' ≃ₐ[k] k'` with fixed field `k₀` (`Set.range (algebraMap k₀ k') = Function.fixedPoints σ`),
we have `P.indClassFun Ψ s = B₀.indClassFun X γ` whenever `s` lies over `σ` with
`s ^ orderOf σ = inl (γ.map (algebraMap k₀ k'))`. -/
theorem indClassFun_galSemidirect_eq_of_pow_orderOf [Finite k₀]
    {B : Subgroup (GL n k')} {P : Subgroup (GalSemidirect k k' n)} [P.FiniteIndex]
    (hP : ∀ s, s ∈ P ↔ s.left ∈ B)
    (hB_adj : ∀ g h : GL n k', g ∈ B →
      (h : Matrix n n k') ∈ Algebra.adjoin k' {(g : Matrix n n k')} → h ∈ B)
    {B₀ : Subgroup (GL n k₀)}
    (hB₀ : ∀ g : GL n k₀, g.map (algebraMap k₀ k') ∈ B ↔ g ∈ B₀)
    {Ψ : P → ℂ} (hΨ : ∀ y c : P, Ψ (c * y * c⁻¹) = Ψ y)
    {X : B₀ → ℂ} (hX : ∀ y c : B₀, X (c * y * c⁻¹) = X y)
    {σ : k' ≃ₐ[k] k'} (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ)
    (hmatch : ∀ (g : P) (δ : B₀), g.val.right = σ →
      g.val ^ orderOf σ = inl (δ.val.map (algebraMap k₀ k')) → Ψ g = X δ)
    {s : GalSemidirect k k' n} {γ : GL n k₀}
    (hs : s.right = σ) (hγ : s ^ orderOf σ = inl (γ.map (algebraMap k₀ k'))) :
    P.indClassFun Ψ s = B₀.indClassFun X γ := by
  classical
  have : Finite (k' ≃ₐ[k] k') := Finite.of_injective _ DFunLike.coe_injective
  obtain ⟨ρ, hρ, hρ_adj⟩ :=
    exists_isTwistedRoot_glMapMulAut (n := n) σ (MulAction.orderOf_toPerm _ k' σ)
  have hσ' : Set.range (algebraMap k₀ k') = Function.fixedPoints (σ • ·) := by
    simpa only [AlgEquiv.smul_def] using hσ
  let e : GL n k₀ ≃* fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom :=
    fixedSubgroupGlMapMulAutEquiv (n := n) (G := k' ≃ₐ[k] k') hσ'
  have he (g : GL n k₀) : (e g : GL n k') = g.map (algebraMap k₀ k') :=
    coe_fixedSubgroupGlMapMulAutEquiv_apply (n := n) hσ' g
  have hmem_iff (g : GL n k₀) : e g ∈ B.subgroupOf _ ↔ g ∈ B₀ := by
    rw [Subgroup.mem_subgroupOf, he]; exact hB₀ g
  let φ : B.subgroupOf (fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom) →* B₀ :=
    { toFun x := ⟨e.symm x.val, (hmem_iff _).mp (by rw [e.apply_symm_apply]; exact x.property)⟩
      map_one' := Subtype.ext (map_one e.symm)
      map_mul' x y := Subtype.ext (map_mul e.symm x.val y.val) }
  have hdesc := hρ.descendsOnCoset_indClassFun (Ψ := Ψ)
    (fun δ hδ ↦ hB_adj δ.val (ρ δ) hδ (hρ_adj δ)) hP hΨ (X := fun δ ↦ X (φ δ))
    (fun g δ hgr hgp ↦ hmatch g (φ δ) hgr (by
      rw [← he (φ δ : GL n k₀)]
      exact hgp.trans (congrArg inl (congrArg Subtype.val (e.apply_symm_apply δ.val)).symm)))
  have hX_conj (y c) : X (φ (c * y * c⁻¹)) = X (φ y) := by
    rw [map_mul, map_mul, map_inv]; exact hX (φ y) (φ c)
  have h1 := (MonoidHom.descendsOnCoset_iff_forall.mp hdesc) s (e γ) hs (by rw [he]; exact hγ)
  rw [h1, Subgroup.indClassFun_mulEquiv B₀ e hmem_iff hX_conj γ]
  congr 1; funext p; exact congrArg X (Subtype.ext (e.symm_apply_apply p.val))

/-- If conjugation-invariant functions `Ψ a` on the diagonal blocks
`GalSemidirect k k' {i // b i = a}` descend to `Y a ∈ HallAlgebra k₀`, then the parabolic induction
of `s ↦ ∏ a, Ψ a (semidirectDiagBlock b a s)` descends to
`∏ a, rankPart (Fintype.card {i // b i = a}) (Y a)`. -/
theorem DescendsTo.indClassFun_parabolic [Finite k₀] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : n → ι) [(semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k') b).FiniteIndex]
    {Ψ : ∀ a : ι, GalSemidirect k k' {i // b i = a} → ℂ}
    (hΨ : ∀ a y c, Ψ a (c * y * c⁻¹) = Ψ a y)
    {Y : ι → HallAlgebra k₀} (hY : ∀ a, DescendsTo (Ψ a) (Y a)) :
    DescendsTo ((semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k') b).indClassFun
        (fun s ↦ ∏ a : ι, Ψ a (semidirectDiagBlock b a s)))
      (∏ a : ι, rankPart (Fintype.card {i // b i = a}) (Y a)) := by
  classical
  intro σ hσ s γ hs hγ
  have hΦ_conj (y c : semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k') b) :
      (∏ a : ι, Ψ a (semidirectDiagBlock b a (c * y * c⁻¹))) =
        ∏ a : ι, Ψ a (semidirectDiagBlock b a y) :=
    Finset.prod_congr rfl fun a _ ↦ by rw [map_mul, map_mul, map_inv]; exact hΨ a _ _
  have hX_conj (y c : blockTriangularGroup k₀ b) :
      (∏ a : ι, ((Y a).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a (c * y * c⁻¹))) =
        ∏ a : ι, ((Y a).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a y) :=
    Finset.prod_congr rfl fun a _ ↦ by
      simp only [map_mul, map_inv]; exact ClassFunction.apply_conj ((Y a).toClassFunction _) _ _
  rw [indClassFun_galSemidirect_eq_of_pow_orderOf (mem_semidirectBlockTriangularGroup_iff b)
    (fun g h hg hh ↦ mem_blockTriangularGroup_iff.mpr (Matrix.mem_blockTriangularSubalgebra.mp
      ((Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (Matrix.mem_blockTriangularSubalgebra.mpr (mem_blockTriangularGroup_iff.mp hg)))) hh)))
    (fun g ↦ by simp [mem_blockTriangularGroup_iff, Matrix.BlockTriangular]) hΦ_conj hX_conj hσ
    (fun g δ hgr hgp ↦ Finset.prod_congr rfl fun a _ ↦
      hY a σ hσ (semidirectDiagBlock b a g) (BlockTriangularGroup.diagBlock b a δ)
        (by simpa using hgr) (semidirectDiagBlock_pow_eq_inl (algebraMap k₀ k') b a hgp)) hs hγ,
    toClassFunction_prod_rankPart_eq_indClassFun b Y (fun _ ↦ Finset.mem_univ _)]

/-- Lifts are multiplicative under the Hall-algebra induction product. -/
theorem LiftsTo.mul (hF : LiftsTo Z F F') (hG : LiftsTo Z G G') :
    LiftsTo Z (F * G) (F' * G') := by
  classical
  have : Finite k := Finite.of_injective _ (algebraMap k k').injective
  have : Module.Finite k k' := Module.Finite.of_finite
  intro m
  have hpair (r : ℕ) (a : Fin 2) :
      HasCommonLift Z (![F, G] a) (![F', G'] a) {i // twoBlockPartition m r i = a} := by
    fin_cases a
    · exact hF.hasCommonLift _
    · exact hG.hasCommonLift _
  choose Φ hΦ hΦk hΦk' using hpair
  refine ⟨∑ r ∈ Finset.range (m + 1),
      (semidirectBlockTriangularGroup (R := k') (G := k' ≃ₐ[k] k')
        (twoBlockPartition m r)).indClassFun
        (fun s ↦ ∏ a : Fin 2, Φ r a (semidirectDiagBlock (twoBlockPartition m r) a s)),
    sum_mem fun r _ ↦ indClassFun_parabolic_mem_span_character (twoBlockPartition m r) (hΦ r),
    ?_, ?_⟩
  all_goals
    intro σ hσ s γ hs hγ
    rw [Finset.sum_apply, ← toClassFunction_rankPart _ (Fin m), Fintype.card_fin, rankPart_mul,
      toClassFunction_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hd := DescendsTo.indClassFun_parabolic (twoBlockPartition m r)
      (fun a ↦ apply_conj_of_mem_span_character (hΦ r a))
      (by first | exact hΦk r | exact hΦk' r) σ hσ s γ hs hγ
    simpa [Fin.prod_univ_two, Fintype.card_subtype, card_twoBlockPartition_zero,
      card_twoBlockPartition_one, Nat.min_eq_right hrm] using hd

variable [Finite k]

/-- Lifts over a commutative semiring are closed under natural powers. -/
theorem LiftsTo.pow (hF : LiftsTo Z F F') (d : ℕ) : LiftsTo Z (F ^ d) (F' ^ d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ]; exact ih.mul hF

/-- The Möbius inverse `moebius = constOne⁻¹` lifts to itself over any commutative ring `R`. -/
theorem LiftsTo.moebius :
    LiftsTo R (HallAlgebra.moebius : HallAlgebra k) (HallAlgebra.moebius : HallAlgebra k') := by
  intro m
  have hS : LiftsTo R (∑ i ∈ Finset.range (m + 1), (1 - HallAlgebra.constOne : HallAlgebra k) ^ i)
      (∑ i ∈ Finset.range (m + 1), (1 - HallAlgebra.constOne : HallAlgebra k') ^ i) := by
    induction m + 1 with
    | zero => simpa using LiftsTo.zero
    | succ d ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add ((LiftsTo.one.sub LiftsTo.constOne).pow d)
  obtain ⟨Φ, hΦ, hΦk, hΦk'⟩ := hS m
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simpa [toClassFunction_apply, moebius_eq_moebiusSeries, moebiusSeries_apply] using
      hΦk σ hσ s γ hs hγ
  · intro σ hσ s γ hs hγ
    simpa [toClassFunction_apply, moebius_eq_moebiusSeries, moebiusSeries_apply] using
      hΦk' σ hσ s γ hs hγ

/-- If `F` lifts to `F'` over a commutative ring `R`, then `F · μ` lifts to `F' · μ`. -/
theorem LiftsTo.pointwiseMul_moebius (hF : LiftsTo R F F') :
    LiftsTo R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k)
      (fun c ↦ F' c * HallAlgebra.moebius c : HallAlgebra k') :=
  hF.pointwiseMul LiftsTo.moebius

/-- If `F` lifts to `F'` over a commutative ring `R`, then `(-1)^m • rankPart m ((F · μ) * 𝟙)`
lifts to `(-1)^m • rankPart m ((F' · μ) * 𝟙)`. -/
theorem LiftsTo.neg_one_pow_smul_rankPart_pointwiseMul_moebius_mul_constOne (m : ℕ)
    (hF : LiftsTo R F F') :
    LiftsTo R ((-1 : ℂ) ^ m • rankPart m
        (HMul.hMul (α := HallAlgebra k) (fun c ↦ F c * HallAlgebra.moebius c)
          HallAlgebra.constOne))
      ((-1 : ℂ) ^ m • rankPart m
        (HMul.hMul (α := HallAlgebra k') (fun c ↦ F' c * HallAlgebra.moebius c)
          HallAlgebra.constOne)) := by
  have hpart := LiftsTo.rankPart_of_hasCommonLift (hF.pointwiseMul_moebius.mul LiftsTo.constOne m)
  obtain hm | hm := m.even_or_odd
  · simpa [hm.neg_one_pow] using hpart
  · simpa [hm.neg_one_pow] using LiftsTo.zero.sub hpart

/-- For a nontrivial extension of finite fields `k ⊊ k'`, the zero function on `k` lifts to
`|Gal(k'/k)| • constOne` on `k'`, witnessed by the character induced from the trivial character
of the normal subgroup `GL_m(k')`. -/
theorem LiftsTo.zero_card_aut_smul_constOne {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (hproper : ¬Function.Surjective (algebraMap k k')) :
    LiftsTo Z (0 : HallAlgebra k)
      ((Nat.card (k' ≃ₐ[k] k') : ℂ) • (HallAlgebra.constOne : HallAlgebra k')) := by
  classical
  rw [liftsTo_iff_forall]
  intro m
  let H : Subgroup (GalSemidirect k k' (Fin m)) :=
    (SemidirectProduct.rightHom (N := GL (Fin m) k') (G := k' ≃ₐ[k] k')
      (φ := glMapMulAut (Fin m) k' (k' ≃ₐ[k] k'))).ker
  have : H.Normal := MonoidHom.normal_ker _
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [hasCommonLift_iff]
  refine ⟨H.indClassFun (1 : H → ℂ),
    Subgroup.indClassFun_mem_span_character H one_mem_span_character, ?_, ?_⟩
  · rw [descendsTo_iff_forall]
    intro σ hσ s γ hs _
    have hσ1 : σ ≠ 1 := fun h1 ↦ hproper fun x ↦ hσ.ge (by simp [h1, Function.IsFixedPt])
    have hsH : s ∉ H := fun hs_mem ↦ hσ1 (by simpa [H, hs] using hs_mem)
    simp [Subgroup.indClassFun_apply_of_notMem H (1 : H → ℂ) hsH]
  · rw [descendsTo_self_iff]
    funext g
    have hgH : inl g ∈ H := by simp [H]
    have h1 : (1 : H → ℂ) = fun x : H ↦ (1 : GalSemidirect k k' (Fin m) → ℂ) x := by
      ext _; simp
    rw [h1, H.indClassFun_comp_subtype_apply_of_normal (fun _ _ ↦ rfl) (inl g)]
    simp only [hgH, ↓reduceIte, Pi.one_apply, nsmul_eq_mul, mul_one,
      toClassFunction_apply, HallAlgebra.smul_apply, HallAlgebra.constOne_apply]
    simp only [H, SemidirectProduct.index_ker_rightHom]

/-- For a nontrivial extension of finite fields `k ⊊ k'`, the relation `LiftsTo Z A A'` does not
determine `A'` from `A`: it also implies `LiftsTo Z A (A' + |Gal(k'/k)| • constOne)`. -/
theorem LiftsTo.add_card_aut_smul_constOne {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (hproper : ¬Function.Surjective (algebraMap k k')) {A : HallAlgebra k} {A' : HallAlgebra k'}
    (h : LiftsTo Z A A') :
    LiftsTo Z A (A' + (Nat.card (k' ≃ₐ[k] k') : ℂ) • (HallAlgebra.constOne : HallAlgebra k')) := by
  simpa using h.add (LiftsTo.zero_card_aut_smul_constOne hproper)

/-- The subring of `HallAlgebra k` consisting of elements admitting an `R`-lift to
`HallAlgebra k'`. -/
def LiftsTo.domainSubring (R : Type*) [CommRing R] [Algebra R ℂ] (k k' : Type*)
    [Field k] [Field k'] [Algebra k k'] [Finite k] [Finite k'] : Subring (HallAlgebra k) where
  carrier := {F | ∃ F' : HallAlgebra k', LiftsTo R F F'}
  mul_mem' := fun ⟨_, hF⟩ ⟨_, hG⟩ ↦ ⟨_, hF.mul hG⟩
  one_mem' := ⟨1, LiftsTo.one⟩
  add_mem' := fun ⟨_, hF⟩ ⟨_, hG⟩ ↦ ⟨_, hF.add hG⟩
  zero_mem' := ⟨0, LiftsTo.zero⟩
  neg_mem' := fun ⟨_, hF⟩ ↦ ⟨_, by simpa using LiftsTo.zero.sub hF⟩

/-- Membership in `LiftsTo.domainSubring R k k'` is existence of an `R`-lift in `HallAlgebra k'`.
-/
@[simp]
theorem LiftsTo.mem_domainSubring {F : HallAlgebra k} :
    F ∈ LiftsTo.domainSubring R k k' ↔ ∃ F' : HallAlgebra k', LiftsTo R F F' :=
  Iff.rfl

/-- Given `F, B, E : HallAlgebra k` with `F * constOne = -B`, `E c = B c * moebius c`, and
`F = E * constOne`, an `R`-lift of `F · μ` yields an `R`-lift of `-F`. -/
theorem LiftsTo.exists_neg_of_pointwiseMul_moebius {F B E : HallAlgebra k}
    (hFB : F * HallAlgebra.constOne = -B) (hE : ∀ c, E c = B c * HallAlgebra.moebius c)
    (hF : F = E * HallAlgebra.constOne) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k) I) :
    ∃ C : HallAlgebra k', LiftsTo R (-F) C := by
  refine LiftsTo.exists_of_descendsTo fun m ↦ ?_
  obtain ⟨J, ⟨_, hJ⟩, hJ0⟩ := exists_mem_add_apply_eq_zero_of_dim_lt (LiftsTo.domainSubring R k k')
    ⟨HallAlgebra.constOne, LiftsTo.constOne⟩ (fun _ ⟨_, hG⟩ ↦ ⟨_, hG.pointwiseMul_moebius⟩)
    hFB hE hF ⟨I, hI⟩ (m + 1)
  obtain ⟨Φ, hΦ, hΦ_J, -⟩ := hasCommonLift_iff.mp (liftsTo_iff_forall.mp hJ m)
  have heq : J.toClassFunction (Fin m) = (-F).toClassFunction (Fin m) := by
    rw [toClassFunction_neg, toClassFunction_eq_neg_of_add_apply_eq_zero hJ0,
      toClassFunction_neg, neg_neg]
  exact ⟨Φ, hΦ, hΦ_J.congr_toClassFunction heq⟩

/-- Given `F, B, E : HallAlgebra k` with `F * constOne = -B`, `E c = B c * moebius c`, and
`F = E * constOne`, an `R`-lift of `F · μ` yields an `R`-lift of `B`. -/
theorem LiftsTo.exists_of_pointwiseMul_moebius {F B E : HallAlgebra k}
    (hFB : F * HallAlgebra.constOne = -B) (hE : ∀ c, E c = B c * HallAlgebra.moebius c)
    (hF : F = E * HallAlgebra.constOne) {I : HallAlgebra k'}
    (hI : LiftsTo R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k) I) :
    ∃ B' : HallAlgebra k', LiftsTo R B B' := by
  obtain ⟨C, hC⟩ := hI.exists_neg_of_pointwiseMul_moebius hFB hE hF
  exact ⟨C * HallAlgebra.constOne,
    by simpa only [neg_mul, hFB, neg_neg] using hC.mul LiftsTo.constOne⟩

end Basic

end TauCeti.HallAlgebra
