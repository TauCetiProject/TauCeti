/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.SemidirectProduct.TwistedRoot
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.TwistedRoot
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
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
`Z` (`TauCeti.HallAlgebra.Lift`) if in every rank `m` some `Z`-linear combination of characters of
`E_m` descends simultaneously to `F` over `k` and to `F'` over `k'`.

## Main definitions

* `TauCeti.HallAlgebra.GalSemidirect`: the semidirect product `GL_n(k') ⋊ Gal(k'/k)`.
* `TauCeti.HallAlgebra.DescendsTo`: Shintani descent of a function on `GalSemidirect k k' n` to
  an element of `HallAlgebra k₀`.
* `TauCeti.HallAlgebra.HasCommonLift`, `TauCeti.HallAlgebra.Lift`: existence of a `Z`-linear
  combination of characters of `GalSemidirect k k' n` descending to both `F` and `F'`.
* `TauCeti.HallAlgebra.fixedSubgroupGlMapMulAutEquiv`: identification of `GL n k₀` with the
  fixed subgroup of `glMapMulAut n k' (k' ≃ₐ[k] k') σ` when `k₀` is the fixed field of `σ`.
* `TauCeti.HallAlgebra.parabolicSubgroup`, `TauCeti.HallAlgebra.parabolicDiagBlock`: the
  parabolic subgroup `blockTriangularGroup k' b ⋊ Gal(k'/k)` and its diagonal-block projections.

## Main results

* `TauCeti.HallAlgebra.descendsTo_self_iff`, `TauCeti.HallAlgebra.DescendsTo.comp_reindexGL`,
  `TauCeti.HallAlgebra.DescendsTo.indClassFun_parabolic`: descent to `HallAlgebra k'` is
  restriction to `GL_n(k')`, and descent is preserved by reindexing and parabolic induction.
* `TauCeti.HallAlgebra.Lift.hasCommonLift`, `TauCeti.HallAlgebra.Lift.zero`,
  `TauCeti.HallAlgebra.Lift.rankPart_of_hasCommonLift`, `TauCeti.HallAlgebra.Lift.constOne`,
  `TauCeti.HallAlgebra.Lift.one`, `TauCeti.HallAlgebra.Lift.add`, `TauCeti.HallAlgebra.Lift.sub`,
  `TauCeti.HallAlgebra.Lift.mul`, `TauCeti.HallAlgebra.Lift.pow`,
  `TauCeti.HallAlgebra.Lift.pointwiseMul`, `TauCeti.HallAlgebra.Lift.moebius`,
  `TauCeti.HallAlgebra.Lift.pointwiseMul_moebius`,
  `TauCeti.HallAlgebra.Lift.neg_one_pow_smul_rankPart_pointwiseMul_moebius_mul_constOne`:
  closure properties of Shintani lifts under differences, induction products, pointwise products,
  and the Möbius inverse `μ = 𝟙⁻¹`.
* `TauCeti.HallAlgebra.Lift.toClassFunction_mem_characterSpan`: a lift along the trivial extension
  `k' = k` restricts to a `Z`-linear combination of characters of `GL_n(k)`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* T. A. Springer, *Caractères de groupes de Chevalley finis*, Sém. Bourbaki 441 (1973/74), 1.1–1.7.
* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan 28 (1976), 396–414.
* Adapted from `src/Lib/LocalGL/Shintani/CosetDescent.lean` (`New.DescendsTo`,
  `New.HasCommonLift`, `New.Lift`, `New.Lift.lift_constOne`, `New.Lift.one`, `New.Lift.sub`,
  `New.Lift.mul`, `New.Lift.mulMoebius`, `New.Lift.rankPart_mulMoebius_mul_constOne`,
  `New.Lift.evalGL_mem_virtualChars`) of https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix SemidirectProduct TauCeti CategoryTheory MonoidalCategory
open scoped BigOperators

namespace TauCeti.HallAlgebra

/-! ### Definitions -/

/-- The semidirect product `GL_n(k') ⋊ Gal(k'/k)`, where `Gal(k'/k)` acts entrywise on `GL_n(k')`.
-/
abbrev GalSemidirect (k k' n : Type*) [Field k] [Field k'] [Algebra k k'] [Fintype n]
    [DecidableEq n] : Type _ :=
  GL n k' ⋊[glMapMulAut n k' (k' ≃ₐ[k] k')] (k' ≃ₐ[k] k')

/-- A function `Φ` on `GL_n(k') ⋊ Gal(k'/k)` *descends* to `X ∈ HallAlgebra k₀` if for every
`σ ∈ Gal(k'/k)` whose fixed field is `k₀` and every `s` over `σ` with `s^{ord σ} = γ ∈ GL_n(k₀)`,
`Φ s = X(γ)`. -/
def DescendsTo {k k' k₀ n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
    [Fintype n] [DecidableEq n] (Φ : GalSemidirect k k' n → ℂ) (X : HallAlgebra k₀) : Prop :=
  ∀ (σ : k' ≃ₐ[k] k'), Set.range (algebraMap k₀ k') = Function.fixedPoints σ →
    ∀ (s : GalSemidirect k k' n) (γ : GL n k₀),
      s.right = σ → s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) →
      Φ s = (X.toClassFunction n).val γ

/-- Some `Z`-linear combination of characters of `GL_n(k') ⋊ Gal(k'/k)` descends simultaneously to
`F ∈ HallAlgebra k` and to `F' ∈ HallAlgebra k'`. -/
def HasCommonLift (Z : Type*) {k k' : Type*} [CommSemiring Z] [Algebra Z ℂ]
    [Field k] [Field k'] [Algebra k k'] (F : HallAlgebra k) (F' : HallAlgebra k')
    (n : Type*) [Fintype n] [DecidableEq n] : Prop :=
  ∃ Φ ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)),
    DescendsTo Φ F ∧ DescendsTo Φ F'

/-- `F ∈ HallAlgebra k` *lifts* to `F' ∈ HallAlgebra k'` over `Z` if `HasCommonLift Z F F' (Fin m)`
holds for every rank `m : ℕ`. -/
def Lift (Z : Type*) {k k' : Type*} [CommSemiring Z] [Algebra Z ℂ]
    [Field k] [Field k'] [Algebra k k'] (F : HallAlgebra k) (F' : HallAlgebra k') : Prop :=
  ∀ m : ℕ, HasCommonLift Z F F' (Fin m)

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
  simp only [DescendsTo, hfix, forall_eq]
  refine ⟨fun h ↦ funext fun g ↦ h (inl g) g (by simp) (by simp), fun h s γ _ hγ ↦ ?_⟩
  have hs : s = inl (γ.map (algebraMap k' k')) := by simpa using hγ
  simpa [hs] using congrFun h γ

/-- Reindexing rows and columns along `e : n ≃ m` preserves `DescendsTo`. -/
theorem DescendsTo.comp_reindexGL {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    {Φ : GalSemidirect k k' m → ℂ} {X : HallAlgebra k₀} (hΦ : DescendsTo Φ X) :
    DescendsTo (Φ ∘ SemidirectProduct.map (e.reindexGL k').toMonoidHom (.id _) (fun σ ↦ by
      ext g i j
      simp [Equiv.coe_reindexGL])) X := by
  intro σ hσ s γ hs hγ
  let ρ : GalSemidirect k k' n →* GalSemidirect k k' m :=
    SemidirectProduct.map (e.reindexGL k').toMonoidHom (.id _) (fun τ ↦ by
      ext g i j; simp [Equiv.coe_reindexGL])
  have hpow : ρ s ^ orderOf σ = inl ((e.reindexGL k₀ γ).map (algebraMap k₀ k')) := by
    rw [← map_pow, hγ]
    refine SemidirectProduct.ext ?_ (by simp [ρ])
    ext i j
    simp [ρ, Equiv.coe_reindexGL]
  exact (hΦ σ hσ (ρ s) (e.reindexGL k₀ γ) hs hpow).trans (toClassFunction_reindexGL X e γ).symm

/-- A `Lift` yields a common lift on every finite index type `n`. -/
theorem Lift.hasCommonLift (h : Lift Z F F') (n : Type*) [Fintype n] [DecidableEq n] :
    HasCommonLift Z F F' n := by
  obtain ⟨Φ, hΦ, hF, hF'⟩ := h (Fintype.card n)
  let ρ : GalSemidirect k k' n →* GalSemidirect k k' (Fin (Fintype.card n)) :=
    SemidirectProduct.map ((Fintype.equivFin n).reindexGL k').toMonoidHom (.id _) (fun τ ↦ by
      ext g i j; simp [Equiv.coe_reindexGL])
  have hcomp : ∀ f ∈ Submodule.span Z
      (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin (Fintype.card n))) → _)),
      f ∘ ρ ∈ Submodule.span Z
        (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)) := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨V, rfl⟩ := hg
      exact Submodule.subset_span ⟨(Action.res (FGModuleCat ℂ) ρ).obj V, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  exact ⟨Φ ∘ ρ, hcomp Φ hΦ, hF.comp_reindexGL (Fintype.equivFin n),
    hF'.comp_reindexGL (Fintype.equivFin n)⟩

/-- If `F` lifts to `G` along the trivial extension `k' = k`, then `F.toClassFunction n` is a
`Z`-linear combination of characters of `GL_n(k)` (`§5.2(b)`). -/
theorem Lift.toClassFunction_mem_characterSpan (h : Lift Z F G) :
    (F.toClassFunction n).val ∈
      Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GL n k) → _)) := by
  obtain ⟨Φ, hΦ, hF, -⟩ := h.hasCommonLift n
  rw [← descendsTo_self_iff.mp hF]
  have hcomp : ∀ f ∈ Submodule.span Z
      (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k n) → _)),
      (fun g : GL n k ↦ f (inl g)) ∈
        Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GL n k) → _)) := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨V, rfl⟩ := hg
      exact Submodule.subset_span ⟨(Action.res (FGModuleCat ℂ) inl).obj V, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  exact hcomp Φ hΦ

/-- The zero Hall-algebra element lifts to itself. -/
theorem Lift.zero : Lift Z (0 : HallAlgebra k) (0 : HallAlgebra k') :=
  fun _ ↦ ⟨0, zero_mem _, fun _ _ _ _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩

/-- A common lift in rank `m` gives a lift of the rank-`m` parts in all ranks. -/
theorem Lift.rankPart_of_hasCommonLift {m : ℕ} (h : HasCommonLift Z F F' (Fin m)) :
    Lift Z (rankPart m F) (rankPart m F') := by
  intro r
  obtain rfl | hr := eq_or_ne r m
  · obtain ⟨Φ, hΦ, hF, hF'⟩ := h
    exact ⟨Φ, hΦ,
      fun σ hσ s γ hs hγ ↦ by simpa [toClassFunction_rankPart] using hF σ hσ s γ hs hγ,
      fun σ hσ s γ hs hγ ↦ by simpa [toClassFunction_rankPart] using hF' σ hσ s γ hs hγ⟩
  · refine ⟨0, zero_mem _, ?_, ?_⟩ <;>
      intro σ _ s γ _ _ <;>
      simp [toClassFunction_rankPart_of_ne _ (Fin r) (by simpa using hr.symm)]

/-- The constant function `constOne` lifts to itself through the trivial character (`§5.2(a)`). -/
theorem Lift.constOne :
    Lift Z (HallAlgebra.constOne : HallAlgebra k) (HallAlgebra.constOne : HallAlgebra k') :=
  fun m ↦ ⟨1, Submodule.subset_span ⟨𝟙_ (FDRep ℂ (GalSemidirect k k' (Fin m))),
      FDRep.char_tensorUnit ℂ _⟩,
    fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ ↦ by simp⟩

/-- The unit `1` of the induction product lifts to itself (`§5.2(a)`). -/
@[simp]
theorem Lift.one : Lift Z (1 : HallAlgebra k) (1 : HallAlgebra k') := by
  have h1k : (1 : HallAlgebra k) = rankPart 0 HallAlgebra.constOne := by
    ext c; by_cases hc : c.dim = 0 <;> simp [one_apply, rankPart_apply, hc]
  have h1k' : (1 : HallAlgebra k') = rankPart 0 HallAlgebra.constOne := by
    ext c; by_cases hc : c.dim = 0 <;> simp [one_apply, rankPart_apply, hc]
  rw [h1k, h1k']
  exact Lift.rankPart_of_hasCommonLift (Lift.constOne 0)

/-- Lifts over a commutative semiring are closed under addition. -/
theorem Lift.add (hF : Lift Z F F') (hG : Lift Z G G') : Lift Z (F + G) (F' + G') := by
  intro m
  obtain ⟨Φ, hΦ, hΦF, hΦF'⟩ := hF m
  obtain ⟨Ψ, hΨ, hΨG, hΨG'⟩ := hG m
  refine ⟨Φ + Ψ, add_mem hΦ hΨ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simp [hΦF σ hσ s γ hs hγ, hΨG σ hσ s γ hs hγ]
  · intro σ hσ s γ hs hγ
    simp [hΦF' σ hσ s γ hs hγ, hΨG' σ hσ s γ hs hγ]

/-- Lifts over a commutative ring are closed under differences (`§5.2(a)`). -/
theorem Lift.sub (hF : Lift R F F') (hG : Lift R G G') : Lift R (F - G) (F' - G') := by
  intro m
  obtain ⟨Φ, hΦ, hΦF, hΦF'⟩ := hF m
  obtain ⟨Ψ, hΨ, hΨG, hΨG'⟩ := hG m
  refine ⟨Φ - Ψ, sub_mem hΦ hΨ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simp [hΦF σ hσ s γ hs hγ, hΨG σ hσ s γ hs hγ]
  · intro σ hσ s γ hs hγ
    simp [hΦF' σ hσ s γ hs hγ, hΨG' σ hσ s γ hs hγ]

/-- Lifts are closed under pointwise multiplication (`§5.2(a)`). -/
theorem Lift.pointwiseMul (hF : Lift Z F F') (hG : Lift Z G G') :
    Lift Z (fun c ↦ F c * G c : HallAlgebra k) (fun c ↦ F' c * G' c : HallAlgebra k') := by
  intro m
  obtain ⟨Φ, hΦ, hΦF, hΦF'⟩ := hF m
  obtain ⟨Ψ, hΨ, hΨG, hΨG'⟩ := hG m
  have hmul : ∀ f ∈ Submodule.span Z
        (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin m)) → _)),
      ∀ g ∈ Submodule.span Z
        (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin m)) → _)),
      f * g ∈ Submodule.span Z
        (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' (Fin m)) → _)) :=
    fun f hf g hg ↦ by
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨V, rfl⟩ := hx
        induction hg using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨W, rfl⟩ := hy
          exact Submodule.subset_span ⟨V ⊗ W, FDRep.char_tensor V W⟩
        | zero => simp
        | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
        | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  refine ⟨Φ * Ψ, hmul Φ hΦ Ψ hΨ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simp [toClassFunction_apply, hΦF σ hσ s γ hs hγ, hΨG σ hσ s γ hs hγ]
  · intro σ hσ s γ hs hγ
    simp [toClassFunction_apply, hΦF' σ hσ s γ hs hγ, hΨG' σ hσ s γ hs hγ]

/-! ### Multiplicativity under the Hall-algebra induction product -/

/-- When `σ ∈ Gal(k'/k)` has fixed field `k₀`, the map `GL n k₀ → GL n k'` identifies `GL n k₀`
with the fixed subgroup of `glMapMulAut n k' (k' ≃ₐ[k] k') σ`. -/
noncomputable def fixedSubgroupGlMapMulAutEquiv {σ : k' ≃ₐ[k] k'}
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) :
    GL n k₀ ≃* fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom :=
  have hbij : Function.Bijective
      ((GeneralLinearGroup.map (n := n) (algebraMap k₀ k')).codRestrict
        (fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom) fun g ↦ by
        rw [mem_fixedSubgroup]
        ext i j
        simpa [Function.IsFixedPt] using hσ.le ⟨g.val i j, rfl⟩) :=
    ⟨fun _ _ h ↦ GeneralLinearGroup.map_injective (algebraMap k₀ k').injective
        (congrArg Subtype.val h),
      fun ⟨u, hu⟩ ↦ by
        have hfix : ∀ i j, ∃ a : k₀, algebraMap k₀ k' a = u.val i j := fun i j ↦
          hσ.ge (by
            have h := congrFun (congrFun (congrArg (fun x : GL n k' ↦ (x : Matrix n n k'))
              (mem_fixedSubgroup.mp hu)) i) j
            simpa [Function.IsFixedPt] using h)
        choose M hM using hfix
        let M' : Matrix n n k₀ := Matrix.of M
        have hMmap : M'.map (algebraMap k₀ k') = u.val := Matrix.ext fun i j ↦ hM i j
        have hdet : IsUnit (Matrix.det M') := isUnit_iff_ne_zero.mpr fun h0 ↦
          u.det.ne_zero (by rw [GeneralLinearGroup.val_det_apply, ← hMmap,
            ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero])
        refine ⟨GeneralLinearGroup.mk' M' hdet.invertible,
          Subtype.ext (Units.ext (Matrix.ext fun i j ↦ hM i j))⟩⟩
  MulEquiv.ofBijective _ hbij

/-- Evaluation of `fixedSubgroupGlMapMulAutEquiv` on `g : GL n k₀`. -/
theorem coe_fixedSubgroupGlMapMulAutEquiv {σ : k' ≃ₐ[k] k'}
    (hσ : Set.range (algebraMap k₀ k') = Function.fixedPoints σ) (g : GL n k₀) :
    ((fixedSubgroupGlMapMulAutEquiv hσ g : fixedSubgroup _) : GL n k') =
      g.map (algebraMap k₀ k') :=
  congrArg Subtype.val (MulEquiv.ofBijective_apply _ _ g)

/-- The parabolic subgroup `P_b = blockTriangularGroup k' b ⋊ Gal(k'/k)` of
`GalSemidirect k k' n`. -/
def parabolicSubgroup {ι : Type*} [LinearOrder ι] (b : n → ι) :
    Subgroup (GalSemidirect k k' n) where
  carrier := {s | s.left ∈ blockTriangularGroup k' b}
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, mul_left]
    refine (blockTriangularGroup k' b).mul_mem hx (mem_blockTriangularGroup_iff.mpr ?_)
    intro i j hij
    rw [coe_glMapMulAut_apply, mem_blockTriangularGroup_iff.mp hy hij, smul_zero]
  one_mem' := (blockTriangularGroup k' b).one_mem
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq, inv_left, mem_blockTriangularGroup_iff]
    intro i j hij
    rw [coe_glMapMulAut_apply,
      mem_blockTriangularGroup_iff.mp ((blockTriangularGroup k' b).inv_mem hx) hij, smul_zero]

/-- Membership criterion for `parabolicSubgroup`. -/
@[simp]
theorem mem_parabolicSubgroup_iff {ι : Type*} [LinearOrder ι] (b : n → ι)
    (s : GalSemidirect k k' n) :
    s ∈ parabolicSubgroup (k := k) (k' := k') b ↔ s.left ∈ blockTriangularGroup k' b :=
  Iff.rfl

/-- Projection from `parabolicSubgroup b` to the `a`-th diagonal block semidirect product. -/
def parabolicDiagBlock {ι : Type*} [LinearOrder ι] (b : n → ι) (a : ι) :
    parabolicSubgroup (k := k) (k' := k') b →* GalSemidirect k k' {i // b i = a} :=
  MonoidHom.mk'
    (fun s ↦ ⟨BlockTriangularGroup.diagBlock b a ⟨s.val.left, s.property⟩, s.val.right⟩)
    fun x y ↦ SemidirectProduct.ext (by
      have hy' : glMapMulAut n k' (k' ≃ₐ[k] k') x.val.right y.val.left ∈
          blockTriangularGroup k' b := mem_blockTriangularGroup_iff.mpr fun i j hij ↦ by
        rw [coe_glMapMulAut_apply, mem_blockTriangularGroup_iff.mp y.property hij, smul_zero]
      have hblock :
          (glMapMulAut n k' (k' ≃ₐ[k] k') x.val.right y.val.left :
            Matrix n n k').toSquareBlock b a =
          (glMapMulAut {i // b i = a} k' (k' ≃ₐ[k] k') x.val.right
            (BlockTriangularGroup.diagBlock b a ⟨y.val.left, y.property⟩) :
            Matrix {i // b i = a} {i // b i = a} k') := by
        ext i j; simp [BlockTriangularGroup.coe_diagBlock]
      have hmul := Matrix.BlockTriangular.toSquareBlock_mul
        (mem_blockTriangularGroup_iff.mp x.property) (mem_blockTriangularGroup_iff.mp hy') a
      ext i j
      simpa [BlockTriangularGroup.coe_diagBlock, hblock] using congrFun (congrFun hmul i) j) rfl

/-- Parabolic induction of a product of two `Z`-character combinations stays in the `Z`-span of
characters of `GalSemidirect k k' n`. -/
theorem indClassFun_parabolic_two_mem_characterSpan (b : n → Fin 2)
    [(parabolicSubgroup (k := k) (k' := k') b).FiniteIndex]
    {Φ : ∀ a : Fin 2, GalSemidirect k k' {i // b i = a} → ℂ}
    (hΦ : ∀ a, Φ a ∈ Submodule.span Z
      (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' {i // b i = a}) → _))) :
    (parabolicSubgroup (k := k) (k' := k') b).indClassFun
        (fun s ↦ ∏ a : Fin 2, Φ a (parabolicDiagBlock b a s)) ∈
      Submodule.span Z (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)) := by
  set P := parabolicSubgroup (k := k) (k' := k') b
  have hfactor (a : Fin 2) : ∀ f ∈ Submodule.span Z
      (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' {i // b i = a}) → _)),
      f ∘ parabolicDiagBlock b a ∈
        Submodule.span Z (Set.range (FDRep.character : FDRep ℂ P → _)) := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨V, rfl⟩ := hg
      exact Submodule.subset_span ⟨(Action.res (FGModuleCat ℂ) (parabolicDiagBlock b a)).obj V, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul t x _ hx => exact Submodule.smul_mem _ t hx
  have hmulP : ∀ f ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ P → _)),
      ∀ g ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ P → _)),
      f * g ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ P → _)) := fun f hf g hg ↦ by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨V, rfl⟩ := hx
      induction hg using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨W, rfl⟩ := hy
        exact Submodule.subset_span ⟨V ⊗ W, FDRep.char_tensor V W⟩
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul t y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ t hy
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul t x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t hx
  have hindP : ∀ f ∈ Submodule.span Z (Set.range (FDRep.character : FDRep ℂ P → _)),
      P.indClassFun f ∈ Submodule.span Z
        (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' n) → _)) := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨V, rfl⟩ := hg
      exact Submodule.subset_span ⟨indFDRep V, (Subgroup.indClassFun_ofFDRep_character P V).symm⟩
    | zero => rw [Subgroup.indClassFun_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Subgroup.indClassFun_add]; exact add_mem hx hy
    | smul t x _ hx => rw [Subgroup.indClassFun_smul]; exact Submodule.smul_mem _ t hx
  have heq : (fun s : P ↦ ∏ a : Fin 2, Φ a (parabolicDiagBlock b a s)) =
      (Φ 0 ∘ parabolicDiagBlock b 0) * (Φ 1 ∘ parabolicDiagBlock b 1) :=
    funext fun s ↦ by simp [Fin.prod_univ_two]
  rw [heq]
  exact hindP _ (hmulP _ (hfactor 0 _ (hΦ 0)) _ (hfactor 1 _ (hΦ 1)))

/-- Powers in `parabolicSubgroup b` that land in `inl (γ.map (algebraMap k₀ k'))` project to the
corresponding diagonal block of `γ` under `parabolicDiagBlock b a`. -/
theorem parabolicDiagBlock_pow_eq_inl {ι : Type*} [LinearOrder ι] (b : n → ι) (a : ι)
    {g : parabolicSubgroup (k := k) (k' := k') b} {γ : blockTriangularGroup k₀ b} {d : ℕ}
    (hgpow : (g : GalSemidirect k k' n) ^ d = inl ((γ : GL n k₀).map (algebraMap k₀ k'))) :
    parabolicDiagBlock b a g ^ d =
      inl ((BlockTriangularGroup.diagBlock b a γ).map (algebraMap k₀ k')) := by
  rw [← map_pow]
  refine SemidirectProduct.ext ?_ (by
    simpa [parabolicDiagBlock, Subgroup.coe_pow] using congrArg SemidirectProduct.right hgpow)
  ext i j
  have h1 := congrArg (fun x : GalSemidirect k k' n ↦ (x.left : Matrix n n k') i.val j.val) hgpow
  simpa [parabolicDiagBlock, BlockTriangularGroup.coe_diagBlock, Subgroup.coe_pow] using h1

variable [Finite k'] [Finite k₀]

/-- Parabolic induction in `GalSemidirect k k' n` commutes with `DescendsTo`. -/
theorem DescendsTo.indClassFun_parabolic {ι : Type*} [Fintype ι] [LinearOrder ι] (b : n → ι)
    [(parabolicSubgroup (k := k) (k' := k') b).FiniteIndex]
    {Ψ : ∀ a : ι, GalSemidirect k k' {i // b i = a} → ℂ}
    (hΨ : ∀ a y c, Ψ a (c * y * c⁻¹) = Ψ a y)
    {Y : ι → HallAlgebra k₀} (hY : ∀ a, DescendsTo (Ψ a) (Y a)) :
    DescendsTo ((parabolicSubgroup (k := k) (k' := k') b).indClassFun
        (fun s ↦ ∏ a : ι, Ψ a (parabolicDiagBlock b a s)))
      (∏ a : ι, rankPart (Fintype.card {i // b i = a}) (Y a)) := by
  classical
  intro σ hσ s γ hs hγ
  have hord : orderOf (MulAction.toPermHom (k' ≃ₐ[k] k') k' σ) = orderOf σ :=
    orderOf_injective _ (fun _ _ h ↦ AlgEquiv.ext fun x ↦ by simpa using Equiv.congr_fun h x) σ
  obtain ⟨ρ, hρ, hρ_adj⟩ := exists_isTwistedRoot_glMapMulAut (n := n) σ hord
  let e : GL n k₀ ≃* fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom :=
    fixedSubgroupGlMapMulAutEquiv hσ
  have hρ_mem (δ : fixedSubgroup (glMapMulAut n k' (k' ≃ₐ[k] k') σ).toMonoidHom)
      (hδ : (δ : GL n k') ∈ blockTriangularGroup k' b) : ρ δ ∈ blockTriangularGroup k' b :=
    mem_blockTriangularGroup_iff.mpr (Matrix.mem_blockTriangularSubalgebra.mp
      ((Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (Matrix.mem_blockTriangularSubalgebra.mpr (mem_blockTriangularGroup_iff.mp hδ))))
        (hρ_adj δ)))
  have hΦ_conj (y c : parabolicSubgroup (k := k) (k' := k') b) :
      (∏ a : ι, Ψ a (parabolicDiagBlock b a (c * y * c⁻¹))) =
        ∏ a : ι, Ψ a (parabolicDiagBlock b a y) :=
    Finset.prod_congr rfl fun a _ ↦ by rw [map_mul, map_mul, map_inv]; exact hΨ a _ _
  have hmem_iff (g : GL n k₀) :
      e g ∈ (blockTriangularGroup k' b).subgroupOf _ ↔ g ∈ blockTriangularGroup k₀ b := by
    rw [Subgroup.mem_subgroupOf]
    simp only [e, coe_fixedSubgroupGlMapMulAutEquiv, mem_blockTriangularGroup_iff,
      Matrix.BlockTriangular]; simp
  let φ : (blockTriangularGroup k' b).subgroupOf _ →* blockTriangularGroup k₀ b :=
    { toFun x := ⟨e.symm x.val, (hmem_iff _).mp (by rw [e.apply_symm_apply]; exact x.property)⟩
      map_one' := Subtype.ext (map_one e.symm)
      map_mul' x y := Subtype.ext (map_mul e.symm x.val y.val) }
  let X (δ) : ℂ := ∏ a : ι, ((Y a).toClassFunction {i // b i = a}).val
    (BlockTriangularGroup.diagBlock b a (φ δ))
  have hdesc := hρ.descendsOnCoset_indClassFun
    (Ψ := fun s ↦ ∏ a : ι, Ψ a (parabolicDiagBlock b a s))
    hρ_mem (mem_parabolicSubgroup_iff b) hΦ_conj (X := X) (fun g δ hgr hgp ↦
      Finset.prod_congr rfl fun a _ ↦ hY a σ hσ (parabolicDiagBlock b a g) _
        (by simpa [parabolicDiagBlock] using hgr) (parabolicDiagBlock_pow_eq_inl b a (by
          rw [← coe_fixedSubgroupGlMapMulAutEquiv hσ (φ δ : GL n k₀)]
          exact hgp.trans (congrArg inl (congrArg Subtype.val (e.apply_symm_apply δ.val)).symm))))
  have hX_conj (y c) : X (c * y * c⁻¹) = X y := Finset.prod_congr rfl fun a _ ↦ by
    simp only [map_mul, map_inv]; exact ClassFunction.apply_conj ((Y a).toClassFunction _) _ _
  have h1 := (MonoidHom.descendsOnCoset_iff_forall.mp hdesc) s (e γ) hs
    (by rw [coe_fixedSubgroupGlMapMulAutEquiv]; exact hγ)
  rw [h1, Subgroup.indClassFun_mulEquiv (blockTriangularGroup k₀ b) e hmem_iff hX_conj γ,
    toClassFunction_prod_rankPart_eq_indClassFun b Y (fun _ ↦ Finset.mem_univ _)]
  congr 1; ext p; simp only [X]
  exact Finset.prod_congr rfl fun a _ ↦
    congrArg _ (congrArg _ (Subtype.ext (e.symm_apply_apply _)))

variable [Finite k]

/-- Lifts are multiplicative under the Hall-algebra induction product (`§5.2(a)`). -/
theorem Lift.mul (hF : Lift Z F F') (hG : Lift Z G G') : Lift Z (F * G) (F' * G') := by
  classical
  have : Module.Finite k k' := Module.Finite.of_finite
  intro m
  let b (r : ℕ) (i : Fin m) : Fin 2 := if i.val < r then 0 else 1
  have hpair (r : ℕ) (a : Fin 2) : HasCommonLift Z (![F, G] a) (![F', G'] a) {i // b r i = a} := by
    fin_cases a
    · exact hF.hasCommonLift _
    · exact hG.hasCommonLift _
  choose Φ hΦ hΦk hΦk' using hpair
  have hconj (r : ℕ) (a : Fin 2) : ∀ f ∈ Submodule.span Z
      (Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' {i // b r i = a}) → _)),
      ∀ y c, f (c * y * c⁻¹) = f y := fun f hf y c ↦ by
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨V, rfl⟩ := hg; exact FDRep.char_conj V y c
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => simp [hx₁, hx₂]
    | smul t x _ hx => simp [hx]
  refine ⟨∑ r ∈ Finset.range (m + 1), (parabolicSubgroup (k := k) (k' := k') (b r)).indClassFun
      (fun s ↦ ∏ a : Fin 2, Φ r a (parabolicDiagBlock (b r) a s)),
    sum_mem fun r _ ↦ indClassFun_parabolic_two_mem_characterSpan (b r) (hΦ r), ?_, ?_⟩
  all_goals
    intro σ hσ s γ hs hγ
    rw [Finset.sum_apply, ← toClassFunction_rankPart _ (Fin m), Fintype.card_fin, rankPart_mul,
      toClassFunction_sum, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hcard0 : Fintype.card {i : Fin m // b r i = 0} = r := by
      simp [b, Fintype.card_subtype, Fin.card_filter_val_lt, hrm]
    have hcard1 : Fintype.card {i : Fin m // b r i = 1} = m - r := by
      have hpred : ∀ i : Fin m, (b r i = 1) ↔ ¬ b r i = 0 := fun i ↦ by
        dsimp only [b]; split_ifs <;> simp
      simp [hpred, Fintype.card_subtype_compl, hcard0]
    have hd := DescendsTo.indClassFun_parabolic (b r) (fun a ↦ hconj r a (Φ r a) (hΦ r a))
      (by first | exact hΦk r | exact hΦk' r) σ hσ s γ hs hγ
    simpa [Fin.prod_univ_two, hcard0, hcard1] using hd

/-- Lifts over a commutative semiring are closed under natural powers. -/
theorem Lift.pow (hF : Lift Z F F') (d : ℕ) : Lift Z (F ^ d) (F' ^ d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ]; exact ih.mul hF

/-- The Möbius inverse `moebius = constOne⁻¹` lifts to itself over any commutative ring `R`. -/
theorem Lift.moebius :
    Lift R (HallAlgebra.moebius : HallAlgebra k) (HallAlgebra.moebius : HallAlgebra k') := by
  intro m
  have hS : Lift R (∑ i ∈ Finset.range (m + 1), (1 - HallAlgebra.constOne : HallAlgebra k) ^ i)
      (∑ i ∈ Finset.range (m + 1), (1 - HallAlgebra.constOne : HallAlgebra k') ^ i) := by
    induction m + 1 with
    | zero => simpa using Lift.zero
    | succ d ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact ih.add ((Lift.one.sub Lift.constOne).pow d)
  obtain ⟨Φ, hΦ, hΦk, hΦk'⟩ := hS m
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · intro σ hσ s γ hs hγ
    simpa [toClassFunction_apply, moebius_eq_moebiusSeries, moebiusSeries_apply] using
      hΦk σ hσ s γ hs hγ
  · intro σ hσ s γ hs hγ
    simpa [toClassFunction_apply, moebius_eq_moebiusSeries, moebiusSeries_apply] using
      hΦk' σ hσ s γ hs hγ

/-- If `F` lifts to `F'` over a commutative ring `R`, then `F · μ` lifts to `F' · μ` (`§5.2(a)`).
-/
theorem Lift.pointwiseMul_moebius (hF : Lift R F F') :
    Lift R (fun c ↦ F c * HallAlgebra.moebius c : HallAlgebra k)
      (fun c ↦ F' c * HallAlgebra.moebius c : HallAlgebra k') :=
  hF.pointwiseMul Lift.moebius

/-- If `F` lifts to `F'` over a commutative ring `R`, then `(-1)^m • rankPart m ((F · μ) * 𝟙)`
lifts to `(-1)^m • rankPart m ((F' · μ) * 𝟙)` (`§5.2(a)`). -/
theorem Lift.neg_one_pow_smul_rankPart_pointwiseMul_moebius_mul_constOne (m : ℕ)
    (hF : Lift R F F') :
    Lift R ((-1 : ℂ) ^ m • rankPart m
        (HMul.hMul (α := HallAlgebra k) (fun c ↦ F c * HallAlgebra.moebius c)
          HallAlgebra.constOne))
      ((-1 : ℂ) ^ m • rankPart m
        (HMul.hMul (α := HallAlgebra k') (fun c ↦ F' c * HallAlgebra.moebius c)
          HallAlgebra.constOne)) := by
  have hpart := Lift.rankPart_of_hasCommonLift (hF.pointwiseMul_moebius.mul Lift.constOne m)
  obtain hm | hm := m.even_or_odd
  · simpa [hm.neg_one_pow] using hpart
  · simpa [hm.neg_one_pow] using Lift.zero.sub hpart

end Basic

end TauCeti.HallAlgebra
