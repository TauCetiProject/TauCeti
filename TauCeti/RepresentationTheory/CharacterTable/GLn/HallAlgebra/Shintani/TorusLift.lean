/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Cuspidal.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.SemidirectProduct.NormHom
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Induction
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.LinearCharacter
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Shintani torus-induced character lift

Let `k ⊆ k'` be finite fields, `K ⊇ k'` a field with a multiplicative character `θ : MulChar K ℂ`,
`L` a finite field extension of `k` of degree `|ι|`, and `φ : k' ⊗[k] L →ₐ[k'] K` a `k'`-algebra
homomorphism.

Using a `k`-basis `b` of `L` and its base-changed `k'`-basis `B = b.baseChange k'` of `k' ⊗[k] L`,
the units `(k' ⊗[k] L)ˣ` embed via `TauCeti.unitsLeftMulMatrix B` into `GL ι k'` equivariantly
for the Galois action (`TauCeti.unitsLeftMulMatrix_baseChange_glMapMulAut`), yielding a subgroup
`P = (unitsLeftMulMatrix B).range ⋊ Gal(k'/k)` of `GalSemidirect k k' ι` carrying the norm linear
character `s ↦ ∏ τ : k' ≃ₐ[k] k', θ (φ (τ s.left))`
(`TauCeti.HallAlgebra.exists_linearChar_galSemidirect_torus`). Inducing this linear character from
`P` produces an honest character `Φ` of `GalSemidirect k k' ι`
(`TauCeti.HallAlgebra.exists_torus_induced_descendsTo`) that:
* descends over `k` to `C_θ · μ` (`greenCuspidal K θ * moebius`), by Shintani descent for induced
  class functions (`indClassFun_galSemidirect_eq_of_pow_orderOf`) and the Coxeter-torus induction
  formula (`toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun`);
* descends over `k'` to every `X : HallAlgebra k'` whose rank-`|ι|` inner product with every `Y`
  equals the mean over `t ∈ (k' ⊗[k] L)ˣ` of `conj (θ (φ (∏ τ, τ t))) * Y(t·)`
  (`toClassFunction_eq_indClassFun_of_rankInner_eq`).

## Main results

* `TauCeti.HallAlgebra.exists_linearChar_galSemidirect_torus`: existence of the Galois-invariant
  norm linear character on `(unitsLeftMulMatrix (b.baseChange k')).range ⋊ Gal(k'/k)`.
* `TauCeti.HallAlgebra.exists_torus_induced_descendsTo`: existence of the torus-induced character
  of `GalSemidirect k k' ι` descending over `k` to `C_θ · μ` and over `k'` to any `X` with the
  matching torus inner-product formula.

## References

* T. Shintani, *Two remarks on irreducible characters of finite general linear groups*,
  J. Math. Soc. Japan **28** (1976), 396–414.
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. **80**
  (1955), 402–447.
* T. A. Springer, *Caractères de groupes de Chevalley finis*, Sém. Bourbaki **441** (1973/74),
  1.1–1.7.
* Adapted from `New.exists_torus_induced_descendsTo` in
  `src/Lib/LocalGL/Shintani/CosetDescent.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC), generalized to arbitrary finite index types `ι` and
  proved via `MonoidHom.normHom`, `indClassFun_galSemidirect_eq_of_pow_orderOf`, and
  `toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun`.
-/

public section

open Matrix Module SemidirectProduct TauCeti.SimilarityClass
open scoped BigOperators ComplexConjugate TensorProduct

namespace TauCeti.HallAlgebra

/-- Existence of the norm linear character on the subgroup
`P = (unitsLeftMulMatrix (b.baseChange k')).range ⋊ Gal(k'/k) ≤ GalSemidirect k k' ι`: it
evaluates on `inl (unitsLeftMulMatrix B u)` to `∏ τ, θ (φ ((τ ⊗ 1) u))` and descends on every
generator coset `σ` to `u ↦ θ (φ u)`. -/
theorem exists_linearChar_galSemidirect_torus {k k' K L ι : Type*} [Field k] [Field k']
    [Finite k'] [Algebra k k'] [Fintype (k' ≃ₐ[k] k')] [Field K] [Algebra k' K] [CommRing L]
    [Algebra k L] [Fintype ι] [DecidableEq ι] (b : Basis ι k L) (θ : MulChar K ℂ)
    (φ : k' ⊗[k] L →ₐ[k'] K) :
    ∃ (P : Subgroup (GalSemidirect k k' ι)) (χP : P →* ℂˣ),
      (∀ s, s ∈ P ↔ s.left ∈ (unitsLeftMulMatrix (b.baseChange k')).range) ∧
      (∀ (u : (k' ⊗[k] L)ˣ) (hu : inl (unitsLeftMulMatrix (b.baseChange k') u) ∈ P),
        (χP ⟨inl (unitsLeftMulMatrix (b.baseChange k') u), hu⟩ : ℂ) =
          θ (φ (∏ τ : k' ≃ₐ[k] k',
            Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) u.val))) ∧
      (∀ (σ : k' ≃ₐ[k] k'), Set.range (algebraMap k k') = Function.fixedPoints σ →
        ∀ (x : P) (u : (k' ⊗[k] L)ˣ), x.val.right = σ →
          x.val ^ orderOf σ = inl (unitsLeftMulMatrix (b.baseChange k') u) →
            (χP x : ℂ) = θ (φ u.val)) := by
  classical
  have : Module.Finite k k' := Module.Finite.of_finite
  let B := b.baseChange k'; let Tsub := (unitsLeftMulMatrix B).range
  let g (τ : k' ≃ₐ[k] k') := Algebra.TensorProduct.congr τ (AlgEquiv.refl : L ≃ₐ[k] L)
  let β : (k' ≃ₐ[k] k') →* MulAut (k' ⊗[k] L)ˣ :=
    MonoidHom.mk' (fun τ ↦ Units.mapEquiv (g τ).toMulEquiv) fun τ₁ τ₂ ↦ by
      ext u : 1; refine Units.ext (TensorProduct.inductionOn (motive := fun x ↦ g (τ₁ * τ₂) x =
        g τ₁ (g τ₂ x)) u.val (fun a c ↦ by simp [g, AlgEquiv.aut_mul])
        (fun x y hx hy ↦ by simp [map_add, hx, hy]))
  let eT : (k' ⊗[k] L)ˣ ≃* Tsub := MonoidHom.ofInjective (unitsLeftMulMatrix_injective B)
  have hT_stab (τ : k' ≃ₐ[k] k') {x : GL ι k'} (hx : x ∈ Tsub) :
      glMapMulAut ι k' (k' ≃ₐ[k] k') τ x ∈ Tsub := by
    obtain ⟨u, rfl⟩ := hx; exact ⟨β τ u, unitsLeftMulMatrix_baseChange_glMapMulAut b τ u⟩
  let P : Subgroup (GalSemidirect k k' ι) :=
    { carrier := {s | s.left ∈ Tsub}, one_mem' := Tsub.one_mem
      mul_mem' := fun ha hb ↦ Tsub.mul_mem ha (hT_stab _ hb)
      inv_mem' := fun ha ↦ hT_stab _ (Tsub.inv_mem ha) }
  let eP : P ≃* (k' ⊗[k] L)ˣ ⋊[β] (k' ≃ₐ[k] k') :=
    { toFun s := ⟨eT.symm ⟨s.val.left, s.property⟩, s.val.right⟩
      invFun p := ⟨⟨(eT p.left : GL ι k'), p.right⟩, (eT p.left).property⟩
      left_inv s := Subtype.ext (SemidirectProduct.ext
        (congrArg Subtype.val (eT.apply_symm_apply ⟨s.val.left, s.property⟩)) rfl)
      right_inv p := SemidirectProduct.ext (eT.symm_apply_apply p.left) rfl
      map_mul' a b' := SemidirectProduct.ext (eT.injective <| Subtype.ext <| by
        have hb : unitsLeftMulMatrix B (eT.symm ⟨b'.val.left, b'.property⟩) = b'.val.left :=
          congrArg Subtype.val (eT.apply_symm_apply _)
        have h1 := unitsLeftMulMatrix_baseChange_glMapMulAut b a.val.right
          (eT.symm ⟨b'.val.left, b'.property⟩)
        rw [hb] at h1; simp only [Subgroup.coe_mul, mul_left, map_mul, eT.apply_symm_apply]
        exact congrArg (a.val.left * ·) h1.symm) rfl }
  let ν : (k' ⊗[k] L)ˣ →* ℂˣ := θ.toUnitHom.comp (Units.map φ.toMonoidHom)
  let χP : P →* ℂˣ := (MonoidHom.normHom β ν).comp eP.toMonoidHom
  refine ⟨P, χP, fun _ ↦ Iff.rfl, fun u hu ↦ ?_, fun σ hσ x u hxr hxp ↦ ?_⟩
  · have hleft : eT.symm ⟨unitsLeftMulMatrix (b.baseChange k') u, hu⟩ = u := eT.symm_apply_apply u
    simp only [χP, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.normHom_apply,
      eP, MulEquiv.coe_mk, Equiv.coe_fn_mk, left_inl, hleft, ν, β, g, map_prod]; simp
  · have hpow : (eP x ^ orderOf σ).left = u := by
      rw [← map_pow]
      have hxpow : (x ^ orderOf σ : P).val = inl (unitsLeftMulMatrix B u) := by
        simpa only [Subgroup.coe_pow] using hxp
      simp only [eP, MulEquiv.coe_mk, Equiv.coe_fn_mk, hxpow, left_inl]
      exact eT.symm_apply_apply u
    simpa [χP, hpow, ν] using congrArg Units.val (MonoidHom.normHom_eq_map_left_pow_orderOf ν
      (zpowers_eq_top_of_range_eq_fixedPoints hσ) (s := eP x) hxr)

/-- **Shintani torus-induced character lift.** Let `k ⊆ k'` be finite fields, `K ⊇ k'` a field
with a multiplicative character `θ : MulChar K ℂ`, `L` a finite extension of `k` of degree `|ι|`,
and `φ : k' ⊗[k] L →ₐ[k'] K` a `k'`-algebra map. There is a character `Φ` of
`GalSemidirect k k' ι` that:
1. descends over `k` to `C_θ · μ` (`greenCuspidal K θ * moebius`);
2. descends over `k'` to every `X : HallAlgebra k'` whose rank-`|ι|` inner product with every `Y`
   equals the mean over `t ∈ (k' ⊗[k] L)ˣ` of
   `conj (θ (φ (∏ τ : k' ≃ₐ[k] k', (τ ⊗ 1) t))) * Y(t·)`. -/
theorem exists_torus_induced_descendsTo {k k' K L ι : Type*} [Field k] [Finite k] [Field k']
    [Fintype k'] [DecidableEq k'] [Algebra k k'] [Field K] [Algebra k K] [Algebra k' K]
    [IsScalarTower k k' K] [Field L] [Finite L] [Algebra k L] [Fintype ι] [DecidableEq ι]
    [Fintype (k' ⊗[k] L)ˣ]
    (hrank : Module.finrank k L = Fintype.card ι) (θ : MulChar K ℂ) (φ : k' ⊗[k] L →ₐ[k'] K) :
    ∃ Φ ∈ Set.range (FDRep.character : FDRep ℂ (GalSemidirect k k' ι) → _),
      DescendsTo Φ (fun c ↦ greenCuspidal (k := k) K θ c * moebius c) ∧
      ∀ X : HallAlgebra k',
        (∀ Y : HallAlgebra k',
          rankInner (Fintype.card ι) X Y =
            Finset.univ.expect fun t : (k' ⊗[k] L)ˣ ↦
              conj (θ (φ (∏ τ : k' ≃ₐ[k] k',
                  Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
                Y (ofEnd (Algebra.lmul k' (k' ⊗[k] L) t.val))) →
        DescendsTo Φ X := by
  classical
  let b : Basis ι k L := (Module.finBasis k L).reindex (Fintype.equivFinOfCardEq hrank.symm).symm
  let B : Basis ι k' (k' ⊗[k] L) := b.baseChange k'
  obtain ⟨P, χP, hP, hχ_inl, hχ_desc⟩ := exists_linearChar_galSemidirect_torus b θ φ
  let V : FDRep ℂ (GalSemidirect k k' ι) := indFDRep (FDRep.ofLinearCharacter χP)
  have hV_eq : V.character = P.indClassFun (fun s ↦ (χP s : ℂ)) := by
    rw [← Subgroup.indClassFun_ofFDRep_character]
    congr 1; funext s; simp [FDRep.char_ofLinearCharacter]
  have hχ_conj (y c : P) : (χP (c * y * c⁻¹) : ℂ) = (χP y : ℂ) := by
    simp [map_mul, map_inv, mul_inv_cancel_comm]
  have hB_adj (g h : GL ι k') (hg : g ∈ (unitsLeftMulMatrix B).range)
      (hh : (h : Matrix ι ι k') ∈ Algebra.adjoin k' {(g : Matrix ι ι k')}) :
      h ∈ (unitsLeftMulMatrix B).range :=
    (mem_range_unitsLeftMulMatrix_iff B h).mpr (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      ((mem_range_unitsLeftMulMatrix_iff B g).mp hg)) hh)
  refine ⟨V.character, ⟨V, rfl⟩, ?_, fun X hX ↦ ?_⟩
  · rw [hV_eq, descendsTo_iff_forall]; intro σ hσ s γ hs hγ
    let eL := MonoidHom.ofInjective (unitsLeftMulMatrix_injective b)
    let φL : L →ₐ[k] K := (φ.restrictScalars k).comp Algebra.TensorProduct.includeRight
    rw [toClassFunction_greenCuspidal_fun_mul_moebius_eq_indClassFun b φL θ]
    refine indClassFun_galSemidirect_eq_of_pow_orderOf hP hB_adj
      (mem_range_unitsLeftMulMatrix_baseChange_map_iff (algebraMap k k').injective b) hχ_conj
      (fun y c ↦ by simp [map_mul, map_inv, mul_inv_cancel_comm]) hσ (fun x δ hxr hxp ↦ ?_) hs hγ
    have hδ : (δ.val : GL ι k) = unitsLeftMulMatrix b (eL.symm δ) := by simp [eL]
    simpa [φL, eL] using hχ_desc σ hσ x (Units.map Algebra.TensorProduct.includeRight.toMonoidHom
      (eL.symm δ)) hxr (by rw [unitsLeftMulMatrix_baseChange_includeRight, ← hδ]; exact hxp)
  · rw [hV_eq, descendsTo_self_iff, toClassFunction_eq_indClassFun_of_rankInner_eq B
      (η := fun t ↦ θ (φ (∏ τ : k' ≃ₐ[k] k',
        Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val)))
      (fun y c ↦ by rw [mul_inv_cancel_comm]) X hX]
    funext x
    let eT := MonoidHom.ofInjective (unitsLeftMulMatrix_injective B)
    have h1_fix : Set.range (algebraMap k' k') = Function.fixedPoints (1 : k' ≃ₐ[k] k') := by
      ext a; simp [Function.IsFixedPt]
    have hid (g : GL ι k') : g.map (algebraMap k' k') = g := by ext i j; simp
    refine indClassFun_galSemidirect_eq_of_pow_orderOf (k₀ := k') hP hB_adj
      (fun g ↦ by rw [hid]) hχ_conj (fun y c ↦ by simp [map_mul, map_inv, mul_inv_cancel_comm])
      h1_fix (fun a δ _ hap ↦ ?_) rfl (by simp)
    have hδ : (δ.val : GL ι k') = unitsLeftMulMatrix B (eT.symm δ) :=
      (congrArg Subtype.val (eT.apply_symm_apply δ)).symm
    have ha : a = ⟨inl (unitsLeftMulMatrix B (eT.symm δ)), (hP _).mpr ⟨eT.symm δ, rfl⟩⟩ :=
      Subtype.ext (by simpa [hid, hδ] using hap)
    rw [ha, hχ_inl]

end TauCeti.HallAlgebra
