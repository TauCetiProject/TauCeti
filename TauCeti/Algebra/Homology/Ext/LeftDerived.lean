/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.Algebra.Homology.Ext.Basic

import TauCeti.Algebra.Homology.Functor.QuasiIso
import TauCeti.Algebra.Homology.Opposite
import TauCeti.CategoryTheory.Abelian.Projective.Ext

/-!
# Isomorphisms on left derived functors induce bijections on Ext

Let `T : 𝒜 ⥤ ℬ` be an additive functor between abelian categories, where `𝒜` has projective
resolutions, and let `E` be an injective object of `ℬ`. Suppose that `Y` is an object of `𝒜` such
that `Hom(-, Y)` is a retract of the functor `Hom(T -, E)`; for instance, `Y` may represent this
functor. If a morphism `α : X' ⟶ X` of `𝒜` induces an isomorphism `Lₙ T X' ⟶ Lₙ T X`, then it
induces a bijection `Extⁿ(X, Y) ⟶ Extⁿ(X', Y)`.

For `T = K ⊗ -` the hypothesis is that `α` induces an isomorphism on `Torₙ(K, -)`, and the
conclusion concerns those `Y` which are summands of duals of `K`.

## Main results

* `CategoryTheory.Abelian.Ext.precomp_mk₀_bijective_of_isIso_leftDerived_map`

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Chapter VI, §5,
  for the duality between `Tor` and `Ext` behind this comparison.
-/

public section

open CategoryTheory Limits Opposite HomologicalComplex

universe t v

namespace CategoryTheory.Abelian.Ext

variable {𝒜 ℬ : Type*} [Category.{v} 𝒜] [Abelian 𝒜] [Category.{v} ℬ] [Abelian ℬ]

/-- **An isomorphism on a left derived functor gives a bijection on Ext.** Let `T : 𝒜 ⥤ ℬ` be an
additive functor of `k`-linear abelian categories, `E` an injective object of `ℬ` and `Y` an object
of `𝒜` such that `Hom(-, Y)` is a retract of `Hom(T -, E)`. If `α : X' ⟶ X` induces an isomorphism
on the `n`-th left derived functor of `T`, then precomposition with `α` is a bijection
`Extⁿ(X, Y) ⟶ Extⁿ(X', Y)`. -/
theorem precomp_mk₀_bijective_of_isIso_leftDerived_map [HasProjectiveResolutions 𝒜]
    [HasExt.{t} 𝒜] {k : Type*} [Ring k] [Linear k 𝒜] [Linear k ℬ] (T : 𝒜 ⥤ ℬ) [T.Additive] (E : ℬ)
    [Injective E] {Y : 𝒜} (r : Retract ((linearYoneda k 𝒜).obj Y) (T.op ⋙ (linearYoneda k ℬ).obj E))
    {X X' : 𝒜} (α : X' ⟶ X) (n : ℕ) [IsIso ((T.leftDerived n).map α)] :
    Function.Bijective ((mk₀.{t} α).precomp Y (zero_add n)) := by
  let P' := projectiveResolution X'
  let P := projectiveResolution X
  have hφ₀ := ProjectiveResolution.lift_commutes_zero α P' P
  let φ : ProjectiveResolution.Hom P' P α :=
    ⟨ProjectiveResolution.lift α P' P, by simpa only [ChainComplex.single₀_map_f_zero] using hφ₀⟩
  let G := T.op ⋙ (linearYoneda k ℬ).obj E
  -- `Lₙ T α` is the map induced by `T φ` on homology,
  have hT : IsIso (homologyMap ((T.mapHomologicalComplex (.down ℕ)).map φ.hom) n) := by
    have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality α P' P φ.hom hφ₀ T n
    rw [← Iso.inv_comp_eq] at h
    exact (h ▸ inferInstance :
      IsIso ((T.mapHomologicalComplex (.down ℕ) ⋙ homologyFunctor ℬ (.down ℕ) n).map φ.hom))
  -- so the exact functor `Hom(-, E)` turns `T φ` into a quasi-isomorphism in degree `n`,
  have hG : QuasiIsoAt ((G.mapHomologicalComplex _).map ((opFunctor 𝒜 _).map φ.hom.op)) n := by
    have h := opHomologyCompIso_naturality_complex (Iso.refl G) φ.hom n
    rw [← Iso.inv_comp_eq] at h
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).2 (h ▸ inferInstance)
  -- and so does its retract `Hom(-, Y)`, which computes `Extⁿ(-, Y)`.
  have hY := (quasiIsoAt_iff_isIso_homologyMap _ n).1
    (r.quasiIsoAt_map ((opFunctor 𝒜 (.down ℕ)).map φ.hom.op) n)
  have h : P'.homologyLinearYonedaEquiv (k := k) (Y := Y) n ∘ homologyMap
      ((((linearYoneda k 𝒜).obj Y).mapHomologicalComplex _).map ((opFunctor _ _).map φ.hom.op)) n =
      (mk₀ α).precomp Y (zero_add n) ∘ P.homologyLinearYonedaEquiv (k := k) (Y := Y) n :=
    funext fun x ↦ P.homologyLinearYonedaEquiv_naturality P' φ n x
  rw [← Function.Bijective.of_comp_iff _
    (P.homologyLinearYonedaEquiv (k := k) (Y := Y) n).bijective, ← h]
  exact (P'.homologyLinearYonedaEquiv n).bijective.comp (ConcreteCategory.bijective_of_isIso _)

end CategoryTheory.Abelian.Ext
