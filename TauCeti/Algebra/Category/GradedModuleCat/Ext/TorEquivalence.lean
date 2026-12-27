/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Free
public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.Basic
public import TauCeti.Algebra.Homology.Ext.EquivFor.Basic
public import TauCeti.RingTheory.GradedAlgebra.PositivePart

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Category.GradedModuleCat.Products
import TauCeti.Algebra.Category.GradedModuleCat.Truncation
import TauCeti.Algebra.Homology.Ext.EquivFor.Coefficient
import TauCeti.Algebra.Homology.Ext.LeftDerived
import TauCeti.CategoryTheory.Preadditive.Projective.Replete

/-!
# Tor-equivalences of graded modules are Ext-equivalences

Let `A` be a connected graded algebra over a field `k`: it vanishes in negative degrees and its
degree-zero piece is `k · 1`. A map `f : L ⟶ M` of graded left `A`-modules is a
*`Tor`-equivalence* if it induces isomorphisms `Torₙ^A(k, L) ⟶ Torₙ^A(k, M)` for all `n`, where `k`
is the right `A`-module on which the elements of positive degree act by zero. This file proves that
a `Tor`-equivalence induces bijections `Extⁿ(M, N) ⟶ Extⁿ(L, N)` in the category of graded modules,
for all `n` and every graded module `N` that vanishes below some degree. In degree zero this says
that every graded map `L ⟶ N` factors uniquely through `f`. No boundedness is assumed of `L` and
`M`, and no finiteness of any of the modules.

The shifts `N{j}` of a bounded-below module are bounded below, so the statement covers the bigraded
groups `Extⁿ(M, N{j})`. Likewise `Torₙ^A(k, L)` is formed here without recording its internal
grading, and a graded map induces an isomorphism on it if and only if it does so in every internal
degree. Instead of `k` one can use any nonzero right `A`-module killed by the elements of positive
degree, so the theorem applies to any model of the trivial module.

That `N` is bounded below cannot be dropped. For `A = k[x]` with `x` in degree one, `x` acts
invertibly on `M = k[x, x⁻¹]` and by zero on `k`, so `Torₙ^A(k, M) = 0` for all `n` and `0 ⟶ M` is a
`Tor`-equivalence, but `Hom(M, M)` is not zero.

## Main results

* `TauCeti.GradedModuleCat.isExtEquivFor_of_isIso_balancedTor_map`: a `Tor`-equivalence is an
  `Ext`-equivalence for every bounded-below graded module.
* `TauCeti.GradedModuleCat.bijective_precomp_gradedExt_of_isIso_balancedTor_map`: the bigraded form,
  with the shifts of the coefficient module.
* `TauCeti.GradedModuleCat.existsUnique_comp_eq_of_isIso_balancedTor_map`: graded maps into a
  bounded-below graded module extend uniquely along a `Tor`-equivalence.

## Implementation notes

If `N` is concentrated in a single degree, then `Hom(-, N)` is a natural direct summand of
`Hom_k(k ⊗_A -, N)`, since a `k`-linear map `φ : k ⊗_A P ⟶ N` gives the graded map which is
`p ↦ φ (1 ⊗ p)` in the degree of `N` and zero elsewhere. As `N` is injective over `k`, the claim for
`N` follows from the duality between left derived functors and `Ext`
(`CategoryTheory.Abelian.Ext.precomp_mk₀_bijective_of_isIso_leftDerived_map`). A general
bounded-below module is built from modules concentrated in a single degree by extensions and by
limits of towers of epimorphisms (`TauCeti.GradedModuleCat.prop_of_boundedBelow`), and both
operations preserve the claim.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Proposition 1.2, for modules over the Steenrod algebra
  and `N` bounded below and of finite type.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Doc. Math. 17 (2012),
  861–909, Definition 3.2, Proposition 3.3 and Corollary 3.5, where this result is recalled and
  applied to the Singer construction.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Abelian Limits MulOpposite

universe w v uk uA

variable {k : Type uk} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

section Concentrated

variable (hneg : ∀ p < 0, 𝒜 p = ⊥) (h₀ : 𝒜 0 ≤ k ∙ (1 : A)) {K : ModuleCat.{v} Aᵐᵒᵖ}
  (hK : ∀ a ∈ positivePart 𝒜, ∀ x : K, op a • x = 0) {N : GradedModuleCat.{v} 𝒜} {d : ℤ}
  (hN : ∀ q, q ≠ d → N.grading.piece q = ⊥)

include hneg h₀ hK hN in
/-- Over a connected graded algebra, an element acts by the same scalar on a right module killed
by the positive part and on a graded module concentrated in a single degree. -/
private theorem exists_smul_eq (a : A) : ∃ c : k,
    (∀ x : K, op a • x = algebraMap k Aᵐᵒᵖ c • x) ∧ ∀ y : N, a • y = c • y := by
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem_positivePart hneg h₀ a
  refine ⟨c, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [← sub_eq_zero, ← sub_smul, MulOpposite.algebraMap_apply, ← MulOpposite.op_sub]
    exact hK _ hc x
  · rw [← algebraMap_smul A c y, ← sub_eq_zero, ← sub_smul,
      smul_eq_decompose_zero_smul_of_concentrated hN, mem_positivePart_iff.1 hc 0 le_rfl, zero_smul]

/-- The functor `K ⊗_A -` on graded modules. -/
private abbrev tensorFunctor (K : ModuleCat.{v} Aᵐᵒᵖ) : GradedModuleCat.{v} 𝒜 ⥤ ModuleCat.{v} k :=
  toModuleCat ⋙ (BalancedTensorProduct.functor k A).obj K

include hneg h₀ hK hN in
/-- For `x₀` in `K` nonzero there is a map `K ⊗_A N ⟶ N` sending `x₀ ⊗ y` to `y`, namely
`x ⊗ y ↦ l x • y` for a linear functional `l` on `K` with `l x₀ = 1`. -/
private theorem exists_contract {x₀ : K} (hx₀ : x₀ ≠ 0) :
    letI := BalancedTensorProduct.moduleRight k K
    letI := BalancedTensorProduct.moduleLeft k (toModuleCat.obj N)
    ∃ μ : (tensorFunctor K).obj N ⟶ ModuleCat.of k N,
      ∀ y : toModuleCat.obj N, μ (BalancedTensorProduct.tmul k A x₀ y) = y := by
  let := BalancedTensorProduct.moduleRight k K
  let := BalancedTensorProduct.moduleLeft k (toModuleCat.obj N)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hx₀
  -- the identity of `N`, from the scalar action through `A` to the given one
  let e : toModuleCat.obj N →ₗ[k] N :=
    { toFun y := y
      map_add' _ _ := rfl
      map_smul' c y := (BalancedTensorProduct.moduleLeft_smul k (toModuleCat.obj N) c y).trans
        (algebraMap_smul (M := N) A c y) }
  refine ⟨ModuleCat.ofHom <| BalancedTensorProduct.lift
    (((LinearMap.lsmul k N).comp l).compl₂ e) fun a x y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨c, hx, hy⟩ := exists_smul_eq hneg h₀ hK hN a
    have hx' : op a • x = c • x :=
      (hx x).trans (BalancedTensorProduct.moduleRight_smul k K c x).symm
    have hy' : e (a • y) = c • e y := hy y
    simp [hx', hy', smul_smul]
  · refine (BalancedTensorProduct.lift_tmul _ _ x₀ y).trans ?_
    rw [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.lsmul_apply, hl, one_smul]
    rfl

/-- For `x₀` in `K` and a map `φ : K ⊗_A M ⟶ N`, the `A`-linear map `M ⟶ N`, `m ↦ φ (x₀ ⊗ m)`. -/
private def evalAt (x₀ : K) {M : ModuleCat.{v} A}
    (φ : ((BalancedTensorProduct.functor k A).obj K).obj M ⟶ ModuleCat.of k N) : M →ₗ[A] N :=
  letI := BalancedTensorProduct.moduleRight k K
  letI := BalancedTensorProduct.moduleLeft k M
  letI ψ : BalancedTensorProduct k A K M →ₗ[k] N := φ.hom
  { toFun m := ψ (BalancedTensorProduct.tmul k A x₀ m)
    map_add' m m' := by rw [BalancedTensorProduct.tmul_add, map_add]
    map_smul' a m := by
      obtain ⟨c, hx, hy⟩ := exists_smul_eq hneg h₀ hK hN a
      have hx' : op a • x₀ = c • x₀ :=
        (hx x₀).trans (BalancedTensorProduct.moduleRight_smul k K c x₀).symm
      rw [← BalancedTensorProduct.balance, hx', BalancedTensorProduct.smul_tmul, map_smul]
      exact (hy _).symm }

private theorem evalAt_apply (x₀ : K) {M : ModuleCat.{v} A}
    (φ : ((BalancedTensorProduct.functor k A).obj K).obj M ⟶ ModuleCat.of k N) (m : M) :
    letI := BalancedTensorProduct.moduleRight k K
    letI := BalancedTensorProduct.moduleLeft k M
    evalAt hneg h₀ hK hN x₀ φ m = φ (BalancedTensorProduct.tmul k A x₀ m) :=
  rfl

/-- The degree-zero part of `p ↦ φ (x₀ ⊗ p)`, for `x₀` in `K` and a map `φ : K ⊗_A P ⟶ N`. -/
private def gradedEvalAt (x₀ : K) {P : GradedModuleCat.{v} 𝒜}
    (φ : (tensorFunctor K).obj P ⟶ ModuleCat.of k N) : P ⟶ N :=
  ofHom (P.grading.homogeneousPartOfGradedSMul N.grading 𝒜 (evalAt hneg h₀ hK hN x₀ φ) 0)
    (P.grading.isHomogeneous_homogeneousPartOfGradedSMul _ 𝒜 _ 0)

/-- `gradedEvalAt` is additive in the map out of the tensor product. -/
private theorem gradedEvalAt_add (x₀ : K) {P : GradedModuleCat.{v} 𝒜}
    (φ φ' : (tensorFunctor K).obj P ⟶ ModuleCat.of k N) :
    gradedEvalAt hneg h₀ hK hN x₀ (φ + φ') =
      gradedEvalAt hneg h₀ hK hN x₀ φ + gradedEvalAt hneg h₀ hK hN x₀ φ' := by
  have h : evalAt hneg h₀ hK hN x₀ (φ + φ') =
      evalAt hneg h₀ hK hN x₀ φ + evalAt hneg h₀ hK hN x₀ φ' := LinearMap.ext fun m ↦ by
    rw [LinearMap.add_apply, evalAt_apply, evalAt_apply, evalAt_apply]
    -- `rw [ModuleCat.hom_add]` cannot fire here: a pure tensor is an element of
    -- `(tensorFunctor K).obj P` only after unfolding the functor.
    exact (LinearMap.congr_fun (ModuleCat.hom_add φ φ') _).trans
      (LinearMap.add_apply φ.hom φ'.hom _)
  refine hom_ext ?_
  rw [hom_add, gradedEvalAt, hom_ofHom, h]
  exact P.grading.homogeneousPartOfGradedSMul_add N.grading 𝒜 _ _ 0

/-- `gradedEvalAt` is natural in the graded module. -/
private theorem gradedEvalAt_comp (x₀ : K) {P Q : GradedModuleCat.{v} 𝒜} (f : Q ⟶ P)
    (φ : (tensorFunctor K).obj P ⟶ ModuleCat.of k N) :
    gradedEvalAt hneg h₀ hK hN x₀ ((tensorFunctor K).map f ≫ φ) =
      f ≫ gradedEvalAt hneg h₀ hK hN x₀ φ := by
  have h : evalAt hneg h₀ hK hN x₀ ((tensorFunctor K).map f ≫ φ) =
      (evalAt hneg h₀ hK hN x₀ φ).comp f.hom := LinearMap.ext fun q ↦
    (evalAt_apply hneg h₀ hK hN x₀ _ q).trans <|
      (congrArg φ (BalancedTensorProduct.tensorHom_tmul k (𝟙 K) (toModuleCat.map f) x₀ q)).trans
        (evalAt_apply hneg h₀ hK hN x₀ φ (f.hom q)).symm
  refine hom_ext ?_
  rw [hom_comp, gradedEvalAt, hom_ofHom, h]
  exact Q.grading.homogeneousPartOfGradedSMul_comp P.grading 𝒜 N.grading _ 0 f.isHomogeneous

include hneg h₀ hK hN in
/-- For `x₀` in `K` nonzero, the identity of `N` is `y ↦ μ (x₀ ⊗ y)` for some map
`μ : K ⊗_A N ⟶ N`. -/
private theorem exists_gradedEvalAt_eq_id {x₀ : K} (hx₀ : x₀ ≠ 0) :
    ∃ μ : (tensorFunctor K).obj N ⟶ ModuleCat.of k N,
      gradedEvalAt hneg h₀ hK hN x₀ μ = 𝟙 N := by
  obtain ⟨μ, hμ⟩ := exists_contract hneg h₀ hK hN hx₀
  have h : evalAt hneg h₀ hK hN x₀ μ = LinearMap.id := LinearMap.ext fun y ↦
    (evalAt_apply hneg h₀ hK hN x₀ μ y).trans (hμ y)
  refine ⟨μ, hom_ext ?_⟩
  rw [gradedEvalAt, hom_ofHom, h, hom_id]
  exact N.grading.homogeneousPartOfGradedSMul_eq_self N.grading 𝒜 _ 0 (𝟙 N : N ⟶ N).isHomogeneous

/-- For `N` concentrated in a single degree, the functor `Hom(-, N)` on graded modules is a retract
of `Hom_k(K ⊗_A -, N)`. -/
private def linearYonedaRetract {x₀ : K} (hx₀ : x₀ ≠ 0) :
    Retract ((linearYoneda ℤ (GradedModuleCat.{v} 𝒜)).obj N)
      ((tensorFunctor K).op ⋙ (linearYoneda ℤ (ModuleCat.{v} k)).obj (ModuleCat.of k N)) :=
  let μ := (exists_gradedEvalAt_eq_id hneg h₀ hK hN hx₀).choose
  have hμ : gradedEvalAt hneg h₀ hK hN x₀ μ = 𝟙 N :=
    (exists_gradedEvalAt_eq_id hneg h₀ hK hN hx₀).choose_spec
  { i :=
      { app P := ModuleCat.ofHom (AddMonoidHom.mk' (fun g ↦ (tensorFunctor K).map g ≫ μ)
          fun g g' ↦ by rw [Functor.map_add, Preadditive.add_comp]).toIntLinearMap
        naturality P Q f := by
          ext g
          exact (congrArg (· ≫ μ) ((tensorFunctor K).map_comp f.unop g)).trans
            (Category.assoc _ _ _) }
    r :=
      { app P := ModuleCat.ofHom (AddMonoidHom.mk' (gradedEvalAt hneg h₀ hK hN x₀)
          (gradedEvalAt_add hneg h₀ hK hN x₀)).toIntLinearMap
        naturality P Q f := by
          ext φ
          exact gradedEvalAt_comp hneg h₀ hK hN x₀ f.unop φ }
    retract := by
      ext P g
      exact (gradedEvalAt_comp hneg h₀ hK hN x₀ g μ).trans
        ((congrArg (g ≫ ·) hμ).trans (Category.comp_id g)) }

end Concentrated

section Main

variable [HasExt.{w} (GradedModuleCat.{max uA v} 𝒜)] (hneg : ∀ p < 0, 𝒜 p = ⊥)
  (h₀ : 𝒜 0 ≤ k ∙ (1 : A)) {K : ModuleCat.{max uA v} Aᵐᵒᵖ} [Nontrivial K]
  (hK : ∀ a ∈ positivePart 𝒜, ∀ x : K, op a • x = 0) {L M : GradedModuleCat.{max uA v} 𝒜}
  {f : L ⟶ M} (hf : ∀ n, IsIso (((BalancedTor k A n).obj K).map (toModuleCat.map f)))

include hneg h₀ hK hf

/-- A `Tor`-equivalence is an `Ext`-equivalence for every graded module concentrated in a single
degree. -/
private theorem isExtEquivFor_of_concentrated {N : GradedModuleCat.{max uA v} 𝒜} {d : ℤ}
    (hN : ∀ q, q ≠ d → N.grading.piece q = ⊥) : IsExtEquivFor.{w} N f := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : K)
  have : Module.Injective k N := Module.injective_of_isSemisimpleRing k N
  have : Injective (ModuleCat.of k N) := Module.injective_object_of_injective_module k N
  refine (isExtEquivFor_iff f).2 fun n ↦ ?_
  -- the left derived functors of `K ⊗_A -` on graded modules are `Torₙ^A(K, -)`
  have : IsIso (((tensorFunctor K).leftDerived n).map f) :=
    (NatIso.isIso_map_iff (Functor.leftDerivedPrecompIso toModuleCat (Iso.refl _) n) f).1 (hf n)
  exact Ext.precomp_mk₀_bijective_of_isIso_leftDerived_map (tensorFunctor K) (ModuleCat.of k N)
    (linearYonedaRetract hneg h₀ hK hN hx₀) f n

/-- **`Tor`-equivalences are `Ext`-equivalences for bounded-below modules.** Let `A` be a connected
graded algebra over a field `k` and `K` a nonzero right `A`-module killed by the elements of
positive degree, for instance `K = k`. If a map `f : L ⟶ M` of graded modules induces isomorphisms
`Torₙ^A(K, L) ⟶ Torₙ^A(K, M)` for all `n`, then it induces bijections `Extⁿ(M, N) ⟶ Extⁿ(L, N)` for
all `n` and every graded module `N` which vanishes below some degree. -/
theorem isExtEquivFor_of_isIso_balancedTor_map (N : GradedModuleCat.{max uA v} 𝒜) {b : ℤ}
    (hN : ∀ p < b, N.grading.piece p = ⊥) : IsExtEquivFor.{w} N f :=
  have := IsReplete.of_enoughProjectives (C := GradedModuleCat.{max uA v} 𝒜)
  prop_of_boundedBelow hneg (fun N ↦ IsExtEquivFor.{w} N f)
    (fun _ _ hN ↦ isExtEquivFor_of_concentrated hneg h₀ hK hf hN)
    (fun hc hF h ↦ isExtEquivFor_of_isLimit_tower hc hF h) N hN

/-- **`Tor`-equivalences and bigraded `Ext`.** Let `A` be a connected graded algebra over a field
`k` and `K` a nonzero right `A`-module killed by the elements of positive degree. If a map
`f : L ⟶ M` of graded modules induces isomorphisms `Torₙ^A(K, L) ⟶ Torₙ^A(K, M)` for all `n`, then
it induces bijections `Extⁿ(M, N{j}) ⟶ Extⁿ(L, N{j})` for all `n` and `j` and every graded module
`N` which vanishes below some degree. -/
theorem bijective_precomp_gradedExt_of_isIso_balancedTor_map (N : GradedModuleCat.{max uA v} 𝒜)
    {b : ℤ} (hN : ∀ p < b, N.grading.piece p = ⊥) (n : ℕ) (j : ℤ) :
    Function.Bijective ((Ext.mk₀ f).precomp (((shift 𝒜) ^ j).functor.obj N) (zero_add n) :
      GradedExt.{w} (shift 𝒜) M N n j → GradedExt.{w} (shift 𝒜) L N n j) := by
  refine (isExtEquivFor_of_isIso_balancedTor_map hneg h₀ hK hf _ (b := b + j)
    fun p hp ↦ ?_).bijective n
  have e := (shiftPowIso 𝒜 j).app N
  refine piece_eq_bot_of_surjective e.inv ((epi_iff_surjective e.inv).1 inferInstance) p ?_
  simpa [sub_eq_add_neg] using hN (p - j) (by omega)

omit [HasExt.{w} (GradedModuleCat.{max uA v} 𝒜)] in
/-- **Unique extension along `Tor`-equivalences.** Let `A` be a connected graded algebra over a
field `k` and `K` a nonzero right `A`-module killed by the elements of positive degree. If a map
`f : L ⟶ M` of graded modules induces isomorphisms `Torₙ^A(K, L) ⟶ Torₙ^A(K, M)` for all `n`, then
every graded map from `L` to a graded module which vanishes below some degree factors uniquely
through `f`. -/
theorem existsUnique_comp_eq_of_isIso_balancedTor_map {N : GradedModuleCat.{max uA v} 𝒜} {b : ℤ}
    (hN : ∀ p < b, N.grading.piece p = ⊥) (u : L ⟶ N) : ∃! g : M ⟶ N, f ≫ g = u :=
  have := hasExt_of_enoughProjectives.{max uA v} (GradedModuleCat.{max uA v} 𝒜)
  have h := isExtEquivFor_of_isIso_balancedTor_map.{max uA v} hneg h₀ hK hf N hN
  h.bijective_precomp.existsUnique u

end Main

end TauCeti.GradedModuleCat
