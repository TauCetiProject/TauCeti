/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothSingular.Homotopy
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator

/-!
# Integration over smooth prisms

Let `F : ℝ × M → N` be a smooth map, a homotopy from `f = F (0, ·)` to `g = F (1, ·)`. Its smooth
prism operator `P` (`ContMDiff.smoothSingularChainHomotopyOfRealProd`) is a chain homotopy from the
chain map of `f` to that of `g`, sending a smooth singular `n`-simplex to minus the alternating sum
of the `n + 1` simplices triangulating its prism under `F`
(`SSet.Homotopy.ιChainComplex_chainComplexMap_hom`). Let `Φ (x, t) = F (t, x)` be the restriction of
`F` to the cylinder `M × [0, 1]` and `h` the homotopy operator `∫₀¹ ι_(∂ₜ) · dt` of the cylinder
(`TauCeti.homotopyOperator`). This file proves the **prism formula**: for a closed `C¹` form `φ` on
`N` and a smooth singular cycle `z` of `M`,

`∫_(P z) φ = -∫_z h (Φ^* φ)`

(`TauCeti.integrationCochain_smoothSingularChainHomotopyOfRealProd_hom_iCycles`). It compares the
chain homotopy of smooth singular chains with the cochain homotopy of forms, and is the input of the
homotopy formula for differential characters.

## Proof

By naturality of the prism operator (`ContMDiff.smoothSingularChainHomotopyOfRealProd_comp_hom`),
the prism of `z` under `F` is the image under `F` of its prism under the identity of `ℝ × M`, a
homotopy from `i₀ x = (0, x)` to `i₁ x = (1, x)`; so it suffices to treat a closed form `ψ = F^* φ`
on `ℝ × M` and the identity. The homotopy `G ((r, x), s) = (s r, x)` contracts `ℝ × M` onto the
slice at `0`, so `ψ = dβ + c₀^* ψ` with `β = h (G^* ψ)` and `c₀ (r, x) = (0, x)`.

* A homotopy constant in time, such as `c₀` composed with the identity homotopy, has degenerate
  prism simplices, so every form integrates to zero over its prisms
  (`ContMDiff.smoothSingularChainHomotopyOfRealProd_hom_comp_integrationCochain_eq_zero`). Hence
  the prism of `z` integrates `c₀^* ψ` to zero.
* The boundary of the prism of `z` is `i₀ z - i₁ z`, so by Stokes' theorem the prism integrates
  `dβ` to `∫_z i₀^* β - ∫_z i₁^* β`.
* On the cylinder side `h (j^* c₀^* ψ) = 0` for `j (x, t) = (t, x)`, as `c₀ ∘ j` is constant in
  time, and `h (j^* dβ) = i₁^* β - i₀^* β - d (h (j^* β))` by the cochain-homotopy identity, or in
  degree zero by the fundamental theorem of calculus; the last term integrates to zero over the
  cycle `z`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, section Homotopy Invariance,
  and Chapter 18, proof of Theorem 18.7 (the prism operator).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, §4 (the homotopy
  operator).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite Set HomologicalComplex
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : Type} [Ring R] [Module R V]
  {f g : M → N} {F : ℝ × M → N}

namespace ContMDiff

open TauCeti

/-- **The prism of a homotopy constant in time integrates to zero.** If the smooth homotopy `F`
does not depend on time, `F (t, x) = f x`, then every prism simplex of its smooth prism operator is
degenerate, so every form integrates to zero over the prism of every chain. -/
theorem smoothSingularChainHomotopyOfRealProd_hom_comp_integrationCochain_eq_zero
    (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (h₀ : ∀ x, F (0, x) = f x) (h₁ : ∀ x, F (1, x) = g x)
    (hFf : ∀ p, F p = f p.2) {n : ℕ} (α : RoughForm J N V (n + 1)) :
    (hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of R R)).hom n (n + 1) ≫
      integrationCochain α = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [smoothSingularChainHomotopyOfRealProd_hom, smoothSingularChainHomotopy_def,
    SSet.Homotopy.ιChainComplex_chainComplexMap_hom_assoc, comp_zero, Preadditive.neg_comp,
    Preadditive.sum_comp, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Preadditive.zsmul_comp, SSet.Homotopy.toSimplicialObjectHomotopy_h_apply,
    smoothSingularSubcomplexHomotopy_h_eq_fst_comp _ _ _ _ _ hFf]
  refine smul_eq_zero_of_right _ (ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_))
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, integrationCochain_ιChainComplex, NatTrans.comp_app,
    ConcreteCategory.comp_apply, SmoothSimplex.integral_smoothSingularSubcomplexMap_app]
  -- The prism simplex is the image under `f` of the degeneracy `s_k σ`.
  exact smul_eq_zero_of_right _ (SmoothSimplex.integral_σ σ k _)

end ContMDiff

namespace TauCeti

variable (I M R) in
/-- The smooth prism operator of the identity homotopy of `ℝ × M`, from the slice at `0` to the
slice at `1`. -/
private abbrev idPrism :=
  (contMDiff_id : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (id : ℝ × M → ℝ × M)
    ).smoothSingularChainHomotopyOfRealProd (f := fun x ↦ ((0 : ℝ), x))
      (g := fun x ↦ ((1 : ℝ), x)) (fun _ ↦ rfl) (fun _ ↦ rfl) (ModuleCat.of R R)

/-- The prism of a chain under the identity homotopy of `ℝ × M` integrates a form pulled back
along `c₀ (r, x) = (0, x)` to zero: its image under `c₀` is the prism under a homotopy constant in
time. -/
private theorem integrationCochain_mpullback_prodMk_zero_hom_id {n : ℕ}
    (α : RoughForm (𝓘(ℝ).prod I) (ℝ × M) V (n + 1))
    (c : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).X n) :
    (integrationCochain (R := R) (mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (fun p : ℝ × M ↦ ((0 : ℝ), p.2)) α)).hom
        (((idPrism I M R).hom n (n + 1)).hom c) = 0 := by
  have hc₀ : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ fun p : ℝ × M ↦ ((0 : ℝ), p.2) :=
    contMDiff_const.prodMk contMDiff_snd
  have hzero := ContMDiff.smoothSingularChainHomotopyOfRealProd_hom_comp_integrationCochain_eq_zero
    (R := R) (hc₀.comp contMDiff_id) (f := (fun p : ℝ × M ↦ ((0 : ℝ), p.2)) ∘
      fun x ↦ ((0 : ℝ), x)) (g := (fun p : ℝ × M ↦ ((0 : ℝ), p.2)) ∘ fun x ↦ ((1 : ℝ), x))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) α
  rw [ContMDiff.smoothSingularChainHomotopyOfRealProd_comp_hom contMDiff_id hc₀
    (f := fun x ↦ ((0 : ℝ), x)) (g := fun x ↦ ((1 : ℝ), x)) (fun _ ↦ rfl) (fun _ ↦ rfl)] at hzero
  rw [← integrationCochain_chainComplexMap_apply hc₀ α]
  exact congrArg (fun u ↦ u.hom c) hzero

/-- The homotopy operator kills a form pulled back along `c₀ (r, x) = (0, x)` to the cylinder by
`j (x, t) = (t, x)`, since `c₀ ∘ j` is constant in time. -/
private theorem homotopyOperator_mpullback_mpullback_prodMk_zero {k : ℕ}
    (α : RoughForm (𝓘(ℝ).prod I) (ℝ × M) V (k + 1)) :
    homotopyOperator (mpullback (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I)
      (fun p : M × Icc (0 : ℝ) 1 ↦ ((p.2 : ℝ), p.1))
        (mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (fun p : ℝ × M ↦ ((0 : ℝ), p.2)) α)) = 0 := by
  have hj : MDifferentiable (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I)
      fun p : M × Icc (0 : ℝ) 1 ↦ ((p.2 : ℝ), p.1) :=
    contMDiff_subtypeVal_snd_prodMk_fst.mdifferentiable (n := 1) one_ne_zero
  have hc₀ : MDifferentiable (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) fun p : ℝ × M ↦ ((0 : ℝ), p.2) :=
    (contMDiff_const.prodMk contMDiff_snd).mdifferentiable (n := 1) one_ne_zero
  rw [← mpullback_comp hj hc₀]
  exact funext fun x ↦ homotopyOperator_mpullback_apply_eq_zero (fun _ ↦ rfl) α

section HomotopyOperator

variable [IsManifold I 2 M] [CompleteSpace V]

/-- Integrating the homotopy operator of an exact form over a cycle: for a homotopy
`Φ : M × [0, 1] → N` and a `C¹` `n`-form `θ` on `N`, the integral of `h (Φ^* dθ)` over a cycle `z`
is that of `Φ (·, 1)^* θ - Φ (·, 0)^* θ`. -/
private theorem integrationCochain_homotopyOperator_mpullback_mextDeriv_iCycles
    [IsManifold J 2 N] {Φ : M × Icc (0 : ℝ) 1 → N} (hΦ : ContMDiff (I.prod (𝓡∂ 1)) J 2 Φ) {n : ℕ}
    {θ : RoughForm J N V n} (hθ : IsSmoothForm J 1 θ)
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).cycles n) :
    (integrationCochain (R := R) (homotopyOperator
      (mpullback (I.prod (𝓡∂ 1)) J Φ (mextDeriv θ)))).hom
        ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
          z) =
      (integrationCochain (R := R) (mpullback I J (fun x ↦ Φ (x, 1)) θ)).hom
          ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
            z) -
        (integrationCochain (R := R) (mpullback I J (fun x ↦ Φ (x, 0)) θ)).hom
          ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
            z) := by
  have hslice (c : Icc (0 : ℝ) 1) : ContMDiff I J 2 fun x ↦ Φ (x, c) :=
    hΦ.comp (contMDiff_id.prodMk contMDiff_const)
  have h₁ : IsSmoothForm I 0 (mpullback I J (fun x ↦ Φ (x, 1)) θ) :=
    (hθ.of_le (by simp)).mpullback ((hslice 1).of_le (by norm_num))
  have h₀ : IsSmoothForm I 0 (mpullback I J (fun x ↦ Φ (x, 0)) θ) :=
    (hθ.of_le (by simp)).mpullback ((hslice 0).of_le (by norm_num))
  cases n with
  | zero =>
    rw [homotopyOperator_mpullback_mextDeriv_eq_sub hΦ hθ, integrationCochain_sub h₁ h₀,
      ModuleCat.hom_sub, LinearMap.sub_apply]
  | succ m =>
    -- `h (Φ^* dθ) = Φ (·, 1)^* θ - Φ (·, 0)^* θ - d (h (Φ^* θ))`, and `d (h (Φ^* θ))` integrates to
    -- zero over the cycle `z` by Stokes' theorem.
    have : IsManifold I ((1 : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := 2) (by norm_num)
    have hK : IsSmoothForm I 1 (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) J Φ θ)) :=
      (hθ.mpullback (hΦ.of_le (by norm_num))).homotopyOperator
    have key := mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv hΦ hθ
    rw [← eq_sub_iff_add_eq'] at key
    have h₁₀ : IsSmoothForm I 0
        (mpullback I J (fun x ↦ Φ (x, 1)) θ - mpullback I J (fun x ↦ Φ (x, 0)) θ) := by
      rw [sub_eq_add_neg]
      exact h₁.add h₀.neg
    rw [key, integrationCochain_sub h₁₀ (isSmoothForm_mextDeriv hK (by simp)),
      integrationCochain_sub h₁ h₀, ModuleCat.hom_sub, LinearMap.sub_apply,
      ← integrationCochain_d_apply hK]
    simp

/-- A closed `C¹` form `ψ` on `ℝ × M` differs from its pullback along `c₀ (r, x) = (0, x)` by the
exterior derivative of a `C¹` form: the homotopy `((r, x), s) ↦ (s r, x)` contracts `ℝ × M` onto
the slice at `0`. -/
private theorem exists_eq_mextDeriv_add_mpullback_prodMk_zero {n : ℕ}
    {ψ : RoughForm (𝓘(ℝ).prod I) (ℝ × M) V (n + 1)} (hψ : IsSmoothForm (𝓘(ℝ).prod I) 1 ψ)
    (hdψ : mextDeriv ψ = 0) :
    ∃ β : RoughForm (𝓘(ℝ).prod I) (ℝ × M) V n, IsSmoothForm (𝓘(ℝ).prod I) 1 β ∧
      ψ = mextDeriv β + mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
        (fun p : ℝ × M ↦ ((0 : ℝ), p.2)) ψ := by
  have hG : ContMDiff ((𝓘(ℝ).prod I).prod (𝓡∂ 1)) (𝓘(ℝ).prod I) 2
      fun q : (ℝ × M) × Icc (0 : ℝ) 1 ↦ ((q.2 : ℝ) * q.1.1, q.1.2) :=
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).mul (contMDiff_fst.comp contMDiff_fst)).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  have : IsManifold (𝓘(ℝ).prod I) ((1 : ℕ∞) + 1 : WithTop ℕ∞) (ℝ × M) :=
    IsManifold.of_le (n := 2) (by norm_num)
  refine ⟨_, (hψ.mpullback hG).homotopyOperator, ?_⟩
  rw [mextDeriv_homotopyOperator_mpullback hG hψ hdψ]
  simp only [Set.Icc.coe_one, one_mul, Set.Icc.coe_zero, zero_mul, Prod.mk.eta]
  rw [sub_add_cancel]
  exact (mpullback_id ψ).symm

/-- The prism formula for the identity homotopy of `ℝ × M`, from the slice at `0` to the slice at
`1`. -/
private theorem integrationCochain_hom_id_iCycles {n : ℕ}
    {ψ : RoughForm (𝓘(ℝ).prod I) (ℝ × M) V (n + 1)} (hψ : IsSmoothForm (𝓘(ℝ).prod I) 1 ψ)
    (hdψ : mextDeriv ψ = 0)
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).cycles n) :
    (integrationCochain (R := R) ψ).hom
      (((idPrism I M R).hom n (n + 1)).hom
        ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
          z)) =
      -(integrationCochain (R := R) (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I)
        (fun p : M × Icc (0 : ℝ) 1 ↦ ((p.2 : ℝ), p.1)) ψ))).hom
          ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
            z) := by
  -- Write `ψ = dβ + c₀^* ψ`. The prism of `z` integrates `c₀^* ψ` to zero, and `dβ`, by Stokes'
  -- theorem, to `∫_z i₀^* β - ∫_z i₁^* β`, the prism having boundary `i₀ z - i₁ z`. On the other
  -- side `h (j^* c₀^* ψ) = 0`, and `h (j^* dβ)` integrates over `z` to `∫_z i₁^* β - ∫_z i₀^* β`.
  obtain ⟨β, hβ, hdβ⟩ := exists_eq_mextDeriv_add_mpullback_prodMk_zero hψ hdψ
  have hj : ContMDiff (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I) 2
      fun p : M × Icc (0 : ℝ) 1 ↦ ((p.2 : ℝ), p.1) :=
    contMDiff_subtypeVal_snd_prodMk_fst
  have hc₀ψ : IsSmoothForm (𝓘(ℝ).prod I) 0 (mpullback (𝓘(ℝ).prod I) (𝓘(ℝ).prod I)
      (fun p : ℝ × M ↦ ((0 : ℝ), p.2)) ψ) :=
    (hψ.of_le (by simp)).mpullback (contMDiff_const.prodMk contMDiff_snd)
  have hdβ₀ : IsSmoothForm (𝓘(ℝ).prod I) 0 (mextDeriv β) := isSmoothForm_mextDeriv hβ (by simp)
  have hd := congrArg (fun u ↦ u.hom z) (Homotopy.iCycles_comp_hom_comp_d (idPrism I M R) n)
  rw [ChainComplex.prev] at hd
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply, LinearMap.sub_apply]
    at hd
  have hK := integrationCochain_homotopyOperator_mpullback_mextDeriv_iCycles (R := R) hj hβ z
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hK
  conv_lhs => rw [hdβ]
  conv_rhs => rw [hdβ, mpullback_add, homotopyOperator_add (hdβ₀.mpullback (hj.of_le (by simp)))
    (hc₀ψ.mpullback (hj.of_le (by simp))), homotopyOperator_mpullback_mpullback_prodMk_zero,
    add_zero]
  rw [integrationCochain_add hdβ₀ hc₀ψ, ModuleCat.hom_add, LinearMap.add_apply,
    integrationCochain_mpullback_prodMk_zero_hom_id, add_zero, ← integrationCochain_d_apply hβ, hd,
    map_sub, integrationCochain_chainComplexMap_apply, integrationCochain_chainComplexMap_apply, hK,
    neg_sub]

/-- **The prism formula.** Let `F : ℝ × M → N` be a smooth map, a homotopy from `F (0, ·)` to
`F (1, ·)`, and let `Φ (x, t) = F (t, x)` be its restriction to the cylinder `M × [0, 1]`. For a
closed `C¹` form `φ` on `N` and a smooth singular cycle `z` of `M`, the integral of `φ` over the
prism of `z` under `F` (`ContMDiff.smoothSingularChainHomotopyOfRealProd`) is minus the integral
over `z` of the homotopy operator `h (Φ^* φ)`. -/
theorem integrationCochain_smoothSingularChainHomotopyOfRealProd_hom_iCycles [IsManifold J 2 N]
    (hF : ContMDiff (𝓘(ℝ).prod I) J ∞ F) (h₀ : ∀ x, F (0, x) = f x) (h₁ : ∀ x, F (1, x) = g x)
    {n : ℕ} {φ : RoughForm J N V (n + 1)} (hφ : IsSmoothForm J 1 φ) (hdφ : mextDeriv φ = 0)
    (z : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).cycles n) :
    (integrationCochain (R := R) φ).hom
      (((hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of R R)).hom n (n + 1)).hom
        ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
          z)) =
      -(integrationCochain (R := R) (homotopyOperator (mpullback (I.prod (𝓡∂ 1)) J
        (fun p : M × Icc (0 : ℝ) 1 ↦ F ((p.2 : ℝ), p.1)) φ))).hom
          ((((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of R R)).iCycles n).hom
            z) := by
  obtain rfl : f = fun x ↦ F (0, x) := funext fun x ↦ (h₀ x).symm
  obtain rfl : g = fun x ↦ F (1, x) := funext fun x ↦ (h₁ x).symm
  have hF₂ : ContMDiff (𝓘(ℝ).prod I) J 2 F := hF.of_le (by simp)
  have hj : MDifferentiable (I.prod (𝓡∂ 1)) (𝓘(ℝ).prod I)
      fun p : M × Icc (0 : ℝ) 1 ↦ ((p.2 : ℝ), p.1) :=
    contMDiff_subtypeVal_snd_prodMk_fst.mdifferentiable (n := ∞) (by simp)
  -- The prism under `F` is the image under `F` of the prism under the identity of `ℝ × M`.
  have key := ContMDiff.smoothSingularChainHomotopyOfRealProd_comp_hom
    (contMDiff_id : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (id : ℝ × M → ℝ × M)) hF
    (f := fun x ↦ ((0 : ℝ), x)) (g := fun x ↦ ((1 : ℝ), x)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (ModuleCat.of R R) n (n + 1)
  -- `key` is stated for the homotopy `F ∘ id` with endpoints `F ∘ fun x ↦ (0, x)` and
  -- `F ∘ fun x ↦ (1, x)`, which unfold by definition of composition to `F`, `fun x ↦ F (0, x)` and
  -- `fun x ↦ F (1, x)`; the smoothness and endpoint proofs agree by proof irrelevance. So `show`
  -- restates `key` with the left-hand side of the goal, by definitional unfolding.
  rw [show (hF.smoothSingularChainHomotopyOfRealProd h₀ h₁ (ModuleCat.of R R)).hom n (n + 1) = _
    from key, ModuleCat.hom_comp, LinearMap.comp_apply, integrationCochain_chainComplexMap_apply,
    integrationCochain_hom_id_iCycles (hφ.mpullback hF₂)
      ((mpullback_mextDeriv hF₂ ((isSmoothBundleForm_def 1 φ).mpr hφ.contMDiff)).symm.trans
        (by rw [hdφ, mpullback_zero])),
    ← mpullback_comp hj (hF.mdifferentiable (by simp))]
  -- `F ∘ fun p ↦ ((p.2 : ℝ), p.1)` is `fun p ↦ F ((p.2 : ℝ), p.1)` by definition of composition.
  rfl

end HomotopyOperator

end TauCeti
