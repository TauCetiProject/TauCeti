/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.NumberTheory.HeckeRing.GLn.Adjoint
public import TauCeti.NumberTheory.HeckeRing.GLn.Padic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder

/-!
# Adjoints of convolution operators over `ℚ_[p]`

Let `π` be a smooth representation of `GL n ℚ_[p]` over `ℂ`, let `B` be a
`π`-invariant sesquilinear form on its space, conjugate-linear in the first variable,
and let `f` be a Hecke function for the compact open subgroup
`K = GL n ℤ_[p] = integralGL ℤ_[p] ℚ_[p] n`. Viewing `f` as a compactly supported
locally constant test function via
`Subgroup.HeckeFunctionAlgebra.toCompactlySupported`, its integrated (convolution)
action for a Haar measure `μ` with `μ(K) = 1` agrees on `K`-fixed vectors with the
Hecke operator of `f`. Combined with the adjoint formula for Hecke operators, this
gives the adjoint formula for convolution operators: for `K`-fixed vectors `v, v'`,

`B (π(f) v) v' = B v (π(f*) v')`,

where `f* g = conj (f g⁻¹)` is the adjoint function (`HeckeRing.GLn.heckeStar`) and
`π(f)` is the integrated action of the test function of `f`. The same formula is
also stated for the Haar measure normalised to give `K` volume `1`.

The subgroup `K` is packaged as an open subgroup (`HeckeRing.GLn.padicOpenSubgroup`).
The adjoint formula for Hecke operators at this level is proved from Gelfand's
double-coset condition for `GL n ℚ_[p]` over `ℤ_[p]`
(`HeckeRing.GLn.exists_inverseTranspose_inv_mem_doubleCoset_padic`), which is
obtained from diagonalisation over the valuation subring of `ℚ_[p]`
(`HeckeRing.GLn.padicValuationSubring`) by transporting the integral factors.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*,
  Grundlehren der mathematischen Wissenschaften 335, Springer, 2006, §4.2.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn

universe u

/-- The ring of integers of `ℚ_[p]` as a valuation subring: the elements of norm
at most `1`. -/
def HeckeRing.GLn.padicValuationSubring (p : ℕ) [Fact p.Prime] : ValuationSubring ℚ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun hx hy ↦ (norm_mul _ _).le.trans
    (by simpa using mul_le_mul hx hy (norm_nonneg _) zero_le_one)
  one_mem' := by simp
  add_mem' := fun hx hy ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' := fun hx ↦ by simpa using hx
  mem_or_inv_mem' := fun x ↦ by
    rcases le_total ‖x‖ 1 with h | h
    · exact Or.inl h
    -- Membership in the carrier is the norm bound by definition; the `show`
    -- restates it so that `norm_inv` can be rewritten.
    · exact Or.inr (show ‖x⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)

/-- An element of `ℚ_[p]` lies in `padicValuationSubring p` exactly when its norm
is at most `1`. -/
theorem HeckeRing.GLn.mem_padicValuationSubring {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} :
    x ∈ padicValuationSubring p ↔ ‖x‖ ≤ 1 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- The subgroup `GL n ℤ_[p]` of `GL n ℚ_[p]`, packaged as an open subgroup. -/
noncomputable def HeckeRing.GLn.padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] : OpenSubgroup (GL n ℚ_[p]) where
  toSubgroup := TauCeti.GLPadicInt n p
  isOpen' := TauCeti.GLPadicInt.isOpen n p

/-- The subgroup underlying `padicOpenSubgroup p` is `integralGL ℤ_[p] ℚ_[p] n`. -/
@[simp]
theorem HeckeRing.GLn.coe_padicOpenSubgroup {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] :
    (padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p])) = integralGL ℤ_[p] ℚ_[p] n :=
  HeckeRing.GLn.glPadicInt_eq_integralGL

/-- A Hecke function for `integralGL ℤ_[p] ℚ_[p] n`, as an element of the Hecke
function algebra at the level of the open subgroup `padicOpenSubgroup p`. -/
abbrev HeckeRing.GLn.padicHeckeFunction {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {f : GL n ℚ_[p] → ℂ}
    (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f) :
    ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).HeckeFunctionAlgebra ℂ :=
  ⟨f, by rw [coe_padicOpenSubgroup]; exact hf⟩

/-- The function underlying `padicHeckeFunction p hf` is `f`. -/
@[simp]
theorem HeckeRing.GLn.coe_padicHeckeFunction {n : Type u} [Fintype n] [DecidableEq n]
    (p : ℕ) [Fact p.Prime] {f : GL n ℚ_[p] → ℂ}
    (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f) :
    ⇑(padicHeckeFunction p hf) = f :=
  rfl

/-- The open subgroup `padicOpenSubgroup p` is compact. -/
theorem HeckeRing.GLn.isCompact_padicOpenSubgroup {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] :
    IsCompact (padicOpenSubgroup (n := n) p : Set (GL n ℚ_[p])) :=
  TauCeti.GLPadicInt.isCompact n p

/-- The subtype of `padicOpenSubgroup p` is a compact space. -/
instance HeckeRing.GLn.instCompactSpacePadicOpenSubgroup {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] :
    CompactSpace ↥(padicOpenSubgroup (n := n) p) :=
  isCompact_iff_compactSpace.mp (isCompact_padicOpenSubgroup p)

/-- The image of an invertible matrix over `padicValuationSubring p` in
`GL n ℚ_[p]` lies in `integralGL ℤ_[p] ℚ_[p] n`: its entries and the entries of
its inverse have norm at most `1`. -/
theorem HeckeRing.GLn.map_algebraMap_padicValuationSubring_mem {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] (γ : GL n ↥(padicValuationSubring p)) :
    GeneralLinearGroup.map (algebraMap ↥(padicValuationSubring p) ℚ_[p]) γ ∈
      integralGL ℤ_[p] ℚ_[p] n := by
  rw [← HeckeRing.GLn.glPadicInt_eq_integralGL, TauCeti.GLPadicInt.mem_iff_inv]
  constructor
  · intro i j
    rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply]
    exact mem_padicValuationSubring.mp (γ.val i j).property
  · intro i j
    rw [← map_inv, GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply]
    exact mem_padicValuationSubring.mp ((γ⁻¹).val i j).property

/-- **Gelfand's double-coset condition for `GL_n(ℚ_[p])` over `ℤ_[p]`.** For every
`g ∈ GL n ℚ_[p]`, `inverseTranspose g⁻¹` lies in the double coset
`integralGL ℤ_[p] ℚ_[p] n * g * integralGL ℤ_[p] ℚ_[p] n`. This is the
double-coset condition over `padicValuationSubring p`, with the integral factors
transported to `integralGL ℤ_[p] ℚ_[p] n` by
`HeckeRing.GLn.map_algebraMap_padicValuationSubring_mem`. -/
theorem HeckeRing.GLn.exists_inverseTranspose_inv_mem_doubleCoset_padic
    {n : Type u} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime] (g : GL n ℚ_[p]) :
    ∃ a ∈ integralGL ℤ_[p] ℚ_[p] n, ∃ b ∈ integralGL ℤ_[p] ℚ_[p] n,
      GeneralLinearGroup.inverseTranspose g⁻¹ = a * g * b := by
  obtain ⟨a, ha, b, hb, h⟩ :=
    (padicValuationSubring p).exists_inverseTranspose_inv_mem_doubleCoset g
  obtain ⟨γa, hγa⟩ := ha
  obtain ⟨γb, hγb⟩ := hb
  refine ⟨a, ?_, b, ?_, h⟩
  · rw [← hγa]
    exact map_algebraMap_padicValuationSubring_mem p γa
  · rw [← hγb]
    exact map_algebraMap_padicValuationSubring_mem p γb

/-- The adjoint `f*` of a Hecke function for `(GL n ℚ_[p], integralGL ℤ_[p] ℚ_[p] n)`
over `ℂ` is again a Hecke function. -/
theorem Subgroup.IsHeckeFunction.heckeStar_integralGL_padic {n : Type u} [Fintype n]
    [DecidableEq n] (p : ℕ) [Fact p.Prime] {f : GL n ℚ_[p] → ℂ}
    (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f) :
    (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction (HeckeRing.GLn.heckeStar f) := by
  rw [HeckeRing.GLn.heckeStar_eq_dual]
  exact hf.dual (starRingEnd ℂ) GeneralLinearGroup.inverseTranspose
    (HeckeRing.GLn.exists_inverseTranspose_inv_mem_doubleCoset_padic p)

/-- **Adjointness of spherical Hecke operators over `ℚ_[p]`.** For a representation
`π` of `GL n ℚ_[p]` over `ℂ` and a `π`-invariant sesquilinear form `B`, the Hecke
operator of the adjoint function `f*` is the adjoint of the Hecke operator of `f`
on `integralGL ℤ_[p] ℚ_[p] n`-fixed vectors. -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_heckeStar_integralGL_padic
    {n : Type u} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f : GL n ℚ_[p] → ℂ} (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f)
    {π : Representation ℂ (GL n ℚ_[p]) W}
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v = v)
    (hv' : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v' = v')
    (hB : ∀ (g : GL n ℚ_[p]) (x y : W), B (π g x) (π g y) = B x y) :
    B (π.heckeOp (integralGL ℤ_[p] ℚ_[p] n) f v) v' =
      B v (π.heckeOp (integralGL ℤ_[p] ℚ_[p] n) (HeckeRing.GLn.heckeStar f) v') := by
  rw [HeckeRing.GLn.heckeStar_eq_dual]
  exact hf.heckeOp_adjoint GeneralLinearGroup.inverseTranspose
    (HeckeRing.GLn.exists_inverseTranspose_inv_mem_doubleCoset_padic p) B hv hv' hB

/-- **Adjointness of convolution operators at a compact open level.** Let `U` be a
compact open subgroup of a Hausdorff topological group `G`, `π` a smooth
representation of `G` over `ℂ`, `B` a `π`-invariant sesquilinear form on its
space, conjugate-linear in the first variable, and `f` a Hecke function at the
level of the subgroup underlying `U`. Suppose an automorphism `τ` of `G` sends
every `g⁻¹` into the double coset of `g` at that level. For a `ℂ`-valued Haar
measure `μ` with `μ(U) = 1` and `U`-fixed vectors `v, v'`, the integrated action
of the test function of the dual function `g ↦ conj (f g⁻¹)` is the adjoint of
the integrated action of the test function of `f`:
`B (π(f) v) v' = B v (π(f*) v')`. -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_integratedAction_of_doubleCoset
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ContinuousConstSMul G G] (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
    (μ : TauCeti.HaarMeasureWithValues ℂ G) (hμ : μ (U.toCompactOpens hU) = 1)
    (τ : G ≃* G)
    (hτg : ∀ g : G, ∃ a ∈ (U : Subgroup G), ∃ b ∈ (U : Subgroup G), τ g⁻¹ = a * g * b)
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {f : G → ℂ} (hf : ((U : Subgroup G)).IsHeckeFunction f)
    {π : Representation ℂ G V} [π.IsSmooth]
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) {v v' : V}
    (hv : ∀ u ∈ U, π u v = v) (hv' : ∀ u ∈ U, π u v' = v')
    (hB : ∀ (g : G) (x y : V), B (π g x) (π g y) = B x y) :
    B (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hU ⟨f, hf⟩) v) v' =
      B v (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hU
          ⟨fun g ↦ (starRingEnd ℂ) (f g⁻¹), hf.dual (starRingEnd ℂ) τ hτg⟩) v') := by
  rw [Subgroup.HeckeFunctionAlgebra.integratedAction_toCompactlySupported_of_volume_one
      U hU μ hμ π ⟨f, hf⟩ hv,
    Subgroup.HeckeFunctionAlgebra.integratedAction_toCompactlySupported_of_volume_one
      U hU μ hμ π ⟨fun g ↦ (starRingEnd ℂ) (f g⁻¹), hf.dual (starRingEnd ℂ) τ hτg⟩ hv']
  exact hf.heckeOp_adjoint τ hτg B hv hv' hB

/-- **Adjointness of convolution operators over `ℚ_[p]`.** Let `π` be a smooth
representation of `GL n ℚ_[p]` over `ℂ`, `B` a `π`-invariant sesquilinear form on
its space, conjugate-linear in the first variable, `f` a Hecke function for
`integralGL ℤ_[p] ℚ_[p] n`, and `μ` a `ℂ`-valued Haar measure with
`μ(GL n ℤ_[p]) = 1`. For `integralGL ℤ_[p] ℚ_[p] n`-fixed vectors `v, v'`, the
integrated action of the test function of the adjoint function
`f* g = conj (f g⁻¹)` is the adjoint of the integrated action of the test function
of `f`:
`B (π(f) v) v' = B v (π(f*) v')`. -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_integratedAction_padic
    {n : Type u} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f : GL n ℚ_[p] → ℂ} (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f)
    (μ : TauCeti.HaarMeasureWithValues ℂ (GL n ℚ_[p]))
    (hμ : μ ((padicOpenSubgroup (n := n) p).toCompactOpens
      (isCompact_padicOpenSubgroup p)) = 1)
    {π : Representation ℂ (GL n ℚ_[p]) W} [π.IsSmooth]
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v = v)
    (hv' : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v' = v')
    (hB : ∀ (g : GL n ℚ_[p]) (x y : W), B (π g x) (π g y) = B x y) :
    B (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p) (padicHeckeFunction p hf)) v) v' =
      B v (μ.integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p)
          (padicHeckeFunction p (hf.heckeStar_integralGL_padic p))) v') := by
  have hfU : ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).IsHeckeFunction f := by
    rw [coe_padicOpenSubgroup]
    exact hf
  have hτg : ∀ g : GL n ℚ_[p],
      ∃ a ∈ (padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p])),
        ∃ b ∈ (padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p])),
        GeneralLinearGroup.inverseTranspose g⁻¹ = a * g * b := by
    intro g
    obtain ⟨a, ha, b, hb, h⟩ :=
      HeckeRing.GLn.exists_inverseTranspose_inv_mem_doubleCoset_padic p g
    refine ⟨a, ?_, b, ?_, h⟩
    · rw [coe_padicOpenSubgroup]
      exact ha
    · rw [coe_padicOpenSubgroup]
      exact hb
  have hvU : ∀ u ∈ padicOpenSubgroup (n := n) p, π u v = v := by
    intro u hu
    apply hv u
    rw [← coe_padicOpenSubgroup]
    exact hu
  have hvU' : ∀ u ∈ padicOpenSubgroup (n := n) p, π u v' = v' := by
    intro u hu
    apply hv' u
    rw [← coe_padicOpenSubgroup]
    exact hu
  have hfId : padicHeckeFunction p hf =
      (⟨f, hfU⟩ :
        ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).HeckeFunctionAlgebra
          ℂ) := by
    ext g
    simp only [Subgroup.HeckeFunctionAlgebra.coe_mk]
  have hstar : padicHeckeFunction p (hf.heckeStar_integralGL_padic p) =
      (⟨fun g ↦ (starRingEnd ℂ) (f g⁻¹), hfU.dual (starRingEnd ℂ)
        GeneralLinearGroup.inverseTranspose hτg⟩ :
        ((padicOpenSubgroup (n := n) p : Subgroup (GL n ℚ_[p]))).HeckeFunctionAlgebra
          ℂ) := by
    ext g
    simp only [Subgroup.HeckeFunctionAlgebra.coe_mk,
      HeckeRing.GLn.heckeStar_apply, starRingEnd_apply]
  rw [hfId, hstar]
  exact hfU.heckeOp_adjoint_integratedAction_of_doubleCoset
    (padicOpenSubgroup (n := n) p) (isCompact_padicOpenSubgroup p) μ hμ
    GeneralLinearGroup.inverseTranspose hτg B hvU hvU' hB

/-- **Adjointness of convolution operators over `ℚ_[p]`, normalised measure.** The
adjoint formula of
`Subgroup.IsHeckeFunction.heckeOp_adjoint_integratedAction_padic` for the
`ℂ`-valued Haar measure normalised to give `GL n ℤ_[p]` volume `1`, so that no
volume hypothesis is needed. -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_integratedAction_padic_normalized
    {n : Type u} [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f : GL n ℚ_[p] → ℂ} (hf : (integralGL ℤ_[p] ℚ_[p] n).IsHeckeFunction f)
    {π : Representation ℂ (GL n ℚ_[p]) W} [π.IsSmooth]
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v = v)
    (hv' : ∀ k ∈ integralGL ℤ_[p] ℚ_[p] n, π k v' = v')
    (hB : ∀ (g : GL n ℚ_[p]) (x y : W), B (π g x) (π g y) = B x y) :
    B ((TauCeti.HaarMeasureWithValues.normalized ℂ (padicOpenSubgroup (n := n) p)
        (isCompact_padicOpenSubgroup p)
        (TauCeti.hasUnitProOrder_of_algebra ℚ)).integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p) (padicHeckeFunction p hf)) v) v' =
      B v ((TauCeti.HaarMeasureWithValues.normalized ℂ (padicOpenSubgroup (n := n) p)
        (isCompact_padicOpenSubgroup p)
        (TauCeti.hasUnitProOrder_of_algebra ℚ)).integratedAction π
        (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (padicOpenSubgroup (n := n) p)
          (isCompact_padicOpenSubgroup p)
          (padicHeckeFunction p (hf.heckeStar_integralGL_padic p))) v') :=
  hf.heckeOp_adjoint_integratedAction_padic p _
    (TauCeti.HaarMeasureWithValues.normalized_apply_self _ _) B hv hv' hB

end
