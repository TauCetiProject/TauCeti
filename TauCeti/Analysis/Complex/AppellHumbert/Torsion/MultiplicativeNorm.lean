/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.ComapIndex
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The multiplicative theta norm from multiplications with small inverses

Let `(F, B, β)` be a Hermitian action of a commutative ring `R` with involution on the complex
torus `V ⧸ L` (`TauCeti.IsHermitianAction`), with `V` finite-dimensional and `L` a full lattice, and
let `v` be a valuation of `ℂ`. This file gives a criterion for `L` to have a multiplicative theta
norm at `v` (`TauCeti.AppellHumbertData.HasMultiplicativeThetaNorm`), the main condition of good
reduction (`TauCeti.AppellHumbertData.HasGoodReduction`).

A torsion point `w` of `V ⧸ L` *has the constant `C` in degree `A`*
(`TauCeti.AppellHumbertData.HasShiftBound`) if `φ (y) ^ 2 ≤ C · sup_x φ (x) φ (x + w)` for every
bounded size `φ` of degree `A` at `v` and every torsion point `y`. For `c ∈ R` write
`c^* B (u, w) = B (F c u, F c w)` for the pull-back `B.pullbackForm (F c)`
(`ContinuousLinearMap.pullbackForm`) and `c⁻¹ L = {y : F c y ∈ L}`; when `F c` is injective,
`c^* B` is again a form of a Hermitian action (`TauCeti.IsHermitianAction.pullbackForm`).

* **Descent along `c`** (`TauCeti.IsHermitianAction.hasShiftBound_of_map`). Let `F c` be
  injective, and let every torsion point `y` with `F c y ∈ L` have the constant `1` in degree
  `c^* B + c^* B`. Let `A` be a form such that `c^* B - A` has a positive Riemann form. If `F c w`
  has the constant `C` in degree `B`, then `w` has the constant `C · v (#(c⁻¹ L ⧸ L))⁻²` in degree
  `A`. The proof splits a theta function `t` of degree `c^* B` into the eigensums
  `s_ξ = ∑_{k ∈ c⁻¹ L ⧸ L} ξ (-k) N_{F c k} (t ∘ (F c)⁻¹)` over the characters `ξ` of `c⁻¹ L ⧸ L`
  (`TauCeti.IsHermitianAction.normalizedTranslate_finsum_eq_smul`). Each `s_ξ` is a theta function
  of degree `B` for a twisted multiplier, so the bound at `F c w` applies to it; the constant `1`
  on the kernel of `c` compares its sizes with those of `t`; and the eigensums add up to
  `#(c⁻¹ L ⧸ L) · (t ∘ (F c)⁻¹)`.
* **Existence of a constant** (`TauCeti.IsHermitianAction.eventually_hasShiftBound`). Suppose that
  arbitrarily close to `0` there are continuous linear maps `e` with `F c ∘ e = id` for some
  `c ∈ R` such that the torsion points `y` with `F c y ∈ L` have the constant `1` in degree
  `B + B`. Then every torsion point has the constant `C` in degree `B` for all large `C`: the
  evaluation at `0` of the theta functions of `2 • D`, for the datum `D` of the action, is a finite
  combination of the evaluations at the points `y` such that `y + y - w` has the constant `1`.
* **The contraction**
  (`TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_frequently_hasShiftBound`). If such
  `e` exist arbitrarily close to `0`, with the constant `1` in every degree on the kernels, then
  `L` has a multiplicative theta norm at `v`. Choosing `e` so small that
  `B - e^* (B + B)` is positive, the descent along `c` and the doubling argument
  (`TauCeti.AppellHumbertData.HasShiftBound.of_doubling`) give every torsion point the constant
  `v (#(c⁻¹ L ⧸ L))⁻²` in every degree, and then the constant `1`.

## Main declarations

* `TauCeti.IsHermitianAction.pullbackForm`: the pull-back of the form of a Hermitian action along
  an injective `F c`.
* `TauCeti.IsHermitianAction.hasShiftBound_of_map`: constants descend along `c`.
* `TauCeti.IsHermitianAction.eventually_hasShiftBound`: some constant exists.
* `TauCeti.IsHermitianAction.hasMultiplicativeThetaNorm_of_frequently_hasShiftBound`: the
  multiplicative theta norm.

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.hasShiftBound_of_torsionAction`,
`New.ThetaTori.IsHermitianAction.eventually_hasShiftBound` and
`New.ThetaTori.IsHermitianAction.hasMultiplicativeNorm_of_frequently_hasShiftBound`, together with
the private `isHermitianAction_pullForm`, `mem_torsionPoints` and `torsionAction_surjective` (file
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC). Here the descent and the existence of a constant require the constant `1` on the
kernels only in the degree in which it is used, and `c ≠ 0` in a domain finite over `ℤ` is replaced
by the injectivity of `F c`, or by its right inverse `e`.
-/

public section

noncomputable section

open Complex Function Set Submodule TauCeti.AppellHumbertData
open scoped NNReal Real

namespace TauCeti.IsHermitianAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {R : Type*} [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

omit [StarRing R] in
/-- The multiplications of a commutative ring commute. -/
private theorem apply_apply_comm (a b : R) (x : V) : F a (F b x) = F b (F a x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ((Commute.all a b).map F).eq]

include h

/-- **The pull-back of a Hermitian action form along an injective multiplication.** If `F c` is
injective, the form `c^* B (u, w) = B (F c u, F c w)` is again a Hermitian form for the action `F`,
with the same `β`. -/
theorem pullbackForm {c : R} (hc : Injective (F c)) :
    IsHermitianAction L F (B.pullbackForm (F c)) β where
  map_mem := h.map_mem
  conj_apply u v := by simp [h.conj_apply]
  re_apply_self_pos hu := by
    simpa using h.re_apply_self_pos fun h0 ↦ hu (hc (h0.trans (map_zero (F c)).symm))
  exists_riemannForm_eq_intCast hl hm := by
    simpa using h.exists_riemannForm_eq_intCast (h.map_mem c hl) (h.map_mem c hm)
  apply_map a u v := by
    simp only [ContinuousLinearMap.pullbackForm_apply]
    rw [apply_apply_comm, h.apply_map, apply_apply_comm]
  star_eq := h.star_eq

/-! ### Descent of shift bounds along a multiplication -/

section Descent

variable {v : Valuation ℂ ℝ≥0} {c : R}

omit [StarRing R] h in
/-- Every `x` with `F c x ∈ L` is mapped into `L` by `#(c⁻¹ L ⧸ L)`. -/
private theorem natCard_nsmul_mem {x : V} (hx : F c x ∈ L) :
    Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) • x ∈ L := by
  have h0 := card_nsmul_eq_zero' (G := ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
    (x := Submodule.Quotient.mk ⟨x, hx⟩)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
  simpa [Submodule.submoduleOf] using h0

/-- The multiplications map the torsion points modulo `L` into themselves. -/
private theorem map_mem_torsionPoints {x : V} (hx : x ∈ L.torsionPoints) :
    F c x ∈ L.torsionPoints :=
  L.torsionPoints_le_comap (f := (F c : V →ₗ[ℂ] V).restrictScalars ℤ) (fun _ hl ↦ h.map_mem c hl)
    hx

variable [FiniteDimensional ℂ V]

omit h [StarRing R] in
/-- An injective multiplication is a continuous linear automorphism of `V`. -/
private theorem exists_continuousLinearEquiv (hc : Injective (F c)) :
    ∃ e : V ≃L[ℂ] V, ∀ u, e u = F c u :=
  -- `LinearEquiv.ofInjectiveEndo` has underlying function `F c` (`LinearEquiv.coe_ofInjectiveEndo`)
  ⟨(LinearEquiv.ofInjectiveEndo (F c : V →ₗ[ℂ] V) hc).toContinuousLinearEquiv, fun _ ↦ rfl⟩

omit h [StarRing R] in
/-- A multiplication with a right inverse is injective. -/
private theorem injective_of_rightInverse {e : V →L[ℂ] V} (hce : ∀ x, F c (e x) = x) :
    Injective (F c) :=
  (F c : V →ₗ[ℂ] V).injective_iff_surjective.mpr fun y ↦ ⟨e y, hce y⟩

variable [DiscreteTopology L]

/-- For injective `F c`, the group `c⁻¹ L ⧸ L` is finite. -/
private theorem finite_quotient (hc : Injective (F c)) :
    Finite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) :=
  ZLattice.finite_quotient_comap_complex_of_det_ne_zero L (fun _ hl ↦ h.map_mem c hl)
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo (F c : V →ₗ[ℂ] V) hc)).ne_zero

/-- For injective `F c`, every `x` with `F c x` a torsion point is a torsion point. -/
private theorem mem_torsionPoints_of_map_mem (hc : Injective (F c)) {x : V}
    (hx : F c x ∈ L.torsionPoints) : x ∈ L.torsionPoints := by
  have := h.finite_quotient hc
  obtain ⟨n, hn, hnx⟩ := Submodule.mem_torsionPoints_iff.mp hx
  refine Submodule.mem_torsionPoints_iff.mpr ⟨Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) * n,
    mul_ne_zero Nat.card_pos.ne' hn, ?_⟩
  rw [mul_smul]
  exact natCard_nsmul_mem (by rwa [map_nsmul])

omit [FiniteDimensional ℂ V] [DiscreteTopology L] in
/-- Pull-back along an inverse `e⁻¹` of `F c` intertwines the normalised translations of `B` by
`F c a` with those of `c^* B` by `a`. -/
private theorem normalizedTranslate_map_comp_symm (hc : Injective (F c)) {e : V ≃L[ℂ] V}
    (he : ∀ u, e u = F c u) (a : V) (t : V → ℂ) :
    h.appellHumbertData.normalizedTranslate (F β) (F c a) (t ∘ e.symm) =
      (h.pullbackForm hc).appellHumbertData.normalizedTranslate (F β) a t ∘ e.symm := by
  ext z
  have hz : e.symm (z + F c a) = e.symm z + a := by rw [map_add, ← he, e.symm_apply_apply]
  have hz' : F c (e.symm z) = z := by rw [← he, e.apply_symm_apply]
  simp only [normalizedTranslate_apply, riemannForm_appellHumbertData_apply, Pi.smul_apply,
    twistedTranslate_apply, form_appellHumbertData, ContinuousLinearMap.pullbackForm_apply,
    comp_apply, hz, hz', apply_apply_comm β c]

omit [StarRing R] h [FiniteDimensional ℂ V] [DiscreteTopology L] in
/-- The size in degree `B` of `t ∘ e⁻¹` at `F c x` is the size of `t` in degree `c^* B` at `x`. -/
private theorem thetaSize_comp_symm {e : V ≃L[ℂ] V} (he : ∀ u, e u = F c u) (t : V → ℂ)
    {x y : L.torsionPoints} (hxy : (y : V) = F c x) :
    thetaSize L v B (t ∘ e.symm) y = thetaSize L v (B.pullbackForm (F c)) t x := by
  rw [thetaSize_apply, thetaSize_apply, hxy, comp_apply, ← he, e.symm_apply_apply,
    ContinuousLinearMap.pullbackForm_apply, he]

/-- **The eigensums are theta functions.** Let `g` be entire and fixed by the normalised
translations `N_{F c l}` of `B`, `l ∈ L`, and let `ξ` be a character of `c⁻¹ L ⧸ L`. Then the
size in degree `B` of the eigensum `∑ᶠ_z ξ (-z) N_{F c k (z)} g` is a size of degree `B`: the
eigensum is a theta function for `B` with the multiplier twisted by `l ↦ ξ (c⁻¹ l)`. -/
private theorem thetaSize_eigensum_mem_thetaSizes (hc : Injective (F c)) {g : V → ℂ}
    (hg : Differentiable ℂ g)
    (hgL : ∀ l ∈ L, h.appellHumbertData.normalizedTranslate (F β) (F c l) g = g)
    (ξ : AddChar (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) ℂ)
    (k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))
    (hk : ∀ z, Submodule.Quotient.mk (k z) = z) :
    thetaSize L v B
        (∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F c (k z)) g) ∈
      thetaSizes L v B := by
  classical
  have := h.finite_quotient hc
  have := Fintype.ofFinite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
  set D := h.appellHumbertData
  set s := ∑ᶠ z, ξ (-z) • D.normalizedTranslate (F β) (F c (k z)) g
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv hc
  -- `ι l = c⁻¹ l` and the twisting character `ψ l = ξ (c⁻¹ l)` of `L`
  let ι : L →+ ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) :=
    { toFun l := ⟨e.symm l, (ZLattice.mem_comap ℂ L _).mpr (by
        rw [ContinuousLinearMap.coe_coe, ← he, e.apply_symm_apply]
        exact l.property)⟩
      map_zero' := by ext; simp
      map_add' l m := by ext; simp }
  let ψ : AddChar L Circle := (AddChar.circleEquivComplex.symm ξ).compAddMonoidHom
    ((Submodule.mkQ _).toAddMonoidHom.comp ι)
  have hψ_apply (l : L) : (ψ l : ℂ) = ξ (Submodule.Quotient.mk (ι l)) :=
    AddChar.coe_circleEquivComplex_symm_apply ξ _
  have hψ : IsOfFinOrder (ψ : L → Circle) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))), Nat.card_pos, funext fun l ↦ ?_⟩
    rw [Pi.pow_apply, AddChar.compAddMonoidHom_apply, ← AddChar.map_nsmul_eq_pow,
      card_nsmul_eq_zero', AddChar.map_zero_eq_one, Pi.one_apply]
  have hN (x : V) : Differentiable ℂ (D.normalizedTranslate (F β) x g) := by
    rw [show D.normalizedTranslate (F β) x g = fun z ↦ (Circle.exp (π * D.riemannForm x (F β x)) :
        ℂ)⁻¹ * (exp (-(D.form x z + D.form x x / 2)) * g (z + x)) from
      funext fun z ↦ by simp only [normalizedTranslate_apply, Pi.smul_apply, twistedTranslate_apply,
        smul_eq_mul]]
    fun_prop
  have hs_diff : Differentiable ℂ s := by
    rw [show s = _ from finsum_eq_sum_of_fintype _]
    exact Differentiable.sum fun z _ ↦ (hN _).const_smul _
  -- `N_l s = ψ (l) s` for `l ∈ L`
  have hs_eigen (l : L) : D.normalizedTranslate (F β) l s = (ψ l : ℂ) • s := by
    have hl : F c (ι l : V) = l := by simp [ι, ← he]
    rw [hψ_apply, ← hl]
    exact h.normalizedTranslate_finsum_eq_smul hgL ξ k hk (ι l)
  refine mem_thetaSizes_iff.mpr ⟨D + ofAddChar ψ,
    by rw [form_add_ofAddChar, form_appellHumbertData], h.isAmpleType.add_ofAddChar hψ, s,
    h.mem_thetaSpace_add_ofAddChar hs_diff hs_eigen, rfl⟩

omit [FiniteDimensional ℂ V] [DiscreteTopology L] in
/-- **The eigensums add up to a multiple of `g`.** If `g` is fixed by the normalised translations
`N_{F c l}`, `l ∈ L`, the sum over the characters `ξ` of `c⁻¹ L ⧸ L` of the eigensums
`∑ᶠ_z ξ (-z) N_{F c k (z)} g` is `#(c⁻¹ L ⧸ L) • g`. -/
private theorem sum_eigensum {g : V → ℂ}
    (hgL : ∀ l ∈ L, h.appellHumbertData.normalizedTranslate (F β) (F c l) g = g)
    [Finite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    (k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))
    (hk : ∀ z, Submodule.Quotient.mk (k z) = z) :
    ∑ ξ : AddChar (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) ℂ,
      ∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F c (k z)) g =
      (Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℂ) • g := by
  classical
  have := Fintype.ofFinite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
  have hk0 : (k 0 : V) ∈ L := by
    have h0 := hk 0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    simpa [Submodule.submoduleOf] using h0
  simp_rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, AddChar.sum_apply_eq_ite, neg_eq_zero, ite_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hgL _ hk0, Nat.card_eq_fintype_card]

/-- The size in degree `B` of an eigensum of `t ∘ e⁻¹` at `F c y` is at most the size of `t` in
degree `c^* B` at `y + a`, for some torsion point `a` with `F c a ∈ L`. -/
private theorem exists_thetaSize_eigensum_le {e : V ≃L[ℂ] V} (he : ∀ u, e u = F c u)
    (t : V → ℂ)
    (ξ : AddChar (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) ℂ)
    (k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))
    {y z : L.torsionPoints} (hzy : (z : V) = F c y) :
    ∃ a : L.torsionPoints, F c a ∈ L ∧
      thetaSize L v B
          (∑ᶠ i, ξ (-i) • h.appellHumbertData.normalizedTranslate (F β) (F c (k i)) (t ∘ e.symm))
          z ≤
        thetaSize L v (B.pullbackForm (F c)) t (y + a) := by
  classical
  have hc : Injective (F c) := fun x x' hxx' ↦ e.injective (by rwa [he, he])
  have := h.finite_quotient hc
  have := Fintype.ofFinite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨i, -, hi⟩ := exists_thetaSize_sum_le (v := v) (B := B) ⟨0, Finset.mem_univ 0⟩
    (fun i ↦ ξ (-i) • h.appellHumbertData.normalizedTranslate (F β) (F c (k i)) (t ∘ e.symm)) z
  have hki : F c (k i) ∈ L := (ZLattice.mem_comap ℂ L _).mp (k i).property
  -- `ξ (-i)` is a root of unity
  have hξ : v (ξ (-i)) = 1 :=
    v.map_eq_one_of_pow_eq_one (isOfFinAddOrder_of_finite (-i)).addOrderOf_pos.ne' (by
      rw [← AddChar.map_nsmul_eq_pow, addOrderOf_nsmul_eq_zero, AddChar.map_zero_eq_one])
  have hsize := thetaSize_normalizedTranslate (v := v) h.appellHumbertData (F β) (t ∘ e.symm)
    ⟨F c (k i), L.mem_torsionPoints_of_mem hki⟩ z (L.mem_torsionPoints_of_mem (h.map_mem β hki))
  rw [form_appellHumbertData] at hsize
  refine ⟨⟨k i, h.mem_torsionPoints_of_map_mem hc (L.mem_torsionPoints_of_mem hki)⟩, hki,
    hi.trans_eq ?_⟩
  rw [thetaSize_smul, hξ, one_mul, hsize]
  exact thetaSize_comp_symm he t (by simp [hzy])

/-- **The kernel of `c` compares the sizes of the eigensums with those of `t`.** If every torsion
point killed by `F c` modulo `L` has the constant `1` in degree `c^* B + c^* B`, then the product
of the sizes of an eigensum of `t ∘ e⁻¹` at `F c y` and `F c (y + w)` is at most
`⨆ u, φ (u) φ (u + w)`, for the size `φ` of the theta function `t` of degree `c^* B`. -/
private theorem thetaSize_eigensum_mul_le (hc : Injective (F c)) [IsZLattice ℝ L]
    {e : V ≃L[ℂ] V} (he : ∀ u, e u = F c u) {t : V → ℂ}
    (ht : t ∈ (h.pullbackForm hc).appellHumbertData.thetaSpace)
    (h_ker : ∀ y : L.torsionPoints, F c y ∈ L →
      HasShiftBound L v (B.pullbackForm (F c) + B.pullbackForm (F c)) y 1)
    (ξ : AddChar (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) ℂ)
    (k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))
    {w y z z' : L.torsionPoints} (hz : (z : V) = F c y) (hz' : (z' : V) = F c (y + w)) :
    thetaSize L v B
          (∑ᶠ i, ξ (-i) • h.appellHumbertData.normalizedTranslate (F β) (F c (k i)) (t ∘ e.symm))
          z *
        thetaSize L v B
          (∑ᶠ i, ξ (-i) • h.appellHumbertData.normalizedTranslate (F β) (F c (k i)) (t ∘ e.symm))
          z' ≤
      ⨆ u : L.torsionPoints,
        thetaSize L v (B.pullbackForm (F c)) t u *
          thetaSize L v (B.pullbackForm (F c)) t (u + w) := by
  obtain ⟨a, ha, h1⟩ := h.exists_thetaSize_eigensum_le he t ξ k hz
  obtain ⟨b, hb, h2⟩ :=
    h.exists_thetaSize_eigensum_le he t ξ k (y := y + w) (by rw [hz', Submodule.coe_add])
  have hφ := thetaSize_mem_thetaSizes (v := v) (h.pullbackForm hc).isAmpleType ht
  rw [form_appellHumbertData] at hφ
  have hab : ((y + w + b - (y + a) - w : L.torsionPoints) : V) = b - a := by
    push_cast
    abel
  refine (mul_le_mul' h1 h2).trans (mul_le_iSup_of_hasShiftBound hφ hφ (h_ker _ ?_))
  rw [hab, map_sub]
  exact sub_mem hb ha

variable [IsZLattice ℝ L]

/-- **Shift bounds descend along a multiplication.** Let `V` be finite-dimensional, `L` a full
lattice and `F c` injective, and suppose that every torsion point `y` with `F c y ∈ L` has the
constant `1` in degree `c^* B + c^* B`, where `c^* B = B.pullbackForm (F c)`. Let `A` be a form such
that `c^* B - A` has a positive Riemann form. If `F c w` has the constant `C` in degree `B`, then
`w` has the constant `C · v (#(c⁻¹ L ⧸ L))⁻²` in degree `A`, where `c⁻¹ L = {y : F c y ∈ L}`. -/
theorem hasShiftBound_of_map (hc : Injective (F c))
    (h_ker : ∀ y : L.torsionPoints, F c y ∈ L →
      HasShiftBound L v (B.pullbackForm (F c) + B.pullbackForm (F c)) y 1)
    {A : V →L[ℝ] V →L[ℂ] ℂ} (h_pos : (B.pullbackForm (F c) - A).HasPositiveRiemannForm)
    {w w' : L.torsionPoints} (hw : (w' : V) = F c w) {C : ℝ≥0}
    (h_cw : HasShiftBound L v B w' C) :
    HasShiftBound L v A w (C * (v (Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℂ))⁻¹ ^ 2) := by
  classical
  have := h.finite_quotient hc
  have hpull := h.pullbackForm hc
  refine HasShiftBound.of_hasPositiveRiemannForm_sub hpull.isAmpleType
    (by rwa [form_appellHumbertData]) fun t ht x ↦ ?_
  rw [form_appellHumbertData]
  obtain ⟨e, he⟩ := exists_continuousLinearEquiv hc
  set n := Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
  set φ := thetaSize L v (B.pullbackForm (F c)) t
  set S := ⨆ y : L.torsionPoints, φ y * φ (y + w)
  obtain ⟨k, hk⟩ : ∃ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)) → ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V),
      ∀ z, Submodule.Quotient.mk (k z) = z :=
    ⟨surjInv (Submodule.Quotient.mk_surjective _), surjInv_eq (Submodule.Quotient.mk_surjective _)⟩
  -- `g = t ∘ (F c)⁻¹` is fixed by the normalised translations `N_{F c l}` of `B`, `l ∈ L`
  have hgL (l : V) (hl : l ∈ L) :
      h.appellHumbertData.normalizedTranslate (F β) (F c l) (t ∘ e.symm) = t ∘ e.symm := by
    rw [h.normalizedTranslate_map_comp_symm hc he,
      ((hpull.mem_thetaSpace_appellHumbertData_iff).mp ht).2 ⟨l, hl⟩]
  have hg : Differentiable ℂ (t ∘ e.symm) :=
    (differentiable_of_mem_thetaSpace ht).comp e.symm.differentiable
  let s (ξ : AddChar (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) ℂ) : V → ℂ :=
    ∑ᶠ z, ξ (-z) • h.appellHumbertData.normalizedTranslate (F β) (F c (k z)) (t ∘ e.symm)
  have hx := h.map_mem_torsionPoints (c := c) x.property
  -- each eigensum is bounded at `F c x` through the constant `C` at `F c w`
  have h_each (ξ) : thetaSize L v B (s ξ) ⟨F c x, hx⟩ ≤ NNReal.sqrt (C * S) := by
    have hσ := h.thetaSize_eigensum_mem_thetaSizes (v := v) hc hg hgL ξ k hk
    refine NNReal.le_sqrt_iff_sq_le.mpr
      ((hasShiftBound_iff.mp h_cw _ hσ (bddAbove_of_mem_thetaSizes hσ) _).trans
      (mul_le_mul_right (ciSup_le fun z ↦ ?_) C))
    obtain ⟨y, hy⟩ : ∃ y : L.torsionPoints, (z : V) = F c y :=
      ⟨⟨e.symm z, h.mem_torsionPoints_of_map_mem hc (by rw [← he, e.apply_symm_apply]; exact
        z.property)⟩, by rw [← he, e.apply_symm_apply]⟩
    exact h.thetaSize_eigensum_mul_le hc he ht h_ker ξ k hy
      (by rw [Submodule.coe_add, hy, hw, map_add])
  -- the eigensums add up to `n • (t ∘ e⁻¹)`
  have h_main : φ x * v n ≤ NNReal.sqrt (C * S) := by
    calc φ x * v n = thetaSize L v B ((n : ℂ) • (t ∘ e.symm)) ⟨F c x, hx⟩ := by
          rw [thetaSize_smul, thetaSize_comp_symm he t rfl, mul_comm]
      _ = thetaSize L v B (∑ ξ, s ξ) ⟨F c x, hx⟩ := by rw [h.sum_eigensum hgL k hk]
      _ ≤ NNReal.sqrt (C * S) := thetaSize_sum_le fun ξ _ ↦ h_each ξ
  have hn : v (n : ℂ) ≠ 0 := (Valuation.ne_zero_iff v).mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  calc φ x ^ 2 = (φ x * v n) ^ 2 * (v n)⁻¹ ^ 2 := by
        rw [mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, mul_one]
    _ ≤ (C * S) * (v n)⁻¹ ^ 2 := by grw [NNReal.le_sqrt_iff_sq_le.mp h_main]
    _ = C * (v n)⁻¹ ^ 2 * S := by ring

end Descent

/-! ### Existence of a constant -/

section Constant

variable [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] {v : Valuation ℂ ℝ≥0}

/-- If arbitrarily close to `0` there are right inverses `e` of multiplications `F c` such that
the torsion points killed by `F c` modulo `L` have the constant `1` in degree `B + B`, then a
continuous function vanishing at every torsion point `y` such that `y + y - w` has the constant `1`
in degree `B + B` vanishes at `0`: it vanishes at the midpoints of `w` and the points of the
lattices `c⁻¹ L`, which have arbitrarily small mesh. -/
private theorem apply_zero_eq_zero_of_vanishes
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, (∀ x, F c (e x) = x) ∧
      ∀ y : L.torsionPoints, F c y ∈ L → HasShiftBound L v (B + B) y 1)
    {w : L.torsionPoints} {f : V → ℂ} (hf : Continuous f)
    (h_zero : ∀ y : L.torsionPoints, HasShiftBound L v (B + B) (y + y - w) 1 → f y = 0) :
    f 0 = 0 := by
  have ht : Filter.Tendsto (fun e : V →L[ℂ] V ↦ e.restrictScalars ℝ) (nhds 0) (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousLinearMap.norm_restrictScalars] using tendsto_norm_zero
  have hg : (fun z ↦ f ((2 : ℂ)⁻¹ • ((w : V) + z))) = 0 := by
    refine (hf.comp (by fun_prop)).eq_zero_of_vanishes_on_lattices_of_small_mesh (L := L)
      (ht.frequently (h_frequently.mono fun e ⟨c, hce, h_one⟩ ↦
        ⟨(F c).restrictScalars ℝ, hce, fun z hz ↦ ?_⟩))
    have hz' : z ∈ L.torsionPoints :=
      h.mem_torsionPoints_of_map_mem (injective_of_rightInverse hce)
        (L.mem_torsionPoints_of_mem hz)
    obtain ⟨n, hn, hwz⟩ := Submodule.mem_torsionPoints_iff.mp (add_mem w.property hz')
    have hm : (2 : ℂ)⁻¹ • ((w : V) + z) ∈ L.torsionPoints := by
      refine Submodule.mem_torsionPoints_iff.mpr ⟨n * 2, mul_ne_zero hn two_ne_zero, ?_⟩
      rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul, Nat.cast_two,
        mul_inv_cancel₀ two_ne_zero, one_smul]
    refine h_zero ⟨_, hm⟩ ?_
    have hmz : (⟨_, hm⟩ + ⟨_, hm⟩ - w : L.torsionPoints) = ⟨z, hz'⟩ := by
      ext
      simp only [Submodule.coe_sub, Submodule.coe_add, ← two_smul ℂ, smul_smul,
        mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, add_sub_cancel_left]
    exact hmz ▸ h_one ⟨z, hz'⟩ hz
  simpa using congrFun hg (-(w : V))

omit [FiniteDimensional ℂ V] [DiscreteTopology L] [IsZLattice ℝ L] in
/-- For a theta function `f` of degree `B` and any multiplier, and a point `x`, the function
`y ↦ exp (-B (x, x)) f (x - y) f (x + y)` is a theta function of `2 • D` for the datum `D` of the
Hermitian action: the multiplier of `f` cancels, and that of `2 • D` is `χ ^ 2 = 1`. -/
private theorem mem_thetaSpace_two_smul {D' : AppellHumbertData L} (hD' : D'.form = B)
    {f : V → ℂ} (hf : f ∈ D'.thetaSpace) (x : V) :
    (fun y ↦ exp (-B x x) * f (x - y) * f (x + y)) ∈ (2 • h.appellHumbertData).thetaSpace := by
  have hfd := differentiable_of_mem_thetaSpace hf
  refine (mem_thetaSpace_iff _).mpr ⟨by fun_prop, fun l z ↦ ?_⟩
  have h1 := apply_add_of_mem_thetaSpace hf l (x + z)
  have h2 := apply_add_of_mem_thetaSpace hf l (x - (z + l))
  rw [show x - (z + l) + l = x - z by abel] at h2
  have hsq : (h.appellHumbertData.semichar l : ℂ) ^ 2 = 1 := by
    rw [← Circle.coe_pow, h.semichar_apply_sq_eq_one, Circle.coe_one]
  have hexp : B l (x + z) + B l l / 2 =
      (B l z + B l l / 2) + (B l z + B l l / 2) + (B l (x - (z + l)) + B l l / 2) := by
    simp only [map_add, map_sub]
    ring
  rw [show x + (z + l) = x + z + l by abel, h1, h2, factor_nsmul, factor_def, factor_def,
    factor_def, hD', form_appellHumbertData, hexp, exp_add, exp_add, mul_pow, hsq]
  ring

/-- **Some constant exists.** Suppose that arbitrarily close to `0` there are continuous linear maps
`e` with `F c ∘ e = id` for some `c ∈ R` such that every torsion point `y` with `F c y ∈ L` has the
constant `1` in degree `B + B`. Then every torsion point `w` has the constant `C` in degree `B` for
all sufficiently large `C`. -/
theorem eventually_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, (∀ x, F c (e x) = x) ∧
      ∀ y : L.torsionPoints, F c y ∈ L → HasShiftBound L v (B + B) y 1)
    (w : L.torsionPoints) : ∀ᶠ C : ℝ≥0 in Filter.atTop, HasShiftBound L v B w C := by
  -- The evaluations `ev y`, scaled by `exp (-B (y, y))`, on the finite-dimensional space `Θ` of
  -- theta functions of `2 • D`, at the points `y` such that `y + y - w` has the constant `1`, have
  -- no common zero outside the kernel of `ev 0`; so `ev 0` is a finite combination of them, and
  -- the valuations of the coefficients give the constant.
  set Θ := (2 • h.appellHumbertData).thetaSpace
  have := (h.isPositive.nsmul two_ne_zero).finiteDimensional_thetaSpace
  let ev (y : V) : Θ →ₗ[ℂ] ℂ := exp (-B y y) • (LinearMap.proj y ∘ₗ Θ.subtype)
  have h_ker : ⨅ y : {y : L.torsionPoints // HasShiftBound L v (B + B) (y + y - w) 1},
      LinearMap.ker (ev y) ≤ LinearMap.ker (ev 0) := by
    intro f hf
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hf ⊢
    have h0 := h.apply_zero_eq_zero_of_vanishes h_frequently
      (differentiable_of_mem_thetaSpace f.property).continuous fun y hy ↦ by
        simpa [ev, exp_ne_zero] using hf ⟨y, hy⟩
    simp [ev, h0]
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker h_ker)
  filter_upwards [Filter.eventually_ge_atTop (g.support.sup fun y ↦ v (g y))] with C hC
  refine hasShiftBound_iff.mpr fun φ hφ _ x ↦ ?_
  obtain ⟨D', hD'B, -, f, hf, rfl⟩ := mem_thetaSizes_iff.mp hφ
  let P : Θ := ⟨fun y ↦ exp (-B x x) * f (x - y) * f (x + y), h.mem_thetaSpace_two_smul hD'B hf x⟩
  have hP (y : L.torsionPoints) :
      v (ev y P) = thetaSize L v B f (x - y) * thetaSize L v B f (x + y) := by
    have hexp : -B y y + -B x x = -(B (x - y) (x - y) / 2) + -(B (x + y) (x + y) / 2) := by
      simp only [map_sub, map_add, _root_.sub_apply, _root_.add_apply]
      ring
    rw [thetaSize_apply, thetaSize_apply, ← map_mul, Submodule.coe_sub, Submodule.coe_add]
    simp only [ev, P, LinearMap.smul_apply, LinearMap.coe_comp, comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, smul_eq_mul]
    rw [show exp (-B y y) * (exp (-B x x) * f (x - y) * f (x + y)) =
      exp (-B y y + -B x x) * (f (x - y) * f (x + y)) by rw [exp_add]; ring, hexp, exp_add]
    ring_nf
  calc thetaSize L v B f x ^ 2 = v (ev 0 P) := by
        simpa [sq] using (hP 0).symm
    _ = v (∑ y ∈ g.support, g y * ev y P) := by
        rw [← hg]
        simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    _ ≤ C * ⨆ z, thetaSize L v B f z * thetaSize L v B f (z + w) := v.map_sum_le fun y hy ↦ by
        rw [map_mul, hP]
        refine mul_le_mul' ((Finset.le_sup (f := fun y ↦ v (g y)) hy).trans hC)
          (mul_le_iSup_of_hasShiftBound hφ hφ ?_)
        convert y.property using 2
        abel

/-! ### The contraction -/

omit [StarRing R] h [DiscreteTopology L] [IsZLattice ℝ L] in
/-- If `F c ∘ e = id` and `B - e^* (B + B)` has a positive Riemann form, then
`c^* (a • B) - (a • B + a • B)` has a positive Riemann form for every `a ≠ 0`. -/
private theorem hasPositiveRiemannForm_pullbackForm_nsmul_sub {c : R} {e : V →L[ℂ] V}
    (hce : ∀ x, F c (e x) = x)
    (h_pos : (B - (B + B).pullbackForm e).HasPositiveRiemannForm) {a : ℕ} (ha : a ≠ 0) :
    ((a • B).pullbackForm (F c) - (a • B + a • B)).HasPositiveRiemannForm := by
  have hinj := injective_of_rightInverse hce
  refine ContinuousLinearMap.hasPositiveRiemannForm_iff.mpr fun z hz ↦ ?_
  have hu : F c z ≠ 0 := fun h0 ↦ hz (hinj (h0.trans (map_zero (F c)).symm))
  have hez : e (F c z) = z := hinj (hce _)
  have h := ContinuousLinearMap.hasPositiveRiemannForm_iff.mp h_pos (F c z) hu
  simp only [ContinuousLinearMap.riemannForm_sub, ContinuousLinearMap.riemannForm_add,
    ContinuousLinearMap.riemannForm_nsmul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, ContinuousLinearMap.riemannForm_pullbackForm, map_smul, hez,
    nsmul_eq_mul] at h ⊢
  nlinarith [(Nat.cast_pos (α := ℝ)).mpr (Nat.pos_of_ne_zero ha)]

/-- **The constant `v (#(c⁻¹ L ⧸ L))⁻²` holds everywhere.** Let `F c ∘ e = id`, let the torsion
points killed by `F c` modulo `L` have the constant `1` in every degree, and let `B - e^* (B + B)`
have a positive Riemann form. If some constant holds in every case (as given by
`TauCeti.IsHermitianAction.eventually_hasShiftBound`), then every torsion point has the constant
`v (#(c⁻¹ L ⧸ L))⁻²` in every degree: by the doubling argument of
`TauCeti.AppellHumbertData.HasShiftBound.of_doubling` on the points killed by a multiple, together
with the descent `TauCeti.IsHermitianAction.hasShiftBound_of_map`. -/
private theorem hasShiftBound_inv_sq
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, (∀ x, F c (e x) = x) ∧
      ∀ (A : V →L[ℝ] V →L[ℂ] ℂ) (y : L.torsionPoints), F c y ∈ L → HasShiftBound L v A y 1)
    {c : R} {e : V →L[ℂ] V} (hce : ∀ x, F c (e x) = x)
    (h_ker : ∀ (A : V →L[ℝ] V →L[ℂ] ℂ) (y : L.torsionPoints), F c y ∈ L →
      HasShiftBound L v A y 1)
    (h_pos : (B - (B + B).pullbackForm e).HasPositiveRiemannForm)
    (A : V →L[ℝ] V →L[ℂ] ℂ) (w : L.torsionPoints) :
    HasShiftBound L v A w ((v (Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℂ))⁻¹ ^ 2) := by
  have hinj := injective_of_rightInverse hce
  have : HasUniqueDiv V := .of_isTorsionFree ℂ V
  obtain ⟨m, hm, hmw⟩ := Submodule.mem_torsionPoints_iff.mp w.property
  obtain ⟨a, ha, h_exceeds⟩ := (h.hasPositiveRiemannForm.eventually_nsmul_sub A).exists
  have h_mul := h.nsmul ha
  -- it suffices to treat the degree `a • B`, which exceeds `A`
  suffices h_aB : ∀ y : L.comap (m • L.torsionPoints.subtype),
      HasShiftBound L v (a • B) y ((v (Nat.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℂ))⁻¹ ^ 2) by
    refine HasShiftBound.of_hasPositiveRiemannForm_sub h_mul.isAmpleType
      (by rwa [form_appellHumbertData]) fun f hf ↦ ?_
    have hσ := thetaSize_mem_thetaSizes (v := v) h_mul.isAmpleType hf
    rw [form_appellHumbertData] at hσ ⊢
    exact hasShiftBound_iff.mp (h_aB ⟨w, by simpa [Submodule.mem_comap] using hmw⟩) _ hσ
      (bddAbove_of_mem_thetaSizes hσ)
  refine HasShiftBound.of_doubling (fun _ : L.comap (m • L.torsionPoints.subtype) ↦ a • B)
    (fun y ↦ (y : L.torsionPoints)) ?_ fun D hD y ↦ ?_
  · -- some constant serves all the points killed by `m` modulo `L`, a finite set of classes
    have h_fin := Submodule.finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ hm
      (p := fun y ↦ {D : ℝ≥0 | HasShiftBound L v (a • B) y D}) fun y y' hyy' ↦ Set.ext fun D ↦
        hasShiftBound_iff_of_sub_mem (by
          simpa only [Submodule.mkQ_apply, Submodule.Quotient.eq] using hyy')
    have h_mem := (Filter.sInter_mem h_fin).mpr (Set.forall_mem_range.mpr fun y ↦
      h_mul.eventually_hasShiftBound (h_frequently.mono fun e ⟨c, hce, h_one⟩ ↦
        ⟨c, hce, fun y hy ↦ h_one _ y hy⟩) (y : L.torsionPoints))
    obtain ⟨D₀, hD₀⟩ := Filter.nonempty_of_mem h_mem
    exact ⟨D₀, fun y ↦ Set.mem_sInter.mp hD₀ _ ⟨y, rfl⟩⟩
  · -- a constant on these points descends along `c` to twice the degree
    have hcy : m • F c y ∈ L := by
      rw [← map_nsmul]
      have hy := Submodule.mem_comap.mp y.property
      simp only [LinearMap.smul_apply, Submodule.coe_subtype] at hy
      exact h.map_mem c hy
    have hy' := h.map_mem_torsionPoints (c := c) (y : L.torsionPoints).property
    exact h_mul.hasShiftBound_of_map hinj (fun y hy ↦ h_ker _ y hy)
      (hasPositiveRiemannForm_pullbackForm_nsmul_sub hce h_pos ha)
      (w' := ⟨F c y, hy'⟩) rfl (hD ⟨⟨F c y, hy'⟩, by simpa [Submodule.mem_comap] using hcy⟩)

/-- **The multiplicative norm from small right inverses.** Suppose that arbitrarily close to `0`
there are continuous linear maps `e` with `F c ∘ e = id` for some `c ∈ R` such that every torsion
point `y` with `F c y ∈ L` has the constant `1` in every degree. Then `L` has a multiplicative
theta norm at `v`: for sizes `φ`, `ψ` of any degrees, `sup (φ ψ) = sup φ · sup ψ`. -/
theorem hasMultiplicativeThetaNorm_of_frequently_hasShiftBound
    (h_frequently : ∃ᶠ e : V →L[ℂ] V in nhds 0, ∃ c : R, (∀ x, F c (e x) = x) ∧
      ∀ (A : V →L[ℝ] V →L[ℂ] ℂ) (y : L.torsionPoints), F c y ∈ L → HasShiftBound L v A y 1) :
    HasMultiplicativeThetaNorm L v := by
  obtain ⟨e, ⟨c, hce, h_ker⟩, h_pos⟩ := (h_frequently.and_eventually
    (h.hasPositiveRiemannForm.eventually_sub_pullbackForm (B + B))).exists
  -- a constant valid in every degree improves to `1` by the doubling argument
  have h_one (w : L.torsionPoints) (A : V →L[ℝ] V →L[ℂ] ℂ) : HasShiftBound L v A w 1 :=
    HasShiftBound.of_doubling (fun A ↦ A) (fun _ ↦ w)
      ⟨_, fun A ↦ h.hasShiftBound_inv_sq h_frequently hce h_ker h_pos A w⟩
      (fun D hD A ↦ by simpa using hD (A + A)) A
  refine hasMultiplicativeThetaNorm_iff.mpr fun A A' φ ψ hφ hψ hbφ hbψ ↦
    (ciSup_mul_le_ciSup_mul_ciSup hbφ hbψ).antisymm (NNReal.iSup_mul_iSup_le fun x y ↦ ?_)
  simpa using mul_le_iSup_of_hasShiftBound hφ hψ (h_one (y - x - 0) (A + A'))

end Constant

end TauCeti.IsHermitianAction
