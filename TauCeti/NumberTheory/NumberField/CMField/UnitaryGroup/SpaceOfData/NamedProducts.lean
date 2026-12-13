/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport

/-!
# Products and transport of named data

Let `S` be a set of finite places disjoint from its conjugate and `Ψ·` the operator on the space
of data named by a Schwartz–Bruhat function `Ψ` above `S` (`TauCeti.WeilData.schrodingerOp`).
For a splitting `e : n₁ ⊕ n₂ ≃ n` compatible with the signs and `Θ(x) = Ψ₁(x₁) Ψ₂(x₂)`,
`(Ψ₁·f₁) ⊠ (Ψ₂·f₂) = Θ·(f₁ ⊠ f₂)`. For a change of coordinates `D` whose finite part `B` satisfies
`B(e_{S'} x) = e_S B(x)` and `B(e_{S' ∪ conj S'} x) = e_{S ∪ conj S} B(x)`,
`D_φ (Ψ·f) = (σ ∘ Ψ ∘ B)·(D_φ f)`.
With `vac ⊠ vac = vac` and `D_φ vac = vac` these give `(Ψ₁·vac) ⊠ (Ψ₂·vac) = Θ·vac` and
`D_φ (Ψ·vac) = (σ ∘ Ψ ∘ B)·vac`.

## Main results

* `TauCeti.WeilData.boxProd_schrodingerOp`, `TauCeti.WeilData.CoordChange.map_schrodingerOp`:
  products and transport of named data.
* `TauCeti.WeilData.boxProd_projOn`, `TauCeti.WeilData.CoordChange.map_projOn`: `P^S` commutes
  with `⊠` and is carried to `P^{S'}` by `D_φ`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Weil/MixedModel/NamedData.lean`, declarations `New.CoordChange.map_schrodingerOp`,
`New.Space.boxProd_projOn` and `New.Space.boxProd_schrodingerOp`. Here the statements are for
arbitrary data, and the character identity and box preservation, fields of the grh-lean change of
coordinates, are derived from the finite datum and the finite vacuum.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField Matrix TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n₁ n₂ : Type*} {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n}
  {S : Set (HeightOneSpectrum (𝓞 E))}

/-! ### Products -/

omit [IsCMField E] in
/-- Membership in a box splits along `e : n₁ ⊕ n₂ ≃ n`. -/
theorem mem_integralBox_iff_comp_inl_and_comp_inr [Finite n] [Finite n₁] [Finite n₂]
    (T : Set (HeightOneSpectrum (𝓞 E))) (x : n → 𝔸ᶠ[E]) :
    x ∈ integralBox T ↔ x ∘ e ∘ Sum.inl ∈ integralBox T ∧ x ∘ e ∘ Sum.inr ∈ integralBox T := by
  simp only [mem_integralBox_iff, projectPlaces_eq_smul, Pi.smul_apply, Function.comp_apply]
  rw [← e.forall_congr_right, Sum.forall]

omit [IsCMField E] in
/-- The indicator of the box `B_T` in `𝔸_fⁿ` is the product of the indicators of its parts. -/
theorem indicator_integralBox_comp [Finite n] [Finite n₁] [Finite n₂]
    (T : Set (HeightOneSpectrum (𝓞 E))) (x : n → 𝔸ᶠ[E]) :
    (integralBox (K := E) (ι := n₁) T : Set (n₁ → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        (x ∘ e ∘ Sum.inl) *
      (integralBox (K := E) (ι := n₂) T : Set (n₂ → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ))
        (x ∘ e ∘ Sum.inr) =
      (integralBox (K := E) (ι := n) T : Set (n → 𝔸ᶠ[E])).indicator (fun _ ↦ 1) x := by
  classical
  simp only [Set.indicator_apply, SetLike.mem_coe,
    mem_integralBox_iff_comp_inl_and_comp_inr (e := e) T x]
  split_ifs <;> simp_all

variable [Fintype n] [Fintype n₁] [Fintype n₂]

/-- Schrödinger operators act factorwise on products of functions: with `y = (y₁, y₂)` joined
along `e`, `ρ(y₁) Ψ₁ (x₁) · ρ(y₂) Ψ₂ (x₂) = ρ(y) (Ψ₁ ⊠ Ψ₂) (x)`. -/
theorem schrodingerAct_mul_schrodingerAct_comp (a : 𝔸ᶠ[E]) (y₁ : n₁ → 𝔸ᶠ[E])
    (y₂ : n₂ → 𝔸ᶠ[E]) (Ψ₁ : (n₁ → 𝔸ᶠ[E]) → ℂ) (Ψ₂ : (n₂ → 𝔸ᶠ[E]) → ℂ) (x : n → 𝔸ᶠ[E]) :
    W.schrodingerAct a y₁ Ψ₁ (x ∘ e ∘ Sum.inl) * W.schrodingerAct a y₂ Ψ₂ (x ∘ e ∘ Sum.inr) =
      W.schrodingerAct a (Sum.elim y₁ y₂ ∘ e.symm)
        (fun x ↦ Ψ₁ (x ∘ e ∘ Sum.inl) * Ψ₂ (x ∘ e ∘ Sum.inr)) x := by
  have hdot : star (Sum.elim y₁ y₂ ∘ e.symm) ⬝ᵥ (2 • x + Sum.elim y₁ y₂ ∘ e.symm) =
      star y₁ ⬝ᵥ (2 • (x ∘ e ∘ Sum.inl) + y₁) + star y₂ ⬝ᵥ (2 • (x ∘ e ∘ Sum.inr) + y₂) := by
    simp [dotProduct, ← e.sum_comp]
  have hx₁ : x ∘ e ∘ Sum.inl + y₁ = (x + Sum.elim y₁ y₂ ∘ e.symm) ∘ e ∘ Sum.inl := by ext; simp
  have hx₂ : x ∘ e ∘ Sum.inr + y₂ = (x + Sum.elim y₁ y₂ ∘ e.symm) ∘ e ∘ Sum.inr := by ext; simp
  simp only [schrodingerAct_apply, hdot, mul_add, AddChar.map_add_eq_mul, hx₁, hx₂,
    Circle.coe_mul]
  ring

/-- The product `Ψ₁(x₁) Ψ₂(x₂)` of two combinations of translates of the box is the combination of
the translates by the joined vectors, with the products of the coefficients. -/
theorem schrodingerCombination_mul_comp (c₁ : (n₁ → 𝔸ᶠ[E]) →₀ ℂ) (c₂ : (n₂ → 𝔸ᶠ[E]) →₀ ℂ)
    (x : n → 𝔸ᶠ[E]) :
    W.schrodingerCombination S c₁ (x ∘ e ∘ Sum.inl) *
        W.schrodingerCombination S c₂ (x ∘ e ∘ Sum.inr) =
      W.schrodingerCombination S (c₁.sum fun y₁ a₁ ↦ c₂.sum fun y₂ a₂ ↦
        Finsupp.single (Sum.elim y₁ y₂ ∘ e.symm) (a₁ * a₂)) x := by
  simp only [map_finsuppSum, schrodingerCombination_single]
  simp only [schrodingerCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [mul_mul_mul_comm, schrodingerAct_mul_schrodingerAct_comp]
  simp only [OpenAddSubgroup.coe_toAddSubgroup, indicator_integralBox_comp]

/-- `Θ(x) = Ψ₁(x₁) Ψ₂(x₂)` is Schwartz–Bruhat above `S` if `Ψ₁` and `Ψ₂` are. -/
theorem mul_comp_mem_range_schrodingerCombination {Ψ₁ : (n₁ → 𝔸ᶠ[E]) → ℂ} {Ψ₂ : (n₂ → 𝔸ᶠ[E]) → ℂ}
    (h₁ : Ψ₁ ∈ LinearMap.range (W.schrodingerCombination S))
    (h₂ : Ψ₂ ∈ LinearMap.range (W.schrodingerCombination S)) :
    (fun x : n → 𝔸ᶠ[E] ↦ Ψ₁ (x ∘ e ∘ Sum.inl) * Ψ₂ (x ∘ e ∘ Sum.inr)) ∈
      LinearMap.range (W.schrodingerCombination S) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨_, funext fun x ↦ (W.schrodingerCombination_mul_comp c₁ c₂ x).symm⟩

variable [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂] (hs : s ∘ e = Sum.elim s₁ s₂)

/-- The vacuum projections commute with products of data: `P^S f₁ ⊠ P^S f₂ = P^S (f₁ ⊠ f₂)`. -/
theorem boxProd_projOn (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.projOn s₁ S f₁) (W.projOn s₂ S f₂) = W.projOn s S (W.boxProd hs f₁ f₂) := by
  refine ReproducingModel.ext fun x ↦ ?_
  have h := mem_integralBox_iff_comp_inl_and_comp_inr (e := e) (S ∪ conjPlace ⁻¹' S)
    (W.α⁻¹ • x.2)
  simp only [Pi.smul_comp] at h
  simp only [boxProd_apply, projOn_apply_apply, adelicSplitEquiv_symm_apply]
  split_ifs <;> simp_all

/-- **Products of named data.** Let `S` be disjoint from its conjugate, `Ψ₁`, `Ψ₂` Schwartz–Bruhat
above `S` and `Θ(x) = Ψ₁(x₁) Ψ₂(x₂)`, where `x₁`, `x₂` are the parts of `x` along
`e : n₁ ⊕ n₂ ≃ n`. Then `(Ψ₁·f₁) ⊠ (Ψ₂·f₂) = Θ·(f₁ ⊠ f₂)`. -/
theorem boxProd_schrodingerOp (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (Ψ₁ : LinearMap.range (W.schrodingerCombination (n := n₁) S))
    (Ψ₂ : LinearMap.range (W.schrodingerCombination (n := n₂) S))
    (Θ : LinearMap.range (W.schrodingerCombination (n := n) S))
    (hΘ : ∀ x, (Θ : (n → 𝔸ᶠ[E]) → ℂ) x =
      (Ψ₁ : (n₁ → 𝔸ᶠ[E]) → ℂ) (x ∘ e ∘ Sum.inl) * (Ψ₂ : (n₂ → 𝔸ᶠ[E]) → ℂ) (x ∘ e ∘ Sum.inr))
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.schrodingerOp s₁ hc Ψ₁ f₁) (W.schrodingerOp s₂ hc Ψ₂ f₂) =
      W.schrodingerOp s hc Θ (W.boxProd hs f₁ f₂) := by
  obtain ⟨_, c₁, rfl⟩ := Ψ₁
  obtain ⟨_, c₂, rfl⟩ := Ψ₂
  have hj (y₁ : n₁ → 𝔸ᶠ[E]) (y₂ : n₂ → 𝔸ᶠ[E]) : adelicSplitEquiv E e (W.finVec (projectPlaces
      (S ∪ conjPlace ⁻¹' S) y₁), W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) y₂)) =
        W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (Sum.elim y₁ y₂ ∘ e.symm)) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp [finVec_apply, projectPlaces_eq_smul]
  -- `Θ` is the combination of the translates by the joined vectors, with product coefficients.
  rw [show Θ = ⟨_, LinearMap.mem_range_self _ _⟩ from Subtype.ext (funext fun x ↦
      (hΘ x).trans (W.schrodingerCombination_mul_comp c₁ c₂ x)),
    schrodingerOp_schrodingerCombination, schrodingerOp_schrodingerCombination,
    schrodingerOp_schrodingerCombination, W.heisenbergCombination_apply c₁,
    W.heisenbergCombination_apply c₂]
  simp only [Finsupp.sum, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    heisenbergCombination_single_apply, boxProd_dataHeisenbergRep, boxProd_projOn,
    hj, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm.trans (by simp only [mul_comm])

/-! ### Transport -/

omit [DecidableEq n] in
/-- The finite vacuum vanishes exactly off `Ôⁿ`. -/
theorem finiteVacuum_ne_zero_iff (w : n → 𝔸ᶠ[E]) :
    W.finiteVacuum n w ≠ 0 ↔ w ∈ piIntegralAdeles (𝓞 E) E n := by
  by_cases hw : w ∈ piIntegralAdeles (𝓞 E) E n <;> simp [hw]

namespace CoordChange

variable [DecidableEq (InfinitePlace E)] {W} {σ : ℂ →+* ℂ} (D : W.CoordChange s s₁ σ)
  {S' : Set (HeightOneSpectrum (𝓞 E))}

/-- If `B(e_{T'} x) = e_T B(x)` for all `x`, then `B` carries the box `B_{T'}` onto the box
`B_T`. -/
theorem finEquiv_mem_integralBox_iff {T T' : Set (HeightOneSpectrum (𝓞 E))}
    (h : ∀ x, D.finEquiv (indicatorOne (K := E) T' • x) = indicatorOne (K := E) T • D.finEquiv x)
    (z : n → 𝔸ᶠ[E]) :
    D.finEquiv z ∈ integralBox T ↔ z ∈ integralBox T' := by
  rw [mem_integralBox_iff, mem_integralBox_iff, projectPlaces_eq_smul, projectPlaces_eq_smul,
    ← mem_piIntegralAdeles, ← mem_piIntegralAdeles, ← h, ← finiteVacuum_ne_zero_iff,
    ← finiteVacuum_ne_zero_iff, D.finiteVacuum_finEquiv]

/-- If `B` carries the box `B_{S' ∪ conj S'}` onto the box `B_{S ∪ conj S}`, the transport of
data intertwines the vacuum projections: `D_φ (P^S f) = P^{S'} (D_φ f)`. -/
theorem map_projOn [RingHomIsometric σ]
    (h : ∀ z, D.finEquiv z ∈ integralBox (S ∪ conjPlace ⁻¹' S) ↔
      z ∈ integralBox (S' ∪ conjPlace ⁻¹' S')) (f : W.spaceOfData s₁) :
    D.map (W.projOn s₁ S f) = W.projOn s S' (D.map f) := by
  refine ReproducingModel.ext fun x ↦ ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [map_apply, projOn_apply_apply, projOn_apply_apply, map_apply, equiv_coordEquiv]
  split_ifs <;> simp_all [coordEquiv_apply, finCoord_apply]

variable (h₁ : ∀ x, D.finEquiv (indicatorOne (K := E) S' • x) =
    indicatorOne (K := E) S • D.finEquiv x)
  (h₂ : ∀ x, D.finEquiv (star (indicatorOne (K := E) S') • x) =
    star (indicatorOne (K := E) S) • D.finEquiv x)
include h₁ h₂

/-- The Schrödinger translates of the box are transported by `B`: if `B(e_{S'} x) = e_S B(x)` and
`B(conj e_{S'} x) = conj e_S B(x)`, then `σ((ρ(B w) 1_{B_S})(B x)) = (ρ(w) 1_{B_{S'}})(x)`. -/
theorem map_schrodingerAct_finEquiv (w x : n → 𝔸ᶠ[E]) :
    σ (W.schrodingerAct (indicatorOne (K := E) S) (D.finEquiv w)
        ((integralBox (K := E) (ι := n₁) S : Set (n₁ → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
        (D.finEquiv x)) =
      W.schrodingerAct (indicatorOne (K := E) S') w
        ((integralBox (K := E) (ι := n) S' : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1) x := by
  classical
  have hβ := D.map_finiteDatum_finEquiv (2 • x + w) (star (indicatorOne (K := E) S') • w)
  simp only [finiteDatum_apply, map_add, map_nsmul, h₂, star_smul, star_star, smul_dotProduct,
    smul_eq_mul, ← mul_assoc] at hβ
  rw [schrodingerAct_apply, schrodingerAct_apply, map_mul, hβ, ← map_add]
  simp only [Set.indicator_apply, SetLike.mem_coe, D.finEquiv_mem_integralBox_iff h₁]
  split_ifs <;> simp

/-- The transport `σ ∘ Ψ ∘ B` of a combination `Ψ` of translates of the box above `S` is the
combination of the translates by `B⁻¹ y` above `S'`, with coefficients `σ a`. -/
theorem map_schrodingerCombination_finEquiv (c : (n₁ → 𝔸ᶠ[E]) →₀ ℂ) (x : n → 𝔸ᶠ[E]) :
    σ (W.schrodingerCombination S c (D.finEquiv x)) = W.schrodingerCombination S'
      (c.sum fun y a ↦ Finsupp.single (D.finEquiv.symm y) (σ a)) x := by
  simp only [map_finsuppSum, schrodingerCombination_single]
  simp only [schrodingerCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [OpenAddSubgroup.coe_toAddSubgroup]
  rw [← D.map_schrodingerAct_finEquiv h₁ h₂, ContinuousAddEquiv.apply_symm_apply]

/-- `σ ∘ Ψ ∘ B` is Schwartz–Bruhat above `S'` if `Ψ` is Schwartz–Bruhat above `S`. -/
theorem comp_finEquiv_mem_range_schrodingerCombination
    {Ψ : (n₁ → 𝔸ᶠ[E]) → ℂ} (hΨ : Ψ ∈ LinearMap.range (W.schrodingerCombination S)) :
    (fun x ↦ σ (Ψ (D.finEquiv x))) ∈ LinearMap.range (W.schrodingerCombination (n := n) S') := by
  obtain ⟨c, rfl⟩ := hΨ
  exact ⟨_, funext fun x ↦ (D.map_schrodingerCombination_finEquiv h₁ h₂ c x).symm⟩

omit h₂ in
/-- **Transport of named data.** Let `S` and `S'` be disjoint from their conjugates and let the
finite part `B` of `D` carry `e_{S'}` to `e_S` and `e_{S' ∪ conj S'}` to `e_{S ∪ conj S}`:
`B(e_{S'} x) = e_S B(x)` and `B(e_{S' ∪ conj S'} x) = e_{S ∪ conj S} B(x)`. If `Ψ` is
Schwartz–Bruhat above `S` and `Ψ' = σ ∘ Ψ ∘ B`, then `D_φ (Ψ·f) = Ψ'·(D_φ f)`. -/
theorem map_schrodingerOp [RingHomIsometric σ]
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (hc' : indicatorOne (K := E) S' * star (indicatorOne (K := E) S') = 0)
    (hU : ∀ x, D.finEquiv (indicatorOne (K := E) (S' ∪ conjPlace ⁻¹' S') • x) =
      indicatorOne (K := E) (S ∪ conjPlace ⁻¹' S) • D.finEquiv x)
    (Ψ : LinearMap.range (W.schrodingerCombination (n := n₁) S))
    (Ψ' : LinearMap.range (W.schrodingerCombination (n := n) S'))
    (hΨ' : ∀ x, (Ψ' : (n → 𝔸ᶠ[E]) → ℂ) x = σ ((Ψ : (n₁ → 𝔸ᶠ[E]) → ℂ) (D.finEquiv x)))
    (f : W.spaceOfData s₁) :
    D.map (W.schrodingerOp s₁ hc Ψ f) = W.schrodingerOp s hc' Ψ' (D.map f) := by
  obtain ⟨_, c, rfl⟩ := Ψ
  have h₂ (x : n → 𝔸ᶠ[E]) : D.finEquiv (star (indicatorOne (K := E) S') • x) =
      star (indicatorOne (K := E) S) • D.finEquiv x := by
    simpa only [indicatorOne_union_preimage_conjPlace_of_mul_star_eq_zero, hc, hc', add_smul,
      map_add, h₁, add_right_inj] using hU x
  have hU' (y : n₁ → 𝔸ᶠ[E]) : D.finEquiv.symm (projectPlaces (S ∪ conjPlace ⁻¹' S) y) =
      projectPlaces (S' ∪ conjPlace ⁻¹' S') (D.finEquiv.symm y) := by
    rw [ContinuousAddEquiv.symm_apply_eq, projectPlaces_eq_smul, projectPlaces_eq_smul, hU,
      ContinuousAddEquiv.apply_symm_apply]
  have hϱ (y : n₁ → 𝔸ᶠ[E]) (g : W.spaceOfData s₁) :
      D.map (W.dataHeisenbergRep s₁ (W.finVec y) g) =
        W.dataHeisenbergRep s (W.finVec (D.finEquiv.symm y)) (D.map g) := by
    rw [← map_dataHeisenbergRep, equiv_finVec, ContinuousAddEquiv.apply_symm_apply]
  have hP := D.map_projOn (D.finEquiv_mem_integralBox_iff hU) f
  rw [show Ψ' = ⟨_, LinearMap.mem_range_self _ _⟩ from Subtype.ext (funext fun x ↦
      (hΨ' x).trans (D.map_schrodingerCombination_finEquiv h₁ h₂ c x)),
    schrodingerOp_schrodingerCombination, schrodingerOp_schrodingerCombination,
    W.heisenbergCombination_apply c]
  simp only [Finsupp.sum, map_sum, map_smulₛₗ, _root_.sum_apply, heisenbergCombination_single_apply,
    hϱ, hP, hU']

end CoordChange

end TauCeti.WeilData
