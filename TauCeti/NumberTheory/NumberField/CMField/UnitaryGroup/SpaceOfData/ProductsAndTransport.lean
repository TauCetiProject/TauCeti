/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.Transport
import TauCeti.Analysis.Complex.RingHomIsometric

/-!
# Products of data and changes of coordinates

Let `E` be a CM field with Weil data `(j, α, υ)`. This file treats two constructions on the spaces
of data `𝒮(V)` (`TauCeti.WeilData.spaceOfData`).

**Products.** A bijection `e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = s₁ ⊔ s₂` splits `𝔸^n` as `𝔸^{n₁} × 𝔸^{n₂}`
(`TauCeti.adelicSplitEquiv`), and along this splitting the adelic Heisenberg datum and the
adelic vacuum of the signs `s` are the products of those of `s₁` and `s₂`
(`TauCeti.WeilData.splitOrthogonalSum`). The tensor product of the orthogonal sum is the product
of data `(f₁ ⊠ f₂)(x) = f₁(x₁) f₂(x₂)` (`TauCeti.WeilData.boxProd`), a bounded bilinear map
`𝒮(V₁) × 𝒮(V₂) → 𝒮(V)` with `vac ⊠ vac = vac`, `ϱ(x)(f₁ ⊠ f₂) = ϱ(x₁) f₁ ⊠ ϱ(x₂) f₂`,
`‖f₁ ⊠ f₂‖ = ‖f₁‖ ‖f₂‖` and `⟨f₁ ⊠ f₂, f₁′ ⊠ f₂′⟩ = ⟨f₁, f₁′⟩ ⟨f₂, f₂′⟩`. It is compatible with the
real insertion: `(v₁ ⊗ f₁) ⊠ (v₂ ⊗ f₂) = (v₁ ⊠ v₂) ⊗ (f₁ ⊠ f₂)`, where `v₁ ⊠ v₂` is the external
product `TauCeti.Fock.boxProd` of Fock vectors along the induced splitting of the real
coordinates.

**Changes of coordinates.** Let `σ` be an isometric ring endomorphism of `ℂ` (in the uses, the
identity or complex conjugation). A change of coordinates `TauCeti.WeilData.CoordChange` is a
pair of a change `A` of the real coordinates that keeps the Gaussian and keeps the Fock datum up
to `σ`, and an additive homeomorphism `B` of the finite coordinates that keeps the finite vacuum
and keeps the finite datum `ψ₀(½ y* x)` up to `σ`; the finite vacuum is kept when
`B(Ô^n) = Ô^{n₁}` and `B(x)* B(x) = −x* x`. Read in the real and finite
coordinates it is an isomorphism `φ : 𝔸^n ≃ 𝔸^{n₁}` that keeps the adelic vacuum and the adelic
Heisenberg datum up to `σ`, and `D_φ f = σ ∘ f ∘ φ` (`TauCeti.WeilData.CoordChange.map`) is a
norm-preserving bijective `σ`-semilinear map `𝒮(V₁) → 𝒮(V)` with `D_φ(ϱ(φ x) f) = ϱ(x) D_φ f`
and `D_φ vac = vac`, compatible with the real insertion.

## Main definitions

* `TauCeti.adelicSplitEquiv`, `TauCeti.realSplitEquiv`: the splittings of the adelic vectors and
  of the real coordinates along `e : n₁ ⊕ n₂ ≃ n`.
* `TauCeti.WeilData.splitOrthogonalSum`: the adelic datum as an orthogonal sum along the
  splitting.
* `TauCeti.WeilData.boxProd`: the product `f₁ ⊠ f₂` of data.
* `TauCeti.WeilData.CoordChange`: a change of coordinates, with its isomorphism
  `TauCeti.WeilData.CoordChange.equiv` of adelic vectors.
* `TauCeti.WeilData.CoordChange.map`, `TauCeti.WeilData.CoordChange.realMap`: the transport of
  data and of Fock vectors of the real coordinates along a change of coordinates.

## Main results

* `TauCeti.adelicHeisenbergDatum_adelicSplitEquiv`,
  `TauCeti.WeilData.adelicVacuum_adelicSplitEquiv`: the adelic datum and the adelic vacuum along
  a splitting.
* `TauCeti.WeilData.boxProd_apply`, `TauCeti.WeilData.boxProd_dataVacuum`,
  `TauCeti.WeilData.dataHeisenbergRep_boxProd`, `TauCeti.WeilData.norm_boxProd`,
  `TauCeti.WeilData.innerSL_boxProd`, `TauCeti.WeilData.boxProd_realIntegrated`: the product of
  data.
* `TauCeti.WeilData.CoordChange.map_adelicHeisenbergDatum_equiv`,
  `TauCeti.WeilData.CoordChange.adelicVacuum_equiv`: a change of coordinates keeps the adelic
  datum up to `σ` and the adelic vacuum.
* `TauCeti.WeilData.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg`: a finite part `B` with
  `B(Ô^n) = Ô^{n₁}` and `B(x)* B(x) = −x* x` keeps the finite vacuum.
* `TauCeti.WeilData.CoordChange.map_apply`, `TauCeti.WeilData.CoordChange.norm_map`,
  `TauCeti.WeilData.CoordChange.map_dataVacuum`,
  `TauCeti.WeilData.CoordChange.map_dataHeisenbergRep`,
  `TauCeti.WeilData.CoordChange.innerSL_map`, `TauCeti.WeilData.CoordChange.map_bijective`,
  `TauCeti.WeilData.CoordChange.map_realIntegrated`: the transport of data.

The Weil representations of block diagonal elements on products and of intertwined elements
under transport are not treated here: they need the adelic multiplier, after which the abstract
`TauCeti.HeisenbergDatum.OrthogonalSum.weilRep_tmul` and
`TauCeti.ReproducingModel.transport_weilRep` apply.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, revision bc0e48a9c6, Apache 2.0),
file `src/Lib/Weil/Construction/ProductsAndTransport.lean` (`New.Space.boxProd`,
`New.Space.boxProd_val`, `New.Space.rho_boxProd`, `New.Space.boxProd_rho`,
`New.Space.boxProd_vacElem`, `New.Space.boxProd_integrated`, `New.CoordChange`,
`New.CoordChange.beta_phi`, `New.CoordChange.vacuumFn_apply`, `New.CoordChange.map`,
`New.CoordChange.map_rho`, `New.CoordChange.map_vacElem`, `New.CoordChange.realMap`,
`New.CoordChange.map_integrated`). That repository descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here both
constructions are instances of the abstract orthogonal sums and transport of reproducing models,
`TauCeti.HeisenbergDatum.OrthogonalSum.tmul` and `TauCeti.ReproducingModel.transport`, and a
change of coordinates is given by its real and finite parts, the isomorphism of adelic vectors
being derived from them.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open MeasureTheory Matrix
open TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] {n n₁ n₂ : Type*} {s : n → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-! ### Splitting the coordinates -/

section Split

variable (E) (e : n₁ ⊕ n₂ ≃ n)

/-- The splitting `Φ × n₁ ⊔ Φ × n₂ ≃ Φ × n` of the real coordinates induced by a splitting
`e : n₁ ⊕ n₂ ≃ n` of the coordinates. -/
def realSplitEquiv : (InfinitePlace E × n₁) ⊕ (InfinitePlace E × n₂) ≃ InfinitePlace E × n :=
  (Equiv.prodSumDistrib (InfinitePlace E) n₁ n₂).symm.trans
    ((Equiv.refl (InfinitePlace E)).prodCongr e)

@[simp]
theorem realSplitEquiv_inl (p : InfinitePlace E × n₁) :
    realSplitEquiv E e (.inl p) = (p.1, e (.inl p.2)) :=
  (rfl)

@[simp]
theorem realSplitEquiv_inr (p : InfinitePlace E × n₂) :
    realSplitEquiv E e (.inr p) = (p.1, e (.inr p.2)) :=
  (rfl)

variable [NumberField E]

/-- The splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^n` of adelic vectors along `e : n₁ ⊕ n₂ ≃ n`, in the
infinite and finite components: the coordinate at `e (inl i)` is that of the first part at `i`,
and the coordinate at `e (inr i)` is that of the second part at `i`. -/
def adelicSplitEquiv :
    ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) × ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) ≃ₜ+
      (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) where
  toFun x := (Sum.elim x.1.1 x.2.1 ∘ e.symm, Sum.elim x.1.2 x.2.2 ∘ e.symm)
  invFun x := ((x.1 ∘ e ∘ Sum.inl, x.2 ∘ e ∘ Sum.inl), (x.1 ∘ e ∘ Sum.inr, x.2 ∘ e ∘ Sum.inr))
  left_inv x := by simp [Function.comp_def]
  right_inv x := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp
  map_add' x y := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp
  continuous_toFun := by
    refine .prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_) <;>
      obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp only [Function.comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem adelicSplitEquiv_apply
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    adelicSplitEquiv E e x = (Sum.elim x.1.1 x.2.1 ∘ e.symm, Sum.elim x.1.2 x.2.2 ∘ e.symm) :=
  (rfl)

@[simp]
theorem adelicSplitEquiv_symm_apply (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    (adelicSplitEquiv E e).symm x =
      ((x.1 ∘ e ∘ Sum.inl, x.2 ∘ e ∘ Sum.inl), (x.1 ∘ e ∘ Sum.inr, x.2 ∘ e ∘ Sum.inr)) :=
  (rfl)

end Split

variable {e : n₁ ⊕ n₂ ≃ n}

/-- The induced splitting of the real coordinates carries the signs `(w, i) ↦ s_i` to those of
`s₁` followed by those of `s₂`. -/
theorem blockSign_comp_realSplitEquiv (hs : s ∘ e = Sum.elim s₁ s₂) :
    Fock.blockSign (InfinitePlace E) s ∘ realSplitEquiv E e =
      Sum.elim (Fock.blockSign (InfinitePlace E) s₁) (Fock.blockSign (InfinitePlace E) s₂) :=
  funext fun p ↦ by rcases p with p | p <;> exact congrFun hs _

variable [NumberField E]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Products of data -/

/-- In the real and finite coordinates, the splitting of adelic vectors is the splitting of the
real coordinates times the splitting of the finite coordinates. -/
theorem adelicSplitEquiv_coordEquiv (y₁ : InfinitePlace E × n₁ → ℂ) (z₁ : n₁ → 𝔸ᶠ[E])
    (y₂ : InfinitePlace E × n₂ → ℂ) (z₂ : n₂ → 𝔸ᶠ[E]) :
    adelicSplitEquiv E e (W.coordEquiv (y₁, z₁), W.coordEquiv (y₂, z₂)) =
      W.coordEquiv (Fock.coordSumEquiv _ _ (realSplitEquiv E e) (y₁, y₂),
        Sum.elim z₁ z₂ ∘ e.symm) := by
  refine Prod.ext (funext fun i ↦ funext fun w ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨j | j, rfl⟩ := e.surjective i
    · have h := Fock.coordSumEquiv_apply (realSplitEquiv E e) (y₁, y₂) (.inl (w, j))
      simp only [realSplitEquiv_inl, Sum.elim_inl] at h
      simp [realCoord_apply, h]
    · have h := Fock.coordSumEquiv_apply (realSplitEquiv E e) (y₁, y₂) (.inr (w, j))
      simp only [realSplitEquiv_inr, Sum.elim_inr] at h
      simp [realCoord_apply, h]
  · obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp

/-- The splitting of adelic vectors carries a pair of real vectors to the real vector of their
join along the induced splitting of the real coordinates. -/
theorem adelicSplitEquiv_realVec (y₁ : InfinitePlace E × n₁ → ℂ) (y₂ : InfinitePlace E × n₂ → ℂ) :
    adelicSplitEquiv E e (W.realVec y₁, W.realVec y₂) =
      W.realVec (Fock.coordSumEquiv _ _ (realSplitEquiv E e) (y₁, y₂)) := by
  have h := W.adelicSplitEquiv_coordEquiv (e := e) y₁ 0 y₂ 0
  simp only [Sum.elim_zero_zero, Pi.zero_comp, coordEquiv_apply, map_zero] at h
  rwa [realVec_apply, realVec_apply, realVec_apply]

end WeilData

variable [Fintype n] [Fintype n₁] [Fintype n₂]

/-- The Gaussian of the real coordinates splits along the induced splitting of the real
coordinates. -/
theorem gaussian_coordSumEquiv_realSplitEquiv (y₁ : InfinitePlace E × n₁ → ℂ)
    (y₂ : InfinitePlace E × n₂ → ℂ) :
    Fock.gaussian (InfinitePlace E × n) (Fock.coordSumEquiv _ _ (realSplitEquiv E e) (y₁, y₂)) =
      Fock.gaussian (InfinitePlace E × n₁) y₁ * Fock.gaussian (InfinitePlace E × n₂) y₂ := by
  simp only [Fock.gaussian_apply, ← Complex.exp_add]
  congr 1
  rw [← (realSplitEquiv E e).sum_comp, Fintype.sum_sum_type]
  simp only [Fock.coordSumEquiv_apply, Sum.elim_inl, Sum.elim_inr]
  ring

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The finite vacuum splits along a splitting of the coordinates. -/
theorem finiteVacuum_sumElim_comp_symm (z₁ : n₁ → 𝔸ᶠ[E]) (z₂ : n₂ → 𝔸ᶠ[E]) :
    W.finiteVacuum n (Sum.elim z₁ z₂ ∘ e.symm) = W.finiteVacuum n₁ z₁ * W.finiteVacuum n₂ z₂ := by
  have hiff : Sum.elim z₁ z₂ ∘ e.symm ∈ piIntegralAdeles (𝓞 E) E n ↔
      z₁ ∈ piIntegralAdeles (𝓞 E) E n₁ ∧ z₂ ∈ piIntegralAdeles (𝓞 E) E n₂ := by
    simp only [mem_piIntegralAdeles, ← e.forall_congr_right, Sum.forall, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  by_cases h₁ : z₁ ∈ piIntegralAdeles (𝓞 E) E n₁
  · by_cases h₂ : z₂ ∈ piIntegralAdeles (𝓞 E) E n₂
    · rw [W.finiteVacuum_of_mem (hiff.2 ⟨h₁, h₂⟩), W.finiteVacuum_of_mem h₁,
        W.finiteVacuum_of_mem h₂, semichar_apply, semichar_apply, semichar_apply,
        ← e.sum_comp, Fintype.sum_sum_type]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
    · rw [W.finiteVacuum_of_notMem (fun h ↦ h₂ (hiff.1 h).2), W.finiteVacuum_of_notMem h₂,
        mul_zero]
  · rw [W.finiteVacuum_of_notMem (fun h ↦ h₁ (hiff.1 h).1), W.finiteVacuum_of_notMem h₁,
      zero_mul]

/-- An additive map `B : 𝔸_f^n → 𝔸_f^{n₁}` with `B(x)* B(x) = −x* x` that carries exactly the
vectors of `Ô^n` into `Ô^{n₁}` keeps the finite vacuum: on `Ô^n` the semicharacter of `B(z)` is
the conjugate of that of `z`, and the finite vacuum is real. -/
theorem finiteVacuum_apply_eq_of_star_dotProduct_eq_neg (B : (n → 𝔸ᶠ[E]) → n₁ → 𝔸ᶠ[E])
    (hB : ∀ x, star (B x) ⬝ᵥ B x = -(star x ⬝ᵥ x))
    (hmem : ∀ x, B x ∈ piIntegralAdeles (𝓞 E) E n₁ ↔ x ∈ piIntegralAdeles (𝓞 E) E n)
    (z : n → 𝔸ᶠ[E]) : W.finiteVacuum n₁ (B z) = W.finiteVacuum n z := by
  classical
  by_cases hz : z ∈ piIntegralAdeles (𝓞 E) E n
  · rw [W.finiteVacuum_of_mem ((hmem z).2 hz),
      ← (W.isVacuum_finiteVectorMeasure (n := n)).conj_apply z, W.finiteVacuum_of_mem hz]
    have h := hB z
    simp only [dotProduct, Pi.star_apply] at h
    rw [semichar_apply, semichar_apply, h, mul_neg, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  · rw [W.finiteVacuum_of_notMem (fun h ↦ hz ((hmem z).1 h)), W.finiteVacuum_of_notMem hz]

/-- **The adelic vacuum along a splitting**: the adelic vacuum of `𝔸^n` at the vector with parts
`x₁ ∈ 𝔸^{n₁}` and `x₂ ∈ 𝔸^{n₂}` is the product of the adelic vacua of `x₁` and `x₂`. -/
theorem adelicVacuum_adelicSplitEquiv
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    W.adelicVacuum n (adelicSplitEquiv E e x) = W.adelicVacuum n₁ x.1 * W.adelicVacuum n₂ x.2 := by
  obtain ⟨⟨⟨y₁, z₁⟩, ⟨y₂, z₂⟩⟩, rfl⟩ :
      ∃ p : ((InfinitePlace E × n₁ → ℂ) × (n₁ → 𝔸ᶠ[E])) ×
        ((InfinitePlace E × n₂ → ℂ) × (n₂ → 𝔸ᶠ[E])),
        (W.coordEquiv p.1, W.coordEquiv p.2) = x :=
    ⟨(W.coordEquiv.symm x.1, W.coordEquiv.symm x.2), by simp⟩
  rw [adelicSplitEquiv_coordEquiv, adelicVacuum_coordEquiv, adelicVacuum_coordEquiv,
    adelicVacuum_coordEquiv, gaussian_coordSumEquiv_realSplitEquiv,
    finiteVacuum_sumElim_comp_symm]
  ring

end WeilData

variable [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]

/-- **The adelic Heisenberg datum along a splitting.** If `e : n₁ ⊕ n₂ ≃ n` carries the signs
`s` to `s₁` followed by `s₂`, then along the splitting of adelic vectors the adelic datum of
the signs `s` is the product of those of `s₁` and `s₂`. -/
theorem adelicHeisenbergDatum_adelicSplitEquiv [IsCMField E] (t : E) (ht : t ∈ skewAdjoint E)
    (hs : s ∘ e = Sum.elim s₁ s₂)
    (x y : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    adelicHeisenbergDatum n t ht s (adelicSplitEquiv E e x) (adelicSplitEquiv E e y) =
      adelicHeisenbergDatum n₁ t ht s₁ x.1 y.1 * adelicHeisenbergDatum n₂ t ht s₂ x.2 y.2 := by
  have h₁ (i : n₁) : s (e (.inl i)) = s₁ i := congrFun hs (.inl i)
  have h₂ (i : n₂) : s (e (.inr i)) = s₂ i := congrFun hs (.inr i)
  simp only [adelicHeisenbergDatum_apply, dotProduct, mulVec_diagonal, ← e.sum_comp,
    Fintype.sum_sum_type, adelicSplitEquiv_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.star_apply, h₁, h₂, mul_add, AddChar.map_add_eq_mul]
  exact mul_mul_mul_comm _ _ _ _

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

section Product

/-- **The adelic datum along a splitting as an orthogonal sum**: if `e : n₁ ⊕ n₂ ≃ n` carries
the signs `s` to `s₁` followed by `s₂`, the adelic datum and the adelic vacuum of `s` are the
orthogonal sum of those of `s₁` and `s₂` along the splitting of adelic vectors. -/
def splitOrthogonalSum (hs : s ∘ e = Sum.elim s₁ s₂) :
    (adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s).OrthogonalSum
      (adelicHeisenbergDatum n₁ (W.j / 2) W.half_j_mem_skewAdjoint s₁)
      (adelicHeisenbergDatum n₂ (W.j / 2) W.half_j_mem_skewAdjoint s₂)
      (W.adelicVacuum n) (W.adelicVacuum n₁) (W.adelicVacuum n₂) where
  equiv := adelicSplitEquiv E e
  apply_equiv_equiv := adelicHeisenbergDatum_adelicSplitEquiv _ _ hs
  vacuum_equiv := W.adelicVacuum_adelicSplitEquiv

@[simp]
theorem splitOrthogonalSum_equiv (hs : s ∘ e = Sum.elim s₁ s₂) :
    (W.splitOrthogonalSum hs).equiv = adelicSplitEquiv E e :=
  (rfl)

variable (hs : s ∘ e = Sum.elim s₁ s₂)

/-- The **product of data** `f₁ ⊠ f₂` along a splitting `e : n₁ ⊕ n₂ ≃ n` compatible with the
signs: the bounded bilinear map `𝒮(V₁) × 𝒮(V₂) → 𝒮(V)` with `(f₁ ⊠ f₂)(x) = f₁(x₁) f₂(x₂)`
(`TauCeti.WeilData.boxProd_apply`), the tensor product of the orthogonal sum
`TauCeti.WeilData.splitOrthogonalSum`. -/
def boxProd : W.spaceOfData s₁ →L[ℂ] W.spaceOfData s₂ →L[ℂ] W.spaceOfData s :=
  (W.splitOrthogonalSum hs).tmul (W.vacuumMeasure n)

/-- The product of data is the product of functions: `(f₁ ⊠ f₂)(x) = f₁(x₁) f₂(x₂)`, where
`x₁` and `x₂` are the two parts of `x`. -/
theorem boxProd_apply (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂)
    (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.boxProd hs f₁ f₂ x =
      f₁ ((adelicSplitEquiv E e).symm x).1 * f₂ ((adelicSplitEquiv E e).symm x).2 :=
  HeisenbergDatum.OrthogonalSum.tmul_apply _ f₁ f₂ x

/-- The product of data at the vector with parts `x₁` and `x₂` is `f₁(x₁) f₂(x₂)`. -/
theorem boxProd_apply_adelicSplitEquiv (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂)
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    W.boxProd hs f₁ f₂ (adelicSplitEquiv E e x) = f₁ x.1 * f₂ x.2 := by
  rw [boxProd_apply, ContinuousAddEquiv.symm_apply_apply]

/-- The product of the vacua is the vacuum: `vac ⊠ vac = vac`. -/
@[simp]
theorem boxProd_dataVacuum : W.boxProd hs (W.dataVacuum s₁) (W.dataVacuum s₂) = W.dataVacuum s := by
  rw [dataVacuum_eq, dataVacuum_eq, dataVacuum_eq]
  exact HeisenbergDatum.OrthogonalSum.tmul_vacuum _

/-- The Heisenberg operators act factorwise on products: `ϱ(x)(f₁ ⊠ f₂) = ϱ(x₁) f₁ ⊠ ϱ(x₂) f₂`,
where `x₁` and `x₂` are the two parts of `x`. -/
theorem dataHeisenbergRep_boxProd (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.dataHeisenbergRep s x (W.boxProd hs f₁ f₂) =
      W.boxProd hs (W.dataHeisenbergRep s₁ ((adelicSplitEquiv E e).symm x).1 f₁)
        (W.dataHeisenbergRep s₂ ((adelicSplitEquiv E e).symm x).2 f₂) := by
  rw [dataHeisenbergRep_eq, dataHeisenbergRep_eq, dataHeisenbergRep_eq]
  exact HeisenbergDatum.OrthogonalSum.heisenbergRep_tmul _ f₁ f₂ x

/-- A product of Heisenberg translates is a Heisenberg translate of the product:
`ϱ(y₁) f₁ ⊠ ϱ(y₂) f₂ = ϱ(y)(f₁ ⊠ f₂)`, where `y` is the vector with parts `y₁` and `y₂`. -/
theorem boxProd_dataHeisenbergRep (y₁ : (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]))
    (y₂ : (n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E])) (f₁ : W.spaceOfData s₁)
    (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.dataHeisenbergRep s₁ y₁ f₁) (W.dataHeisenbergRep s₂ y₂ f₂) =
      W.dataHeisenbergRep s (adelicSplitEquiv E e (y₁, y₂)) (W.boxProd hs f₁ f₂) := by
  rw [dataHeisenbergRep_boxProd, ContinuousAddEquiv.symm_apply_apply]

/-- The norm of a product of data is the product of the norms: `‖f₁ ⊠ f₂‖ = ‖f₁‖ ‖f₂‖`. -/
theorem norm_boxProd (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    ‖W.boxProd hs f₁ f₂‖ = ‖f₁‖ * ‖f₂‖ :=
  HeisenbergDatum.OrthogonalSum.norm_tmul _ f₁ f₂

/-- The product of data is multiplicative for the inner product:
`⟨f₁ ⊠ f₂, f₁′ ⊠ f₂′⟩ = ⟨f₁, f₁′⟩ ⟨f₂, f₂′⟩`. -/
theorem innerSL_boxProd (f₁ f₁' : W.spaceOfData s₁) (f₂ f₂' : W.spaceOfData s₂) :
    ReproducingModel.innerSL (W.boxProd hs f₁ f₂) (W.boxProd hs f₁' f₂') =
      ReproducingModel.innerSL f₁ f₁' * ReproducingModel.innerSL f₂ f₂' :=
  HeisenbergDatum.OrthogonalSum.innerSL_tmul _ f₁ f₁' f₂ f₂'

/-- **Real insertion into products**: `(v₁ ⊗ f₁) ⊠ (v₂ ⊗ f₂) = (v₁ ⊠ v₂) ⊗ (f₁ ⊠ f₂)`, where
`v ⊗ f` is the real insertion of a Fock vector `v` of the real coordinates and `v₁ ⊠ v₂` is the
external product of Fock vectors along the induced splitting of the real coordinates. -/
theorem boxProd_realIntegrated [DecidableEq (InfinitePlace E)]
    (v₁ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (v₂ : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₂)) (f₁ : W.spaceOfData s₁)
    (f₂ : W.spaceOfData s₂) :
    W.boxProd hs (W.realIntegrated s₁ v₁ f₁) (W.realIntegrated s₂ v₂ f₂) =
      W.realIntegrated s (Fock.boxProd (blockSign_comp_realSplitEquiv hs) v₁ v₂)
        (W.boxProd hs f₁ f₂) := by
  set F := W.boxProd hs f₁ f₂
  set G : (InfinitePlace E × n₁ → ℂ) × (InfinitePlace E × n₂ → ℂ) → W.spaceOfData s :=
    fun p ↦ W.dataHeisenbergRep s (W.realVec (Fock.coordSumEquiv _ _ (realSplitEquiv E e) p)) F
  -- Inserting `v₂` into the second factor of a product of a translate of `f₁` with `v₂ ⊗ f₂`.
  have h_inner (y₁ : InfinitePlace E × n₁ → ℂ) :
      W.boxProd hs (W.dataHeisenbergRep s₁ (W.realVec y₁) f₁) (W.realIntegrated s₂ v₂ f₂) =
        ∫ y₂, v₂ y₂ • G (y₁, y₂) ∂Fock.measure (InfinitePlace E × n₂) := by
    rw [W.map_realIntegrated_eq_integral_realVec s₂ v₂ f₂
      (W.boxProd hs (W.dataHeisenbergRep s₁ (W.realVec y₁) f₁))]
    simp_rw [G, F, boxProd_dataHeisenbergRep, adelicSplitEquiv_realVec]
  have h_lhs : W.boxProd hs (W.realIntegrated s₁ v₁ f₁) (W.realIntegrated s₂ v₂ f₂) =
      ∫ y₁, v₁ y₁ • ∫ y₂, v₂ y₂ • G (y₁, y₂) ∂Fock.measure (InfinitePlace E × n₂)
        ∂Fock.measure (InfinitePlace E × n₁) := by
    rw [← ContinuousLinearMap.flip_apply (W.boxProd hs),
      W.map_realIntegrated_eq_integral_realVec s₁ v₁ f₁]
    simp_rw [ContinuousLinearMap.flip_apply, h_inner]
  have h_int : Integrable (fun p ↦ (v₁ p.1 * v₂ p.2) • G p)
      ((Fock.measure (InfinitePlace E × n₁)).prod (Fock.measure (InfinitePlace E × n₂))) :=
    have h₁ : Integrable (fun y ↦ v₁ y) (Fock.measure (InfinitePlace E × n₁)) := v₁.integrable
    have h₂ : Integrable (fun y ↦ v₂ y) (Fock.measure (InfinitePlace E × n₂)) := v₂.integrable
    have hG : Continuous G := by fun_prop
    (h₁.mul_prod h₂).smul_bdd ‖F‖ hG.aestronglyMeasurable
      (.of_forall fun p ↦ (HeisenbergDatum.Representation.norm_apply _ _ _).le)
  rw [h_lhs, W.realIntegrated_apply,
    (Fock.coordSum (blockSign_comp_realSplitEquiv hs)).integral_eq_integral_prod
      (μ₁ := Fock.measure (InfinitePlace E × n₁)) (μ₂ := Fock.measure (InfinitePlace E × n₂)),
    integral_prod _ ?_]
  · simp_rw [Fock.coordSum_equiv, Fock.boxProd_apply, mul_smul, integral_smul, G]
  · simpa [Fock.boxProd_apply, G] using h_int

end Product

/-! ### Changes of coordinates -/

section CoordChange

variable [DecidableEq (InfinitePlace E)]

variable (s s₁) in
/-- A **change of coordinates** from the signs `s` on `n` to the signs `s₁` on `n₁`, with twist a
ring endomorphism `σ` of `ℂ` (in the uses, the identity or complex conjugation): a change `A` of
the real coordinates that keeps the Gaussian and carries `σ` of the Fock datum of the signs
`(w, i) ↦ s₁ i` to that of `(w, i) ↦ s i`, and an additive homeomorphism `B` of the finite
coordinates that keeps the finite vacuum and carries `σ` of the finite datum to the finite
datum, `σ(ψ₀(½ B(y)* B(x))) = ψ₀(½ y* x)`. The finite vacuum is kept when `B(Ô^n) = Ô^{n₁}` and
`B(x)* B(x) = −x* x` (`TauCeti.WeilData.finiteVacuum_apply_eq_of_star_dotProduct_eq_neg`). -/
structure CoordChange (σ : ℂ →+* ℂ) where
  /-- The change `A` of the real coordinates. -/
  realEquiv : (InfinitePlace E × n → ℂ) ≃ₜ+ (InfinitePlace E × n₁ → ℂ)
  /-- The change `B` of the finite coordinates. -/
  finEquiv : (n → 𝔸ᶠ[E]) ≃ₜ+ (n₁ → 𝔸ᶠ[E])
  map_heisenbergDatum_realEquiv (x y : InfinitePlace E × n → ℂ) :
    σ (Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s₁) (realEquiv x) (realEquiv y)) =
      Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s) x y
  gaussian_realEquiv (x : InfinitePlace E × n → ℂ) :
    Fock.gaussian (InfinitePlace E × n₁) (realEquiv x) = Fock.gaussian (InfinitePlace E × n) x
  map_finiteDatum_finEquiv (x y : n → 𝔸ᶠ[E]) :
    σ (W.finiteDatum n₁ (finEquiv x) (finEquiv y)) = W.finiteDatum n x y
  finiteVacuum_finEquiv (z : n → 𝔸ᶠ[E]) : W.finiteVacuum n₁ (finEquiv z) = W.finiteVacuum n z

namespace CoordChange

variable {W} {σ : ℂ →+* ℂ} (D : W.CoordChange s s₁ σ)

/-- The isomorphism `φ : 𝔸^n ≃ 𝔸^{n₁}` of a change of coordinates: the product `A × B` of its real
and finite parts, read in the real and finite coordinates. -/
def equiv :
    (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]) ≃ₜ+ (n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E]) :=
  W.coordEquiv.symm.trans
    ((ContinuousAddEquiv.mk' (D.realEquiv.toHomeomorph.prodCongr D.finEquiv.toHomeomorph)
      fun x y ↦ Prod.ext (map_add D.realEquiv x.1 y.1) (map_add D.finEquiv x.2 y.2)).trans
        W.coordEquiv)

/-- In the real and finite coordinates, `φ` is `A × B`: `φ(κ y, α z) = (κ A(y), α B(z))`. -/
theorem equiv_coordEquiv (y : InfinitePlace E × n → ℂ) (z : n → 𝔸ᶠ[E]) :
    D.equiv (W.coordEquiv (y, z)) = W.coordEquiv (D.realEquiv y, D.finEquiv z) := by
  simp [equiv, ContinuousAddEquiv.mk']

/-- `φ` carries the real vector of `y` to the real vector of `A(y)`. -/
@[simp]
theorem equiv_realVec (y : InfinitePlace E × n → ℂ) :
    D.equiv (W.realVec y) = W.realVec (D.realEquiv y) := by
  have h := D.equiv_coordEquiv y 0
  simp only [coordEquiv_apply, map_zero] at h
  rwa [realVec_apply, realVec_apply]

/-- `φ` carries the finite vector of `z` to the finite vector of `B(z)`. -/
@[simp]
theorem equiv_finVec (z : n → 𝔸ᶠ[E]) : D.equiv (W.finVec z) = W.finVec (D.finEquiv z) := by
  have h := D.equiv_coordEquiv 0 z
  simp only [coordEquiv_apply, map_zero] at h
  rwa [finVec_apply, finVec_apply, ← finCoord_apply, ← finCoord_apply]

/-- A change of coordinates keeps the adelic Heisenberg datum up to `σ`:
`σ(β_{s₁}(φ x, φ y)) = β_s(x, y)`. -/
theorem map_adelicHeisenbergDatum_equiv (x y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    σ (adelicHeisenbergDatum n₁ (W.j / 2) W.half_j_mem_skewAdjoint s₁ (D.equiv x) (D.equiv y)) =
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s x y := by
  obtain ⟨⟨x, z⟩, rfl⟩ := W.coordEquiv.surjective x
  obtain ⟨⟨y, z'⟩, rfl⟩ := W.coordEquiv.surjective y
  rw [equiv_coordEquiv, equiv_coordEquiv, adelicHeisenbergDatum_coordEquiv,
    adelicHeisenbergDatum_coordEquiv, ← finiteDatum_apply, ← finiteDatum_apply]
  exact (map_mul σ _ _).trans (congrArg₂ (· * ·) (D.map_heisenbergDatum_realEquiv x y)
    (D.map_finiteDatum_finEquiv z z'))

/-- A change of coordinates keeps the adelic vacuum: `vac(φ x) = vac(x)`. -/
@[simp]
theorem adelicVacuum_equiv (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    W.adelicVacuum n₁ (D.equiv x) = W.adelicVacuum n x := by
  obtain ⟨⟨y, z⟩, rfl⟩ := W.coordEquiv.surjective x
  rw [equiv_coordEquiv, adelicVacuum_coordEquiv, adelicVacuum_coordEquiv, D.gaussian_realEquiv,
    D.finiteVacuum_finEquiv]

variable [RingHomIsometric σ]

/-- The **transport of data** along a change of coordinates: the norm-preserving `σ`-semilinear
map `𝒮(V₁) → 𝒮(V)`, `D_φ f = σ ∘ f ∘ φ`. -/
def map : W.spaceOfData s₁ →SL[σ] W.spaceOfData s :=
  ReproducingModel.transport (W.vacuumMeasure n₁) (W.vacuumMeasure n)
    D.map_adelicHeisenbergDatum_equiv D.adelicVacuum_equiv

/-- The transport of data is `D_φ f = σ ∘ f ∘ φ`. -/
@[simp]
theorem map_apply (f : W.spaceOfData s₁) (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    D.map f x = σ (f (D.equiv x)) :=
  ReproducingModel.transport_apply _ _ f x

/-- The transport of data preserves the norm. -/
@[simp]
theorem norm_map (f : W.spaceOfData s₁) : ‖D.map f‖ = ‖f‖ :=
  ReproducingModel.norm_transport _ _ f

/-- The transport of data carries the vacuum to the vacuum. -/
@[simp]
theorem map_dataVacuum : D.map (W.dataVacuum s₁) = W.dataVacuum s := by
  rw [dataVacuum_eq, dataVacuum_eq]
  exact ReproducingModel.transport_vacuum _ _

/-- The transport of data intertwines the Heisenberg operators: `D_φ(ϱ(φ x) f) = ϱ(x) D_φ f`. -/
@[simp]
theorem map_dataHeisenbergRep (x : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E]))
    (f : W.spaceOfData s₁) :
    D.map (W.dataHeisenbergRep s₁ (D.equiv x) f) = W.dataHeisenbergRep s x (D.map f) := by
  rw [dataHeisenbergRep_eq, dataHeisenbergRep_eq]
  exact ReproducingModel.transport_heisenbergRep _ _ x f

/-- The transport of data transforms the inner product by `σ`. -/
@[simp]
theorem innerSL_map (f g : W.spaceOfData s₁) :
    ReproducingModel.innerSL (D.map f) (D.map g) = σ (ReproducingModel.innerSL f g) :=
  ReproducingModel.innerSL_transport _ _ f g

/-- The transport of data is bijective. -/
theorem map_bijective : Function.Bijective D.map :=
  ReproducingModel.transport_bijective _ _

/-- The **transport of Fock vectors** of the real coordinates along the real part `A` of a change
of coordinates: the norm-preserving `σ`-semilinear map `v ↦ σ ∘ v ∘ A`. -/
def realMap : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁) →SL[σ]
    Fock.FockSpace (Fock.blockSign (InfinitePlace E) s) :=
  ReproducingModel.transport (Fock.measure (InfinitePlace E × n₁))
    (Fock.measure (InfinitePlace E × n)) D.map_heisenbergDatum_realEquiv D.gaussian_realEquiv

/-- The transport of Fock vectors is `v ↦ σ ∘ v ∘ A`. -/
@[simp]
theorem realMap_apply (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (y : InfinitePlace E × n → ℂ) : D.realMap v y = σ (v (D.realEquiv y)) :=
  ReproducingModel.transport_apply _ _ v y

/-- The transport of data respects the real insertion: `D_φ(v ⊗ f) = (σ ∘ v ∘ A) ⊗ D_φ f`. -/
theorem map_realIntegrated (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (f : W.spaceOfData s₁) :
    D.map (W.realIntegrated s₁ v f) = W.realIntegrated s (D.realMap v) (D.map f) := by
  ext x
  rw [map_apply, ← ReproducingModel.evalCLM_apply (x := D.equiv x),
    W.map_realIntegrated_eq_integral_realVec, ← ReproducingModel.evalCLM_apply (x := x),
    W.map_realIntegrated_eq_integral_realVec, Complex.map_integral_of_isometric,
    ← (ReproducingModel.measurePreserving_of_vacuum
      (β := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s₁))
      (β' := Fock.heisenbergDatum (Fock.blockSign (InfinitePlace E) s))
      (Fock.measure (InfinitePlace E × n₁))
      (Fock.measure (InfinitePlace E × n)) D.gaussian_realEquiv).integral_comp
      D.realEquiv.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [ReproducingModel.evalCLM_apply, smul_eq_mul, map_mul, realMap_apply, ← map_apply,
    ← equiv_realVec, map_dataHeisenbergRep]

end CoordChange

end CoordChange

end WeilData

end TauCeti
