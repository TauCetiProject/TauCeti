/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.Analysis.HeisenbergModel.Transport
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
import TauCeti.Analysis.Complex.RingHomIsometric

/-!
# Products of data and changes of coordinates

Let `E` be a CM field with Weil data `(j, α, υ)`. This file treats two constructions on the spaces
of data `𝒮(V)` (`TauCeti.WeilData.spaceOfData`).

**Products.** A bijection `e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = s₁ ⊔ s₂` splits `𝔸^n` as `𝔸^{n₁} × 𝔸^{n₂}`
(`TauCeti.adelicSplitEquiv`), along which the adelic Heisenberg datum of the signs `s` is the
product of those of `s₁` and `s₂` (`TauCeti.adelicHeisenbergDatum_adelicSplitEquiv`); both are in
`TauCeti.NumberTheory.NumberField.CMField.HeisenbergDatum`. The adelic vacuum splits in the same
way (`TauCeti.WeilData.adelicVacuum_adelicSplitEquiv`), so the adelic datum and vacuum of `s` are
the orthogonal sum of those of `s₁` and `s₂` (`TauCeti.WeilData.splitOrthogonalSum`). The tensor
product of the orthogonal sum is the product of data `(f₁ ⊠ f₂)(x) = f₁(x₁) f₂(x₂)`
(`TauCeti.WeilData.boxProd`), a bounded bilinear map
`𝒮(V₁) × 𝒮(V₂) → 𝒮(V)` with `vac ⊠ vac = vac`, `ϱ(x)(f₁ ⊠ f₂) = ϱ(x₁) f₁ ⊠ ϱ(x₂) f₂`,
`‖f₁ ⊠ f₂‖ = ‖f₁‖ ‖f₂‖` and `⟨f₁ ⊠ f₂, f₁′ ⊠ f₂′⟩ = ⟨f₁, f₁′⟩ ⟨f₂, f₂′⟩`. It is compatible with the
real insertion: `(v₁ ⊗ f₁) ⊠ (v₂ ⊗ f₂) = (v₁ ⊠ v₂) ⊗ (f₁ ⊠ f₂)`, where `v₁ ⊠ v₂` is the external
product `TauCeti.Fock.boxProd` of Fock vectors along the induced splitting
`TauCeti.Fock.blockSplitEquiv` of the real coordinates.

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

**The adelic Weil representation.** Both constructions intertwine the adelic Weil
representations `ω_V` (`TauCeti.WeilData.dataWeilRep`). If `g ∈ G(s)` is the block-diagonal
element `diag(g₁, g₂)` reindexed along `e`, then `Δ(g) = Δ(g₁) Δ(g₂)` and
`ω_V(g)(f₁ ⊠ f₂) = ω_{V₁}(g₁) f₁ ⊠ ω_{V₂}(g₂) f₂`. If `φ(g x) = g₁ φ(x)` for all `x` and
`σ(Δ(g₁)) = c Δ(g)`, then `D_φ(ω(g₁) f) = c ω(g) D_φ(f)`.

## Main definitions

* `TauCeti.WeilData.splitOrthogonalSum`: the adelic datum as an orthogonal sum along the
  splitting.
* `TauCeti.WeilData.boxProd`: the product `f₁ ⊠ f₂` of data.
* `TauCeti.WeilData.CoordChange`: a change of coordinates, with its isomorphism
  `TauCeti.WeilData.CoordChange.equiv` of adelic vectors.
* `TauCeti.WeilData.CoordChange.map`, `TauCeti.WeilData.CoordChange.realMap`: the transport of
  data and of Fock vectors of the real coordinates along a change of coordinates.

## Main results

* `TauCeti.WeilData.adelicVacuum_adelicSplitEquiv`: the adelic vacuum along a splitting.
* `TauCeti.WeilData.boxProd_apply`, `TauCeti.WeilData.boxProd_dataVacuum`,
  `TauCeti.WeilData.dataHeisenbergRep_boxProd`, `TauCeti.WeilData.norm_boxProd`,
  `TauCeti.WeilData.innerSL_boxProd`, `TauCeti.WeilData.boxProd_realIntegrated`: the product of
  data.
* `TauCeti.WeilData.CoordChange.map_adelicHeisenbergDatum_equiv`,
  `TauCeti.WeilData.CoordChange.adelicVacuum_equiv`: a change of coordinates keeps the adelic
  datum up to `σ` and the adelic vacuum.
* `TauCeti.WeilData.CoordChange.map_apply`, `TauCeti.WeilData.CoordChange.norm_map`,
  `TauCeti.WeilData.CoordChange.map_dataVacuum`,
  `TauCeti.WeilData.CoordChange.map_dataHeisenbergRep`,
  `TauCeti.WeilData.CoordChange.innerSL_map`, `TauCeti.WeilData.CoordChange.map_bijective`,
  `TauCeti.WeilData.CoordChange.map_realIntegrated`: the transport of data.
* `TauCeti.WeilData.CoordChange.norm_realMap`, `TauCeti.WeilData.CoordChange.innerSL_realMap`,
  `TauCeti.WeilData.CoordChange.realMap_bijective`: the transport of Fock vectors.
* `TauCeti.WeilData.smul_adelicSplitEquiv_of_blocks`,
  `TauCeti.WeilData.weilMultiplier_eq_mul_of_blocks`: a block-diagonal element acts on the two
  parts separately, and its adelic multiplier is the product of those of its blocks.
* `TauCeti.WeilData.dataWeilRep_boxProd`, `TauCeti.WeilData.CoordChange.map_dataWeilRep`: the
  adelic Weil representation on products of data and under transport.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, revision bc0e48a9c6, Apache 2.0),
file `src/Lib/Weil/Construction/ProductsAndTransport.lean` (`New.Space.boxProd`,
`New.Space.boxProd_val`, `New.Space.rho_boxProd`, `New.Space.boxProd_rho`,
`New.Space.boxProd_vacElem`, `New.Space.boxProd_integrated`, `New.CoordChange`,
`New.CoordChange.beta_phi`, `New.CoordChange.vacuumFn_apply`, `New.CoordChange.map`,
`New.CoordChange.map_rho`, `New.CoordChange.map_vacElem`, `New.CoordChange.realMap`,
`New.CoordChange.map_integrated`, `New.weilMultiplier_fromBlocks`, `New.Space.omega_boxProd`,
`New.CoordChange.map_omega`). That repository descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here both
constructions are instances of the abstract orthogonal sums and transport of reproducing models,
`TauCeti.HeisenbergDatum.OrthogonalSum.tmul` and `TauCeti.ReproducingModel.transport`, and a
change of coordinates is given by its real and finite parts, the isomorphism of adelic vectors
being derived from them. A block-diagonal element is the reindexing
(`TauCeti.adelicUnitaryGroup.reindexEquiv`) of the block-diagonal embedding
(`TauCeti.adelicUnitaryGroup.sumHom`), and the Weil representations of products and of transports
are the abstract `TauCeti.HeisenbergDatum.OrthogonalSum.weilRep_tmul` and
`TauCeti.ReproducingModel.transport_weilRep`.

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

variable {e : n₁ ⊕ n₂ ≃ n} [NumberField E]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-! ### Products of data -/

/-- In the real and finite coordinates, the splitting of adelic vectors is the splitting of the
real coordinates times the splitting of the finite coordinates. -/
theorem adelicSplitEquiv_coordEquiv (y₁ : InfinitePlace E × n₁ → ℂ) (z₁ : n₁ → 𝔸ᶠ[E])
    (y₂ : InfinitePlace E × n₂ → ℂ) (z₂ : n₂ → 𝔸ᶠ[E]) :
    adelicSplitEquiv E e (W.coordEquiv (y₁, z₁), W.coordEquiv (y₂, z₂)) =
      W.coordEquiv (Fock.coordSumEquiv _ _ (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂),
        Sum.elim z₁ z₂ ∘ e.symm) := by
  refine Prod.ext (funext fun i ↦ funext fun w ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨j | j, rfl⟩ := e.surjective i
    · have h :=
        Fock.coordSumEquiv_apply (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂) (.inl (w, j))
      simp only [Fock.blockSplitEquiv_inl, Sum.elim_inl] at h
      simp [realCoord_apply, h]
    · have h :=
        Fock.coordSumEquiv_apply (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂) (.inr (w, j))
      simp only [Fock.blockSplitEquiv_inr, Sum.elim_inr] at h
      simp [realCoord_apply, h]
  · obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp

/-- The splitting of adelic vectors carries a pair of real vectors to the real vector of their
join along the induced splitting of the real coordinates. -/
theorem adelicSplitEquiv_realVec (y₁ : InfinitePlace E × n₁ → ℂ) (y₂ : InfinitePlace E × n₂ → ℂ) :
    adelicSplitEquiv E e (W.realVec y₁, W.realVec y₂) =
      W.realVec (Fock.coordSumEquiv _ _ (Fock.blockSplitEquiv (InfinitePlace E) e) (y₁, y₂)) := by
  have h := W.adelicSplitEquiv_coordEquiv (e := e) y₁ 0 y₂ 0
  simp only [Sum.elim_zero_zero, Pi.zero_comp, coordEquiv_apply, map_zero] at h
  rwa [realVec_apply, realVec_apply, realVec_apply]

end WeilData

variable [Fintype n] [Fintype n₁] [Fintype n₂]

namespace WeilData

variable [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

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
    adelicVacuum_coordEquiv, Fock.gaussian_coordSumEquiv,
    finiteVacuum_sumElim_comp_symm]
  ring

end WeilData

variable [DecidableEq n] [DecidableEq n₁] [DecidableEq n₂]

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

/-- The product of data is the tensor product of the orthogonal sum
`TauCeti.WeilData.splitOrthogonalSum`. -/
theorem boxProd_eq : W.boxProd hs = (W.splitOrthogonalSum hs).tmul (W.vacuumMeasure n) :=
  (rfl)

/-- The product of data is the product of functions: `(f₁ ⊠ f₂)(x) = f₁(x₁) f₂(x₂)`, where
`x₁` and `x₂` are the two parts of `x`. -/
@[simp]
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
      W.realIntegrated s (Fock.boxProd (Fock.blockSign_comp_blockSplitEquiv _ hs) v₁ v₂)
        (W.boxProd hs f₁ f₂) := by
  set F := W.boxProd hs f₁ f₂
  set G : (InfinitePlace E × n₁ → ℂ) × (InfinitePlace E × n₂ → ℂ) → W.spaceOfData s :=
    fun p ↦ W.dataHeisenbergRep s
      (W.realVec (Fock.coordSumEquiv _ _ (Fock.blockSplitEquiv (InfinitePlace E) e) p)) F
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
    (Fock.coordSum (Fock.blockSign_comp_blockSplitEquiv _ hs)).integral_eq_integral_prod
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

/-- The transport of data is the transport of reproducing models along `φ`. -/
theorem map_eq :
    D.map = ReproducingModel.transport (W.vacuumMeasure n₁) (W.vacuumMeasure n)
      D.map_adelicHeisenbergDatum_equiv D.adelicVacuum_equiv :=
  (rfl)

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

/-- The transport of Fock vectors is the transport of reproducing models along `A`. -/
theorem realMap_eq :
    D.realMap = ReproducingModel.transport (Fock.measure (InfinitePlace E × n₁))
      (Fock.measure (InfinitePlace E × n)) D.map_heisenbergDatum_realEquiv D.gaussian_realEquiv :=
  (rfl)

/-- The transport of Fock vectors is `v ↦ σ ∘ v ∘ A`. -/
@[simp]
theorem realMap_apply (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁))
    (y : InfinitePlace E × n → ℂ) : D.realMap v y = σ (v (D.realEquiv y)) :=
  ReproducingModel.transport_apply _ _ v y

/-- The transport of Fock vectors preserves the norm. -/
@[simp]
theorem norm_realMap (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁)) :
    ‖D.realMap v‖ = ‖v‖ :=
  ReproducingModel.norm_transport _ _ v

/-- The transport of Fock vectors transforms the inner product by `σ`. -/
@[simp]
theorem innerSL_realMap (v w : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s₁)) :
    ReproducingModel.innerSL (D.realMap v) (D.realMap w) = σ (ReproducingModel.innerSL v w) :=
  ReproducingModel.innerSL_transport _ _ v w

/-- The transport of Fock vectors is bijective. -/
theorem realMap_bijective : Function.Bijective D.realMap :=
  ReproducingModel.transport_bijective _ _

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

/-! ### The adelic Weil representation on products and under transport -/

namespace TauCeti

namespace WeilData

section Blocks

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} {g : adelicUnitaryGroup E s}
  {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}

/-- A block-diagonal element acts on the parts of a vector separately: if `g ∈ G(s)` is the
block-diagonal element `diag(g₁, g₂)` reindexed along `e`, then `g` moves the vector with parts
`x₁`, `x₂` to the vector with parts `g₁ x₁`, `g₂ x₂`. -/
theorem smul_adelicSplitEquiv_of_blocks
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)))
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    g • adelicSplitEquiv E e x = adelicSplitEquiv E e (g₁ • x.1, g₂ • x.2) := by
  simp only [adelicUnitaryGroup.smul_def, adelicSplitEquiv_apply, Subgroup.smul_def,
    Units.smul_def, Matrix.smul_eq_mulVec, adelicUnitaryGroup.coe_infinitePart,
    adelicUnitaryGroup.coe_finitePart, hg, adelicUnitaryGroup.coe_reindexEquiv,
    adelicUnitaryGroup.coe_sumHom, Equiv.coe_reindexGL, coe_fromBlocksGL,
    submatrix_mulVec_equiv, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, Equiv.symm_symm,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Sum.elim_comp_inl,
    Sum.elim_comp_inr]

variable {Φ : CMType E} (W : WeilData Φ)

/-- **The multiplier of a block-diagonal element**: if `g ∈ G(s)` is the block-diagonal element
`diag(g₁, g₂)` reindexed along a splitting `e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = s₁ ⊔ s₂`, then
`Δ(g) = Δ(g₁) Δ(g₂)`. -/
theorem weilMultiplier_eq_mul_of_blocks (hs : s ∘ e = Sum.elim s₁ s₂)
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂))) :
    W.weilMultiplier g = W.weilMultiplier g₁ * W.weilMultiplier g₂ := by
  obtain rfl : s = Sum.elim s₁ s₂ ∘ e.symm := by
    rw [← hs, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  rw [show g = _ from Subtype.ext hg, weilMultiplier_reindexEquiv, weilMultiplier_sumHom]

end Blocks

section WeilRep

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **`ω_V` on products of data**: if `g ∈ G(s)` is the block-diagonal element `diag(g₁, g₂)`
reindexed along a splitting `e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = s₁ ⊔ s₂`, then
`ω_V(g)(f₁ ⊠ f₂) = ω_{V₁}(g₁) f₁ ⊠ ω_{V₂}(g₂) f₂`. -/
theorem dataWeilRep_boxProd {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = Sum.elim s₁ s₂)
    {g : adelicUnitaryGroup E s} {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      adelicUnitaryGroup.reindexEquiv E e (Sum.elim s₁ s₂)
        (adelicUnitaryGroup.sumHom E s₁ s₂ (g₁, g₂)))
    (f₁ : W.spaceOfData s₁) (f₂ : W.spaceOfData s₂) :
    W.dataWeilRep s h₄ h₇ g (W.boxProd hs f₁ f₂) =
      W.boxProd hs (W.dataWeilRep s₁ h₄ h₇ g₁ f₁) (W.dataWeilRep s₂ h₄ h₇ g₂ f₂) := by
  rw [dataWeilRep_eq, dataWeilRep_eq, dataWeilRep_eq, boxProd_eq]
  exact (W.splitOrthogonalSum hs).weilRep_tmul f₁ f₂ (W.adelicMultiplier s)
    (W.adelicMultiplier s₁) (W.adelicMultiplier s₂) _ _ _
    (by simp only [adelicMultiplier_apply]; exact W.weilMultiplier_eq_mul_of_blocks hs hg)
    (fun x ↦ by rw [splitOrthogonalSum_equiv]; exact smul_adelicSplitEquiv_of_blocks hg x)

/-- **`ω_V` under transport**: for a change of coordinates `φ` with twist `σ`, if
`φ(g x) = g₁ φ(x)` for all `x` and `σ(Δ(g₁)) = c Δ(g)`, then `D_φ(ω(g₁) f) = c ω(g) D_φ(f)`. -/
theorem CoordChange.map_dataWeilRep [DecidableEq (InfinitePlace E)] {σ : ℂ →+* ℂ}
    [RingHomIsometric σ] (D : W.CoordChange s s₁ σ) {g : adelicUnitaryGroup E s}
    {g₁ : adelicUnitaryGroup E s₁} (hφ : ∀ x, D.equiv (g • x) = g₁ • D.equiv x) {c : ℂ}
    (hc : σ (W.weilMultiplier g₁) = c * W.weilMultiplier g) (f : W.spaceOfData s₁) :
    D.map (W.dataWeilRep s₁ h₄ h₇ g₁ f) = c • W.dataWeilRep s h₄ h₇ g (D.map f) := by
  rw [dataWeilRep_eq, dataWeilRep_eq, CoordChange.map_eq]
  exact ReproducingModel.transport_weilRep D.map_adelicHeisenbergDatum_equiv D.adelicVacuum_equiv
    (W.adelicMultiplier s₁) (W.adelicMultiplier s) g₁ g (fun x ↦ (hφ x).symm) _ _
    (by simpa only [adelicMultiplier_apply] using hc) f

end WeilRep

end WeilData

end TauCeti
