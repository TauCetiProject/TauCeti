/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.FinitePart
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ProductsAndTransport.Flip.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.FinitePart
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Hom

/-!
# Joining two edges of dual pairs into one datum

Let `E` be a CM field with Weil data `W = (j, α, υ)`, `c` a unit of `Ô` with `conj c · c = -1`,
and `s`, `s′`, `s''` sign vectors on finite index types `n`, `n′`, `n''`. For hermitian spaces
`V`, `V′`, `V''` with adelic frames of these signs, data `f ∈ 𝒮(Hom(V, V′))` and
`f′ ∈ 𝒮(Hom(V′, V''))` on two consecutive edges `V → V′ → V''` are joined into a single datum
`f ⊛ f′ = D(f) ⊠ f′` on `Hom(V′, V^♭ ⊕ V'')` (`TauCeti.WeilData.arrowProduct`), where `V^♭` is
the flipped space of `V` (`TauCeti.WeilData.pairFlipSpace`), `D` is the transport along the flip
(`TauCeti.WeilData.pairFlip`), and `⊠` is the product of data (`TauCeti.WeilData.boxProd`).

This file establishes the four compatibility laws of the joining map:

* **Theta functionals**: for theta functionals `θ` of `Hom(V′, V^♭ ⊕ V'')`, `θ₁` of `Hom(V, V′)`
  and `θ₂` of `Hom(V′, V'')` for right-invariant probability measures, there is a constant `z` of
  modulus one with `θ(f ⊛ f′) = z · θ₁(f) · θ₂(f′)`; more generally, for any nonzero
  lattice-invariant continuous linear forms `θ`, `θ₁`, `θ₂`, there is `z ≠ 0` with
  `θ(f ⊛ f′) = z · θ₁(f) · θ₂(f′)`.
* **Heisenberg operators**: `ϱ` acts factorwise on `f ⊛ f′` through the flip and splitting, in
  particular translating by the block matrix `(w†; w′)` in the frame coordinates of
  `Hom(V′, V^♭ ⊕ V'')` agrees with translating `f` by `w` and `f′` by `w′`; the finite Heisenberg
  operators `ϱ_f` act through the two blocks with the semicharacter factor `semi(y₁)²`.
* **Triple Weil representation**: when `E` contains primitive fourth and seventh roots of unity,
  for automorphic characters `a₁, a₂, b₁, b₂` of `U(1)`, the action `ω_{a₁,a₂}(g, g′)` on `f` and
  `ω_{b₁,b₂}(g′, g'')` on `f′` join into a jointly continuous representation `ω₃`
  (`TauCeti.WeilData.tripleWeilRep`) of `G(s) × G(s′) × G(s'')` on `𝒮(Hom(V′, V^♭ ⊕ V''))` whose
  composition with any lattice-invariant form `θ` is invariant under the rational points of `V`,
  `V′` and `V''`.
* **Finite parts**: on the finite parts `𝒮_f`, `⊛` induces a linear isomorphism
  `𝒮_f(Hom(V, V′)) ⊗ 𝒮_f(Hom(V′, V'')) ≃ 𝒮_f(Hom(V′, V^♭ ⊕ V''))`
  (`TauCeti.WeilData.arrowFinitePartEquiv`) intertwining the finite pair representations
  (`TauCeti.WeilData.finitePairWeilRep`) with the finite points of `ω₃`.

## Main definitions

* `TauCeti.WeilData.arrowProduct`: the bounded bilinear joining map `f ⊛ f′ = D(f) ⊠ f′`.
* `TauCeti.WeilData.tripleCharacter`: the continuous character of `G(s) × G(s′) × G(s'')` twisting
  the Weil action on `Hom(V′, V^♭ ⊕ V'')`.
* `TauCeti.WeilData.tripleWeilRep`: the jointly continuous Weil representation `ω₃` of
  `G(s) × G(s′) × G(s'')` on `𝒮(Hom(V′, V^♭ ⊕ V''))`.
* `TauCeti.WeilData.arrowFinitePartEquiv`: the linear isomorphism of finite parts induced by `⊛`.

## Main results

* `TauCeti.WeilData.exists_norm_eq_one_apply_arrowProduct`,
  `TauCeti.WeilData.exists_ne_zero_apply_arrowProduct`: compatibility of `⊛` with theta
  functionals.
* `TauCeti.WeilData.dataHeisenbergRep_arrowProduct`,
  `TauCeti.WeilData.dataHeisenbergRep_fromRows_formAdjoint_arrowProduct`,
  `TauCeti.WeilData.finHeisenbergOp_arrowProduct`: compatibility of `⊛` with Heisenberg and finite
  Heisenberg operators.
* `TauCeti.WeilData.tripleWeilRep_eq_smul_pairWeilRep`: `ω₃(g, g′, g'')` is the character
  `tripleCharacter` times the pair Weil representation at `(g′, g⁻ ⊕ g'')`.
* `TauCeti.WeilData.arrowProduct_pairWeilRep`: `ω_{a₁,a₂}(g, g′) f ⊛ ω_{b₁,b₂}(g′, g'') f′` is
  `ω₃(g, g′, g'')(f ⊛ f′)`.
* `TauCeti.WeilData.tripleCharacter_eq_one_of_mem_rationalPoints`,
  `TauCeti.WeilData.apply_tripleWeilRep_mul_of_mem_rationalPoints`: triviality of `tripleCharacter`
  and invariance of `θ(ω₃(g, g′, g'') F)` under rational points of `V`, `V′` and `V''`.
* `TauCeti.WeilData.coe_arrowFinitePartEquiv_map_finitePairWeilRep`: `arrowFinitePartEquiv`
  intertwines `finitePairWeilRep` with `tripleWeilRep` at finite points.

## Attribution

Adapted from `New.Seesaw.arrowProduct`, `New.Seesaw.tripleWeil`, `New.Seesaw.arrowTensor`,
`New.Seesaw.theta_arrowProduct`, `New.Seesaw.homHeisenbergOp_arrowProduct`,
`New.Seesaw.finHeisenbergOp_arrowProduct`, `New.Seesaw.arrowProduct_twistedPairWeil`,
`New.Seesaw.injective_arrowTensor`, `New.Seesaw.range_arrowTensor`,
`New.Seesaw.arrowTensor_map_liftWeilFin` and `New.Seesaw.theta_tripleWeil_rat_mul` in
`src/Lib/Weil/DualPair/TwoEdges.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0),
which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC). Here `tripleWeilRep` is parameterized by arbitrary automorphic characters
`a₁, a₂, b₁, b₂` as a `TauCeti.ContinuousRep`, and the map on finite parts is bundled as a linear
equivalence using `TauCeti.WeilData.finitePartTensorEquiv`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory NumberField
open NumberField.IsCMField TensorProduct
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' n'' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n'']
  [DecidableEq n'']

/-! ### The joining map `arrowProduct` -/

section ArrowProduct

variable [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
  (s : n → ℤˣ) (s' : n' → ℤˣ) (s'' : n'' → ℤˣ)

/-- The **joining map** `f ⊛ f′ = D(f) ⊠ f′` combining a datum `f` on `Hom(V, V′)` and a datum
`f′` on `Hom(V′, V'')` into a datum on `Hom(V′, V^♭ ⊕ V'')`, by transporting `f` along the flip
(`TauCeti.WeilData.pairFlip`) and taking the product of data (`TauCeti.WeilData.boxProd`). -/
def arrowProduct :
    W.spaceOfData (pairSigns s' s) →L[ℂ] W.spaceOfData (pairSigns s'' s') →L[ℂ]
      W.spaceOfData (pairSigns (Sum.elim (-s) s'') s') :=
  (W.boxProd (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (e := Equiv.refl _) rfl
      s')).comp (W.pairFlip hc s s').map

variable {s s' s''}

/-- `arrowProduct f f′` is `D(f) ⊠ f′`, by definition. -/
theorem arrowProduct_apply (f : W.spaceOfData (pairSigns s' s))
    (f' : W.spaceOfData (pairSigns s'' s')) :
    W.arrowProduct hc s s' s'' f f' =
      W.boxProd (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (e := Equiv.refl _) rfl
          s') ((W.pairFlip hc s s').map f) f' :=
  (rfl)

/-- Joining the vacua gives the vacuum. -/
@[simp]
theorem arrowProduct_dataVacuum :
    W.arrowProduct hc s s' s'' (W.dataVacuum (pairSigns s' s)) (W.dataVacuum (pairSigns s'' s')) =
      W.dataVacuum (pairSigns (Sum.elim (-s) s'') s') := by
  rw [arrowProduct_apply, CoordChange.map_dataVacuum, boxProd_dataVacuum]

/-- The norm of `f ⊛ f′` is `‖f‖ ‖f′‖`. -/
@[simp]
theorem norm_arrowProduct (f : W.spaceOfData (pairSigns s' s))
    (f' : W.spaceOfData (pairSigns s'' s')) :
    ‖W.arrowProduct hc s s' s'' f f'‖ = ‖f‖ * ‖f'‖ := by
  rw [arrowProduct_apply, norm_boxProd, CoordChange.norm_map]

/-- The inner product of joined data is the product of the inner products. -/
@[simp]
theorem innerSL_arrowProduct (f₁ g₁ : W.spaceOfData (pairSigns s' s))
    (f₂ g₂ : W.spaceOfData (pairSigns s'' s')) :
    innerSL (W.arrowProduct hc s s' s'' f₁ f₂) (W.arrowProduct hc s s' s'' g₁ g₂) =
      innerSL f₁ g₁ * innerSL f₂ g₂ := by
  rw [arrowProduct_apply, arrowProduct_apply, innerSL_boxProd, CoordChange.innerSL_map,
    RingHom.id_apply]

/-! ### Compatibility with theta functionals -/

/-- **Theta functionals on joined data (probability measures)**: for theta functionals `θ` of
`Hom(V′, V^♭ ⊕ V'')`, `θ₁` of `Hom(V, V′)` and `θ₂` of `Hom(V′, V'')` for right-invariant
probability measures, there is `z` of modulus one with `θ(f ⊛ f′) = z · θ₁(f) · θ₂(f′)`. -/
theorem exists_norm_eq_one_apply_arrowProduct
    (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
    (V'' : FramedHermitianSpace E s'')
    {ν : Measure ((((n ⊕ n'') × n' → InfiniteAdeleRing E) × ((n ⊕ n'') × n' → 𝔸ᶠ[E])) ⧸
      (V'.hom ((W.pairFlipSpace hc V).sum V'')).rationalVectors.range)}
    [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {θ : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s') →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (V'.hom ((W.pairFlipSpace hc V).sum V'')).rationalVectors ν θ)
    {ν₁ : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (V.hom V').rationalVectors.range)}
    [IsProbabilityMeasure ν₁] [ν₁.IsAddRightInvariant]
    {θ₁ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ₁ : IsThetaFunctional (V.hom V').rationalVectors ν₁ θ₁)
    {ν₂ : Measure (((n'' × n' → InfiniteAdeleRing E) × (n'' × n' → 𝔸ᶠ[E])) ⧸
      (V'.hom V'').rationalVectors.range)}
    [IsProbabilityMeasure ν₂] [ν₂.IsAddRightInvariant]
    {θ₂ : W.spaceOfData (pairSigns s'' s') →L[ℂ] ℂ}
    (hθ₂ : IsThetaFunctional (V'.hom V'').rationalVectors ν₂ θ₂) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ f f', θ (W.arrowProduct hc s s' s'' f f') = z * (θ₁ f * θ₂ f') := by
  obtain ⟨ν_flip, θ_flip, _, _, hθ_flip⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (V'.hom (W.pairFlipSpace hc V))
  obtain ⟨z₁, hz₁, h_flip⟩ := W.exists_norm_eq_one_apply_pairFlip_map hc V V' hθ₁ hθ_flip
  have h_frame := V'.frame_hom_of_target_blocks (e := Equiv.refl (n ⊕ n''))
    (T := (W.pairFlipSpace hc V).sum V'') (T₁ := W.pairFlipSpace hc V) (T₂ := V'') (by simp)
  obtain ⟨z₂, hz₂, h_box⟩ := hθ.exists_norm_eq_one_apply_boxProd_of_blocks
    (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (e := Equiv.refl _) rfl s')
    h_frame hθ_flip hθ₂
  refine ⟨z₂ * z₁, by rw [norm_mul, hz₂, hz₁, one_mul], fun f f' ↦ ?_⟩
  rw [arrowProduct_apply, h_box, h_flip]
  ring

/-- **Lattice-invariant forms on joined data**: for nonzero continuous linear forms `θ` of
`Hom(V′, V^♭ ⊕ V'')`, `θ₁` of `Hom(V, V′)` and `θ₂` of `Hom(V′, V'')` invariant under the
respective lattices of rational vectors, there is `z ≠ 0` with
`θ(f ⊛ f′) = z · θ₁(f) · θ₂(f′)`. -/
theorem exists_ne_zero_apply_arrowProduct
    (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
    (V'' : FramedHermitianSpace E s'')
    {θ : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s') →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V'.hom ((W.pairFlipSpace hc V).sum V'')).rationalVectors θ)
    (hθ_ne : θ ≠ 0)
    {θ₁ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ₁ : IsLatticeInvariant (V.hom V').rationalVectors θ₁) (hθ₁_ne : θ₁ ≠ 0)
    {θ₂ : W.spaceOfData (pairSigns s'' s') →L[ℂ] ℂ}
    (hθ₂ : IsLatticeInvariant (V'.hom V'').rationalVectors θ₂) (hθ₂_ne : θ₂ ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ f f', θ (W.arrowProduct hc s s' s'' f f') = z * (θ₁ f * θ₂ f') := by
  obtain ⟨ν₀, θ₀, _, _, hθ₀⟩ :=
    W.exists_isProbabilityMeasure_isThetaFunctional (V'.hom ((W.pairFlipSpace hc V).sum V''))
  obtain ⟨ν₀₁, θ₀₁, _, _, hθ₀₁⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V.hom V')
  obtain ⟨ν₀₂, θ₀₂, _, _, hθ₀₂⟩ := W.exists_isProbabilityMeasure_isThetaFunctional (V'.hom V'')
  obtain ⟨z, hz, h⟩ := W.exists_norm_eq_one_apply_arrowProduct hc V V' V'' hθ₀ hθ₀₁ hθ₀₂
  obtain ⟨k, hk, rfl⟩ := hθ₀.exists_ne_zero_eq_smul (W.isSelfDualLattice_rationalVectors _)
    hθ hθ_ne
  obtain ⟨k₁, hk₁, rfl⟩ := hθ₀₁.exists_ne_zero_eq_smul (W.isSelfDualLattice_rationalVectors _)
    hθ₁ hθ₁_ne
  obtain ⟨k₂, hk₂, rfl⟩ := hθ₀₂.exists_ne_zero_eq_smul (W.isSelfDualLattice_rationalVectors _)
    hθ₂ hθ₂_ne
  have hz₀ : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  refine ⟨k * z * (k₁ * k₂)⁻¹,
    mul_ne_zero (mul_ne_zero hk hz₀) (inv_ne_zero (mul_ne_zero hk₁ hk₂)), fun f f' ↦ ?_⟩
  simp only [_root_.smul_apply, smul_eq_mul, h]
  field_simp

/-! ### Compatibility with Heisenberg operators -/

/-- **Heisenberg operators on joined data**: translating `f ⊛ f′` by `(x, x′)` along the splitting
of `(n ⊕ n'') × n'` acts on `f` by the flip of `x` and on `f′` by `x′`. -/
theorem dataHeisenbergRep_arrowProduct
    (x : (n × n' → InfiniteAdeleRing E) × (n × n' → 𝔸ᶠ[E]))
    (x' : (n'' × n' → InfiniteAdeleRing E) × (n'' × n' → 𝔸ᶠ[E]))
    (f : W.spaceOfData (pairSigns s' s)) (f' : W.spaceOfData (pairSigns s'' s')) :
    W.dataHeisenbergRep (pairSigns (Sum.elim (-s) s'') s')
        (adelicSplitEquiv E (Equiv.sumProdDistrib n n'' n').symm (x, x'))
        (W.arrowProduct hc s s' s'' f f') =
      W.arrowProduct hc s s' s''
        (W.dataHeisenbergRep (pairSigns s' s) ((W.pairFlip hc s s').equiv x) f)
        (W.dataHeisenbergRep (pairSigns s'' s') x' f') := by
  rw [arrowProduct_apply, arrowProduct_apply, CoordChange.map_dataHeisenbergRep]
  simpa only [Equiv.prodCongr_refl_refl, Equiv.trans_refl] using
    (W.boxProd_dataHeisenbergRep
      (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (e := Equiv.refl _) rfl s')
      x x' ((W.pairFlip hc s s').map f) f').symm

/-- **Heisenberg operators in frame coordinates**: translating `f ⊛ f′` by the block matrix
`(w†; w′)` in the frame coordinates of `Hom(V′, V^♭ ⊕ V'')` (where `w†` is the form adjoint of `w`
for `V` and `V′`) agrees with translating `f` by `w` in the frame coordinates of `Hom(V, V′)` and
`f′` by `w′` in the frame coordinates of `Hom(V′, V'')`. -/
theorem dataHeisenbergRep_fromRows_formAdjoint_arrowProduct
    (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
    (V'' : FramedHermitianSpace E s'')
    (w : Matrix n' n (InfiniteAdeleRing E) × Matrix n' n 𝔸ᶠ[E])
    (w' : Matrix n'' n' (InfiniteAdeleRing E) × Matrix n'' n' 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) (f' : W.spaceOfData (pairSigns s'' s')) :
    W.dataHeisenbergRep (pairSigns (Sum.elim (-s) s'') s')
        (adelicUncurry E (n ⊕ n'') n'
          (((((W.pairFlipSpace hc V).sum V'').frame.1⁻¹ : GL (n ⊕ n'') _) :
              Matrix (n ⊕ n'') (n ⊕ n'') _) *
              fromRows (formAdjoint (V.gram.map (algebraMap E _))
                (V'.gram.map (algebraMap E _)) w.1) w'.1 * (V'.frame.1 : Matrix n' n' _),
            ((((W.pairFlipSpace hc V).sum V'').frame.2⁻¹ : GL (n ⊕ n'') _) :
              Matrix (n ⊕ n'') (n ⊕ n'') _) *
              fromRows (formAdjoint (V.gram.map (algebraMap E _))
                (V'.gram.map (algebraMap E _)) w.2) w'.2 * (V'.frame.2 : Matrix n' n' _)))
        (W.arrowProduct hc s s' s'' f f') =
      W.arrowProduct hc s s' s''
        (W.dataHeisenbergRep (pairSigns s' s)
          (adelicUncurry E n' n
            (((V'.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * w.1 * (V.frame.1 : Matrix n n _),
              ((V'.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * w.2 * (V.frame.2 : Matrix n n _))) f)
        (W.dataHeisenbergRep (pairSigns s'' s')
          (adelicUncurry E n'' n'
            (((V''.frame.1⁻¹ : GL n'' _) : Matrix n'' n'' _) * w'.1 * (V'.frame.1 : Matrix n' n' _),
              ((V''.frame.2⁻¹ : GL n'' _) : Matrix n'' n'' _) * w'.2 *
                (V'.frame.2 : Matrix n' n' _))) f') := by
  set M₁ : Matrix n n' (InfiniteAdeleRing E) × Matrix n n' 𝔸ᶠ[E] :=
    ((((W.pairFlipSpace hc V).frame.1⁻¹ : GL n _) : Matrix n n _) *
        formAdjoint (V.gram.map (algebraMap E _)) (V'.gram.map (algebraMap E _)) w.1 *
        (V'.frame.1 : Matrix n' n' _),
      (((W.pairFlipSpace hc V).frame.2⁻¹ : GL n _) : Matrix n n _) *
        formAdjoint (V.gram.map (algebraMap E _)) (V'.gram.map (algebraMap E _)) w.2 *
        (V'.frame.2 : Matrix n' n' _))
  set M₂ : Matrix n'' n' (InfiniteAdeleRing E) × Matrix n'' n' 𝔸ᶠ[E] :=
    (((V''.frame.1⁻¹ : GL n'' _) : Matrix n'' n'' _) * w'.1 * (V'.frame.1 : Matrix n' n' _),
      ((V''.frame.2⁻¹ : GL n'' _) : Matrix n'' n'' _) * w'.2 * (V'.frame.2 : Matrix n' n' _))
  have h_rows :
      (((((W.pairFlipSpace hc V).sum V'').frame.1⁻¹ : GL (n ⊕ n'') _) :
          Matrix (n ⊕ n'') (n ⊕ n'') _) *
          fromRows (formAdjoint (V.gram.map (algebraMap E _))
            (V'.gram.map (algebraMap E _)) w.1) w'.1 * (V'.frame.1 : Matrix n' n' _),
        ((((W.pairFlipSpace hc V).sum V'').frame.2⁻¹ : GL (n ⊕ n'') _) :
          Matrix (n ⊕ n'') (n ⊕ n'') _) *
          fromRows (formAdjoint (V.gram.map (algebraMap E _))
            (V'.gram.map (algebraMap E _)) w.2) w'.2 * (V'.frame.2 : Matrix n' n' _)) =
      (fromRows M₁.1 M₂.1, fromRows M₁.2 M₂.2) := by
    refine Prod.ext ?_ ?_ <;>
      simp [M₁, M₂, FramedHermitianSpace.frame_sum, ← map_inv, coe_fromBlocksGL,
        fromBlocks_mul_fromRows, fromRows_mul]
  have h_split : adelicUncurry E (n ⊕ n'') n' (fromRows M₁.1 M₂.1, fromRows M₁.2 M₂.2) =
      adelicSplitEquiv E (Equiv.sumProdDistrib n n'' n').symm
        (adelicUncurry E n n' M₁, adelicUncurry E n'' n' M₂) := by
    refine Prod.ext (funext fun ⟨i, j⟩ ↦ ?_) (funext fun ⟨i, j⟩ ↦ ?_) <;> cases i <;>
      simp [adelicUncurry_apply, vec]
  rw [h_rows, h_split, dataHeisenbergRep_arrowProduct, pairFlip_equiv_formAdjoint_frameCoords]

/-- **Finite Heisenberg operators on joined data**: `ϱ_f(y)(f ⊛ f′)` acts on `f′` by the second
block of `y` and on `f` by `c` times the conjugate transpose of the first block, with the scalar
`semi(y₁)²`. -/
theorem finHeisenbergOp_arrowProduct (y : (n ⊕ n'') × n' → 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) (f' : W.spaceOfData (pairSigns s'' s')) :
    W.finHeisenbergOp (pairSigns (Sum.elim (-s) s'') s') y (W.arrowProduct hc s s' s'' f f') =
      ((W.semichar fun q : n' × n ↦ y (Sum.inl q.2, q.1)) ^ 2 : Circle) •
        W.arrowProduct hc s s' s''
          (W.finHeisenbergOp (pairSigns s' s)
            (fun q : n' × n ↦ ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (y (Sum.inl q.2, q.1)))
            f)
          (W.finHeisenbergOp (pairSigns s'' s')
            (fun q : n'' × n' ↦ y (Sum.inr q.1, q.2)) f') := by
  set z₁ : n × n' → 𝔸ᶠ[E] := fun p ↦ y (Sum.inl p.1, p.2)
  set z₂ : n'' × n' → 𝔸ᶠ[E] := fun p ↦ y (Sum.inr p.1, p.2)
  have hy : Sum.elim z₁ z₂ ∘
      ((Equiv.sumProdDistrib n n'' n').symm.trans
        ((Equiv.refl (n ⊕ n'')).prodCongr (.refl n'))).symm = y := by
    rw [Equiv.prodCongr_refl_refl, Equiv.trans_refl]
    funext ⟨i, j⟩
    cases i <;> rfl
  have h_fin : (W.pairFlip hc s s').finEquiv z₁ =
      fun q : n' × n ↦ ((c : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) * star (y (Sum.inl q.2, q.1)) := by
    funext q
    simp [z₁]
  have h_semi_z₁ : W.semichar z₁ = W.semichar fun q : n' × n ↦ y (Sum.inl q.2, q.1) := by
    rw [semichar_apply, semichar_apply]
    congr 2
    exact Fintype.sum_equiv (Equiv.prodComm n n') _ _ fun _ ↦ rfl
  have h_map := (W.pairFlip hc s s').map_finHeisenbergOp z₁ f
  rw [W.semichar_pairFlip_finEquiv hc s s' z₁, RingHom.id_apply, ← Circle.coe_mul, ← mul_inv,
    ← sq] at h_map
  have h_inv : W.finHeisenbergOp (pairSigns (-s) s') z₁ ((W.pairFlip hc s s').map f) =
      (((W.semichar z₁ ^ 2 : Circle) : ℂ)) •
        (W.pairFlip hc s s').map (W.finHeisenbergOp (pairSigns s' s)
          ((W.pairFlip hc s s').finEquiv z₁) f) := by
    rw [h_map, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  rw [arrowProduct_apply, arrowProduct_apply]
  conv_lhs => rw [← hy]
  rw [← boxProd_finHeisenbergOp, h_inv, ContinuousLinearMap.map_smul₂, h_fin, h_semi_z₁,
    Circle.smul_def]

end ArrowProduct

/-! ### Compatibility on finite parts (isomorphism) -/

section FinitePart

variable [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
  (s : n → ℤˣ) (s' : n' → ℤˣ) (s'' : n'' → ℤˣ)

/-- **The joining map on finite parts**: the linear isomorphism
`𝒮_f(Hom(V, V′)) ⊗ 𝒮_f(Hom(V′, V'')) ≃ 𝒮_f(Hom(V′, V^♭ ⊕ V''))` sending `f ⊗ f′` to `f ⊛ f′`. -/
def arrowFinitePartEquiv :
    W.finitePart (pairSigns s' s) ⊗[ℂ] W.finitePart (pairSigns s'' s') ≃ₗ[ℂ]
      W.finitePart (pairSigns (Sum.elim (-s) s'') s') :=
  (TensorProduct.congr (W.pairFlip hc s s').finitePartEquiv (LinearEquiv.refl ℂ _)).trans
    (W.finitePartTensorEquiv
      (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (e := Equiv.refl _) rfl s'))

variable {s s' s''}

/-- `arrowFinitePartEquiv` sends `f ⊗ f′` to `f ⊛ f′`. -/
@[simp]
theorem coe_arrowFinitePartEquiv_tmul (f : W.finitePart (pairSigns s' s))
    (f' : W.finitePart (pairSigns s'' s')) :
    (W.arrowFinitePartEquiv hc s s' s'' (f ⊗ₜ f') :
        W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) =
      W.arrowProduct hc s s' s'' f f' := by
  rw [arrowFinitePartEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    coe_finitePartTensorEquiv_tmul, CoordChange.coe_finitePartEquiv_apply, LinearEquiv.refl_apply,
    arrowProduct_apply]

end FinitePart

end TauCeti.WeilData

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' n'' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype n'']
  [DecidableEq n'']

/-! ### The triple Weil representation -/

section TripleWeil

variable (s : n → ℤˣ) (s' : n' → ℤˣ) (s'' : n'' → ℤˣ)
  (a₁ a₂ b₁ b₂ : normOneAutomorphicCharacters E)

/-- The continuous group homomorphism `(g, g′, g'') ↦ (g′, g⁻ ⊕ g'')` from
`G(s) × G(s′) × G(s'')` to the pair `G(s′) × G(-s ⊕ s'')`. -/
private def onTwoEdgesHom :
    adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'' →ₜ*
      adelicUnitaryGroup E s' × adelicUnitaryGroup E (Sum.elim (-s) s'') :=
  ContinuousMonoidHom.prod
    ((ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _))
    (ContinuousMonoidHom.comp ⟨sumHom E (-s) s'', continuous_sumHom⟩
      (ContinuousMonoidHom.prod
        ((negEquiv E s).toContinuousMonoidHom.comp (ContinuousMonoidHom.fst _ _))
        ((ContinuousMonoidHom.snd _ _).comp (ContinuousMonoidHom.snd _ _))))

/-- The **character of two joined edges**:
`(g, g′, g'') ↦ χ_{a₁,a₂}(g, g′) · χ_{b₁,b₂}(g′, g'') · χ_{υ₁^{|n′|}, υ₁^{|n|}}(g′, g⁻)`. -/
def tripleCharacter :
    adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'' →ₜ* ℂˣ :=
  ((pairCharacter s s' a₁ a₂).comp
      (ContinuousMonoidHom.prod (ContinuousMonoidHom.fst _ _)
        ((ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _)))) *
    ((pairCharacter s' s'' b₁ b₂).comp (ContinuousMonoidHom.snd _ _)) *
    ((pairCharacter s' (-s) (normOneAutomorphicRestriction W.υ ^ Fintype.card n')
        (normOneAutomorphicRestriction W.υ ^ Fintype.card n)).comp
      (ContinuousMonoidHom.prod ((ContinuousMonoidHom.fst _ _).comp (ContinuousMonoidHom.snd _ _))
        ((negEquiv E s).toContinuousMonoidHom.comp (ContinuousMonoidHom.fst _ _))))

variable {s s' s''} in
/-- The value of `tripleCharacter` at `(g, g′, g'')`. -/
@[simp]
theorem tripleCharacter_apply
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'') :
    W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ p =
      pairCharacter s s' a₁ a₂ (p.1, p.2.1) * pairCharacter s' s'' b₁ b₂ p.2 *
        pairCharacter s' (-s) (normOneAutomorphicRestriction W.υ ^ Fintype.card n')
          (normOneAutomorphicRestriction W.υ ^ Fintype.card n) (p.2.1, negEquiv E s p.1) :=
  (rfl)

variable {s s' s''} in
/-- `tripleCharacter` has modulus one at every point. -/
@[simp↓]
theorem norm_tripleCharacter
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'') :
    ‖(W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ p : ℂ)‖ = 1 := by
  simp

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The **triple Weil representation** `ω₃` of `G(s) × G(s′) × G(s'')` on
`𝒮(Hom(V′, V^♭ ⊕ V''))`: the Weil representation of the pair `G(s′) × G(-s ⊕ s'')`
(`TauCeti.WeilData.pairWeilRep`) with trivial characters, restricted along
`(g, g′, g'') ↦ (g′, g⁻ ⊕ g'')` and twisted by `TauCeti.WeilData.tripleCharacter`. -/
def tripleWeilRep :
    ContinuousRep (adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'') ℂ
      (W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) :=
  ((W.pairWeilRep s' (Sum.elim (-s) s'') 1 1 h₄ h₇).res (onTwoEdgesHom s s' s'')).twist
    (W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂)

variable {s s' s''}

/-- `tripleWeilRep` at `(g, g′, g'')` is `tripleCharacter (g, g′, g'')` times the Weil
representation of the pair `G(s′) × G(-s ⊕ s'')` with trivial characters at `(g′, g⁻ ⊕ g'')`. -/
theorem tripleWeilRep_eq_smul_pairWeilRep
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'')
    (F : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) :
    W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ p F =
      (W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ p : ℂ) •
        W.pairWeilRep s' (Sum.elim (-s) s'') 1 1 h₄ h₇
          (p.2.1, sumHom E (-s) s'' (negEquiv E s p.1, p.2.2)) F := by
  simp [tripleWeilRep, onTwoEdgesHom]

/-- `tripleWeilRep` at `(g, g′, g'')` is `tripleCharacter (g, g′, g'')` times the Weil operator of
`x ↦ (g⁻ ⊕ g'') x g′⁻¹`. -/
theorem tripleWeilRep_apply
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'')
    (F : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) :
    W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ p F =
      (W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ p : ℂ) •
        W.dataWeilRep (pairSigns (Sum.elim (-s) s'') s') h₄ h₇
          (onHom E s' (Sum.elim (-s) s'') (p.2.1, sumHom E (-s) s'' (negEquiv E s p.1, p.2.2)))
          F := by
  rw [tripleWeilRep_eq_smul_pairWeilRep, pairWeilRep_apply, pairCharacter_one, _root_.one_apply,
    Units.val_one, one_smul]

/-- `tripleWeilRep` preserves the inner product. -/
@[simp]
theorem innerSL_tripleWeilRep
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s' × adelicUnitaryGroup E s'')
    (F F' : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) :
    innerSL (W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ p F)
        (W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ p F') = innerSL F F' := by
  simp only [tripleWeilRep_eq_smul_pairWeilRep, map_smulₛₗ, _root_.smul_apply, innerSL_pairWeilRep,
    smul_smul, RingHom.id_apply, RCLike.mul_conj, norm_tripleCharacter, RCLike.ofReal_one,
    one_pow, one_smul]

/-- **Compatibility of `arrowProduct` with the pair Weil representations**:
`ω_{a₁,a₂}(g, g′) f ⊛ ω_{b₁,b₂}(g′, g'') f′ = ω₃(g, g′, g'')(f ⊛ f′)`. -/
theorem arrowProduct_pairWeilRep [DecidableEq (InfinitePlace E)] {c : (integralAdeles (𝓞 E) E)ˣ}
    (hc : star c * c = -1) (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s')
    (g'' : adelicUnitaryGroup E s'') (f : W.spaceOfData (pairSigns s' s))
    (f' : W.spaceOfData (pairSigns s'' s')) :
    W.arrowProduct hc s s' s''
        (W.pairWeilRep s s' a₁ a₂ h₄ h₇ (g, g') f)
        (W.pairWeilRep s' s'' b₁ b₂ h₄ h₇ (g', g'') f') =
      W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ (g, g', g'')
        (W.arrowProduct hc s s' s'' f f') := by
  have h_blocks := coe_onHom_of_target_blocks (e := Equiv.refl (n ⊕ n'')) g'
    (h := sumHom E (-s) s'' (negEquiv E s g, g'')) (h₁ := negEquiv E s g) (h₂ := g'')
    (by rw [coe_reindexEquiv]; simp)
  have h_char :
      (pairCharacter s' (-s) (a₂⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n')
          (a₁⁻¹ * normOneAutomorphicRestriction W.υ ^ Fintype.card n) (g', negEquiv E s g) : ℂ) *
        (pairCharacter s' s'' b₁ b₂ (g', g'') : ℂ) =
      (W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ (g, g', g'') : ℂ) := by
    simp only [tripleCharacter_apply, pairCharacter_apply, det_negEquiv, Units.val_mul,
      Units.val_inv_eq_inv_val, Subgroup.coe_mul, InvMemClass.coe_inv, _root_.mul_apply,
      _root_.inv_apply, mul_inv, inv_inv]
    ring
  rw [arrowProduct_apply, arrowProduct_apply, ← pairWeilRep_pairFlip, tripleWeilRep_apply,
    pairWeilRep_apply, pairWeilRep_apply, ContinuousLinearMap.map_smul₂, map_smul, smul_smul,
    h_char, W.dataWeilRep_boxProd h₄ h₇
      (pairSigns_comp_sumProdDistrib (ε := Sum.elim (-s) s'') (e := Equiv.refl _) rfl s') h_blocks]

/-- **`tripleCharacter` is trivial on rational points**:
`tripleCharacter (γ, δ, η) = 1` for `γ ∈ Γ_V`, `δ ∈ Γ_{V′}`, `η ∈ Γ_{V''}`. -/
theorem tripleCharacter_eq_one_of_mem_rationalPoints
    {V : FramedHermitianSpace E s} {V' : FramedHermitianSpace E s'}
    {V'' : FramedHermitianSpace E s''} {γ : adelicUnitaryGroup E s} (hγ : γ ∈ V.rationalPoints)
    {δ : adelicUnitaryGroup E s'} (hδ : δ ∈ V'.rationalPoints)
    {η : adelicUnitaryGroup E s''} (hη : η ∈ V''.rationalPoints) :
    W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ (γ, δ, η) = 1 := by
  have h_third :
      pairCharacter s' (-s) (normOneAutomorphicRestriction W.υ ^ Fintype.card n')
          (normOneAutomorphicRestriction W.υ ^ Fintype.card n) (δ, negEquiv E s γ) = 1 := by
    simpa only [pairCharacter_apply, det_negEquiv] using
      pairCharacter_eq_one_of_mem_rationalPoints
        (normOneAutomorphicRestriction W.υ ^ Fintype.card n')
        (normOneAutomorphicRestriction W.υ ^ Fintype.card n) hδ hγ
  rw [tripleCharacter_apply, pairCharacter_eq_one_of_mem_rationalPoints a₁ a₂ hγ hδ,
    pairCharacter_eq_one_of_mem_rationalPoints b₁ b₂ hδ hη, h_third, one_mul, one_mul]

/-- **Rational invariance of `θ ∘ ω₃`**: for a bounded form `θ` invariant under the rational
vectors of `Hom(V′, V^♭ ⊕ V'')`, `θ(ω₃(γ g, δ g′, η g'') F) = θ(ω₃(g, g′, g'') F)` for all rational
points `γ ∈ Γ_V`, `δ ∈ Γ_{V′}`, `η ∈ Γ_{V''}`. -/
theorem apply_tripleWeilRep_mul_of_mem_rationalPoints {c : (integralAdeles (𝓞 E) E)ˣ}
    (hc : star c * c = -1) (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')
    (V'' : FramedHermitianSpace E s'')
    {θ : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s') →L[ℂ] ℂ}
    (hθ : IsLatticeInvariant (V'.hom ((W.pairFlipSpace hc V).sum V'')).rationalVectors θ)
    {γ : adelicUnitaryGroup E s} (hγ : γ ∈ V.rationalPoints)
    {δ : adelicUnitaryGroup E s'} (hδ : δ ∈ V'.rationalPoints)
    {η : adelicUnitaryGroup E s''} (hη : η ∈ V''.rationalPoints)
    (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') (g'' : adelicUnitaryGroup E s'')
    (F : W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) :
    θ (W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ (γ * g, δ * g', η * g'') F) =
      θ (W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇ (g, g', g'') F) := by
  have hγ_flip : negEquiv E s γ ∈ (W.pairFlipSpace hc V).rationalPoints :=
    (W.negEquiv_mem_rationalPoints_pairFlipSpace_iff hc V γ).2 hγ
  have h_sum : sumHom E (-s) s'' (negEquiv E s γ, η) ∈
      ((W.pairFlipSpace hc V).sum V'').rationalPoints :=
    FramedHermitianSpace.map_sumHom_prod_rationalPoints_le (W.pairFlipSpace hc V) V''
      ⟨(negEquiv E s γ, η), ⟨hγ_flip, hη⟩, rfl⟩
  have h_mul : W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ (γ * g, δ * g', η * g'') =
      W.tripleCharacter s s' s'' a₁ a₂ b₁ b₂ (g, g', g'') := by
    rw [← Prod.mk_mul_mk, ← Prod.mk_mul_mk, map_mul,
      W.tripleCharacter_eq_one_of_mem_rationalPoints a₁ a₂ b₁ b₂ hγ hδ hη, one_mul]
  rw [tripleWeilRep_eq_smul_pairWeilRep, tripleWeilRep_eq_smul_pairWeilRep, map_smul, map_smul,
    h_mul]
  dsimp only
  rw [map_mul (negEquiv E s), ← Prod.mk_mul_mk, map_mul (sumHom E (-s) s''),
    W.apply_pairWeilRep_mul_of_mem_rationalPoints hθ hδ h_sum]

/-- **`arrowFinitePartEquiv` intertwines the finite actions**: it intertwines the tensor product
of `finitePairWeilRep` on the two edges with `tripleWeilRep` at the corresponding finite points. -/
theorem coe_arrowFinitePartEquiv_map_finitePairWeilRep [DecidableEq (InfinitePlace E)]
    {c : (integralAdeles (𝓞 E) E)ˣ} (hc : star c * c = -1)
    (p : finiteAdelicUnitaryGroup E n) (q : finiteAdelicUnitaryGroup E n')
    (r : finiteAdelicUnitaryGroup E n'')
    (t : W.finitePart (pairSigns s' s) ⊗[ℂ] W.finitePart (pairSigns s'' s')) :
    (W.arrowFinitePartEquiv hc s s' s''
        (TensorProduct.map (W.finitePairWeilRep s s' a₁ a₂ h₄ h₇ (p, q))
          (W.finitePairWeilRep s' s'' b₁ b₂ h₄ h₇ (q, r)) t) :
        W.spaceOfData (pairSigns (Sum.elim (-s) s'') s')) =
      W.tripleWeilRep s s' s'' a₁ a₂ b₁ b₂ h₄ h₇
        (ofFinite E s p, ofFinite E s' q, ofFinite E s'' r)
        (W.arrowFinitePartEquiv hc s s' s'' t) := by
  induction t with
  | tmul u u' =>
    simp only [TensorProduct.map_tmul, coe_arrowFinitePartEquiv_tmul, coe_finitePairWeilRep_apply,
      arrowProduct_pairWeilRep]
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

end TripleWeil

end TauCeti.WeilData
