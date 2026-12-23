/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.WeilRep
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.MatrixCoeff
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom.IntegralOn
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicShear
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.WeilRep

/-!
# The dual datum of a vacuum

Let `E` be a CM field with Weil data `W`, containing a primitive fourth and a primitive seventh
root of unity, let `s`, `s′` be sign vectors on finite index types `n`, `n′` with
`2 |n| ≤ |n′|`, let `A` be a finite set of finite places, and let `f ∈ 𝒮(Hom(S, T))` be a vacuum
above `A`, that is `P^A f = f`. This file constructs a second datum `f′` whose matrix coefficient
`c_b(f, f′; g) = ⟨f′, ω_{1,b}(g, 1) f⟩` is `c_b(f, f; g)` at the points `g` whose finite part is
integral at `A`, and `0` at all other points (`TauCeti.WeilData.exists_dualDatum`).

The datum is `f′ = ϱ_f(e) ω(κ) f` up to a scalar. Here `κ = 1 + z x x*` is an isotropic shear of
`G_f(n′)` along an integral isotropic frame `x`, with `conj z = -z` large at the places of
`A ∪ conj A` and zero elsewhere, and `e` is the vector of the rows of `x` that form the identity
matrix, cut to `A ∪ conj A`. At the points `g` integral at `A`, `ϱ_f(e)` fixes the vacuum
`ω(g, 1) f` above `A`
(`TauCeti.WeilData.weilMatrixCoeff_finHeisenbergOp_projectPlaces_of_mem_integralOn`). At the
other points, the Heisenberg operators fixing both `ω(κ) f` and `ω(g, 1) f` act on `f′` by
characters (`TauCeti.WeilData.selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero`), which
cannot all be trivial (`TauCeti.WeilData.finitePart_mem_integralOn_of_innerSL_ne_zero`).

## Main results

* `TauCeti.WeilData.weilMatrixCoeff_finHeisenbergOp_projectPlaces_of_mem_integralOn`: if
  `P^A f₀ = f`, `y` is integral and `g_f ∈ K_A`, then `c_b(f, ϱ_f(e_{A ∪ conj A} y) f₀; g)` is
  `c_b(f, f; g)`.
* `TauCeti.WeilData.selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero`: for a vacuum `f`
  above `A` with `⟨ϱ_f(e) ω(γ) f, ω(γ′) f⟩ ≠ 0`, `ψ₀(e* y′) = 1` for the cut `y′` to `A ∪ conj A`
  of every `y` with `γ_f⁻¹ y` and `γ′_f⁻¹ y` integral.
* `TauCeti.WeilData.finitePart_mem_integralOn_of_innerSL_ne_zero`: if `κ ∈ G_f(n′)` carries the
  columns `u l` of the identity to `e_{u l} + z x_l` with `|z| > 1` on `A ∪ conj A`, then
  `⟨ϱ_f(e) ω(κ) f, ω(g, 1) f⟩ ≠ 0` forces `g_f ∈ K_A`.
* `TauCeti.WeilData.exists_dualDatum`: the dual datum.

## Attribution

Adapted from `New.SiegelWeil.exists_dualDatum` in `src/Lib/SiegelWeil/RallisInner/DualDatum.lean`
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`, which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
open NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexConjugate Kronecker

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- **Heisenberg characters at a nonzero coefficient of moved vacua.** Let `P^A f = f` and
`⟨ϱ_f(e) ω(γ) f, ω(γ′) f⟩ ≠ 0`. If `γ_f⁻¹ y` and `γ′_f⁻¹ y` are integral, then `ψ₀(e* y′) = 1`
for `y′` the vector `y` cut to `A ∪ conj A`. -/
theorem selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {s : ι → ℤˣ} {A : Set (HeightOneSpectrum (𝓞 E))} {f : W.spaceOfData s}
    (hf : W.projOn s A f = f) {γ γ' : adelicUnitaryGroup E s} {e : ι → 𝔸ᶠ[E]}
    (h_ne : ReproducingModel.innerSL (W.finHeisenbergOp s e (W.dataWeilRep s h₄ h₇ γ f))
      (W.dataWeilRep s h₄ h₇ γ' f) ≠ 0)
    {y : ι → 𝔸ᶠ[E]} (hy : (adelicUnitaryGroup.finitePart E s γ)⁻¹ • y ∈ piIntegralAdeles (𝓞 E) E ι)
    (hy' : (adelicUnitaryGroup.finitePart E s γ')⁻¹ • y ∈ piIntegralAdeles (𝓞 E) E ι) :
    W.selfDualAddChar (star e ⬝ᵥ projectPlaces (A ∪ conjPlace ⁻¹' A) y) = 1 := by
  have h := W.finHeisenbergOp_projectPlaces_smul_dataWeilRep h₄ h₇ hf γ hy
  have h' := W.finHeisenbergOp_projectPlaces_smul_dataWeilRep h₄ h₇ hf γ' hy'
  rw [smul_inv_smul] at h h'
  exact W.selfDualAddChar_eq_one_of_innerSL_ne_zero h h' h_ne

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (s : n → ℤˣ) (s' : n' → ℤˣ) (b : normOneAutomorphicCharacters E)

/-- **Coefficients at integral points.** If `P^A f₀ = f`, `y` is an integral vector and the finite
part of `g` is integral at `A`, then `c_b(f, ϱ_f(y′) f₀; g) = c_b(f, f; g)`, for `y′` the vector
`y` cut to `A ∪ conj A`. -/
theorem weilMatrixCoeff_finHeisenbergOp_projectPlaces_of_mem_integralOn
    {A : Set (HeightOneSpectrum (𝓞 E))} {f f₀ : W.spaceOfData (pairSigns s' s)}
    (hf₀ : W.projOn (pairSigns s' s) A f₀ = f) {y : n' × n → 𝔸ᶠ[E]}
    (hy : y ∈ piIntegralAdeles (𝓞 E) E (n' × n)) {g : adelicUnitaryGroup E s}
    (hg : adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n A) :
    W.weilMatrixCoeff s s' b h₄ h₇ f
        (W.finHeisenbergOp (pairSigns s' s) (projectPlaces (A ∪ conjPlace ⁻¹' A) y) f₀) g =
      W.weilMatrixCoeff s s' b h₄ h₇ f f g := by
  have hf : W.projOn (pairSigns s' s) A f = f := by rw [← hf₀, projOn_projOn_apply]
  -- `ω(g, 1) f` is a vacuum above `A`, fixed by `ϱ_f(y′)`
  set w₀ := W.pairWeilRep s s' 1 b h₄ h₇ (g, 1) f
  have h_vac : W.projOn (pairSigns s' s) A w₀ = w₀ := by
    rw [← W.pairWeilRep_projOn 1 b h₄ h₇ hg (by rw [map_one]; exact one_mem _) f, hf]
  have h_y :
      W.finHeisenbergOp (pairSigns s' s) (projectPlaces (A ∪ conjPlace ⁻¹' A) y) w₀ = w₀ := by
    rw [← h_vac, W.finHeisenbergOp_projOn hy]
  rw [weilMatrixCoeff_def, weilMatrixCoeff_def]
  calc ReproducingModel.innerSL
        (W.finHeisenbergOp (pairSigns s' s) (projectPlaces (A ∪ conjPlace ⁻¹' A) y) f₀) w₀
      = ReproducingModel.innerSL
          (W.finHeisenbergOp (pairSigns s' s) (projectPlaces (A ∪ conjPlace ⁻¹' A) y) f₀)
          (W.finHeisenbergOp (pairSigns s' s) (projectPlaces (A ∪ conjPlace ⁻¹' A) y) w₀) := by
        rw [h_y]
    _ = ReproducingModel.innerSL f₀ (W.projOn (pairSigns s' s) A w₀) := by
        rw [W.innerSL_finHeisenbergOp, h_vac]
    _ = ReproducingModel.innerSL f w₀ := by rw [← W.innerSL_projOn, hf₀]

variable {s s'}

/-- The frame vector against a moved single entry. Let the rows `u k` of `x` form the identity
matrix and let `κ` carry column `u l` of the identity matrix to `e_{u l} + z x_l`. For `D` with the
single entry `c` at `(u l, i)`, `e* y = e_{A ∪ conj A} (1 + z) H i l c`, where `e` is the vector
with entries `1` at the indices `(u k, k)` and `y` is `(κ ⊗ Hᵀ) D`, both cut to `A ∪ conj A`. -/
private theorem star_projectPlaces_dotProduct_kronecker_mulVec_single
    {A : Set (HeightOneSpectrum (𝓞 E))} {x : Matrix n' n 𝔸ᶠ[E]} {u : n ↪ n'}
    (hu : ∀ i, x (u i) = Pi.single i 1) {z : 𝔸ᶠ[E]} {κ : Matrix n' n' 𝔸ᶠ[E]}
    (hκ : ∀ r l, κ r (u l) = (if r = u l then 1 else 0) + z * x r l) (H : Matrix n n 𝔸ᶠ[E])
    (i l : n) (c : 𝔸ᶠ[E]) :
    star (projectPlaces (A ∪ conjPlace ⁻¹' A)
        fun p : n' × n ↦ if p.1 = u p.2 then (1 : 𝔸ᶠ[E]) else 0) ⬝ᵥ
      projectPlaces (A ∪ conjPlace ⁻¹' A) ((κ ⊗ₖ Hᵀ) *ᵥ Pi.single (u l, i) c) =
        indicatorOne (A ∪ conjPlace ⁻¹' A) * ((1 + z) * H i l * c) := by
  set T := A ∪ conjPlace ⁻¹' A
  have hκu (k l : n) : κ (u k) (u l) = if k = l then 1 + z else 0 := by
    rw [hκ, hu k]
    by_cases hkl : k = l
    · subst hkl
      simp
    · simp [hkl, Ne.symm hkl, u.injective.eq_iff]
  have hY (r : n') (k : n) : projectPlaces T ((κ ⊗ₖ Hᵀ) *ᵥ Pi.single (u l, i) c) (r, k) =
      indicatorOne T * (κ r (u l) * H i k * c) := by
    rw [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul]
    simp [mulVec_single, mul_assoc]
  have he (k : n) : (projectPlaces T fun p : n' × n ↦ if p.1 = u p.2 then (1 : 𝔸ᶠ[E]) else 0)
      (u k, k) = indicatorOne T := by
    simp [projectPlaces_eq_smul]
  calc _ = ∑ k : n, indicatorOne T * (κ (u k) (u l) * H i k * c) := by
        rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single (u k)]
        · rw [Pi.star_apply, hY, he, star_indicatorOne_union_preimage_conjPlace, ← mul_assoc,
            indicatorOne_mul_indicatorOne, Set.inter_self]
        · intro r _ hr
          simp [projectPlaces_eq_smul, hr]
        · simp
    _ = _ := by
        simp only [hκu, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]

/-- The integrality step of `TauCeti.WeilData.finitePart_mem_integralOn_of_innerSL_ne_zero`:
under its hypotheses, let `h` be the matrix of `g_f⁻¹`. For `σ` supported on `A ∪ conj A` with
`σ`, `z σ` and every `h i k σ` integral, also `z h i l σ` is integral. -/
private theorem mul_mem_integralAdeles_of_innerSL_ne_zero {A : Set (HeightOneSpectrum (𝓞 E))}
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) A f = f)
    {x : Matrix n' n 𝔸ᶠ[E]} (hx : ∀ i j, x i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {u : n ↪ n'} (hu : ∀ i, x (u i) = Pi.single i 1) {z : 𝔸ᶠ[E]}
    {κ : finiteAdelicUnitaryGroup E n'}
    (hκ : ∀ r l, ((κ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) r (u l) =
      (if r = u l then 1 else 0) + z * x r l)
    {g : adelicUnitaryGroup E s}
    (h_ne : ReproducingModel.innerSL
      (W.finHeisenbergOp (pairSigns s' s)
        (projectPlaces (A ∪ conjPlace ⁻¹' A) fun p ↦ if p.1 = u p.2 then 1 else 0)
        (W.dataWeilRep (pairSigns s' s) h₄ h₇
          (adelicUnitaryGroup.onHom E s s' (1, adelicUnitaryGroup.ofFinite E s' κ)) f))
      (W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (g, 1)) f) ≠ 0)
    (i l : n) {σ : 𝔸ᶠ[E]} (hσ : σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hσ_supp : indicatorOne (A ∪ conjPlace ⁻¹' A) * σ = σ)
    (hzσ : z * σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    (hhσ : ∀ k, ((((adelicUnitaryGroup.finitePart E s g)⁻¹ : finiteAdelicUnitaryGroup E n) :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i k * σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) :
    z * ((((adelicUnitaryGroup.finitePart E s g)⁻¹ : finiteAdelicUnitaryGroup E n) :
      GL n 𝔸ᶠ[E]) : Matrix n n 𝔸ᶠ[E]) i l * σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
  set κm : Matrix n' n' 𝔸ᶠ[E] := ((κ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E])
  set h : Matrix n n 𝔸ᶠ[E] :=
    ((((adelicUnitaryGroup.finitePart E s g)⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E])
  have h01 (P : Prop) [Decidable P] :
      (if P then (1 : 𝔸ᶠ[E]) else 0) ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    split_ifs <;> simp
  have hsingle (Q : finiteAdelicUnitaryGroup E (n' × n)) (q : n' × n) (c : 𝔸ᶠ[E]) (p : n' × n) :
      (Q • Pi.single q c : n' × n → 𝔸ᶠ[E]) p =
        ((Q : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) p q * c := by
    simp [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_single]
  -- the finite parts `K`, `G` of `(1, κ)`, `(g, 1)` on `Hom(S, T)`, as Kronecker products
  set K := adelicUnitaryGroup.finitePart E (pairSigns s' s)
    (adelicUnitaryGroup.onHom E s s' (1, adelicUnitaryGroup.ofFinite E s' κ))
  set G := adelicUnitaryGroup.finitePart E (pairSigns s' s) (adelicUnitaryGroup.onHom E s s' (g, 1))
  have hK : ((K : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) = κm ⊗ₖ 1 := by
    simp [K, κm, adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.coe_onHom_snd]
  have hG : ((G : GL (n' × n) 𝔸ᶠ[E]) : Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) = 1 ⊗ₖ hᵀ := by
    simp [G, h, adelicUnitaryGroup.coe_finitePart, adelicUnitaryGroup.coe_onHom_snd]
  have hKG : (((K * G : finiteAdelicUnitaryGroup E (n' × n)) : GL (n' × n) 𝔸ᶠ[E]) :
      Matrix (n' × n) (n' × n) 𝔸ᶠ[E]) = κm ⊗ₖ hᵀ := by
    rw [Subgroup.coe_mul, Units.val_mul, hK, hG, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hcomm : Commute K G := by
    simp only [K, G, Commute, SemiconjBy, ← map_mul, Prod.mk_mul_mk, one_mul, mul_one]
  -- `ϱ_f(κ D h)`, `D = d σ` at `(u l, i)`, fixes both moved vacua: so `ψ₀(z h i l σ d) = 1`
  refine (W.forall_selfDualAddChar_mul_eq_one_iff _).1 fun d hd ↦ ?_
  set D : n' × n → 𝔸ᶠ[E] := Pi.single (u l, i) (d * σ)
  have hKD : K • D ∈ piIntegralAdeles (𝓞 E) E (n' × n) := mem_piIntegralAdeles.2 fun p ↦ by
    rw [hsingle, hK, kronecker_apply, hκ, Matrix.one_apply,
      show ((if p.1 = u l then (1 : 𝔸ᶠ[E]) else 0) + z * x p.1 l) *
          (if p.2 = i then 1 else 0) * (d * σ) =
        (if p.1 = u l then 1 else 0) * (if p.2 = i then 1 else 0) * d * σ +
          x p.1 l * (if p.2 = i then 1 else 0) * d * (z * σ) by ring]
    exact add_mem (mul_mem (mul_mem (mul_mem (h01 _) (h01 _)) hd) hσ)
      (mul_mem (mul_mem (mul_mem (hx _ _) (h01 _)) hd) hzσ)
  have hGD : G • D ∈ piIntegralAdeles (𝓞 E) E (n' × n) := mem_piIntegralAdeles.2 fun p ↦ by
    rw [hsingle, hG, kronecker_apply, transpose_apply, Matrix.one_apply,
      show (if p.1 = u l then (1 : 𝔸ᶠ[E]) else 0) * h i p.2 * (d * σ) =
        (if p.1 = u l then 1 else 0) * d * (h i p.2 * σ) by ring]
    exact mul_mem (mul_mem (h01 _) hd) (hhσ _)
  have h_one := W.selfDualAddChar_eq_one_of_innerSL_dataWeilRep_ne_zero h₄ h₇ hf h_ne
    (y := (K * G) • D) (by rwa [mul_smul, inv_smul_smul])
    (by rwa [hcomm.eq, mul_smul, inv_smul_smul])
  rwa [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, hKG,
    star_projectPlaces_dotProduct_kronecker_mulVec_single hu hκ,
    show indicatorOne (A ∪ conjPlace ⁻¹' A) * ((1 + z) * h i l * (d * σ)) =
      d * (h i l * σ) + z * h i l * σ * d by linear_combination ((1 + z) * h i l * d) * hσ_supp,
    AddChar.map_add_eq_mul, W.selfDualAddChar_eq_one_of_mem (mul_mem hd (hhσ l)),
    one_mul] at h_one

/-- **Coefficients at nonintegral points.** Let `P^A f = f`, let `x` be an integral `n′ × n`
matrix whose rows `u k` form the identity matrix, let `z` have valuation `> 1` at every place of
`A ∪ conj A`, and let `κ ∈ G_f(n′)` carry column `u l` of the identity matrix to
`e_{u l} + z x_l`. Let `e` be the vector with entries `1` at the indices `(u k, k)` and `0`
elsewhere, cut to `A ∪ conj A`. If `⟨ϱ_f(e) ω(1, κ) f, ω(g, 1) f⟩ ≠ 0`, then the finite part of
`g` is integral at `A`. -/
theorem finitePart_mem_integralOn_of_innerSL_ne_zero {A : Set (HeightOneSpectrum (𝓞 E))}
    {f : W.spaceOfData (pairSigns s' s)} (hf : W.projOn (pairSigns s' s) A f = f)
    {x : Matrix n' n 𝔸ᶠ[E]} (hx : ∀ i j, x i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E)
    {u : n ↪ n'} (hu : ∀ i, x (u i) = Pi.single i 1) {z : 𝔸ᶠ[E]}
    (hz : ∀ w ∈ A ∪ conjPlace ⁻¹' A, 1 < Valued.v (z w)) {κ : finiteAdelicUnitaryGroup E n'}
    (hκ : ∀ r l, ((κ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) r (u l) =
      (if r = u l then 1 else 0) + z * x r l)
    {g : adelicUnitaryGroup E s}
    (h_ne : ReproducingModel.innerSL
      (W.finHeisenbergOp (pairSigns s' s)
        (projectPlaces (A ∪ conjPlace ⁻¹' A) fun p ↦ if p.1 = u p.2 then 1 else 0)
        (W.dataWeilRep (pairSigns s' s) h₄ h₇
          (adelicUnitaryGroup.onHom E s s' (1, adelicUnitaryGroup.ofFinite E s' κ)) f))
      (W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' (g, 1)) f) ≠ 0) :
    adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n A := by
  set h : Matrix n n 𝔸ᶠ[E] :=
    ((((adelicUnitaryGroup.finitePart E s g)⁻¹ : finiteAdelicUnitaryGroup E n) : GL n 𝔸ᶠ[E]) :
      Matrix n n 𝔸ᶠ[E])
  -- the entries of `g⁻¹` are integral at `A ∪ conj A`; suppose `h i k` is not, at `w`
  refine inv_mem_iff.1
    (finiteAdelicUnitaryGroup.mem_integralOn_iff_forall_entry_mem_adicCompletionIntegers.2
      fun w hw i k ↦ ?_)
  rw [mem_adicCompletionIntegers]
  by_contra h_big
  rw [not_le] at h_big
  have : Nonempty n := ⟨i⟩
  -- a largest entry `h i l` of row `i` at `w`, and `μ` with `|μ| = max |z_w| |h i l|`
  obtain ⟨l, hl⟩ := Finite.exists_max fun l ↦ Valued.v (h i l w)
  have h_il : 1 < Valued.v (h i l w) := h_big.trans_le (hl k)
  have hz_w : 1 < Valued.v (z w) := hz w hw
  set μ : w.adicCompletion E := if Valued.v (z w) ≤ Valued.v (h i l w) then h i l w else z w
  have hμ : Valued.v μ = max (Valued.v (z w)) (Valued.v (h i l w)) := by
    by_cases h_le : Valued.v (z w) ≤ Valued.v (h i l w)
    · simp [μ, h_le]
    · simp [μ, h_le, max_eq_left (le_of_not_ge h_le)]
  have hμ_one : 1 < Valued.v μ := by
    rw [hμ]
    exact hz_w.trans_le (le_max_left _ _)
  have hμ_ne : μ ≠ 0 := (Valuation.ne_zero_iff _).1 (zero_lt_one.trans hμ_one).ne'
  -- `σ = μ⁻¹` at `w`: then `σ`, `z σ` and the `h i k σ` are integral, hence so is `z h i l σ`,
  -- which bounds `|z_w| |h i l|` by `|μ|`, against the choice of `μ`
  set σ : 𝔸ᶠ[E] := FiniteAdeleRing.single E w μ⁻¹
  have hσ (y : 𝔸ᶠ[E]) : y * σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E ↔
      Valued.v (y w) ≤ Valued.v μ := mul_single_inv_mem_integralAdeles_iff hμ_ne y
  have hσ_int : σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E :=
    FiniteAdeleRing.single_mem_integralAdeles w
      (by rw [mem_adicCompletionIntegers, map_inv₀]; exact inv_le_one_of_one_le₀ hμ_one.le)
  have hσ_supp : indicatorOne (A ∪ conjPlace ⁻¹' A) * σ = σ := by
    rw [← FiniteAdeleRing.mul_single, indicatorOne_apply_of_mem hw, one_mul]
  have hzσ : z * σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    rw [hσ, hμ]
    exact le_max_left _ _
  have hhσ (k' : n) : h i k' * σ ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
    rw [hσ, hμ]
    exact (hl k').trans (le_max_right _ _)
  have h_le := (hσ _).1 (W.mul_mem_integralAdeles_of_innerSL_ne_zero h₄ h₇ hf hx hu hκ h_ne i l
    hσ_int hσ_supp hzσ hhσ)
  rw [FiniteAdeleRing.mul_apply, map_mul, hμ] at h_le
  exact (max_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hz_w) h_il)
    (lt_mul_of_one_lt_left (zero_lt_one.trans h_il) hz_w)).not_ge h_le

variable (s s')

open scoped Classical in
/-- **The dual datum.** Let `2 |n| ≤ |n′|`, let `A` be a finite set of finite places, and let `f`
be a vacuum above `A` (`P^A f = f`). There is a datum `f′` whose matrix coefficient
`c_b(f, f′; g) = ⟨f′, ω_{1,b}(g, 1) f⟩` equals `c_b(f, f; g)` at the points `g` whose finite part
is integral at `A` and vanishes at the others. -/
theorem exists_dualDatum (h_rank : 2 * Fintype.card n ≤ Fintype.card n')
    {A : Set (HeightOneSpectrum (𝓞 E))} (hA : A.Finite) {f : W.spaceOfData (pairSigns s' s)}
    (hf : W.projOn (pairSigns s' s) A f = f) :
    ∃ f' : W.spaceOfData (pairSigns s' s), ∀ g : adelicUnitaryGroup E s,
      W.weilMatrixCoeff s s' b h₄ h₇ f f' g =
        if adelicUnitaryGroup.finitePart E s g ∈ finiteAdelicUnitaryGroup.integralOn E n A then
          W.weilMatrixCoeff s s' b h₄ h₇ f f g else 0 := by
  -- the isotropic shear `κ = 1 + z x x*` of `G_f(n′)`, supported on `A ∪ conj A`
  obtain ⟨x, hx_int, hx_iso, u, hu⟩ := exists_integral_isotropic_frame h₄ h₇ h_rank
  obtain ⟨z, hz_star, hz_supp, hz_big⟩ := exists_star_eq_neg_and_one_lt_valued (E := E) hA
  set κ : finiteAdelicUnitaryGroup E n' := isotropicShear hz_star hx_iso
  have hκ (r : n') (l : n) : ((κ : GL n' 𝔸ᶠ[E]) : Matrix n' n' 𝔸ᶠ[E]) r (u l) =
      (if r = u l then 1 else 0) + z * x r l := by
    simp [κ, Matrix.mul_apply, Matrix.one_apply, hu, Pi.single_apply, apply_ite star]
  set K := adelicUnitaryGroup.finitePart E (pairSigns s' s)
    (adelicUnitaryGroup.onHom E s s' (1, adelicUnitaryGroup.ofFinite E s' κ))
  have hK_supp : K ∈ finiteAdelicUnitaryGroup.supportedOn E (n' × n) (A ∪ conjPlace ⁻¹' A) :=
    adelicUnitaryGroup.finitePart_onHom_mem_supportedOn (by rw [map_one]; exact one_mem _)
      (by rw [adelicUnitaryGroup.finitePart_ofFinite]
          exact finiteAdelicUnitaryGroup.isotropicShear_mem_supportedOn hz_star hz_supp hx_iso)
  -- `f₀ = c⁻¹ ω(1, κ) f`, normalized so that `P^A f₀ = f`
  set c : ℂ := (conj (W.finMultiplier (K : GL (n' × n) 𝔸ᶠ[E])))⁻¹
  have hc : c ≠ 0 := inv_ne_zero ((map_ne_zero _).2 (W.finMultiplier_ne_zero _))
  set f₀ := c⁻¹ • W.dataWeilRep (pairSigns s' s) h₄ h₇
    (adelicUnitaryGroup.onHom E s s' (1, adelicUnitaryGroup.ofFinite E s' κ)) f
  have h_proj : W.projOn (pairSigns s' s) A f₀ = f := by
    rw [map_smul, ← map_one (adelicUnitaryGroup.ofFinite E s),
      ← adelicUnitaryGroup.ofFinite_finitePart_onHom_ofFinite, map_one,
      W.projOn_dataWeilRep_ofFinite h₄ h₇ hK_supp hf, smul_smul, inv_mul_cancel₀ hc, one_smul]
  set e := projectPlaces (A ∪ conjPlace ⁻¹' A)
    fun p : n' × n ↦ if p.1 = u p.2 then (1 : 𝔸ᶠ[E]) else 0
  have he : (fun p : n' × n ↦ if p.1 = u p.2 then (1 : 𝔸ᶠ[E]) else 0) ∈
      piIntegralAdeles (𝓞 E) E (n' × n) :=
    mem_piIntegralAdeles.2 fun p ↦ by
      split_ifs
      exacts [one_mem (FiniteAdeleRing.integralAdeles (𝓞 E) E),
        zero_mem (FiniteAdeleRing.integralAdeles (𝓞 E) E)]
  refine ⟨W.finHeisenbergOp (pairSigns s' s) e f₀, fun g ↦ ?_⟩
  split_ifs with hg
  · exact W.weilMatrixCoeff_finHeisenbergOp_projectPlaces_of_mem_integralOn h₄ h₇ s s' b h_proj
      he hg
  · -- otherwise the coefficient vanishes
    by_contra h_ne
    refine hg (W.finitePart_mem_integralOn_of_innerSL_ne_zero h₄ h₇ hf hx_int hu hz_big hκ
      fun h_zero ↦ h_ne ?_)
    rw [weilMatrixCoeff_def, pairWeilRep_apply, map_smul, map_smul, map_smulₛₗ, smul_apply,
      smul_eq_mul, h_zero, smul_zero, mul_zero]

end TauCeti.WeilData
