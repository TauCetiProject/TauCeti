/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic

/-!
# The mixed law on named data at adapted points

Let `D` be an isotropic splitting of a framed hermitian space `V` over `V₀` along `p`, `g` a point
of the adelic unitary group adapted to `t ∈ GL_p(𝔸)`, and `F_f(a, w, b)` the finite frame vectors
of `D` seen from `g` and scaled by `t` (`TauCeti.IsotropicSplitting.finFrameVector`). Let `S` be a
set of finite places disjoint from its conjugate, `e_S` its indicator, `B_S` the box of the vectors
integral at every place of `S`, and `ρ(y)` the Schrödinger operators above `S`. For a function
`Ψ` on `𝔸_fⁿ` and `x ∈ 𝔸_f^p` put

`Ψ_x(y) = ∫ ψ₀(e_S x* b) Ψ(F_f(x, y, b)) db`,

the integral running over the `b ∈ 𝔸_f^p` integral outside `S`, for the Haar measure giving
`Ô^p` mass one (`TauCeti.IsotropicSplitting.sliceDatum`). If `Ψ` is Schwartz–Bruhat above `S`,
so is `Ψ_x`, and a family `T` with the mixed law of `D`, for instance the slices, takes the datum
named by `Ψ` to the datum named by `Ψ_x`:

`T_{(t⁻¹)* finVec x}(ω(g)(Ψ·f)) = Ψ_x · T_{(t⁻¹)* finVec(x − e_{S ∪ conj S} x)}(ω(g) P^S f)`.

## Main definitions

* `TauCeti.IsotropicSplitting.sliceDatum`: the function `Ψ_x` on `𝔸_f^{n₀}`.

## Main results

* `TauCeti.WeilData.setIntegral_selfDualAddChar_mul_ite_add_mem_integralBox`: the partial
  Fourier transform `∫ ψ₀(e_S z* b) 1_{B_S}(b + c) db = ψ₀(−e_S z* c) 1_{B_{conj S}}(z)` of a
  translated box.
* `TauCeti.WeilData.finiteDatum_projectPlaces_eq_mul`: the phase `β_f(x + (x + e_U a), e_U c)`
  as a product of two characters, for `U = S ∪ conj S`.
* `TauCeti.IsotropicSplitting.IsAdapted.schrodingerAct_indicator_finFrameVector_apply`: the
  value of a Schrödinger translate `ρ(F_f(a, w, c)) 1_{B_S}` at a finite frame vector.
* `TauCeti.IsotropicSplitting.IsAdapted.sliceDatum_schrodingerAct_indicator`: `Ψ_x` for a
  Schrödinger translate of the box.
* `TauCeti.IsotropicSplitting.IsAdapted.integrableOn_sliceDatum`,
  `TauCeti.IsotropicSplitting.sliceDatum_add`, `TauCeti.IsotropicSplitting.sliceDatum_smul`: the
  integral defining `Ψ_x` converges, and `Ψ ↦ Ψ_x` is linear on Schwartz–Bruhat functions.
* `TauCeti.IsotropicSplitting.IsAdapted.isSchwartzBruhatAbove_sliceDatum`: `Ψ_x` is
  Schwartz–Bruhat above `S` when `Ψ` is.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_dataHeisenbergRep_projOn`: the mixed
  law on a Heisenberg translate of `P^S f`.
* `TauCeti.IsotropicSplitting.IsAdapted.apply_dataWeilRep_schrodingerOp`: the mixed law on the
  datum named by `Ψ`.

## References

Ported from `New.Space.Splitting.sliceDatum`, `New.fourier_boxIndicator`, and
`New.Space.Splitting.IsAdapted.omega_schrodingerOp_of_isMixedLaw` with its private steps
`IsAdapted.sliceDatum_schrodingerAct_boxIndicator` and `sliceDatum_sum_smul`, in
`src/Lib/Weil/MixedModel/ZeroTerm.lean` and `src/Lib/Weil/MixedModel/NamedData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source names data by arbitrary functions;
here `Ψ_x` is shown to be Schwartz–Bruhat above `S`, as naming requires.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields
open scoped NumberField NumberField.AdeleRing

namespace TauCeti

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {p : Type*} [Fintype p]
  {Φ : CMType E} (W : WeilData Φ) (S : Set (HeightOneSpectrum (𝓞 E)))

open scoped Classical in
/-- **The partial Fourier transform of a translated box.** For `z, c ∈ 𝔸_f^p`,
`∫ ψ₀(e_S z* b) 1_{B_S}(b + c) db = ψ₀(−e_S z* c) 1_{B_{conj S}}(z)`, the integral running over
the `b` integral at every place outside `S`, for the Haar measure giving `Ô^p` mass one. -/
theorem setIntegral_selfDualAddChar_mul_ite_add_mem_integralBox (z c : p → 𝔸ᶠ[E]) :
    ∫ b in (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E])),
        (W.selfDualAddChar (indicatorOne S * (star z ⬝ᵥ b)) : ℂ) *
          (if b + c ∈ integralBox (K := E) S then 1 else 0) ∂finiteVectorMeasure (𝓞 E) E p =
      W.selfDualAddChar (-(indicatorOne S * (star z ⬝ᵥ c))) *
        (if z ∈ integralBox (K := E) (conjPlace ⁻¹' S) then 1 else 0) := by
  set e : 𝔸ᶠ[E] := indicatorOne S
  have he : e * e = e := isIdempotentElem_indicatorOne S
  -- Translating `b` by `-e_S c` moves the box to `B_S` and splits off the phase `ψ₀(-e_S z* c)`.
  have h_shift : -projectPlaces S c ∈ integralBox (K := E) (ι := p) Sᶜ :=
    neg_mem (projectPlaces_mem_integralBox_compl S c)
  have h_off : c - projectPlaces S c ∈ integralBox (K := E) (ι := p) S :=
    mem_integralBox_of_projectPlaces_eq_zero (by
      rw [projectPlaces_sub, projectPlaces_projectPlaces, sub_self])
  rw [← setIntegral_add_left_eq_self_of_mem _ h_shift]
  have h_term (b : p → 𝔸ᶠ[E]) :
      (W.selfDualAddChar (e * (star z ⬝ᵥ (-projectPlaces S c + b))) : ℂ) *
          (if -projectPlaces S c + b + c ∈ integralBox (K := E) S then 1 else 0) =
        W.selfDualAddChar (-(e * (star z ⬝ᵥ c))) *
          (integralBox (K := E) (ι := p) S : Set (p → 𝔸ᶠ[E])).indicator
            (fun b ↦ (W.selfDualAddChar (e * (star z ⬝ᵥ b)) : ℂ)) b := by
    have h_mem : -projectPlaces S c + b + c ∈ integralBox (K := E) S ↔
        b ∈ integralBox (K := E) S := by
      rw [neg_add_eq_sub, sub_add_eq_add_sub, add_sub_assoc, add_mem_cancel_right h_off]
    have h_phase : e * (star z ⬝ᵥ (-projectPlaces S c + b)) =
        -(e * (star z ⬝ᵥ c)) + e * (star z ⬝ᵥ b) := by
      rw [dotProduct_add, dotProduct_neg, projectPlaces_eq_smul, dotProduct_smul, smul_eq_mul]
      linear_combination (-(star z ⬝ᵥ c)) * he
    rw [h_phase, AddChar.map_add_eq_mul, Circle.coe_mul, Set.indicator_apply]
    simp only [h_mem, SetLike.mem_coe]
    split_ifs <;> ring
  simp_rw [h_term]
  rw [integral_const_mul, setIntegral_indicator (integralBox S).isOpen.measurableSet,
    Set.inter_comm, coe_integralBox_inter_coe_integralBox_compl]
  -- On `Ô^p` the phase is `ψ₀(z'* e_{S ∪ conj S} b)` with `z'` the part of `z` above `conj S`.
  have h_conj : conjPlace ⁻¹' (conjPlace ⁻¹' S) = S := by
    ext v
    simp [conjPlace_conjPlace]
  have h_char (b : p → 𝔸ᶠ[E]) : e * (star z ⬝ᵥ b) =
      star (projectPlaces (conjPlace ⁻¹' S) z) ⬝ᵥ projectPlaces (S ∪ conjPlace ⁻¹' S) b := by
    rw [star_dotProduct_projectPlaces, projectPlaces_projectPlaces_of_subset
      Set.subset_union_right, projectPlaces_eq_smul, star_smul, smul_dotProduct, smul_eq_mul,
      star_indicatorOne, h_conj]
  simp_rw [h_char]
  rw [W.setIntegral_selfDualAddChar_star_dotProduct_projectPlaces,
    projectPlaces_mem_integralBox_iff_mem_integralBox_inter,
    Set.inter_eq_left.2 Set.subset_union_right]


/-- **The phase of a translated box.** For `S` disjoint from its conjugate and `U = S ∪ conj S`,
`β_f(x + (x + e_U a), e_U c) = ψ₀(e_S(c* x + ½(a* c + c* a))) ψ₀(−e_S (x + a)* c)`, where
`β_f(u, v) = ψ₀(½ v* u)`. -/
theorem finiteDatum_projectPlaces_eq_mul [DecidableEq p]
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0) (x a c : p → 𝔸ᶠ[E]) :
    (W.finiteDatum p (x + (x + projectPlaces (S ∪ conjPlace ⁻¹' S) a))
        (projectPlaces (S ∪ conjPlace ⁻¹' S) c) : ℂ) =
      W.selfDualAddChar (indicatorOne S * (star c ⬝ᵥ x +
          algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) *
        W.selfDualAddChar (-(indicatorOne S * (star (x + a) ⬝ᵥ c))) := by
  -- The phases differ by `ψ₀(z + conj z) = 1`, with `z = e_S (x* c + ½ a* c)`.
  set e : 𝔸ᶠ[E] := indicatorOne S
  set h : 𝔸ᶠ[E] := algebraMap E 𝔸ᶠ[E] 2⁻¹
  have he : e * e = e := isIdempotentElem_indicatorOne S
  have hē : star e * star e = star e := by rw [← star_mul, he]
  have h2 : 2 * h = 1 := by
    rw [← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h_star : star h = h := by
    rw [← algebraMap_star_comm, star_inv₀, star_ofNat]
  set z := e * (star x ⬝ᵥ c) + h * e * (star a ⬝ᵥ c)
  have hz : star z = star e * (star c ⬝ᵥ x) + h * star e * (star c ⬝ᵥ a) := by
    simp only [z, star_add, star_mul', h_star, star_dotProduct x, star_dotProduct a, star_star]
  rw [finiteDatum_apply, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← mul_one
    (W.selfDualAddChar (_ + _)), ← W.selfDualAddChar_add_star z, ← AddChar.map_add_eq_mul]
  congr 2
  rw [hz, projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc,
    projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hc, star_smul, star_add,
    star_star, smul_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, star_add, add_dotProduct]
  linear_combination ((e + star e) * (star c ⬝ᵥ x) - e * (star a ⬝ᵥ c)) * h2 +
    h * (star c ⬝ᵥ a) * he + h * (star c ⬝ᵥ a) * hē + 2 * h * (star c ⬝ᵥ a) * hc

end WeilData

namespace IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)
  (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
  {Φ : CMType E} (W : WeilData Φ) (S : Set (HeightOneSpectrum (𝓞 E)))

/-- A sum of finite frame vectors is the finite frame vector of the sums of the parts. -/
theorem finFrameVector_add (a a' : p → 𝔸ᶠ[E]) (w w' : n₀ → 𝔸ᶠ[E]) (b b' : p → 𝔸ᶠ[E]) :
    D.finFrameVector g t a w b + D.finFrameVector g t a' w' b' =
      D.finFrameVector g t (a + a') (w + w') (b + b') := by
  simp only [finFrameVector_def, ← mulVec_add, Sum.elim_add_add]

/-- The **slice of a named datum**: for a function `Ψ` on `𝔸_fⁿ` and `x ∈ 𝔸_f^p`, the function
`Ψ_x(y) = ∫ ψ₀(e_S x* b) Ψ(F_f(x, y, b)) db` on `𝔸_f^{n₀}`, the integral running over the
`b ∈ 𝔸_f^p` integral at every place outside `S`, for the Haar measure giving `Ô^p` mass one. Here
`F_f` is the finite frame vector of `D` seen from `g` and scaled by `t`
(`TauCeti.IsotropicSplitting.finFrameVector`). -/
def sliceDatum (Ψ : (n → 𝔸ᶠ[E]) → ℂ) (x : p → 𝔸ᶠ[E]) (y : n₀ → 𝔸ᶠ[E]) : ℂ :=
  ∫ b in (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E])),
    W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) * Ψ (D.finFrameVector g t x y b)
      ∂finiteVectorMeasure (𝓞 E) E p

/-- The defining formula of `TauCeti.IsotropicSplitting.sliceDatum`. -/
theorem sliceDatum_apply (Ψ : (n → 𝔸ᶠ[E]) → ℂ) (x : p → 𝔸ᶠ[E]) (y : n₀ → 𝔸ᶠ[E]) :
    D.sliceDatum g t W S Ψ x y =
      ∫ b in (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E])),
        W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) * Ψ (D.finFrameVector g t x y b)
          ∂finiteVectorMeasure (𝓞 E) E p :=
  (rfl)

open scoped Classical in
variable {D g t} in
/-- **Schrödinger translates of the box at frame vectors.** For `g` adapted to `t`, the translate
`ρ(F_f(a, w, c)) 1_{B_S}` of the box indicator above `S` takes at `F_f(x, v, b)` the value
`ψ₀(e_S(a* b + c* x + ½(a* c + c* a))) 1_{B_S}(x + a) 1_{B_S}(b + c) (ρ(w) 1_{B_S})(v)`. -/
theorem IsAdapted.schrodingerAct_indicator_finFrameVector_apply (hg : D.IsAdapted g t)
    (x a : p → 𝔸ᶠ[E]) (v w : n₀ → 𝔸ᶠ[E]) (b c : p → 𝔸ᶠ[E]) :
    W.schrodingerAct (indicatorOne S) (D.finFrameVector g t a w c)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)
        (D.finFrameVector g t x v b) =
      W.selfDualAddChar (indicatorOne S * (star a ⬝ᵥ b + star c ⬝ᵥ x +
          algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) *
        ((if x + a ∈ integralBox (K := E) S then 1 else 0) *
          (if b + c ∈ integralBox (K := E) S then 1 else 0)) *
        W.schrodingerAct (indicatorOne S) w
          ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) v := by
  have h2 : (2 : 𝔸ᶠ[E]) * algebraMap E 𝔸ᶠ[E] 2⁻¹ = 1 := by
    rw [← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  rw [schrodingerAct_apply, schrodingerAct_apply, add_comm (D.finFrameVector g t x v b),
    finFrameVector_add, dotProduct_add, dotProduct_smul, star_finFrameVector_dotProduct,
    star_finFrameVector_dotProduct, Set.indicator_apply, Set.indicator_apply]
  simp only [SetLike.mem_coe, hg.finFrameVector_mem_integralBox_iff, add_comm a x, add_comm w v,
    add_comm c b]
  -- Split the phase into the part of `ρ(w) 1_{B_S}` and the rest.
  have h_phase : algebraMap E 𝔸ᶠ[E] 2⁻¹ * indicatorOne S *
        (2 • (star a ⬝ᵥ b + star c ⬝ᵥ x + star w ⬝ᵥ v) +
          (star a ⬝ᵥ c + star c ⬝ᵥ a + star w ⬝ᵥ w)) =
      indicatorOne S * (star a ⬝ᵥ b + star c ⬝ᵥ x +
          algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a)) +
        algebraMap E 𝔸ᶠ[E] 2⁻¹ * indicatorOne S * (star w ⬝ᵥ (2 • v + w)) := by
    rw [dotProduct_add, dotProduct_smul, two_nsmul, two_nsmul]
    linear_combination (indicatorOne S * (star a ⬝ᵥ b + star c ⬝ᵥ x)) * h2
  rw [h_phase, AddChar.map_add_eq_mul, Circle.coe_mul]
  split_ifs <;> simp_all

/-- The zero function has `0_x = 0`. -/
@[simp]
theorem sliceDatum_zero (x : p → 𝔸ᶠ[E]) : D.sliceDatum g t W S 0 x = 0 := by
  funext y
  simp [sliceDatum_apply]

/-- `Ψ ↦ Ψ_x` is additive on functions whose integrands are integrable. -/
theorem sliceDatum_add {Ψ Ψ' : (n → 𝔸ᶠ[E]) → ℂ} {x : p → 𝔸ᶠ[E]}
    (hΨ : ∀ y, IntegrableOn (fun b ↦ (W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) : ℂ) *
      Ψ (D.finFrameVector g t x y b)) (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E]))
        (finiteVectorMeasure (𝓞 E) E p))
    (hΨ' : ∀ y, IntegrableOn (fun b ↦ (W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) : ℂ) *
      Ψ' (D.finFrameVector g t x y b)) (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E]))
        (finiteVectorMeasure (𝓞 E) E p)) :
    D.sliceDatum g t W S (Ψ + Ψ') x = D.sliceDatum g t W S Ψ x + D.sliceDatum g t W S Ψ' x := by
  funext y
  simp only [sliceDatum_apply, Pi.add_apply, mul_add]
  exact integral_add (hΨ y) (hΨ' y)

/-- `Ψ ↦ Ψ_x` is homogeneous. -/
theorem sliceDatum_smul (r : ℂ) (Ψ : (n → 𝔸ᶠ[E]) → ℂ) (x : p → 𝔸ᶠ[E]) :
    D.sliceDatum g t W S (r • Ψ) x = r • D.sliceDatum g t W S Ψ x := by
  funext y
  simp only [sliceDatum_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, integral_const_mul]

open scoped Classical in
variable {D g t} in
/-- **The slice of a translated box.** For `g` adapted to `t` and `S` disjoint from its conjugate,
the translate `Ψ = ρ(F_f(a, w, c)) 1_{B_S}` of the box indicator has
`Ψ_x = β_f(x + (x + e_{S ∪ conj S} a), e_{S ∪ conj S} c) 1_{B_{S ∪ conj S}}(x + a) ρ(w) 1_{B_S}`,
where `β_f(u, v) = ψ₀(½ v* u)`. -/
theorem IsAdapted.sliceDatum_schrodingerAct_indicator (hg : D.IsAdapted g t)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    (x a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (c : p → 𝔸ᶠ[E]) :
    D.sliceDatum g t W S (W.schrodingerAct (indicatorOne S) (D.finFrameVector g t a w c)
        ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)) x =
      ((W.finiteDatum p (x + (x + projectPlaces (S ∪ conjPlace ⁻¹' S) a))
          (projectPlaces (S ∪ conjPlace ⁻¹' S) c) : ℂ) *
        (if x + a ∈ integralBox (K := E) (S ∪ conjPlace ⁻¹' S) then 1 else 0)) •
        W.schrodingerAct (indicatorOne S) w
          ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) := by
  funext v
  -- By the value of the translate at frame vectors, the integrand is a constant times
  -- `ψ₀(e_S (x + a)* b) 1_{B_S}(b + c)`.
  have h_int : D.sliceDatum g t W S (W.schrodingerAct (indicatorOne S)
      (D.finFrameVector g t a w c)
      ((integralBox (K := E) (ι := n) S : Set (n → 𝔸ᶠ[E])).indicator fun _ ↦ 1)) x v =
        W.selfDualAddChar (indicatorOne S * (star c ⬝ᵥ x +
            algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) *
          (if x + a ∈ integralBox (K := E) S then 1 else 0) *
          W.schrodingerAct (indicatorOne S) w
            ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) v *
        ∫ b in (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E])),
          (W.selfDualAddChar (indicatorOne S * (star (x + a) ⬝ᵥ b)) : ℂ) *
            (if b + c ∈ integralBox (K := E) S then 1 else 0) ∂finiteVectorMeasure (𝓞 E) E p := by
    rw [sliceDatum_apply, ← integral_const_mul]
    refine setIntegral_congr_fun (integralBox Sᶜ).isOpen.measurableSet fun b _ ↦ ?_
    rw [hg.schrodingerAct_indicator_finFrameVector_apply W S x a v w b c]
    have h_mul : (W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) : ℂ) *
          W.selfDualAddChar (indicatorOne S * (star a ⬝ᵥ b + star c ⬝ᵥ x +
            algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) =
        W.selfDualAddChar (indicatorOne S * (star c ⬝ᵥ x +
            algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) *
          W.selfDualAddChar (indicatorOne S * (star (x + a) ⬝ᵥ b)) := by
      rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul, star_add, add_dotProduct]
      ring_nf
    linear_combination ((if x + a ∈ integralBox (K := E) S then 1 else 0) *
      (if b + c ∈ integralBox (K := E) S then 1 else 0) *
        W.schrodingerAct (indicatorOne S) w
          ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) v) * h_mul
  rw [h_int, W.setIntegral_selfDualAddChar_mul_ite_add_mem_integralBox, Pi.smul_apply,
    smul_eq_mul]
  -- The two integrality conditions combine to integrality above `S ∪ conj S`.
  have h_mem : x + a ∈ integralBox (K := E) (ι := p) (S ∪ conjPlace ⁻¹' S) ↔
      x + a ∈ integralBox (K := E) S ∧ x + a ∈ integralBox (K := E) (conjPlace ⁻¹' S) := by
    rw [← SetLike.mem_coe, ← coe_integralBox_inter_coe_integralBox, Set.mem_inter_iff,
      SetLike.mem_coe, SetLike.mem_coe]
  rw [W.finiteDatum_projectPlaces_eq_mul S hc, h_mem]
  split_ifs <;> simp_all
  ring

variable {D g t} in
/-- **Integrability of the integrand of `Ψ_x`.** For `g` adapted to `t`, `S` disjoint from its
conjugate and `Ψ` Schwartz–Bruhat above `S`, the function `b ↦ ψ₀(e_S x* b) Ψ(F_f(x, y, b))` is
integrable on the vectors integral outside `S`. -/
theorem IsAdapted.integrableOn_sliceDatum (hg : D.IsAdapted g t)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (x : p → 𝔸ᶠ[E]) (y : n₀ → 𝔸ᶠ[E]) :
    IntegrableOn (fun b ↦ (W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) : ℂ) *
      Ψ (D.finFrameVector g t x y b)) (integralBox (K := E) (ι := p) Sᶜ : Set (p → 𝔸ᶠ[E]))
        (finiteVectorMeasure (𝓞 E) E p) := by
  classical
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' =>
    simp only [map_add, Pi.add_apply, mul_add]
    exact (hd (W.isSchwartzBruhatAbove_schrodingerCombination S d)).add
      (hd' (W.isSchwartzBruhatAbove_schrodingerCombination S d'))
  | single z r =>
    obtain ⟨a, w, c, rfl⟩ := D.exists_eq_finFrameVector g t z
    -- The integrand is a constant times `ψ₀(e_S (x + a)* b) 1_{B_S}(b + c)`.
    have h_box : IsSchwartzBruhatAbove S fun b : p → 𝔸ᶠ[E] ↦
        (if b + c ∈ integralBox (K := E) S then 1 else 0 : ℂ) := by
      simpa only [OpenAddSubgroup.coe_toAddSubgroup, Set.indicator_apply, SetLike.mem_coe] using
        (isSchwartzBruhatAbove_integralBox (K := E) (ι := p) S).comp_add c
    have h_cont : Continuous fun b : p → 𝔸ᶠ[E] ↦
        (W.selfDualAddChar (indicatorOne S * (star (x + a) ⬝ᵥ b)) : ℂ) :=
      continuous_subtypeVal.comp (W.continuous_selfDualAddChar.comp (by fun_prop))
    have h_int := (h_box.integrableOn_integralBox_compl_mul_left
      (μ := finiteVectorMeasure (𝓞 E) E p)
      (h_cont.continuousOn.locallyIntegrableOn (integralBox Sᶜ).isOpen.measurableSet)).const_mul
      (r * W.selfDualAddChar (indicatorOne S * (star c ⬝ᵥ x +
            algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) *
        (if x + a ∈ integralBox (K := E) S then 1 else 0) *
          W.schrodingerAct (indicatorOne S) w
            ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) y)
    refine IntegrableOn.congr_fun h_int (fun b _ ↦ ?_) (integralBox Sᶜ).isOpen.measurableSet
    rw [schrodingerCombination_single, OpenAddSubgroup.coe_toAddSubgroup, Pi.smul_apply,
      smul_eq_mul, hg.schrodingerAct_indicator_finFrameVector_apply W S x a y w b c]
    have h_mul : (W.selfDualAddChar (indicatorOne S * (star x ⬝ᵥ b)) : ℂ) *
          W.selfDualAddChar (indicatorOne S * (star a ⬝ᵥ b + star c ⬝ᵥ x +
            algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) =
        W.selfDualAddChar (indicatorOne S * (star c ⬝ᵥ x +
            algebraMap E 𝔸ᶠ[E] 2⁻¹ * (star a ⬝ᵥ c + star c ⬝ᵥ a))) *
          W.selfDualAddChar (indicatorOne S * (star (x + a) ⬝ᵥ b)) := by
      rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul, star_add, add_dotProduct]
      ring_nf
    linear_combination (-r * (if x + a ∈ integralBox (K := E) S then 1 else 0) *
      (if b + c ∈ integralBox (K := E) S then 1 else 0) *
        W.schrodingerAct (indicatorOne S) w
          ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) y) * h_mul

variable {D g t} in
/-- **`Ψ_x` is Schwartz–Bruhat.** For `g` adapted to `t`, `S` disjoint from its conjugate and `Ψ`
Schwartz–Bruhat above `S`, the function `Ψ_x` is Schwartz–Bruhat above `S`. -/
theorem IsAdapted.isSchwartzBruhatAbove_sliceDatum (hg : D.IsAdapted g t)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (x : p → 𝔸ᶠ[E]) :
    IsSchwartzBruhatAbove S (D.sliceDatum g t W S Ψ x) := by
  classical
  rw [← W.mem_range_schrodingerCombination_iff hc]
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, sliceDatum_zero]
    exact zero_mem _
  | add d d' hd hd' =>
    rw [map_add, D.sliceDatum_add g t W S
      (hg.integrableOn_sliceDatum W S hc (W.isSchwartzBruhatAbove_schrodingerCombination S d) x)
      (hg.integrableOn_sliceDatum W S hc (W.isSchwartzBruhatAbove_schrodingerCombination S d') x)]
    exact add_mem (hd (W.isSchwartzBruhatAbove_schrodingerCombination S d))
      (hd' (W.isSchwartzBruhatAbove_schrodingerCombination S d'))
  | single z r =>
    obtain ⟨a, w, c, rfl⟩ := D.exists_eq_finFrameVector g t z
    rw [schrodingerCombination_single, sliceDatum_smul, OpenAddSubgroup.coe_toAddSubgroup,
      hg.sliceDatum_schrodingerAct_indicator W S hc]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ⟨Finsupp.single w 1, ?_⟩)
    rw [schrodingerCombination_single, one_smul, OpenAddSubgroup.coe_toAddSubgroup]

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}

variable {D g t} in
include h₄ h₇ in
open scoped Classical in
/-- **The mixed law on a translate of `P^S`.** Let `g` be adapted to `t`, `T` a family with the
mixed law of `D`, `S` a set of finite places and `U = S ∪ conj S`. For `x ∈ 𝔸_f^p`,
`T_{(t⁻¹)* finVec x}(ω(g) ϱ(finVec(e_U F_f(a, w, c))) P^S f)` is
`β_f(x + (x + e_U a), e_U c) 1_{B_U}(x + a) ϱ(finVec(e_U w)) P^S T_y(ω(g) P^S f)`, with
`y = (t⁻¹)* finVec(x − e_U x)` and `β_f(u, v) = ψ₀(½ v* u)`. -/
theorem IsAdapted.apply_dataWeilRep_dataHeisenbergRep_projOn (hg : D.IsAdapted g t)
    (hT : D.IsMixedLaw W T) (x a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (c : p → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.finVec x))
        (W.dataWeilRep s h₄ h₇ g (W.dataHeisenbergRep s
          (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) (D.finFrameVector g t a w c)))
          (W.projOn s S f))) =
      ((W.finiteDatum p (x + (x + projectPlaces (S ∪ conjPlace ⁻¹' S) a))
          (projectPlaces (S ∪ conjPlace ⁻¹' S) c) : ℂ) *
        (if x + a ∈ integralBox (K := E) (S ∪ conjPlace ⁻¹' S) then 1 else 0)) •
        W.dataHeisenbergRep s₀ (W.finVec (projectPlaces (S ∪ conjPlace ⁻¹' S) w))
          (W.projOn s₀ S (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
            (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
              (W.finVec (x - projectPlaces (S ∪ conjPlace ⁻¹' S) x)))
            (W.dataWeilRep s h₄ h₇ g (W.projOn s S f)))) := by
  set U := S ∪ conjPlace ⁻¹' S
  -- Move the translate past `ω(g)`, then evaluate on the image of `P^S`.
  rw [projectPlaces_finFrameVector,
    hT.apply_dataWeilRep_dataHeisenbergRep_finVec_finFrameVector D g t W h₄ h₇,
    ← finVec_add, ← finVec_add, adelicHeisenbergDatum_finVec_finVec,
    hg.apply_dataWeilRep_projOn_eq_ite W h₄ h₇ hT S]
  have h_fin (z : p → 𝔸ᶠ[E]) : W.α⁻¹ • (W.finVec z).2 = z := by
    rw [finVec_apply]
    exact inv_smul_smul W.α z
  simp only [h_fin]
  -- The integrality conditions agree, and off them both sides vanish.
  have h_cond : x + projectPlaces U a ∈ integralBox (K := E) U ↔
      x + a ∈ integralBox (K := E) U := by
    have h_off : a - projectPlaces U a ∈ integralBox (K := E) (ι := p) U :=
      mem_integralBox_of_projectPlaces_eq_zero (by
        rw [projectPlaces_sub, projectPlaces_projectPlaces, sub_self])
    rw [← add_mem_cancel_right h_off, add_assoc, add_sub_cancel]
  have h_pt : W.finVec (x + projectPlaces U a) - W.finVec (projectPlaces U
      (x + projectPlaces U a)) = W.finVec (x - projectPlaces U x) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← finVec_neg, ← finVec_add, projectPlaces_add,
      projectPlaces_projectPlaces]
    congr 1
    abel
  rw [h_pt, h_cond]
  split_ifs
  · rw [mul_one]
  · simp

variable {D g t} in
include h₄ h₇ in
/-- **The mixed law on named data.** Let `g` be adapted to `t`, `T` a family with the mixed law of
`D`, `S` a set of finite places disjoint from its conjugate and `Ψ` Schwartz–Bruhat above `S`.
For `x ∈ 𝔸_f^p`,
`T_{(t⁻¹)* finVec x}(ω(g)(Ψ·f)) = Ψ_x · T_{(t⁻¹)* finVec(x − e_{S ∪ conj S} x)}(ω(g) P^S f)`. -/
theorem IsAdapted.apply_dataWeilRep_schrodingerOp (hg : D.IsAdapted g t) (hT : D.IsMixedLaw W T)
    (hc : indicatorOne (K := E) S * star (indicatorOne (K := E) S) = 0)
    {Ψ : (n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove S Ψ) (x : p → 𝔸ᶠ[E])
    (f : W.spaceOfData s) :
    T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
        (W.finVec x))
        (W.dataWeilRep s h₄ h₇ g (W.schrodingerOp s hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
          f)) =
      W.schrodingerOp s₀ hc ⟨D.sliceDatum g t W S Ψ x, W.mem_range_schrodingerCombination hc
          (hg.isSchwartzBruhatAbove_sliceDatum W S hc hΨ x)⟩
        (T (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
            (W.finVec (x - projectPlaces (S ∪ conjPlace ⁻¹' S) x)))
          (W.dataWeilRep s h₄ h₇ g (W.projOn s S f))) := by
  classical
  obtain ⟨c, rfl⟩ := W.mem_range_schrodingerCombination hc hΨ
  rw [schrodingerOp_schrodingerCombination]
  -- Both sides are additive in the coefficients, so it suffices to treat one translate.
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, _root_.zero_apply]
    rw [show (⟨_, _⟩ : LinearMap.range (W.schrodingerCombination (n := n₀) S)) = 0 from
      Subtype.ext (by simp), map_zero, _root_.zero_apply]
  | add d d' hd hd' =>
    have hd₀ := W.isSchwartzBruhatAbove_schrodingerCombination S d
    have hd₀' := W.isSchwartzBruhatAbove_schrodingerCombination S d'
    simp only [map_add, _root_.add_apply]
    rw [hd hd₀, hd' hd₀', ← _root_.add_apply, ← map_add]
    congr 2
    exact Subtype.ext (D.sliceDatum_add g t W S (hg.integrableOn_sliceDatum W S hc hd₀ x)
      (hg.integrableOn_sliceDatum W S hc hd₀' x)).symm
  | single z r =>
    obtain ⟨a, w, c, rfl⟩ := D.exists_eq_finFrameVector g t z
    -- On the right, `Ψ_x` is a multiple of the translate `ρ(w) 1_{B_S}`, which names
    -- `ϱ(finVec(e_{S ∪ conj S} w)) P^S`.
    have h_mem : W.schrodingerAct (indicatorOne S) w
        ((integralBox (K := E) (ι := n₀) S : Set (n₀ → 𝔸ᶠ[E])).indicator fun _ ↦ 1) ∈
          LinearMap.range (W.schrodingerCombination S) :=
      ⟨Finsupp.single w 1, by rw [schrodingerCombination_single, one_smul,
        OpenAddSubgroup.coe_toAddSubgroup]⟩
    rw [show (⟨_, _⟩ : LinearMap.range (W.schrodingerCombination (n := n₀) S)) =
        (r * ((W.finiteDatum p (x + (x + projectPlaces (S ∪ conjPlace ⁻¹' S) a))
            (projectPlaces (S ∪ conjPlace ⁻¹' S) c) : ℂ) *
          (if x + a ∈ integralBox (K := E) (S ∪ conjPlace ⁻¹' S) then 1 else 0))) • ⟨_, h_mem⟩ from
      Subtype.ext (by
        simp only [Submodule.coe_smul]
        rw [schrodingerCombination_single, sliceDatum_smul,
          OpenAddSubgroup.coe_toAddSubgroup, hg.sliceDatum_schrodingerAct_indicator W S hc,
          smul_smul]),
      map_smul, _root_.smul_apply, schrodingerOp_schrodingerAct_indicator,
      heisenbergCombination_single_apply, map_smul, map_smul,
      hg.apply_dataWeilRep_dataHeisenbergRep_projOn W S h₄ h₇ hT, smul_smul]

end IsotropicSplitting

end TauCeti
