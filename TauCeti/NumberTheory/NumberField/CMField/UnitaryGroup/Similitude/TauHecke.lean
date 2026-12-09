/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.CentralScalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.SplitHecke
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# The Hecke elements `τ_{w,j}` at safe split places

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers, `GU⁺ ⊆ GU` the monoid of those with integral inverse, `K(𝔑)` the principal
level of an ideal `𝔑` of `𝓞 E` (`TauCeti.similitudePrincipalLevel`) and `K₀ ⊆ E` an imaginary
quadratic field. For a split finite place `w` of `E` (`conj w ≠ w`) let
`j_w : GL_n(E_w) → GL_n(𝔸_f)` (`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`) be the unitary
embedding with component `(hᵀ)⁻¹` at `w`, and `c_w` (`TauCeti.centralScalar`) the scalar matrix of
the conjugate of the norm to `K₀` of the finite idele with component a uniformizer `π` at `w` and
`1` elsewhere.

* A finite place `w` is **safe** for `𝔑` and `β₀ ∈ 𝓞 K₀` (`TauCeti.IsSafePlace`) if the place `u`
  of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with `β₀ - b` coprime to its conjugate,
  `𝔑 ⊄ w`, and `𝔑` lies in no place above `conj u`. Then `u ≠ conj u`, so `w` is split, and
  `𝔑 ⊄ conj w`.
* For `γ ∈ GL_n(E_w)` the image of an integral `A` with `A B = ϖ 1`, where `ϖ` is a uniformizer
  with image `π`, the **Hecke element** `g = c_w^{-j} j_w(γᵀ)` (`TauCeti.heckeElement`), with
  `j = dim ker Ā`, lies in `GU⁺`: its inverse `ι_w(γ) c_w^j` is integral at `w` as `γ` is, and at
  `conj w` because `c_w` has valuation at most `|π|` there while `|det γ| = |π|^j`.
* `τ_{w,j} = ∑_{dim U = j} [g_U]` (`TauCeti.tauHecke`) in the group ring `S[GL_n(𝔸_f)]`, for
  `γ_U` as above with reduction kernel `U`. On `K(𝔑)`-fixed vectors of a representation `ρ` it acts
  as `ρ(c_w^{-j})` times the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of
  `η_j = diag(π 1_j, 1_{n - j})` acting through `j_w`.
* At a safe place, `τ_{w,j}` is a combination of elements of `GU⁺` and maps `K(𝔑)`-fixed vectors
  to `K(𝔑)`-fixed vectors in every representation of `GL_n(𝔸_f)`. Every `κ ∈ K(𝔑)` is
  `j_w(h) κ'` with `h ∈ GL_n(𝒪_w)` and `κ' ∈ K(𝔑)` trivial at `w`; an element of `GU` trivial at
  `w` is a scalar at `conj w`, so `κ'` commutes with the image of `j_w`.

## Main definitions

* `TauCeti.IsSafePlace`: safe places.
* `TauCeti.heckeElement`: `c_w^{-j} j_w(γᵀ)`.
* `TauCeti.tauHecke`: the element `τ_{w,j}` of the group ring.

## Main results

* `TauCeti.IsSafePlace.conjPlace_ne`, `TauCeti.IsSafePlace.not_le_conjPlace`: a safe place is
  split, and `𝔑 ⊄ conj w`.
* `TauCeti.valued_det_eq_pow_finrank_residueKer`: `|det A| = |ϖ|^{dim ker Ā}` when `A B = ϖ 1`.
* `TauCeti.proj_conjPlace_ofSplitPlace_apply_mul_mem`: the component of `ι_w(γ)` at `conj w`
  becomes integral after multiplication by a scalar of absolute value at most `|ϖ|^{dim ker Ā}`.
* `TauCeti.heckeElement_mem_unitarySimilitudesPlus`: `c_w^{-j} j_w(γᵀ) ∈ GU⁺`.
* `TauCeti.commute_ofSplitPlace_of_mem_unitarySimilitudes`: an element of `GU` trivial at `w`
  commutes with the image of `ι_w`.
* `TauCeti.exists_dualOfSplitPlace_mul_eq`: every `κ ∈ K(𝔑)` is `j_w(h) κ'` with
  `h ∈ GL_n(𝒪_w)` and `κ' ∈ K(𝔑)` trivial at `w`.
* `TauCeti.asAlgebraHom_tauHecke_apply`: the action of `τ_{w,j}` on `K(𝔑)`-fixed vectors.
* `TauCeti.tauHecke_mem_span_unitarySimilitudesPlus`,
  `TauCeti.IsSafePlace.asAlgebraHom_tauHecke_mem_weightSpace`: `τ_{w,j}` is supported on `GU⁺`
  and preserves `K(𝔑)`-fixed vectors.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.

## Attribution

Adapted from `New.Variety.IsSafe`, `New.Variety.SafePlace`, `New.Variety.invHeckeIsogeny` and
`New.Variety.heckeSum` in `src/Lib/Shimura/HeckeTower/HeckeData.lean`,
`New.GaloisRep.IsSplitPrimeToDisc` in the same file, and `New.Variety.invHeckeIsogeny_mem_GUPlus`,
`New.Variety.conj_conjAtSplit`, `New.Variety.commute_conjAtSplit`,
`New.Variety.conjAtSplit_dualComponent`, `New.Variety.mem_heckeAlgebra_of_mem_fixedToEigen`,
`New.Variety.asAlgebraHom_heckeSum`, `New.Variety.heckeSum_mem_heckeAlgebra` and
`New.Variety.tauHecke` in `src/Lib/Shimura/HeckeTower/Model.lean`, of the Riemann Hypothesis
project of the Lean community (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0, at commit `bc0e48a9c6`), which descends from grh-lean
(https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Matrix
  NumberField NumberField.IsCMField TauCeti.finiteAdelicUnitaryGroup TauCeti.GlobalNumberFields
  IsLocalRing Module
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {K₀ : Type*} [Field K₀] [NumberField K₀] [Algebra K₀ E]

/-- For CM fields `K₀ ⊆ E`, the place of `K₀` below `conj w` is the conjugate of the place below
`w`. -/
theorem IsDedekindDomain.HeightOneSpectrum.under_conjPlace_eq_conjPlace_under [IsCMField K₀]
    (w : HeightOneSpectrum (𝓞 E)) :
    w.conjPlace.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace :=
  under_eq_iff_liesOver.2 inferInstance

namespace TauCeti

/-! ### Safe places -/

/-- A finite place `w` of `E` is **safe** for an ideal `𝔑` of `𝓞 E` and `β₀ ∈ 𝓞 K₀` if the
place `u` of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with `β₀ - b` coprime to its
conjugate, `𝔑 ⊄ w`, and `𝔑` lies in no place of `E` above `conj u`. -/
structure IsSafePlace [IsCMField K₀] (β₀ : 𝓞 K₀) (𝔑 : Ideal (𝓞 E))
    (w : HeightOneSpectrum (𝓞 E)) : Prop where
  exists_sub_intCast_mem : ∃ b : ℤ, β₀ - b ∈ (w.under (𝓞 K₀)).asIdeal ∧
    IsCoprime (β₀ - b) (ringOfIntegersComplexConj K₀ (β₀ - b))
  not_le : ¬ 𝔑 ≤ w.asIdeal
  not_le_of_under_eq : ∀ v : HeightOneSpectrum (𝓞 E),
    v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal

namespace IsSafePlace

variable [IsCMField K₀] {β₀ : 𝓞 K₀} {𝔑 : Ideal (𝓞 E)} {w : HeightOneSpectrum (𝓞 E)}

omit [NumberField E] [IsCMField E] in
/-- The place of `K₀` below a safe place is split. -/
theorem under_conjPlace_ne (hs : IsSafePlace β₀ 𝔑 w) :
    (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) := by
  obtain ⟨b, hb, s, t, hst⟩ := hs.exists_sub_intCast_mem
  intro h
  -- `β₀ - b` and its conjugate both lie in `u = conj u`, and they are coprime
  have hb' : ringOfIntegersComplexConj K₀ (β₀ - b) ∈ (w.under (𝓞 K₀)).asIdeal := by
    rw [← h, mem_asIdeal_conjPlace_iff, ringOfIntegersComplexConj_apply_apply]
    exact hb
  exact (w.under (𝓞 K₀)).isPrime.ne_top <| (Ideal.eq_top_iff_one _).2 <|
    hst ▸ add_mem (Ideal.mul_mem_left _ s hb) (Ideal.mul_mem_left _ t hb')

/-- A safe place is split: `conj w ≠ w`. -/
theorem conjPlace_ne (hs : IsSafePlace β₀ 𝔑 w) : w.conjPlace ≠ w :=
  conjPlace_ne_of_liesOver (u := w.under (𝓞 K₀)) hs.under_conjPlace_ne

/-- At a safe place `w`, the ideal `𝔑` is not contained in `conj w`. -/
theorem not_le_conjPlace (hs : IsSafePlace β₀ 𝔑 w) : ¬ 𝔑 ≤ w.conjPlace.asIdeal :=
  hs.not_le_of_under_eq _ (under_conjPlace_eq_conjPlace_under w)

end IsSafePlace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

/-! ### Determinants of the coset representatives -/

omit [IsCMField E] in
/-- If `A B = ϖ 1` for integral matrices over `𝒪_w` and a uniformizer `ϖ`, then
`|det A| = |ϖ|^{dim ker Ā}` in `E_w`. -/
theorem valued_det_eq_pow_finrank_residueKer {ϖ : w.adicCompletionIntegers E}
    (hϖ : Irreducible ϖ) {A B : Matrix ι ι (w.adicCompletionIntegers E)} (hAB : A * B = ϖ • 1) :
    Valued.v (algebraMap _ (w.adicCompletion E) A.det) =
      Valued.v (algebraMap _ (w.adicCompletion E) ϖ) ^
        finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer := by
  obtain ⟨t, ht⟩ := associated_det_pow_finrank_residueKer hϖ hAB
  -- the unit `t` has valuation `1`, as both `t` and `t⁻¹` are integral
  have ht₁ : Valued.v (algebraMap _ (w.adicCompletion E) (t : w.adicCompletionIntegers E)) = 1 := by
    have h := congrArg (fun x ↦ Valued.v (algebraMap _ (w.adicCompletion E) x)) t.mul_inv
    simp only [map_mul, map_one] at h
    exact le_antisymm (t : w.adicCompletionIntegers E).property
      (h.symm.le.trans (mul_le_of_le_one_right' (t⁻¹ : (w.adicCompletionIntegers E)ˣ).val.property))
  rw [← map_pow, ← map_pow, ← ht, map_mul, map_mul, ht₁, mul_one]

/-! ### Elements of `GU` trivial at a split place -/

variable (hw : w.conjPlace ≠ w)
include hw

/-- **An element of `GU` trivial at `w` commutes with the image of `ι_w`**: its component at
`conj w` is a scalar, since `c g* g = ε 1` and `g*` is trivial at `conj w`. -/
theorem commute_ofSplitPlace_of_mem_unitarySimilitudes {g : GL ι 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E ι)
    (hgw : GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) g = 1)
    (m : GL ι (w.adicCompletion E)) : Commute g (ofSplitPlace E ι w hw m) := by
  set P := (FiniteAdeleRing.proj E w.conjPlace : 𝔸ᶠ[E] →+* w.conjPlace.adicCompletion E)
  obtain ⟨c, hc, ε, h⟩ := mem_unitarySimilitudes_iff.1 hg
  -- `star g` has component `1` at `conj w`; its matrix is `(star (g : Matrix)).map P` by definition
  have hstar : (star (g : Matrix ι ι 𝔸ᶠ[E])).map P = 1 :=
    congrArg Units.val (FiniteAdeleRing.map_proj_conjPlace_star_eq_one hgw)
  have h' := congrArg (Matrix.map · P) h
  rw [Matrix.map_smul' _ _ _ (map_mul P), Matrix.map_mul, hstar, one_mul,
    Matrix.map_smul' _ _ _ (map_mul P), Matrix.map_one _ (map_zero P) (map_one P)] at h'
  have hP0 : P (algebraMap E 𝔸ᶠ[E] c) ≠ 0 :=
    ((isUnit_iff_ne_zero.2 (Rat.cast_ne_zero.2 hc.ne')).map (P.comp (algebraMap E 𝔸ᶠ[E]))).ne_zero
  have hG : (g : Matrix ι ι 𝔸ᶠ[E]).map P =
      ((P (algebraMap E 𝔸ᶠ[E] c))⁻¹ * P (zhatUnitsMap E ε)) • 1 := by
    rw [mul_smul, ← h', smul_smul, inv_mul_cancel₀ hP0, one_smul]
  refine generalLinearGroup_ext fun v ↦ ?_
  change GeneralLinearGroup.map (FiniteAdeleRing.proj E v : _ →+* v.adicCompletion E) (g * _) =
    GeneralLinearGroup.map (FiniteAdeleRing.proj E v : _ →+* v.adicCompletion E) (_ * g)
  rw [map_mul, map_mul]
  rcases eq_or_ne v w with rfl | hv
  · rw [hgw, one_mul, mul_one]
  rcases eq_or_ne v w.conjPlace with rfl | hv'
  · refine Units.ext ?_
    -- the matrix of `GeneralLinearGroup.map P g` is `(g : Matrix).map P` by definition
    change (g : Matrix ι ι 𝔸ᶠ[E]).map P * _ = _ * (g : Matrix ι ι 𝔸ᶠ[E]).map P
    rw [hG, smul_one_mul, mul_smul_one]
  · rw [← proj_eq_map, proj_ofSplitPlace_of_ne hw hv hv', one_mul, mul_one]

/-- **Every `κ ∈ K(𝔑)` is `j_w(h) κ'`** with `h ∈ GL_n(𝒪_w)` and `κ' ∈ K(𝔑)` trivial at `w`,
when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`. -/
theorem exists_dualOfSplitPlace_mul_eq {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {κ : GL ι 𝔸ᶠ[E]}
    (hκ : κ ∈ similitudePrincipalLevel E ι 𝔑) :
    ∃ h ∈ HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι,
      ∃ κ' ∈ similitudePrincipalLevel E ι 𝔑,
        GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) κ' = 1 ∧
          (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) * κ' = κ := by
  set κw := GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) κ
  -- `h = (κ_wᵀ)⁻¹`, so that `j_w(h) = ι_w(κ_w)` has component `κ_w` at `w`
  have hh : GeneralLinearGroup.inverseTranspose κw ∈
      HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) ι := by
    have hκ₀ : κ ∈ (integralGL E ι (R := 𝓞 E)).range := by
      rw [← principalLevel_top]
      exact principalLevel_mono E ι le_top (mem_similitudePrincipalLevel_iff.1 hκ).2
    rw [HeckeRing.GLn.inverseTranspose_mem_integralGL_iff]
    exact mem_range_integralGL_iff_forall_place.1 hκ₀ w
  have hc := dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' hh
  refine ⟨_, hh, _, mul_mem (inv_mem hc) hκ, ?_, mul_inv_cancel_left _ _⟩
  rw [map_mul, map_inv, ← proj_eq_map, proj_dualOfSplitPlace_self,
    GeneralLinearGroup.inverseTranspose_inverseTranspose, inv_mul_cancel]

/-! ### The Hecke elements `c_w^{-j} j_w(γᵀ)` -/

/-- **The component of `ι_w(γ)` at `conj w`, up to a scalar.** Let `ϖ` be a uniformizer of `𝒪_w`
and `γ ∈ GL_n(E_w)` the image of an integral `A` with `A B = ϖ 1` for an integral `B`. For
`x ∈ E_{conj w}` with `|x| ≤ |ϖ|^{dim ker Ā}`, the entries of the component `(σ(γ)⁻¹)ᵀ` of
`ι_w(γ)` at `conj w`, multiplied by `x`, are integral. -/
theorem proj_conjPlace_ofSplitPlace_apply_mul_mem {ϖ : w.adicCompletionIntegers E}
    (hϖ : Irreducible ϖ) {A B : Matrix ι ι (w.adicCompletionIntegers E)} (hAB : A * B = ϖ • 1)
    {γ : GL ι (w.adicCompletion E)} (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ)
    {x : w.conjPlace.adicCompletion E}
    (hx : Valued.v x ≤ Valued.v (algebraMap _ (w.adicCompletion E) ϖ) ^
      finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer) (i k : ι) :
    (proj E ι w.conjPlace (ofSplitPlace E ι w hw γ) : Matrix ι ι _) i k * x ∈
      w.conjPlace.adicCompletionIntegers E := by
  set σ : w.adicCompletion E →+* w.conjPlace.adicCompletion E :=
    (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
      w.adicCompletion E →+* w.conjPlace.adicCompletion E)
  set f : w.adicCompletionIntegers E →+* w.conjPlace.adicCompletion E := σ.comp (algebraMap _ _)
  have hfv (y : w.adicCompletionIntegers E) :
      Valued.v (f y) = Valued.v (algebraMap _ (w.adicCompletion E) y) := by
    simp only [f, σ, RingHom.comp_apply, RingEquiv.coe_toRingHom, valued_adicCompletionCongr]
  have hM : ((GeneralLinearGroup.map σ γ : GL ι _) : Matrix ι ι _) = f.mapMatrix A := by
    -- the matrix of `GeneralLinearGroup.map σ γ` is `(γ : Matrix).map σ` by definition
    change (γ : Matrix ι ι _).map σ = _
    rw [← hγ, Matrix.map_map]
    -- `f = σ ∘ algebraMap` by definition
    rfl
  -- `|det σ(γ)| = |ϖ|^j`, and `(σ γ)⁻¹ = det(σ γ)⁻¹ adj(σ γ)` with `adj(σ γ)` integral
  have hdet : Valued.v (f A.det) = Valued.v (algebraMap _ (w.adicCompletion E) ϖ) ^
      finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer := by
    rw [hfv, valued_det_eq_pow_finrank_residueKer hϖ hAB]
  have hd0 : Valued.v (f A.det) ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ (by simpa using hϖ.ne_zero)
  rw [proj_conjPlace_ofSplitPlace, GeneralLinearGroup.coe_inverseTranspose, transpose_apply,
    Matrix.coe_units_inv, hM, inv_def, Matrix.smul_apply, smul_eq_mul, ← RingHom.map_det,
    ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply, Ring.inverse_eq_inv',
    mem_adicCompletionIntegers, map_mul, map_mul, map_inv₀]
  calc _ ≤ (Valued.v (f A.det))⁻¹ * 1 * Valued.v (f A.det) :=
        mul_le_mul' (mul_le_mul_right ((hfv _).trans_le (A.adjugate k i).property) _)
          (hx.trans hdet.ge)
    _ = 1 := by rw [mul_one, inv_mul_cancel₀ hd0]


variable (K₀) in
/-- The **Hecke element** `c_w^{-j} j_w(γᵀ) ∈ GL_n(𝔸_f)` at a split place `w`, for a unit `π` of
`E_w` (a uniformizer in the applications), `j ∈ ℕ` and `γ ∈ GL_n(E_w)`, where `c_w` is the central
scalar of `π` (`TauCeti.centralScalar`). -/
def heckeElement (π : (w.adicCompletion E)ˣ) (j : ℕ) (γ : GL ι (w.adicCompletion E)) :
    GL ι 𝔸ᶠ[E] :=
  (centralScalar E K₀ ι w π ^ j)⁻¹ *
    dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι γ).unop

/-- The inverse of `c_w^{-j} j_w(γᵀ)` is `ι_w(γ) c_w^j`. -/
theorem inv_heckeElement (π : (w.adicCompletion E)ˣ) (j : ℕ) (γ : GL ι (w.adicCompletion E)) :
    (heckeElement K₀ hw π j γ)⁻¹ = ofSplitPlace E ι w hw γ * centralScalar E K₀ ι w π ^ j := by
  rw [heckeElement, dualOfSplitPlace_transpose, _root_.mul_inv_rev, inv_inv, map_inv,
    Subgroup.coe_inv, inv_inv]

/-- **The Hecke elements lie in `GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, a uniformizer
`ϖ` of `𝒪_w` with image `π`, and `γ ∈ GL_n(E_w)` the image of an integral matrix `A` with
`A B = ϖ 1` for an integral `B`, the element `c_w^{-j} j_w(γᵀ)` with `j = dim ker Ā` lies in
`GU⁺`. -/
theorem heckeElement_mem_unitarySimilitudesPlus [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {A B : Matrix ι ι (w.adicCompletionIntegers E)}
    (hAB : A * B = ϖ • 1) {γ : GL ι (w.adicCompletion E)}
    (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ) :
    heckeElement K₀ hw π (finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer) γ ∈
      unitarySimilitudesPlus E ι := by
  set j := finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer
  -- `c_w^{-j} ∈ GU`, `j_w(γᵀ) ∈ U(𝔸_f) ⊆ GU`, and the inverse `ι_w(γ) c_w^j` is integral
  refine mem_unitarySimilitudesPlus_iff.2 ⟨mul_mem (inv_mem (pow_mem
    (centralScalar_mem_unitarySimilitudes w π) j))
    (finiteAdelicUnitaryGroup_le_unitarySimilitudes (SetLike.coe_mem _)), fun i k ↦ ?_⟩
  have hπ_int : (π : w.adicCompletion E) ∈ w.adicCompletionIntegers E := hπ ▸ ϖ.property
  have hy := star_finiteAdeleExtension_normUnitsOfAdicCompletion_mem_integralAdeles
    (K₀ := K₀) hπ_int
  rw [inv_heckeElement, Units.val_mul, Units.val_pow_eq_pow_val, coe_centralScalar,
    ← map_pow, scalar_apply, mul_diagonal, mem_integralAdeles]
  intro u
  rw [FiniteAdeleRing.mul_apply, ← finiteAdelicUnitaryGroup.proj_apply]
  rcases eq_or_ne u w with rfl | hu
  · rw [proj_ofSplitPlace_self, ← hγ]
    exact mul_mem (A i k).property (mem_integralAdeles.1 (pow_mem hy j) _)
  rcases eq_or_ne u w.conjPlace with rfl | hu'
  · refine proj_conjPlace_ofSplitPlace_apply_mul_mem hw hϖ hAB hγ ?_ i k
    rw [hπ, ← FiniteAdeleRing.proj_apply, map_pow, FiniteAdeleRing.proj_apply, map_pow]
    exact pow_le_pow_left₀ zero_le
      (valued_star_finiteAdeleExtension_normUnitsOfAdicCompletion_conjPlace_le hπ_int) j
  · rw [proj_ofSplitPlace_of_ne hw hu hu', Units.val_one, Matrix.one_apply]
    split_ifs
    · rw [one_mul]
      exact mem_integralAdeles.1 (pow_mem hy j) _
    · rw [zero_mul]
      exact zero_mem _

/-! ### The elements `τ_{w,j}` of the group ring -/

variable (K₀) (S : Type*) [CommSemiring S] {n : ℕ}

/-- The element `τ_{w,j} = ∑_{U ∈ s} [c_w^{-j} j_w(γ_Uᵀ)]` of the group ring `S[GL_n(𝔸_f)]`, for
a finite set `s` of subspaces of `k_wⁿ` (all those of dimension `j` in the applications) and a
choice `U ↦ γ_U ∈ GL_n(E_w)` of coset representatives. -/
def tauHecke (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E)) :
    MonoidAlgebra S (GL (Fin n) 𝔸ᶠ[E]) :=
  ∑ U ∈ s, MonoidAlgebra.of S _ (heckeElement K₀ hw π j (γ U))

variable {K₀ S}

/-- **The action of `τ_{w,j}` on `K(𝔑)`-fixed vectors.** Let `𝔑` be contained in neither `w`
nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π`, `j ≤ n`, `s` the set of `j`-dimensional
subspaces of `k_wⁿ`, and `γ_U` the image of an integral `A` with `A B = ϖ 1` whose reduction has
kernel `U`. On a `K(𝔑)`-fixed vector `v` of a representation `ρ` of `GL_n(𝔸_f)`, `τ_{w,j}` acts
as `ρ(c_w^{-j})` applied to the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of
`η_j = diag(π 1_j, 1_{n - j})` for `ρ ∘ j_w`. -/
theorem asAlgebraHom_tauHecke_apply {V : Type*} [AddCommMonoid V] [Module S V]
    (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ} (hj : j ≤ n)
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j s γ) v =
      ρ (centralScalar E K₀ (Fin n) w π ^ j)⁻¹
        (Representation.doubleCosetOperator
          (ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
            (dualOfSplitPlace E (Fin n) w hw)))
          (HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
          (HeckeRing.GLn.minusculeDiag π n j) v) := by
  rw [← asAlgebraHom_sum_dualOfSplitPlace_apply hw ρ h𝔑 h𝔑' hv hϖ hπ hj s hs γ hγ,
    ← Representation.asAlgebraHom_of, ← mul_apply_eq_comp, ← map_mul, Finset.mul_sum]
  simp only [tauHecke, heckeElement, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
    mul_one]

/-- **`τ_{w,j}` is supported on `GU⁺`**: it is a combination of elements of `GU⁺`, for an
imaginary quadratic field `K₀ ⊆ E` and the representatives `γ_U` of
`TauCeti.asAlgebraHom_tauHecke_apply`. -/
theorem tauHecke_mem_span_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    tauHecke K₀ hw S π j s γ ∈
      Submodule.span S (MonoidAlgebra.of S _ '' (unitarySimilitudesPlus E (Fin n) : Set _)) := by
  refine Submodule.sum_mem _ fun U hU ↦ Submodule.subset_span ⟨_, ?_, rfl⟩
  obtain ⟨A, B, hA, hAB, hAU⟩ := hγ U hU
  have h := heckeElement_mem_unitarySimilitudesPlus (K₀ := K₀) hw hϖ hπ hAB hA
  rwa [hAU, (hs U).1 hU] at h

/-- **`τ_{w,j}` preserves `K(𝔑)`-fixed vectors at a safe place**: for `w` safe for `𝔑`, any `j`,
and the representatives `γ_U` of `TauCeti.asAlgebraHom_tauHecke_apply`, `τ_{w,j}` maps
`K(𝔑)`-fixed vectors of every representation of `GL_n(𝔸_f)` to `K(𝔑)`-fixed vectors. -/
theorem IsSafePlace.asAlgebraHom_tauHecke_mem_weightSpace [IsCMField K₀] {β₀ : 𝓞 K₀}
    {𝔑 : Ideal (𝓞 E)} (hsafe : IsSafePlace β₀ 𝔑 w) {V : Type*} [AddCommMonoid V] [Module S V]
    (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j s γ) v ∈
      Representation.weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1 := by
  -- for `j > n` there are no subspaces of dimension `j`, so `τ_{w,j} = 0`
  by_cases hj : j ≤ n
  swap
  · have hs₀ : s = ∅ := Finset.eq_empty_of_forall_notMem fun U hU ↦ hj <| (hs U).1 hU ▸
      (Submodule.finrank_le U).trans (Module.finrank_fin_fun _).le
    simp [hs₀, tauHecke]
  set τv := ρ.asAlgebraHom (tauHecke K₀ hw S π j s γ) v
  rw [Representation.mem_weightSpace]
  rintro ⟨κ, hκ⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply,
    one_smul]
  obtain ⟨h, hh, κ', hκ', hκ'w, rfl⟩ :=
    exists_dualOfSplitPlace_mul_eq hw hsafe.not_le hsafe.not_le_conjPlace hκ
  -- `κ'` commutes with every `c_w^{-j} j_w(γ_Uᵀ)` and fixes `v`, so it fixes `τ v`
  have h₁ : ρ κ' τv = τv := by
    simp only [τv, tauHecke, map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_of]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hcomm : Commute κ' (heckeElement K₀ hw π j (γ U)) := by
      refine ((commute_centralScalar w π _).pow_left j).inv_left.symm.mul_right ?_
      rw [dualOfSplitPlace_apply]
      exact commute_ofSplitPlace_of_mem_unitarySimilitudes hw
        (similitudePrincipalLevel_le _ hκ') hκ'w _
    rw [← mul_apply_eq_comp, ← map_mul, hcomm.eq, map_mul, mul_apply_eq_comp]
    congr 1
    simpa using Representation.mem_weightSpace.1 hv ⟨κ', hκ'⟩
  -- `j_w(h)` fixes the image of the Hecke operator of `GL_n(E_w)`, and commutes with `c_w`
  have h₂ : ρ (dualOfSplitPlace E (Fin n) w hw h) τv = τv := by
    simp only [τv]
    rw [asAlgebraHom_tauHecke_apply hw ρ hsafe.not_le hsafe.not_le_conjPlace hv hϖ hπ hj s hs γ hγ,
      ← mul_apply_eq_comp, ← map_mul,
      ((commute_centralScalar w π _).pow_left j).inv_left.eq.symm, map_mul, mul_apply_eq_comp]
    congr 1
    have hT := Representation.doubleCosetOperator_apply_mem_weightSpace
      (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
      (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
      (HeckeRing.GLn.minusculeDiag π n j)
      (mem_weightSpace_comp_dualOfSplitPlace hw ρ hsafe.not_le hsafe.not_le_conjPlace hv)
    simpa using Representation.mem_weightSpace.1 hT ⟨h, hh⟩
  rw [map_mul, mul_apply_eq_comp, h₁, h₂]

end TauCeti
