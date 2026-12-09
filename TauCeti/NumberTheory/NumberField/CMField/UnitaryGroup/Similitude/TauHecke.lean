/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.CentralScalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.SplitHecke
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Integrality
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# The Hecke elements `τ_{w,j}` at safe split places

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers, `GU⁺ ⊆ GU` the monoid of those with integral inverse, `K(𝔑)` the principal
level of an ideal `𝔑` of `𝓞 E` (`TauCeti.similitudePrincipalLevel`) and `K₀ ⊆ E` an imaginary
quadratic field. For a split finite place `w` of `E` (`conj w ≠ w`) let
`j_w : GL_n(E_w) → GL_n(𝔸_f)` (`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`) be the unitary
embedding with component `(hᵀ)⁻¹` at `w`, `ι_w(γ) = j_w((γᵀ)⁻¹)`, and `c_w`
(`TauCeti.centralScalar`) the scalar matrix of the conjugate of the norm to `K₀` of the finite
idele with component a unit `π` at `w` and `1` elsewhere.

* A finite place `w` is **safe** for `𝔑` and `β₀ ∈ 𝓞 K₀` (`TauCeti.IsSafePlace`) if the place `u`
  of `K₀` below `w` contains `β₀ - b` for some `b ∈ ℤ` with `β₀ - b` coprime to its conjugate,
  `𝔑 ⊄ w`, and `𝔑` lies in no place above `conj u`. Then `u ≠ conj u`, so `w` is split, and
  `𝔑 ⊄ conj w`.
* For `γ ∈ GL_n(E_w)` the image of an integral `A` with `A B = ϖ 1`, where `ϖ ∈ 𝒪_w` has image
  `π`, the **Hecke element** `g = c_w^{-j} j_w(γᵀ)` (`TauCeti.heckeElement`), with
  `j = dim ker Ā`, lies in `GU⁺`: its inverse `ι_w(γ) c_w^j` is integral at `w` as `γ` is, and at
  `conj w` because `c_w` has valuation at most `|π|` there, while `ϖ γ⁻¹` is integral, and `γ⁻¹`
  is integral when `j = 0`.
* `τ_{w,j} = ∑_{dim U = j} [g_U]` (`TauCeti.tauHecke`) in the group ring `S[GL_n(𝔸_f)]`, for
  `γ_U` as above with reduction kernel `U`; it vanishes for `j > n`. When `𝔑` is contained in
  neither `w` nor `conj w` and `ϖ` is a uniformizer, on `K(𝔑)`-fixed vectors of a representation
  `ρ` it acts as `ρ(c_w^{-j})` times the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of
  `η_j = diag(π 1_j, 1_{n - j})` acting through `j_w`.
* `τ_{w,j}` is a combination of elements of `GU⁺`. When `𝔑` is contained in neither `w` nor
  `conj w`, in particular at a safe place, it maps `K(𝔑)`-fixed vectors to `K(𝔑)`-fixed vectors in
  every representation of `GL_n(𝔸_f)`. Every `κ ∈ K(𝔑)` is `j_w(h) κ'` with `h ∈ GL_n(𝒪_w)` and
  `κ' ∈ K(𝔑)` trivial at `w`; an element of `GU` trivial at `w` is a scalar at `conj w`, so `κ'`
  commutes with the image of `j_w`.

## Main definitions

* `TauCeti.IsSafePlace`: safe places.
* `TauCeti.heckeElement`: `c_w^{-j} j_w(γᵀ)`.
* `TauCeti.tauHecke`: the element `τ_{w,j}` of the group ring.

## Main results

* `TauCeti.IsSafePlace.conjPlace_ne`, `TauCeti.IsSafePlace.not_le_conjPlace`: a safe place is
  split, and `𝔑 ⊄ conj w`.
* `TauCeti.heckeElement_mem_unitarySimilitudesPlus`: `c_w^{-j} j_w(γᵀ) ∈ GU⁺`.
* `TauCeti.tauHecke_eq_zero_of_lt`: `τ_{w,j} = 0` for `j > n`.
* `TauCeti.tauHecke_mem_span_unitarySimilitudesPlus`: `τ_{w,j}` is supported on `GU⁺`.
* `Representation.asAlgebraHom_tauHecke_apply`: the action of `τ_{w,j}` on `K(𝔑)`-fixed vectors
  when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`.
* `Representation.asAlgebraHom_tauHecke_mem_weightSpace`,
  `TauCeti.IsSafePlace.asAlgebraHom_tauHecke_mem_weightSpace`: `τ_{w,j}` preserves `K(𝔑)`-fixed
  vectors when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`, in particular at a safe place.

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
theorem conjPlace_under_ne (hs : IsSafePlace β₀ 𝔑 w) :
    (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀) := by
  obtain ⟨b, hb, hcop⟩ := hs.exists_sub_intCast_mem
  intro h
  -- `β₀ - b` and its conjugate are coprime, but both lie in the prime `u = conj u`
  refine Ideal.IsPrime.notMem_of_isCoprime_of_mem hcop hb ?_
  rw [← h, mem_asIdeal_conjPlace_iff, ringOfIntegersComplexConj_apply_apply]
  exact hb

/-- A safe place is split: `conj w ≠ w`. -/
theorem conjPlace_ne (hs : IsSafePlace β₀ 𝔑 w) : w.conjPlace ≠ w :=
  conjPlace_ne_of_liesOver (u := w.under (𝓞 K₀)) hs.conjPlace_under_ne

/-- At a safe place `w`, the ideal `𝔑` is not contained in `conj w`, which lies over the
conjugate of the place below `w`. -/
theorem not_le_conjPlace (hs : IsSafePlace β₀ 𝔑 w) : ¬ 𝔑 ≤ w.conjPlace.asIdeal :=
  hs.not_le_of_under_eq _ (under_eq_iff_liesOver.2 inferInstance)

end IsSafePlace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}
  (hw : w.conjPlace ≠ w)
include hw

/-! ### The Hecke elements `c_w^{-j} j_w(γᵀ)` -/

variable (K₀) in
/-- The **Hecke element** `c_w^{-j} j_w(γᵀ) ∈ GL_n(𝔸_f)` at a split place `w`, for a unit `π` of
`E_w` (a uniformizer in the applications), `j ∈ ℕ` and `γ ∈ GL_n(E_w)`, where `c_w` is the central
scalar of `π` (`TauCeti.centralScalar`). -/
def heckeElement (π : (w.adicCompletion E)ˣ) (j : ℕ) (γ : GL ι (w.adicCompletion E)) :
    GL ι 𝔸ᶠ[E] :=
  (centralScalar E K₀ ι w π ^ j)⁻¹ *
    dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι γ).unop

/-- The defining equation of `TauCeti.heckeElement`. -/
theorem heckeElement_def (π : (w.adicCompletion E)ˣ) (j : ℕ) (γ : GL ι (w.adicCompletion E)) :
    heckeElement K₀ hw π j γ = (centralScalar E K₀ ι w π ^ j)⁻¹ *
      dualOfSplitPlace E ι w hw (GeneralLinearGroup.transposeMulEquiv ι γ).unop :=
  (rfl)

/-- The inverse of `c_w^{-j} j_w(γᵀ)` is `ι_w(γ) c_w^j`. -/
theorem inv_heckeElement (π : (w.adicCompletion E)ˣ) (j : ℕ) (γ : GL ι (w.adicCompletion E)) :
    (heckeElement K₀ hw π j γ)⁻¹ = ofSplitPlace E ι w hw γ * centralScalar E K₀ ι w π ^ j := by
  rw [heckeElement_def, dualOfSplitPlace_transpose, _root_.mul_inv_rev, inv_inv, map_inv,
    Subgroup.coe_inv, inv_inv]

/-- **The Hecke elements lie in `GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, an element
`ϖ ∈ 𝒪_w` whose image `π` in `E_w` is a unit, and `γ ∈ GL_n(E_w)` the image of an integral
matrix `A` with `A B = ϖ 1` for an integral `B`, the element `c_w^{-j} j_w(γᵀ)` with
`j = dim ker Ā` lies in `GU⁺`. -/
theorem heckeElement_mem_unitarySimilitudesPlus [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}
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
  · refine proj_conjPlace_ofSplitPlace_apply_mul_mem hw hAB hγ ?_ i k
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

/-- The defining equation of `TauCeti.tauHecke`. -/
theorem tauHecke_def (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E)) :
    tauHecke K₀ hw S π j s γ = ∑ U ∈ s, MonoidAlgebra.of S _ (heckeElement K₀ hw π j (γ U)) :=
  (rfl)

variable {K₀ S}

/-- **`τ_{w,j} = 0` for `j > n`**, when `s` consists of `j`-dimensional subspaces of `k_wⁿ`: there
are none. -/
theorem tauHecke_eq_zero_of_lt (π : (w.adicCompletion E)ˣ) {j : ℕ} (hj : n < j)
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U ∈ s, finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E)) :
    tauHecke K₀ hw S π j s γ = 0 := by
  have hs₀ : s = ∅ := Finset.eq_empty_of_forall_notMem fun U hU ↦ hj.not_ge <| hs U hU ▸
    (Submodule.finrank_le U).trans (Module.finrank_fin_fun _).le
  rw [tauHecke_def, hs₀, Finset.sum_empty]

/-- **`τ_{w,j}` is supported on `GU⁺`**: it is a combination of elements of `GU⁺`, for an
imaginary quadratic field `K₀ ⊆ E`, an element `ϖ ∈ 𝒪_w` whose image `π` in `E_w` is a unit, a
set `s` of `j`-dimensional subspaces of `k_wⁿ`, and for `U ∈ s` the image `γ_U` of an integral `A`
with `A B = ϖ 1` whose reduction has kernel `U`. -/
theorem tauHecke_mem_span_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U ∈ s, finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    tauHecke K₀ hw S π j s γ ∈
      Submodule.span S (MonoidAlgebra.of S _ '' (unitarySimilitudesPlus E (Fin n) : Set _)) := by
  rw [tauHecke_def]
  refine Submodule.sum_mem _ fun U hU ↦ Submodule.subset_span ⟨_, ?_, rfl⟩
  obtain ⟨A, B, hA, hAB, hAU⟩ := hγ U hU
  have h := heckeElement_mem_unitarySimilitudesPlus (K₀ := K₀) hw hπ hAB hA
  rwa [hAU, hs U hU] at h

end TauCeti

/-! ### The action of `τ_{w,j}` on `K(𝔑)`-fixed vectors -/

namespace Representation

open TauCeti

variable {S : Type*} [CommSemiring S] {V : Type*} [AddCommMonoid V] [Module S V] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)}

/-- **The action of `τ_{w,j}` on `K(𝔑)`-fixed vectors.** Let `𝔑` be contained in neither `w`
nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π'`, `j ≤ n`, `s` the set of
`j`-dimensional subspaces of `k_wⁿ`, and `γ_U` the image of an integral `A` with `A B = ϖ 1` whose
reduction has kernel `U`. On a `K(𝔑)`-fixed vector `v` of a representation `ρ` of `GL_n(𝔸_f)`,
`τ_{w,j}`, formed with the central scalar `c_w` of a unit `π` of `E_w`, acts as `ρ(c_w^{-j})`
applied to the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of `η_j = diag(π' 1_j, 1_{n - j})`
for `ρ ∘ j_w`. In the applications `π = π'`. -/
theorem asAlgebraHom_tauHecke_apply (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V)
    (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {π : (w.adicCompletion E)ˣ} {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    {π' : (w.adicCompletion E)ˣ} (hπ' : algebraMap _ (w.adicCompletion E) ϖ = π') {j : ℕ}
    (hj : j ≤ n) (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j s γ) v =
      ρ (centralScalar E K₀ (Fin n) w π ^ j)⁻¹
        (doubleCosetOperator
          (ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
            (dualOfSplitPlace E (Fin n) w hw)))
          (HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
          (HeckeRing.GLn.minusculeDiag π' n j) v) := by
  rw [← asAlgebraHom_sum_dualOfSplitPlace_apply hw ρ h𝔑 h𝔑' hv hϖ hπ' hj s hs γ hγ,
    ← asAlgebraHom_of, ← mul_apply_eq_comp, ← map_mul, Finset.mul_sum, tauHecke_def]
  simp only [heckeElement_def, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]

/-- **`τ_{w,j}` preserves `K(𝔑)`-fixed vectors** when `𝔑` is contained in neither `w` nor
`conj w`: for a uniformizer `ϖ` of `𝒪_w`, any `j`, the representatives `γ_U` of
`Representation.asAlgebraHom_tauHecke_apply`, and the central scalar `c_w` of any unit `π` of
`E_w`, `τ_{w,j}` maps `K(𝔑)`-fixed vectors of a representation `ρ` of `GL_n(𝔸_f)` to
`K(𝔑)`-fixed vectors. -/
theorem asAlgebraHom_tauHecke_mem_weightSpace (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V)
    (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    (π : (w.adicCompletion E)ˣ) {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {j : ℕ}
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j s γ) v ∈
      weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1 := by
  by_cases hj : j ≤ n
  swap
  · rw [tauHecke_eq_zero_of_lt hw π (not_le.1 hj) s (fun U hU ↦ (hs U).1 hU) γ, map_zero,
      LinearMap.zero_apply]
    exact zero_mem _
  -- the image `π'` of `ϖ` in `E_w`, a unit
  set π' := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ) (by simpa using hϖ.ne_zero)
  set τv := ρ.asAlgebraHom (tauHecke K₀ hw S π j s γ) v
  rw [mem_weightSpace]
  rintro ⟨κ, hκ⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply,
    one_smul]
  obtain ⟨h, hh, κ', hκ', hκ'w, rfl⟩ := exists_dualOfSplitPlace_mul_eq hw h𝔑' hκ
  -- `κ'` commutes with every `c_w^{-j} j_w(γ_Uᵀ)` and fixes `v`, so it fixes `τ v`
  have h₁ : ρ κ' τv = τv := by
    simp only [τv, tauHecke_def, map_sum, LinearMap.sum_apply, asAlgebraHom_of]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hcomm : Commute κ' (heckeElement K₀ hw π j (γ U)) := by
      rw [heckeElement_def]
      refine ((commute_centralScalar w π _).pow_left j).inv_left.symm.mul_right ?_
      rw [dualOfSplitPlace_apply]
      exact commute_ofSplitPlace_of_mem_unitarySimilitudes hw
        (similitudePrincipalLevel_le _ hκ') hκ'w _
    rw [← mul_apply_eq_comp, ← map_mul, hcomm.eq, map_mul, mul_apply_eq_comp]
    congr 1
    simpa using mem_weightSpace.1 hv ⟨κ', hκ'⟩
  -- `j_w(h)` fixes the image of the Hecke operator of `GL_n(E_w)`, and commutes with `c_w`
  have h₂ : ρ (dualOfSplitPlace E (Fin n) w hw h) τv = τv := by
    simp only [τv]
    rw [ρ.asAlgebraHom_tauHecke_apply hw h𝔑 h𝔑' hv hϖ (π' := π') rfl hj s hs γ hγ,
      ← mul_apply_eq_comp, ← map_mul,
      ((commute_centralScalar w π _).pow_left j).inv_left.eq.symm, map_mul, mul_apply_eq_comp]
    congr 1
    have hT := doubleCosetOperator_apply_mem_weightSpace
      (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
      (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _)
      (HeckeRing.GLn.minusculeDiag π' n j)
      (ρ.mem_weightSpace_comp_dualOfSplitPlace hw h𝔑 h𝔑' hv)
    simpa using mem_weightSpace.1 hT ⟨h, hh⟩
  rw [map_mul, mul_apply_eq_comp, h₁, h₂]

end Representation

/-- **`τ_{w,j}` preserves `K(𝔑)`-fixed vectors at a safe place**: for `w` safe for `𝔑`, a
uniformizer `ϖ` of `𝒪_w`, any `j`, the representatives `γ_U` of
`Representation.asAlgebraHom_tauHecke_apply`, and the central scalar `c_w` of any unit `π` of
`E_w`, `τ_{w,j}` maps `K(𝔑)`-fixed vectors of every representation of `GL_n(𝔸_f)` to
`K(𝔑)`-fixed vectors. -/
theorem TauCeti.IsSafePlace.asAlgebraHom_tauHecke_mem_weightSpace [IsCMField K₀] {β₀ : 𝓞 K₀}
    {𝔑 : Ideal (𝓞 E)} {w : HeightOneSpectrum (𝓞 E)} (hsafe : IsSafePlace β₀ 𝔑 w)
    (hw : w.conjPlace ≠ w) {S : Type*} [CommSemiring S] {V : Type*} [AddCommMonoid V] [Module S V]
    {n : ℕ} (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V) {v : V}
    (hv : v ∈ Representation.weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    (π : (w.adicCompletion E)ˣ) {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {j : ℕ}
    (s : Finset (Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E))))
    (hs : ∀ U, U ∈ s ↔ finrank (ResidueField (w.adicCompletionIntegers E)) U = j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U ∈ s, ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
      A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (TauCeti.tauHecke K₀ hw S π j s γ) v ∈
      Representation.weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1 :=
  ρ.asAlgebraHom_tauHecke_mem_weightSpace hw hsafe.not_le hsafe.not_le_conjPlace hv π hϖ s hs γ hγ
