/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.SafePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.CentralScalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude.Hecke.SplitPlace
public import TauCeti.RepresentationTheory.Level.Algebra
import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Integrality
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Similitude
import TauCeti.RepresentationTheory.HeckeOperator.Retraction

/-!
# The Hecke elements `τ_{w,j}` at split places

Let `E` be a CM field, `𝔸_f` its finite adeles, `GU ⊆ GL_n(𝔸_f)` the unitary similitudes with
rational multipliers, `GU⁺ ⊆ GU` the monoid of those with integral inverse, `K(𝔑)` the principal
level of an ideal `𝔑` of `𝓞 E` (`TauCeti.similitudePrincipalLevel`) and `K₀ ⊆ E` an imaginary
quadratic field. For a split finite place `w` of `E` (`conj w ≠ w`) let
`j_w : GL_n(E_w) → GL_n(𝔸_f)` (`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`) be the unitary
embedding with component `(hᵀ)⁻¹` at `w`, `ι_w(γ) = j_w((γᵀ)⁻¹)`, and `c_w`
(`TauCeti.centralScalar`) the scalar matrix of the conjugate of the norm to `K₀` of the finite
idele with component a unit `π` at `w` and `1` elsewhere.

* For `γ ∈ GL_n(E_w)` the image of an integral `A` with `A B = ϖ 1` for an integral `B`, where
  `ϖ ∈ 𝒪_w` has image `π`, the **Hecke element** `g = c_w^{-j} j_w(γᵀ)` (`TauCeti.heckeElement`)
  lies in `GU⁺` for every `j > 0`, and for `j = 0` when the reduction `Ā` of `A` is injective; in
  particular for `j = dim ker Ā`, and for `γ = η_j = diag(π 1_j, 1_{n - j})`. Its inverse
  `ι_w(γ) c_w^j` is integral at `w` as `γ` is, and at `conj w` because `c_w` has valuation at most
  `|π|` there, while `ϖ γ⁻¹` is integral, and `γ⁻¹` is integral when `Ā` is injective. When the
  place of `K₀` below `w` is split, `c_w` is trivial at `w`, so the component of `g⁻¹` at `w` is
  `γ`.
* `τ_{w,j} = ∑_{dim U = j} [g_U]` (`TauCeti.tauHecke`) in the group ring `S[GL_n(𝔸_f)]`, the sum
  over the `j`-dimensional subspaces `U` of `k_wⁿ`, for `γ_U` as above with `ker Ā = U`;
  it vanishes for `j > n`. When `𝔑` is contained in neither `w` nor `conj w` and `ϖ` is a
  uniformizer, on `K(𝔑)`-fixed vectors of a representation `ρ` it acts as `ρ(c_w^{-j})` times the
  Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of `η_j = diag(π 1_j, 1_{n - j})` acting through
  `j_w`.
* `τ_{w,j}` is supported on `GU⁺`. When `𝔑` is contained in neither `w` nor `conj w`, in
  particular at a safe place (`TauCeti.IsSafePlace.not_le`, `TauCeti.IsSafePlace.not_le_conjPlace`),
  it lies in the universal level algebra of `K(𝔑)`: it maps `K(𝔑)`-fixed vectors to `K(𝔑)`-fixed
  vectors in every representation of `GL_n(𝔸_f)`. The map `κ ↦ (κ_wᵀ)⁻¹` retracts `j_w` and sends
  `K(𝔑)` into `GL_n(𝒪_w)`, and an element of `GU` trivial at `w` is a scalar at `conj w`, so it
  commutes with the image of `j_w`; the general retraction argument
  (`Representation.heckeOperator_comp_apply_mem_weightSpace_of_retraction`) applies.

The action formula and the level algebra statement are for `GL_n` indexed by `Fin n`, as is the
Hecke operator of `η_j` (`HeckeRing.GLn.minusculeDiag`) that they use.

## Main definitions

* `TauCeti.heckeElement`: `c_w^{-j} j_w(γᵀ)`.
* `TauCeti.tauHecke`: the element `τ_{w,j}` of the group ring.

## Main results

* `TauCeti.inv_heckeElement_apply_mem_integralAdeles`: `(c_w^{-j} j_w(γᵀ))⁻¹` is integral, for any
  subfield `K₀`.
* `TauCeti.heckeElement_mem_unitarySimilitudesPlus`: `c_w^{-j} j_w(γᵀ) ∈ GU⁺`;
  `TauCeti.heckeElement_minusculeDiag_mem_unitarySimilitudesPlus`: `c_w^{-j} j_w(η_jᵀ) ∈ GU⁺`.
* `TauCeti.heckeElement_minusculeDiag_mul`: `c_w^{-j} j_w(η_jᵀ)` is multiplicative in `π`;
  `TauCeti.heckeElement_minusculeDiag_mem_similitudePrincipalLevel`: for a unit of `𝒪_w` it lies
  in `K(𝔑)`, when `𝔑` lies neither in `w` nor in a place above the conjugate of the place of `K₀`
  below `w`.
* `TauCeti.map_proj_inv_heckeElement`: the component of `(c_w^{-j} j_w(γᵀ))⁻¹` at `w` is `γ` when
  the place of `K₀` below `w` is split;
  `TauCeti.map_proj_inv_heckeElement_of_ne`: its components at the places other than `w` that do
  not lie above the conjugate of the place of `K₀` below `w` are `1`.
* `TauCeti.tauHecke_eq_zero_of_lt`: `τ_{w,j} = 0` for `j > n`.
* `TauCeti.tauHecke_mem_supported_unitarySimilitudesPlus`: `τ_{w,j}` is supported on `GU⁺`.
* `Representation.asAlgebraHom_tauHecke_apply_eq_sum`: `τ_{w,j}` acts as the sum of the actions
  of its summands.
* `Representation.asAlgebraHom_tauHecke_apply`: the action of `τ_{w,j}` on `K(𝔑)`-fixed vectors
  when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`.
* `TauCeti.tauHecke_mem_universalLevelAlgebra`: `τ_{w,j}` lies in the universal level algebra of
  `K(𝔑)` when `𝔑 ⊄ w` and `𝔑 ⊄ conj w`, in particular at a safe place.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), §3.2.

## Attribution

Adapted from `New.Variety.invHeckeIsogeny` and `New.Variety.heckeSum` in
`src/Lib/Shimura/HeckeTower/HeckeData.lean`, and `New.Variety.invHeckeIsogeny_mem_GUPlus`,
`New.Variety.conj_conjAtSplit`, `New.Variety.commute_conjAtSplit`,
`New.Variety.conjAtSplit_dualComponent`, `New.Variety.mem_heckeAlgebra_of_mem_fixedToEigen`,
`New.Variety.asAlgebraHom_heckeSum`, `New.Variety.heckeSum_mem_heckeAlgebra` and
`New.Variety.tauHecke` in `src/Lib/Shimura/HeckeTower/Model.lean`, of the Riemann Hypothesis
project of the Lean community (https://github.com/leanprover-community/riemann-hypothesis,
Apache 2.0, at commit `bc0e48a9c6`), which descends from grh-lean
(https://github.com/lsernau/grh-lean). `TauCeti.map_proj_inv_heckeElement_of_ne` is adapted from
`New.Variety.invHeckeIsogeny_inv_mulVec_of_ne` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of the same project.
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
@[simp]
theorem inv_heckeElement (π : (w.adicCompletion E)ˣ) (j : ℕ) (γ : GL ι (w.adicCompletion E)) :
    (heckeElement K₀ hw π j γ)⁻¹ = ofSplitPlace E ι w hw γ * centralScalar E K₀ ι w π ^ j := by
  rw [heckeElement_def, dualOfSplitPlace_transpose, _root_.mul_inv_rev, inv_inv, map_inv,
    Subgroup.coe_inv, inv_inv]

/-- **The component of `(c_w^{-j} j_w(γᵀ))⁻¹` at `w` is `γ`** when the place of `K₀` below `w` is
split, as `c_w` is trivial at `w`. -/
theorem map_proj_inv_heckeElement [IsCMField K₀]
    (hu : (w.under (𝓞 K₀)).conjPlace ≠ w.under (𝓞 K₀)) (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (γ : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)
      (heckeElement K₀ hw π j γ)⁻¹ = γ := by
  rw [inv_heckeElement, map_mul, map_pow, map_proj_centralScalar_self hu, one_pow, mul_one,
    ← proj_eq_map, proj_ofSplitPlace_self]

/-- **The Hecke element at `w` is trivial away from `w` and the places above the conjugate of the
place of `K₀` below `w`.** The component of `(c_w^{-j} j_w(γᵀ))⁻¹` at a finite place `u ≠ w` is
`1` when the place of `K₀` below `u` is not the conjugate of the one below `w`. -/
theorem map_proj_inv_heckeElement_of_ne [IsCMField K₀] {u : HeightOneSpectrum (𝓞 E)} (hu : u ≠ w)
    (hu' : u.under (𝓞 K₀) ≠ (w.under (𝓞 K₀)).conjPlace) (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (γ : GL ι (w.adicCompletion E)) :
    GeneralLinearGroup.map (FiniteAdeleRing.proj E u : 𝔸ᶠ[E] →+* u.adicCompletion E)
      (heckeElement K₀ hw π j γ)⁻¹ = 1 := by
  have h₁ : u.conjPlace.under (𝓞 K₀) ≠ w.under (𝓞 K₀) := fun h ↦
    hu' (by rw [← h, under_conjPlace_eq_conjPlace_under, conjPlace_conjPlace])
  have h₂ : u ≠ w.conjPlace := fun h ↦ hu' (by rw [h, under_conjPlace_eq_conjPlace_under])
  rw [inv_heckeElement, map_mul, map_pow, map_proj_centralScalar_of_under_ne h₁, one_pow, mul_one,
    ← proj_eq_map, proj_ofSplitPlace_of_ne hw hu h₂]

/-- **The inverses of the Hecke elements are integral.** For an element `ϖ ∈ 𝒪_w` whose image `π`
in `E_w` is a unit, and `γ ∈ GL_n(E_w)` the image of an integral matrix `A` with `A B = ϖ 1` for an
integral `B`, the inverse `ι_w(γ) c_w^j` of `c_w^{-j} j_w(γᵀ)` has integral entries for every `j`
such that `ker Ā = 0` when `j = 0`. -/
theorem inv_heckeElement_apply_mem_integralAdeles {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π)
    {A B : Matrix ι ι (w.adicCompletionIntegers E)} (hAB : A * B = ϖ • 1)
    {γ : GL ι (w.adicCompletion E)} (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ) {j : ℕ}
    (hj₀ : j = 0 → A.residueKer = ⊥) (i k : ι) :
    (↑(heckeElement K₀ hw π j γ)⁻¹ : Matrix ι ι 𝔸ᶠ[E]) i k ∈ integralAdeles (𝓞 E) E := by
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
  · -- `c_w^j` has valuation at most `|π|` at `conj w` when `j > 0`, and is `1` when `j = 0`
    refine proj_conjPlace_ofSplitPlace_apply_mul_mem hw hAB hγ ?_ i k
    have hc := valued_star_finiteAdeleExtension_normUnitsOfAdicCompletion_conjPlace_le
      (K₀ := K₀) hπ_int
    rw [hπ, ← FiniteAdeleRing.proj_apply, map_pow, FiniteAdeleRing.proj_apply, map_pow]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exact Or.inr ⟨hj₀ hj, by rw [hj, pow_zero]⟩
    · exact Or.inl ((pow_le_of_le_one zero_le
        (hc.trans ((mem_adicCompletionIntegers ..).1 hπ_int)) hj.ne').trans hc)
  · rw [proj_ofSplitPlace_of_ne hw hu hu', Units.val_one, Matrix.one_apply]
    split_ifs
    · rw [one_mul]
      exact mem_integralAdeles.1 (pow_mem hy j) _
    · rw [zero_mul]
      exact zero_mem _

/-- **The Hecke elements lie in `GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, an element
`ϖ ∈ 𝒪_w` whose image `π` in `E_w` is a unit, and `γ ∈ GL_n(E_w)` the image of an integral
matrix `A` with `A B = ϖ 1` for an integral `B`, the element `c_w^{-j} j_w(γᵀ)` lies in `GU⁺` for
every `j` such that `ker Ā = 0` when `j = 0`; in particular for `j = dim ker Ā`. -/
theorem heckeElement_mem_unitarySimilitudesPlus [IsCMField K₀] [Algebra.IsQuadraticExtension ℚ K₀]
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}
    (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {A B : Matrix ι ι (w.adicCompletionIntegers E)}
    (hAB : A * B = ϖ • 1) {γ : GL ι (w.adicCompletion E)}
    (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ) {j : ℕ} (hj₀ : j = 0 → A.residueKer = ⊥) :
    heckeElement K₀ hw π j γ ∈ unitarySimilitudesPlus E ι :=
  -- `c_w^{-j} ∈ GU`, `j_w(γᵀ) ∈ U(𝔸_f) ⊆ GU`, and the inverse `ι_w(γ) c_w^j` is integral
  mem_unitarySimilitudesPlus_iff.2 ⟨mul_mem (inv_mem (pow_mem
    (centralScalar_mem_unitarySimilitudes w π) j))
    (finiteAdelicUnitaryGroup_le_unitarySimilitudes (SetLike.coe_mem _)),
    inv_heckeElement_apply_mem_integralAdeles hw hπ hAB hγ hj₀⟩

/-- **`c_w^{-j} j_w(η_jᵀ)` lies in `GU⁺`.** For an imaginary quadratic field `K₀ ⊆ E`, an element
`ϖ ∈ 𝒪_w` whose image `π` in `E_w` is a unit, and any `j`, the element `c_w^{-j} j_w(η_jᵀ)`, for
`η_j = diag(π 1_j, 1_{n - j})`, lies in `GU⁺`. -/
theorem heckeElement_minusculeDiag_mem_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (n j : ℕ) :
    heckeElement K₀ hw π j (HeckeRing.GLn.minusculeDiag π n j) ∈
      unitarySimilitudesPlus E (Fin n) :=
  heckeElement_mem_unitarySimilitudesPlus hw hπ
    (HeckeRing.GLn.minusculeDiagLift_mul_minusculeDiagLiftCompl ϖ n j)
    (HeckeRing.GLn.map_minusculeDiagLift hπ n j) fun hj ↦ by
      -- `η_0 = 1`
      simp [hj, HeckeRing.GLn.minusculeDiagLift_def, residueKer_one]

/-- `c_w^{-j} j_w(η_jᵀ)`, for `η_j = diag(π 1_j, 1_{n - j})`, is multiplicative in `π`. -/
theorem heckeElement_minusculeDiag_mul (π π' : (w.adicCompletion E)ˣ) (n j : ℕ) :
    heckeElement K₀ hw (π * π') j (HeckeRing.GLn.minusculeDiag (π * π') n j) =
      heckeElement K₀ hw π j (HeckeRing.GLn.minusculeDiag π n j) *
        heckeElement K₀ hw π' j (HeckeRing.GLn.minusculeDiag π' n j) := by
  -- `c_w` is central and multiplicative in `π`
  have h (g : GL (Fin n) 𝔸ᶠ[E]) : Commute (centralScalar E K₀ (Fin n) w π' ^ j)⁻¹ g :=
    ((commute_centralScalar w π' g).pow_left j).inv_left
  have hc : (centralScalar E K₀ (Fin n) w (π * π') ^ j)⁻¹ =
      (centralScalar E K₀ (Fin n) w π ^ j)⁻¹ * (centralScalar E K₀ (Fin n) w π' ^ j)⁻¹ := by
    rw [centralScalar_mul, (commute_centralScalar w π (centralScalar E K₀ (Fin n) w π')).mul_pow,
      _root_.mul_inv_rev, (h _).eq]
  simp only [heckeElement_def, HeckeRing.GLn.transposeMulEquiv_minusculeDiag]
  rw [HeckeRing.GLn.minusculeDiag_mul, map_mul, Subgroup.coe_mul, hc]
  exact (h _).mul_mul_mul_comm _ _

/-- For a unit `u` of `𝒪_w`, `c_w^{-j} j_w(diag(u 1_j, 1_{n - j})ᵀ)` lies in `K(𝔑)`, when `𝔑` lies
neither in `w` nor in a place of `E` above the conjugate of the place of `K₀` below `w`, in
particular at a safe place (`TauCeti.IsSafePlace`). -/
theorem heckeElement_minusculeDiag_mem_similitudePrincipalLevel [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] {n : ℕ} {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ∀ v : HeightOneSpectrum (𝓞 E),
      v.under (𝓞 K₀) = (w.under (𝓞 K₀)).conjPlace → ¬ 𝔑 ≤ v.asIdeal)
    (u : (w.adicCompletionIntegers E)ˣ) (j : ℕ) :
    heckeElement K₀ hw (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u) j
      (HeckeRing.GLn.minusculeDiag
        (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u) n j) ∈
        similitudePrincipalLevel E (Fin n) 𝔑 := by
  have hu (u : (w.adicCompletionIntegers E)ˣ) :
      (Units.map (algebraMap _ (w.adicCompletion E)).toMonoidHom u : w.adicCompletion E) ∈
        w.adicCompletionIntegers E := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ValuationSubring.algebraMap_apply]
    exact (u : w.adicCompletionIntegers E).property
  rw [heckeElement_def, HeckeRing.GLn.transposeMulEquiv_minusculeDiag]
  refine mul_mem (inv_mem (pow_mem (centralScalar_mem_similitudePrincipalLevel h𝔑' (hu u)
    (by rw [← map_inv]; exact hu u⁻¹)) j)) (dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑
      (h𝔑' _ (under_conjPlace_eq_conjPlace_under ..))
      ⟨GeneralLinearGroup.diagonal fun i ↦ if (i : ℕ) < j then u else 1, ?_⟩)
  rw [TauCeti.map_diagGL, HeckeRing.GLn.minusculeDiag_def]
  congr 1
  funext i
  split_ifs <;> simp

/-! ### The elements `τ_{w,j}` of the group ring -/

variable (K₀) (S : Type*) [Semiring S]

/-- The element `τ_{w,j} = ∑_{dim U = j} [c_w^{-j} j_w(γ_Uᵀ)]` of the group ring `S[GL_n(𝔸_f)]`,
the sum over the (finitely many) `j`-dimensional subspaces `U` of `k_wⁿ`, for a choice
`U ↦ γ_U ∈ GL_n(E_w)` of coset representatives. -/
def tauHecke (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (ι → ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletion E)) :
    MonoidAlgebra S (GL ι 𝔸ᶠ[E]) :=
  ∑ U ∈ (Set.toFinite {U : Submodule (ResidueField (w.adicCompletionIntegers E))
      (ι → ResidueField (w.adicCompletionIntegers E)) |
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j}).toFinset,
    MonoidAlgebra.of S _ (heckeElement K₀ hw π j (γ U))

/-- The defining equation of `TauCeti.tauHecke`. -/
theorem tauHecke_def (π : (w.adicCompletion E)ˣ) (j : ℕ)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (ι → ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletion E)) :
    tauHecke K₀ hw S π j γ =
      ∑ U ∈ (Set.toFinite {U : Submodule (ResidueField (w.adicCompletionIntegers E))
          (ι → ResidueField (w.adicCompletionIntegers E)) |
          finrank (ResidueField (w.adicCompletionIntegers E)) U = j}).toFinset,
        MonoidAlgebra.of S _ (heckeElement K₀ hw π j (γ U)) :=
  (rfl)

variable {K₀ S}

/-- **`τ_{w,j} = 0` for `j > n`**: there are no `j`-dimensional subspaces of `k_wⁿ`. -/
@[simp]
theorem tauHecke_eq_zero_of_lt (π : (w.adicCompletion E)ˣ) {j : ℕ} (hj : Fintype.card ι < j)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (ι → ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletion E)) :
    tauHecke K₀ hw S π j γ = 0 := by
  rw [tauHecke_def]
  refine Finset.sum_eq_zero fun U hU ↦ absurd ?_ hj.not_ge
  rw [← (Set.Finite.mem_toFinset _).1 hU,
    ← Module.finrank_fintype_fun_eq_card (R := ResidueField (w.adicCompletionIntegers E))]
  exact Submodule.finrank_le U

/-- **`τ_{w,j}` is supported on `GU⁺`**, for an imaginary quadratic field `K₀ ⊆ E`, an element
`ϖ ∈ 𝒪_w` whose image `π` in `E_w` is a unit, and for each `j`-dimensional subspace `U` of `k_wⁿ`
the image `γ_U` of an integral `A` with `A B = ϖ 1` for an integral `B` and with `ker Ā = U`. -/
theorem tauHecke_mem_supported_unitarySimilitudesPlus [IsCMField K₀]
    [Algebra.IsQuadraticExtension ℚ K₀] {ϖ : w.adicCompletionIntegers E}
    {π : (w.adicCompletion E)ˣ} (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) {j : ℕ}
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (ι → ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (ι → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix ι ι (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    tauHecke K₀ hw S π j γ ∈
      MonoidAlgebra.supported S S (unitarySimilitudesPlus E ι : Set (GL ι 𝔸ᶠ[E])) := by
  rw [MonoidAlgebra.supported_eq_span_single, tauHecke_def]
  refine Submodule.sum_mem _ fun U hU ↦
    Submodule.subset_span ⟨_, ?_, (MonoidAlgebra.of_apply ..).symm⟩
  have hU' := (Set.Finite.mem_toFinset _).1 hU
  obtain ⟨A, B, hA, hAB, hAU⟩ := hγ U hU'
  exact heckeElement_mem_unitarySimilitudesPlus hw hπ hAB hA fun hj ↦
    hAU.trans (Submodule.finrank_eq_zero.1 (hU'.trans hj))

end TauCeti

/-! ### The action of `τ_{w,j}` on `K(𝔑)`-fixed vectors -/

namespace Representation

open TauCeti

variable {S : Type*} [CommSemiring S] {V : Type*} [AddCommMonoid V] [Module S V] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)}

/-- **`τ_{w,j}` acts as the sum of its summands.** For a representation `ρ` of `GL_n(𝔸_f)`,
`ρ(τ_{w,j}) v = ∑_{dim U = j} ρ(c_w^{-j} j_w(γ_Uᵀ)) v`. -/
theorem asAlgebraHom_tauHecke_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Representation S (GL ι 𝔸ᶠ[E]) V) (hw : w.conjPlace ≠ w) (π : (w.adicCompletion E)ˣ)
    (j : ℕ)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (ι → ResidueField (w.adicCompletionIntegers E)) → GL ι (w.adicCompletion E)) (v : V) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j γ) v =
      ∑ U ∈ (Set.toFinite {U : Submodule (ResidueField (w.adicCompletionIntegers E))
          (ι → ResidueField (w.adicCompletionIntegers E)) |
          finrank (ResidueField (w.adicCompletionIntegers E)) U = j}).toFinset,
        ρ (heckeElement K₀ hw π j (γ U)) v := by
  rw [tauHecke_def, map_sum, LinearMap.sum_apply]
  simp only [asAlgebraHom_of]

/-- **The action of `τ_{w,j}` on `K(𝔑)`-fixed vectors.** Let `𝔑` be contained in neither `w`
nor `conj w`, `ϖ` a uniformizer of `𝒪_w` with image `π'`, `j ≤ n`, and for each `j`-dimensional
subspace `U` of `k_wⁿ` let `γ_U` be the image of an integral `A` with `A B = ϖ 1` for an integral
`B` and with `ker Ā = U`. On a `K(𝔑)`-fixed vector `v` of a representation `ρ` of `GL_n(𝔸_f)`,
`τ_{w,j}`, formed with the central scalar `c_w` of a unit `π` of `E_w`, acts as `ρ(c_w^{-j})`
applied to the Hecke operator `[GL_n(𝒪_w) η_j GL_n(𝒪_w)]` of `η_j = diag(π' 1_j, 1_{n - j})`
for `ρ ∘ j_w`. In the applications `π = π'`. -/
theorem asAlgebraHom_tauHecke_apply (ρ : Representation S (GL (Fin n) 𝔸ᶠ[E]) V)
    (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)} (h𝔑 : ¬ 𝔑 ≤ w.asIdeal)
    (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (similitudePrincipalLevel E (Fin n) 𝔑).subtype) 1)
    {π : (w.adicCompletion E)ˣ} {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ)
    {π' : (w.adicCompletion E)ˣ} (hπ' : algebraMap _ (w.adicCompletion E) ϖ = π') {j : ℕ}
    (hj : j ≤ n)
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    ρ.asAlgebraHom (tauHecke K₀ hw S π j γ) v =
      ρ (centralScalar E K₀ (Fin n) w π ^ j)⁻¹
        (doubleCosetOperator
          (ρ.comp ((finiteAdelicUnitaryGroup E (Fin n)).subtype.comp
            (dualOfSplitPlace E (Fin n) w hw)))
          (HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
          (HeckeRing.GLn.minusculeDiag π' n j) v) := by
  rw [← asAlgebraHom_sum_dualOfSplitPlace_apply hw ρ h𝔑 h𝔑' hv hϖ hπ' hj
      (Set.toFinite {U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)) |
        finrank (ResidueField (w.adicCompletionIntegers E)) U = j}).toFinset
      (fun U ↦ Set.Finite.mem_toFinset _) γ (fun U hU ↦ hγ U ((Set.Finite.mem_toFinset _).1 hU)),
    ← asAlgebraHom_of, ← mul_apply_eq_comp, ← map_mul, Finset.mul_sum, tauHecke_def]
  simp only [heckeElement_def, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one]

end Representation

namespace TauCeti

open Representation

variable {S : Type*} [CommSemiring S] {n : ℕ} {w : HeightOneSpectrum (𝓞 E)}

/-- **`τ_{w,j}` lies in the universal level algebra of `K(𝔑)`** when `𝔑` is contained in neither
`w` nor `conj w`, in particular at a safe place (`TauCeti.IsSafePlace.not_le`,
`TauCeti.IsSafePlace.not_le_conjPlace`): for a uniformizer `ϖ` of `𝒪_w`, any `j`, the
representatives `γ_U` of `Representation.asAlgebraHom_tauHecke_apply`, and the central scalar `c_w`
of any unit `π` of `E_w`, `τ_{w,j}` maps `K(𝔑)`-fixed vectors of every representation of
`GL_n(𝔸_f)` to `K(𝔑)`-fixed vectors (`Submonoid.universalLevelAlgebra_le`,
`Representation.mem_levelAlgebra_toSubmonoid_iff`). -/
theorem tauHecke_mem_universalLevelAlgebra (hw : w.conjPlace ≠ w) {𝔑 : Ideal (𝓞 E)}
    (h𝔑 : ¬ 𝔑 ≤ w.asIdeal) (h𝔑' : ¬ 𝔑 ≤ w.conjPlace.asIdeal) (π : (w.adicCompletion E)ˣ)
    {ϖ : w.adicCompletionIntegers E} (hϖ : Irreducible ϖ) {j : ℕ}
    (γ : Submodule (ResidueField (w.adicCompletionIntegers E))
      (Fin n → ResidueField (w.adicCompletionIntegers E)) → GL (Fin n) (w.adicCompletion E))
    (hγ : ∀ U : Submodule (ResidueField (w.adicCompletionIntegers E))
        (Fin n → ResidueField (w.adicCompletionIntegers E)),
      finrank (ResidueField (w.adicCompletionIntegers E)) U = j →
      ∃ A B : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers E),
        A.map (algebraMap _ (w.adicCompletion E)) = γ U ∧ A * B = ϖ • 1 ∧ A.residueKer = U) :
    tauHecke K₀ hw S π j γ ∈
      (similitudePrincipalLevel E (Fin n) 𝔑).toSubmonoid.universalLevelAlgebra S := by
  refine Submonoid.mem_universalLevelAlgebra.2 fun V _ _ ρ ↦
    mem_levelAlgebra_toSubmonoid_iff.2 fun v hv ↦ ?_
  by_cases hj : j ≤ n
  swap
  · rw [tauHecke_eq_zero_of_lt hw π (by rwa [Fintype.card_fin, ← not_le]) γ, map_zero,
      LinearMap.zero_apply]
    exact zero_mem _
  -- the image `π'` of `ϖ` in `E_w`, a unit
  set π' := Units.mk0 (algebraMap _ (w.adicCompletion E) ϖ) (by simpa using hϖ.ne_zero)
  rw [ρ.asAlgebraHom_tauHecke_apply hw h𝔑 h𝔑' hv hϖ (π' := π') rfl hj γ hγ]
  -- `c_w^{-j}` is central, so it preserves `K(𝔑)`-fixed vectors
  refine map_mem_weightSpace_of_commute ?_ fun κ ↦
    (((commute_centralScalar w π _).pow_left j).inv_left.map ρ).symm
  -- `(·ᵀ)⁻¹ ∘ proj_w` retracts `j_w`, and `j_w(h)` centralizes each `κ ∈ K(𝔑)` trivial at `w`
  rw [doubleCosetOperator_def]
  refine heckeOperator_comp_apply_mem_weightSpace_of_retraction
    (a := (finiteAdelicUnitaryGroup E (Fin n)).subtype.comp (dualOfSplitPlace E (Fin n) w hw))
    (r := GeneralLinearGroup.inverseTranspose.toMonoidHom.comp
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E)))
    (inverseTranspose_map_proj_dualOfSplitPlace hw)
    (fun h hh ↦ dualOfSplitPlace_mem_similitudePrincipalLevel hw h𝔑 h𝔑' hh)
    (fun _ hκ ↦ inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel hκ)
    (fun h k hk ↦ DoubleCoset.indicator_doubleCoset_mul_right _ h hk)
    (fun k hk h ↦ DoubleCoset.indicator_doubleCoset_mul_left _ h hk)
    (fun h _ κ hκ ↦ commute_dualOfSplitPlace_of_mem_ker_inf hw
      (inf_le_inf_left _ (similitudePrincipalLevel_le 𝔑) hκ) h) hv

end TauCeti
